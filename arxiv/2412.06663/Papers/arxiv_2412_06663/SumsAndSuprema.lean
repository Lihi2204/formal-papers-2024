module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pietruszczak, "Different Theories
   of Parts", arXiv:2412.06663, https://arxiv.org/abs/2412.06663, DOI:
   https://doi.org/10.24425/pfns.2023.146786. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06663.BasicConcepts

/-!
# Mereological Sums and Suprema

This module formalizes Section 3 (`sec3`) of Andrzej Pietruszczak, *"Different Theories of Parts"*
(`arXiv:2412.06663`), developing Leśniewski–Tarski mereological sums (`IsPartSum`), uniqueness and
extensionality principles (`HasUniqueSum`, `HasUniqueSingletonSum`, `HasPartExtensionality`,
`HasIngrediensExtensionality`), and mereological suprema (`IsSup`), together with concrete
verification on nonempty finite sets of natural numbers (`NonemptyFinsetNat`).

All definitions and theorems use shared `Mereology` primitives (`PaperLib.Order.Mereology.Basic`)
and Mathlib's `IsStrictOrder` / `partialOrderOfSO`.

## Main declarations

- Collective classes as mereological sums (Section 3.1):
  `Papers.arxiv_2412_06663.isSum_iff_primitive`,
  `Papers.arxiv_2412_06663.isSum_parts_of_not_isAtom`,
  `Papers.arxiv_2412_06663.not_isSum_empty_and_isSum_univ_unique`.
- Uniqueness and extensionality principles (Section 3.2):
  `Papers.arxiv_2412_06663.isSum_singleton_iff_eq_of_hasUniqueSingletonSum`,
  `Papers.arxiv_2412_06663.hasPartExtensionality_of_hasUniqueSum`,
  `Papers.arxiv_2412_06663.extensionality_of_strictOrder_and_uniqueSum`.
- Mereological suprema (Section 3.3):
  `Papers.arxiv_2412_06663.isSup_ingredienses`,
  `Papers.arxiv_2412_06663.isSup_singleton_iff_eq_of_isAntisymmStrict`,
  `Papers.arxiv_2412_06663.isSup_empty_iff_isZero`.
- Concrete model verification:
  `Papers.arxiv_2412_06663.hasUniqueSum_nonemptyFinsetStrictSubset`,
  `Papers.arxiv_2412_06663.nonemptyFinsetStrictSubset_sums_and_suprema`,
  `Papers.arxiv_2412_06663.atom_parts_eq_empty_nonemptyFinsetStrictSubset`.

## Source correspondence

- `main.tex` (`arXiv:2412.06663`, Section 3 `sec3`):
  - Section 3.1, `\eqref{def-Sum}`:
    `isSum_iff_primitive`, `isSum_parts_of_not_isAtom`, `not_isSum_empty_and_isSum_univ_unique`
    (with `Mereology.IsPartSum.nonempty`, `Mereology.isPartSum_of_mem_subset_ingrediens`,
    `Mereology.isPartSum_singleton`, `Mereology.isPartSum_ingredienses`,
    `Mereology.isPartSum_univ_iff_isUnity`).
  - Section 3.2, `\eqref{fun-Sum}`, `\eqref{sf-Sum}`, `\eqref{ext-PP}`, `\eqref{ext-Ing}`:
    `isSum_singleton_iff_eq_of_hasUniqueSingletonSum`, `hasPartExtensionality_of_hasUniqueSum`,
    `extensionality_of_strictOrder_and_uniqueSum` (with
    `Mereology.HasUniqueSum.hasUniqueSingletonSum`,
    `Mereology.hasIngrediensExtensionality_of_antisymm`).
  - Section 3.3, `\eqref{def-Sup}`, `\eqref{fun-Sup}`:
    `isSup_ingredienses`, `isSup_singleton_iff_eq_of_isAntisymmStrict`, `isSup_empty_iff_isZero`
    (with `Mereology.isSup_iff_isLUB`, `Mereology.isSup_singleton`, `Mereology.isSup_unique`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06663

open PaperLib.Mereology

section MereologicalSums

variable {U : Type*}

/-! ### Section 3.1: Collective classes as mereological sums (`\eqref{def-Sum}`) -/

/-- Expansion of `IsPartSum P x S` purely in terms of the primitive proper parthood relation `P`
and identity, avoiding the derived relations `ingrediens` and `overlaps`. -/
theorem isSum_iff_primitive (P : U → U → Prop) (x : U) (S : Set U) :
    IsPartSum P x S ↔
      (∀ s ∈ S, s = x ∨ P s x) ∧
        ∀ u, (u = x ∨ P u x) → ∃ s ∈ S, s = u ∨ P s u ∨ P u s ∨ ∃ z, P z s ∧ P z u := by
  rw [isPartSum_def]
  simp only [ingrediens_def, overlaps_iff_eq_or_part_or_common_part]

/-- Any non-atomic object `x` is a mereological sum of the set `{u : U | P u x}` of all its
proper parts (`main.tex:290`). -/
theorem isSum_parts_of_not_isAtom {P : U → U → Prop} {x : U} (hx : ¬ IsAtom P x) :
    IsPartSum P x {u : U | P u x} := by
  rw [isAtom_def, not_not] at hx
  rcases hx with ⟨z, hzx⟩
  rw [isPartSum_def]
  refine ⟨fun s hs ↦ ingrediens_of_part hs, fun u hux ↦ ?_⟩
  rcases (ingrediens_def P u x).1 hux with rfl | hux
  · exact ⟨z, hzx, overlaps_of_part hzx⟩
  · exact ⟨u, hux, overlaps_refl P u⟩

/-- No object is a mereological sum of the empty set `∅` (`main.tex:276`), and under strict
antisymmetry of `P`, the universe `Set.univ` has at most one mereological sum (`main.tex:297`). -/
theorem not_isSum_empty_and_isSum_univ_unique (P : U → U → Prop) :
    (∀ x : U, ¬ IsPartSum P x ∅) ∧
      (IsAntisymmStrict P → ∀ x y : U, IsPartSum P x Set.univ → IsPartSum P y Set.univ → x = y) :=
  ⟨fun _ h ↦ Set.not_nonempty_empty h.nonempty, fun hant _ _ hx hy ↦
    eq_of_isUnity hant (isPartSum_univ_iff_isUnity.1 hx) (isPartSum_univ_iff_isUnity.1 hy)⟩

end MereologicalSums

section SumUniquenessAndExtensionality

variable {U : Type*}

/-! ### Section 3.2: Uniqueness of sums and extensionality (`\eqref{fun-Sum}`, `\eqref{sf-Sum}`,
`\eqref{ext-PP}`, `\eqref{ext-Ing}`) -/

/-- Under uniqueness of singleton sums (`\eqref{sf-Sum}`), `x` is a mereological sum of `{y}`
if and only if `x = y` (`main.tex:308`). -/
theorem isSum_singleton_iff_eq_of_hasUniqueSingletonSum {P : U → U → Prop}
    (h : HasUniqueSingletonSum P) (x y : U) :
    IsPartSum P x {y} ↔ x = y := by
  rw [hasUniqueSingletonSum_def] at h
  exact ⟨fun hxy ↦ h x y hxy, fun hxy ↦ hxy ▸ isPartSum_singleton P y⟩

/-- Uniqueness of mereological sums (`\eqref{fun-Sum}`) implies extensionality with respect to
proper parthood (`\eqref{ext-PP}`) for non-atomic elements (`main.tex:314`). -/
theorem hasPartExtensionality_of_hasUniqueSum {P : U → U → Prop} (h : HasUniqueSum P) :
    HasPartExtensionality P := by
  rw [hasUniqueSum_def] at h
  rw [hasPartExtensionality_def]
  intro x y ⟨z, hzx⟩ hiff
  have hx_natom : ¬ IsAtom P x := fun ha ↦ (isAtom_def P x).1 ha ⟨z, hzx⟩
  have hy_natom : ¬ IsAtom P y := fun ha ↦ (isAtom_def P y).1 ha ⟨z, (hiff z).1 hzx⟩
  have hset : {u : U | P u x} = {u : U | P u y} := Set.ext hiff
  have hx_sum : IsPartSum P x {u : U | P u x} := isSum_parts_of_not_isAtom hx_natom
  have hy_sum : IsPartSum P y {u : U | P u x} := by
    rw [hset]
    exact isSum_parts_of_not_isAtom hy_natom
  exact h {u : U | P u x} x y hx_sum hy_sum

/-- Combined Section 3.2 deductions: `HasUniqueSum P` entails both `HasUniqueSingletonSum P`
(`\eqref{sf-Sum}`) and `HasPartExtensionality P` (`\eqref{ext-PP}`), while strict antisymmetry
(e.g., `[IsStrictOrder U P]`) yields `HasIngrediensExtensionality P` (`\eqref{ext-Ing}`). -/
theorem extensionality_of_strictOrder_and_uniqueSum (P : U → U → Prop) :
    (HasUniqueSum P → HasUniqueSingletonSum P ∧ HasPartExtensionality P) ∧
      (IsStrictOrder U P → HasIngrediensExtensionality P) := by
  refine ⟨fun hus ↦ ⟨hus.hasUniqueSingletonSum, hasPartExtensionality_of_hasUniqueSum hus⟩,
    fun hspo ↦ ?_⟩
  have _ := hspo
  rw [hasIngrediensExtensionality_def]
  intro x y hiff
  exact ingrediens_antisymm isAntisymmStrict_of_isStrictOrder
    ((hiff x).1 (ingrediens_refl P x)) ((hiff y).2 (ingrediens_refl P y))

end SumUniquenessAndExtensionality

section Suprema

variable {U : Type*}

/-! ### Section 3.3: Mereological suprema (`\eqref{def-Sup}`, `\eqref{fun-Sup}`) -/

/-- Every object `x` is a mereological supremum of the set `{u : U | ingrediens P u x}` of all
its ingredienses (`main.tex:326`). -/
theorem isSup_ingredienses (P : U → U → Prop) (x : U) :
    IsSup P x {u : U | ingrediens P u x} := by
  rw [isSup_def]
  exact ⟨fun _ hs ↦ hs, fun _ hu ↦ hu x (ingrediens_refl P x)⟩

/-- Under strict antisymmetry of `P`, `x` is a mereological supremum of `{y}` if and only if
`x = y` (`main.tex:330`). -/
theorem isSup_singleton_iff_eq_of_isAntisymmStrict {P : U → U → Prop}
    (hant : IsAntisymmStrict P) (x y : U) :
    IsSup P x {y} ↔ x = y :=
  ⟨fun hx ↦ isSup_unique hant hx (isSup_singleton P y), fun hxy ↦ hxy ▸ isSup_singleton P y⟩

/-- An object `x` is a mereological supremum of the empty set `∅` if and only if `x` is a
mereological zero (unlike `IsPartSum`, which never holds for `∅`). -/
theorem isSup_empty_iff_isZero (P : U → U → Prop) (x : U) :
    IsSup P x ∅ ↔ IsZero P x := by
  rw [isSup_def, isZero_def]
  simp

end Suprema

section ConcreteModel

/-! ### Non-degenerate model verification on `NonemptyFinsetNat` -/

private lemma subset_of_isSum_nonemptyFinsetStrictSubset
    {S : Set NonemptyFinsetNat} {x y : NonemptyFinsetNat}
    (hx : IsPartSum nonemptyFinsetStrictSubset x S)
    (hy : ∀ s ∈ S, ingrediens nonemptyFinsetStrictSubset s y) :
    x.1 ⊆ y.1 := by
  rw [isPartSum_def] at hx
  intro a ha
  have hax : ingrediens nonemptyFinsetStrictSubset
      ⟨{a}, Finset.singleton_nonempty a⟩ x :=
    (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 ha)
  rcases hx.2 ⟨{a}, Finset.singleton_nonempty a⟩ hax with ⟨s, hsS, hov⟩
  rw [overlaps_part_def] at hov
  rcases hov with ⟨z, hzs, hza⟩
  rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hzs hza
  rcases z.2 with ⟨b, hb⟩
  have hba : b = a := Finset.mem_singleton.1 (hza hb)
  have has : a ∈ s.1 := hba ▸ hzs hb
  have hsy : s.1 ⊆ y.1 := (ingrediens_nonemptyFinsetStrictSubset_iff s y).1 (hy s hsS)
  exact hsy has

/-- `NonemptyFinsetNat` under strict subset satisfies uniqueness of mereological sums
(`\eqref{fun-Sum}`). -/
theorem hasUniqueSum_nonemptyFinsetStrictSubset :
    HasUniqueSum nonemptyFinsetStrictSubset := by
  rw [hasUniqueSum_def]
  intro S x y hx hy
  have hx' := hx
  have hy' := hy
  rw [isPartSum_def] at hx' hy'
  exact Subtype.ext (Finset.Subset.antisymm
    (subset_of_isSum_nonemptyFinsetStrictSubset hx hy'.1)
    (subset_of_isSum_nonemptyFinsetStrictSubset hy hx'.1))

/-- Verification of Section 3 properties on `NonemptyFinsetNat`:
`HasUniqueSingletonSum`, `HasPartExtensionality`, `HasIngrediensExtensionality`, joint sum and
supremum of `{{0, 1}, {1, 2}}` at `{0, 1, 2}`, and nonexistence of sums or suprema of `∅`. -/
theorem nonemptyFinsetStrictSubset_sums_and_suprema :
    let s₁ : NonemptyFinsetNat := ⟨{0, 1}, by simp⟩
    let s₂ : NonemptyFinsetNat := ⟨{1, 2}, by simp⟩
    let s : NonemptyFinsetNat := ⟨{0, 1, 2}, by simp⟩
    HasUniqueSingletonSum nonemptyFinsetStrictSubset ∧
      HasPartExtensionality nonemptyFinsetStrictSubset ∧
      HasIngrediensExtensionality nonemptyFinsetStrictSubset ∧
      IsPartSum nonemptyFinsetStrictSubset s {s₁, s₂} ∧
      IsSup nonemptyFinsetStrictSubset s {s₁, s₂} ∧
      (∀ x, ¬ IsPartSum nonemptyFinsetStrictSubset x ∅) ∧
      (∀ x, ¬ IsSup nonemptyFinsetStrictSubset x ∅) := by
  intro s₁ s₂ s
  have hext := extensionality_of_strictOrder_and_uniqueSum nonemptyFinsetStrictSubset
  have hsing_part := hext.1 hasUniqueSum_nonemptyFinsetStrictSubset
  have hing := hext.2 isStrictOrder_nonemptyFinsetStrictSubset
  have hs₁ : ingrediens nonemptyFinsetStrictSubset s₁ s := by
    rw [ingrediens_nonemptyFinsetStrictSubset_iff]
    decide
  have hs₂ : ingrediens nonemptyFinsetStrictSubset s₂ s := by
    rw [ingrediens_nonemptyFinsetStrictSubset_iff]
    decide
  have hsub : ∀ t ∈ ({s₁, s₂} : Set NonemptyFinsetNat),
      ingrediens nonemptyFinsetStrictSubset t s := by
    rintro t (rfl | rfl)
    · exact hs₁
    · exact hs₂
  refine ⟨hsing_part.1, hsing_part.2, hing, ?_, ?_,
    (not_isSum_empty_and_isSum_univ_unique nonemptyFinsetStrictSubset).1, ?_⟩
  · rw [isPartSum_def]
    refine ⟨hsub, fun u hus ↦ ?_⟩
    rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hus
    rcases u.2 with ⟨a, ha⟩
    have ha012 : a ∈ ({0, 1, 2} : Finset ℕ) := hus ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha012
    rcases ha012 with rfl | rfl | rfl
    · refine ⟨s₁, Or.inl rfl, (overlaps_part_def _ _ _).2 ⟨⟨{0}, by simp⟩, ?_, ?_⟩⟩
      · rw [ingrediens_nonemptyFinsetStrictSubset_iff]; decide
      · rw [ingrediens_nonemptyFinsetStrictSubset_iff]; exact Finset.singleton_subset_iff.2 ha
    · refine ⟨s₁, Or.inl rfl, (overlaps_part_def _ _ _).2 ⟨⟨{1}, by simp⟩, ?_, ?_⟩⟩
      · rw [ingrediens_nonemptyFinsetStrictSubset_iff]; decide
      · rw [ingrediens_nonemptyFinsetStrictSubset_iff]; exact Finset.singleton_subset_iff.2 ha
    · refine ⟨s₂, Or.inr rfl, (overlaps_part_def _ _ _).2 ⟨⟨{2}, by simp⟩, ?_, ?_⟩⟩
      · rw [ingrediens_nonemptyFinsetStrictSubset_iff]; decide
      · rw [ingrediens_nonemptyFinsetStrictSubset_iff]; exact Finset.singleton_subset_iff.2 ha
  · rw [isSup_def]
    refine ⟨hsub, fun u hu ↦ ?_⟩
    rw [ingrediens_nonemptyFinsetStrictSubset_iff]
    have hu₁ : s₁.1 ⊆ u.1 :=
      (ingrediens_nonemptyFinsetStrictSubset_iff s₁ u).1 (hu s₁ (Or.inl rfl))
    have hu₂ : s₂.1 ⊆ u.1 :=
      (ingrediens_nonemptyFinsetStrictSubset_iff s₂ u).1 (hu s₂ (Or.inr rfl))
    intro a ha
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hu₁ (by decide)
    · exact hu₁ (by decide)
    · exact hu₂ (by decide)
  · intro x hx
    rw [isSup_empty_iff_isZero] at hx
    exact (noZero_def _).1 noZero_nonemptyFinsetStrictSubset nontrivial_nonemptyFinsetNat ⟨x, hx⟩

/-- In `NonemptyFinsetNat`, the distinct singletons `{0}` and `{1}` have identical (empty) sets
of proper parts, confirming why `\eqref{ext-PP}` requires the non-atom assumption. -/
theorem atom_parts_eq_empty_nonemptyFinsetStrictSubset :
    let a₀ : NonemptyFinsetNat := ⟨{0}, Finset.singleton_nonempty 0⟩
    let a₁ : NonemptyFinsetNat := ⟨{1}, Finset.singleton_nonempty 1⟩
    a₀ ≠ a₁ ∧
      (∀ u, nonemptyFinsetStrictSubset u a₀ ↔ nonemptyFinsetStrictSubset u a₁) := by
  intro a₀ a₁
  refine ⟨by decide, fun u ↦ ?_⟩
  rw [nonemptyFinsetStrictSubset_iff, nonemptyFinsetStrictSubset_iff,
    Finset.ssubset_singleton_iff, Finset.ssubset_singleton_iff]

end ConcreteModel

end Papers.arxiv_2412_06663
