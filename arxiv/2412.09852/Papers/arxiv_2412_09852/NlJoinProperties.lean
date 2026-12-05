module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Keehan, Arkadii Slinko, "A
   composition of Condorcet domains", arXiv:2412.09852, https://arxiv.org/abs/2412.09852v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09852.NlJoin

import Mathlib.Data.Finset.Max

/-!
# Ampleness, Maximality, and Copiousness of Never-Last Compositions

This module proves the remaining conclusions of repaired `Theorem 1`:
ampleness, maximality (on finite alternative sets), and copiousness of `nlJoin a₁ aₙ D₁ D₂`.

## Main declarations

- `nlJoin_isAmple`, `nlJoin_isAmple_of_card`
- `nlJoin_isMaximal_of_isCondorcet`, `nlJoin_isMaximal`
- `nlJoin_isCopious_of_isAmple_of_isCondorcet`, `nlJoin_isCopious_of_isCondorcet`,
  `nlJoin_isCopious`

## Source correspondence

Corresponds to the second and third paragraphs of the proof of Theorem `\label{thm:maxmax}`
in `NLjoins.tex` (`arXiv:2412.09852v1`, `L155–L166`).

## Formalization Notes

Copiousness of `D₁ ◇ D₂` requires `4 ≤ |α|` (or ampleness of `D₁, D₂`), and maximality assumes
finiteness of `α`; see `SmallDomains.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section Ampleness

/-- **Theorem 1 (Ampleness)**: If `D₁` and `D₂` are nonempty and ample, then `nlJoin a₁ aₙ D₁ D₂`
is ample. -/
theorem nlJoin_isAmple {α : Type*} {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    (hne₁ : D₁.Nonempty) (hne₂ : D₂.Nonempty) (hA₁ : IsAmple D₁) (hA₂ : IsAmple D₂) :
    IsAmple (nlJoin a₁ aₙ D₁ D₂) := by
  rw [isAmple_def]
  intro x y hxy
  by_cases hxₙ : x = aₙ
  · by_cases hy₁ : y = a₁
    · obtain ⟨v, hv⟩ := hne₂
      refine ⟨LinearOrdering.extendBottom a₁ v, (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr
        (Or.inr ⟨v, hv, rfl⟩), ?_⟩
      simpa [hxₙ, hy₁] using LinearOrdering.extendBottom_lt_self v hne.symm
    · rw [isAmple_def] at hA₂
      obtain ⟨v, hv, hlt⟩ := hA₂ ⟨aₙ, hne.symm⟩ ⟨y, hy₁⟩
        (fun h ↦ hxy (hxₙ ▸ (congrArg Subtype.val h)))
      refine ⟨LinearOrdering.extendBottom a₁ v, (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr
        (Or.inr ⟨v, hv, rfl⟩), ?_⟩
      rw [hxₙ]
      exact (LinearOrdering.extendBottom_lt_of_ne v hne.symm hy₁).mpr hlt
  · by_cases hyₙ : y = aₙ
    · obtain ⟨u, hu⟩ := hne₁
      refine ⟨LinearOrdering.extendBottom aₙ u, (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr
        (Or.inl ⟨u, hu, rfl⟩), ?_⟩
      rw [hyₙ]
      exact LinearOrdering.extendBottom_lt_self u hxₙ
    · rw [isAmple_def] at hA₁
      obtain ⟨u, hu, hlt⟩ := hA₁ ⟨x, hxₙ⟩ ⟨y, hyₙ⟩ (fun h ↦ hxy (congrArg Subtype.val h))
      exact ⟨LinearOrdering.extendBottom aₙ u, (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr
        (Or.inl ⟨u, hu, rfl⟩), (LinearOrdering.extendBottom_lt_of_ne u hxₙ hyₙ).mpr hlt⟩

private noncomputable def sumUnitSubEquiv {α : Type*} (a : α) : Unit ⊕ {t : α // t ≠ a} ≃ α :=
  let _ := Classical.propDecidable
  { toFun := Sum.elim (fun _ ↦ a) Subtype.val
    invFun := fun t ↦ if ht : t = a then Sum.inl () else Sum.inr ⟨t, ht⟩
    left_inv := fun s ↦ by
      cases s with
      | inl u => cases u; simp
      | inr x => simp [x.2]
    right_inv := fun t ↦ by by_cases ht : t = a <;> simp [ht] }

private theorem card_eq_one_add_card_sub {α : Type*} (a : α) :
    ENat.card α = 1 + ENat.card {t : α // t ≠ a} := by
  rw [← ENat.card_congr (sumUnitSubEquiv a), ENat.card_sum]
  have h1 : ENat.card Unit = 1 := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_unique]; rfl
  rw [h1]

private theorem exists_ne_sub_of_three_le_card {α : Type*} (hcard : 3 ≤ ENat.card α) (a : α) :
    ∃ x y : {t : α // t ≠ a}, x ≠ y := by
  by_contra h
  push Not at h
  have hsub : Subsingleton {t : α // t ≠ a} := ⟨h⟩
  have hle1 : ENat.card {t : α // t ≠ a} ≤ 1 := ENat.card_le_one
  have hle2 : ENat.card α ≤ 2 := by
    rw [card_eq_one_add_card_sub a]
    calc (1 : ℕ∞) + ENat.card {t : α // t ≠ a} ≤ 1 + 1 := add_le_add le_rfl hle1
      _ = 2 := one_add_one_eq_two
  have h3 : (3 : ℕ∞) ≤ 2 := hcard.trans hle2
  exact absurd h3 (by decide)

/-- **Theorem 1 (Ampleness for `3 ≤ |α|`)**: When `3 ≤ ENat.card α`, ampleness of `D₁` and `D₂`
suffices for ampleness of `nlJoin a₁ aₙ D₁ D₂`. -/
theorem nlJoin_isAmple_of_card {α : Type*} (hcard : 3 ≤ ENat.card α) {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})} (hA₁ : IsAmple D₁) (hA₂ : IsAmple D₂) :
    IsAmple (nlJoin a₁ aₙ D₁ D₂) := by
  obtain ⟨x₁, y₁, hne₁⟩ := exists_ne_sub_of_three_le_card hcard aₙ
  obtain ⟨x₂, y₂, hne₂⟩ := exists_ne_sub_of_three_le_card hcard a₁
  obtain ⟨u, hu, _⟩ := (isAmple_def _).mp hA₁ x₁ y₁ hne₁
  obtain ⟨v, hv, _⟩ := (isAmple_def _).mp hA₂ x₂ y₂ hne₂
  exact nlJoin_isAmple hne ⟨u, hu⟩ ⟨v, hv⟩ hA₁ hA₂

end Ampleness

section Maximality

private theorem extendBottom_erase {α : Type*} {a : α} {w : LinearOrdering α}
    (hbot : ∀ x : α, x ≠ a → w.lt x a) :
    LinearOrdering.extendBottom a (w.erase a) = w := by
  ext x y
  rw [LinearOrdering.extendBottom_lt_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, ⟨hy, hlt⟩ | rfl⟩
    · simpa [LinearOrdering.erase_lt] using hlt
    · exact hbot x hx
  · intro hlt
    by_cases hx : x = a
    · by_cases hy : y = a
      · rw [hx, hy] at hlt
        exact absurd hlt (w.irrefl a)
      · exact absurd (hbot y hy) (w.asymm (hx ▸ hlt))
    · refine ⟨hx, ?_⟩
      by_cases hy : y = a
      · exact Or.inr hy
      · exact Or.inl ⟨hy, by simpa [LinearOrdering.erase_lt] using hlt⟩

/-- **Theorem 1 (Maximality from Condorcetness)**: On a finite alternative set, if
`nlJoin a₁ aₙ D₁ D₂` is Condorcet and `D₁, D₂` are maximal and ample, then `nlJoin a₁ aₙ D₁ D₂`
is maximal. -/
theorem nlJoin_isMaximal_of_isCondorcet {α : Type*} [Finite α] {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    (hcond : IsCondorcet (nlJoin a₁ aₙ D₁ D₂))
    (hmax₁ : IsMaximal D₁) (hmax₂ : IsMaximal D₂) (hA₁ : IsAmple D₁) (hA₂ : IsAmple D₂) :
    IsMaximal (nlJoin a₁ aₙ D₁ D₂) := by
  rw [isMaximal_def]
  refine ⟨hcond, fun w hw ↦ ?_⟩
  let _ : Fintype α := Fintype.ofFinite α
  have _ : Nonempty α := ⟨a₁⟩
  let _ : LinearOrder α := w.toLinearOrder
  let b : α := Finset.univ.max' Finset.univ_nonempty
  have hb : ∀ x : α, x ≤ b := fun x ↦ Finset.le_max' Finset.univ x (Finset.mem_univ x)
  have hbot : ∀ x : α, x ≠ b → w.lt x b := fun x hxb ↦ by
    rw [← LinearOrdering.toLinearOrder_lt]
    exact lt_of_le_of_ne (hb x) hxb
  by_cases hbₙ : b = aₙ
  · rw [hbₙ] at hbot
    have hw_eq : LinearOrdering.extendBottom aₙ (w.erase aₙ) = w := extendBottom_erase hbot
    have hc1 : IsCondorcet (insert w (LinearOrdering.extendBottom aₙ '' D₁)) :=
      hw.mono (Set.insert_subset_insert (by rw [nlJoin_def]; exact Set.subset_union_left))
    have hc2 := hc1.eraseAlt aₙ
    have himg : eraseAlt aₙ (insert w (LinearOrdering.extendBottom aₙ '' D₁)) =
        insert (w.erase aₙ) D₁ := by
      rw [eraseAlt_def, Set.image_insert_eq, Set.image_image]
      congr 1
      ext u; simp [LinearOrdering.erase_extendBottom]
    rw [himg] at hc2
    rw [isMaximal_def] at hmax₁
    have hw1 : w.erase aₙ ∈ D₁ := hmax₁.2 (w.erase aₙ) hc2
    exact (mem_nlJoin_iff a₁ aₙ D₁ D₂ w).mpr (Or.inl ⟨w.erase aₙ, hw1, hw_eq⟩)
  · by_cases hb₁ : b = a₁
    · rw [hb₁] at hbot
      have hw_eq : LinearOrdering.extendBottom a₁ (w.erase a₁) = w := extendBottom_erase hbot
      have hc1 : IsCondorcet (insert w (LinearOrdering.extendBottom a₁ '' D₂)) :=
        hw.mono (Set.insert_subset_insert (by rw [nlJoin_def]; exact Set.subset_union_right))
      have hc2 := hc1.eraseAlt a₁
      have himg : eraseAlt a₁ (insert w (LinearOrdering.extendBottom a₁ '' D₂)) =
          insert (w.erase a₁) D₂ := by
        rw [eraseAlt_def, Set.image_insert_eq, Set.image_image]
        congr 1
        ext u; simp [LinearOrdering.erase_extendBottom]
      rw [himg] at hc2
      rw [isMaximal_def] at hmax₂
      have hw2 : w.erase a₁ ∈ D₂ := hmax₂.2 (w.erase a₁) hc2
      exact (mem_nlJoin_iff a₁ aₙ D₁ D₂ w).mpr (Or.inr ⟨w.erase a₁, hw2, hw_eq⟩)
    · rw [isAmple_def] at hA₁ hA₂
      obtain ⟨u₁, hu₁, h1b⟩ := hA₁ ⟨a₁, hne⟩ ⟨b, hbₙ⟩ (fun h ↦ hb₁ (congrArg Subtype.val h).symm)
      obtain ⟨u₂, hu₂, hb1⟩ := hA₁ ⟨b, hbₙ⟩ ⟨a₁, hne⟩ (fun h ↦ hb₁ (congrArg Subtype.val h))
      obtain ⟨v₁, hv₁, hbₙ'⟩ := hA₂ ⟨b, hb₁⟩ ⟨aₙ, hne.symm⟩ (fun h ↦ hbₙ (congrArg Subtype.val h))
      obtain ⟨v₂, hv₂, hₙb⟩ :=
        hA₂ ⟨aₙ, hne.symm⟩ ⟨b, hb₁⟩ (fun h ↦ hbₙ (congrArg Subtype.val h).symm)
      have hhas := (isCondorcet_iff_forall_hasNeverCondition.mp hw) a₁ b aₙ
        (Ne.symm hb₁) hne hbₙ
      obtain ⟨x, hx, k, hsat⟩ := (hasNeverCondition_def _ _ _ _).mp hhas
      rw [satisfiesNever_def] at hsat
      let w₁ := LinearOrdering.extendBottom aₙ u₁
      let w₂ := LinearOrdering.extendBottom aₙ u₂
      let w₃ := LinearOrdering.extendBottom a₁ v₁
      let w₄ := LinearOrdering.extendBottom a₁ v₂
      have hw1m : w₁ ∈ insert w (nlJoin a₁ aₙ D₁ D₂) :=
        Set.mem_insert_of_mem _ ((mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inl ⟨u₁, hu₁, rfl⟩))
      have hw2m : w₂ ∈ insert w (nlJoin a₁ aₙ D₁ D₂) :=
        Set.mem_insert_of_mem _ ((mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inl ⟨u₂, hu₂, rfl⟩))
      have hw3m : w₃ ∈ insert w (nlJoin a₁ aₙ D₁ D₂) :=
        Set.mem_insert_of_mem _ ((mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inr ⟨v₁, hv₁, rfl⟩))
      have hw4m : w₄ ∈ insert w (nlJoin a₁ aₙ D₁ D₂) :=
        Set.mem_insert_of_mem _ ((mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inr ⟨v₂, hv₂, rfl⟩))
      have c1 := atTripleRank_of_chain
        ((LinearOrdering.extendBottom_lt_of_ne u₁ hne hbₙ).mpr h1b)
        (LinearOrdering.extendBottom_lt_self u₁ hbₙ)
      have c2 := atTripleRank_of_chain
        ((LinearOrdering.extendBottom_lt_of_ne u₂ hbₙ hne).mpr hb1)
        (LinearOrdering.extendBottom_lt_self u₂ hne)
      have c3 := atTripleRank_of_chain
        ((LinearOrdering.extendBottom_lt_of_ne v₁ hb₁ hne.symm).mpr hbₙ')
        (LinearOrdering.extendBottom_lt_self v₁ hne.symm)
      have c4 := atTripleRank_of_chain
        ((LinearOrdering.extendBottom_lt_of_ne v₂ hne.symm hb₁).mpr hₙb)
        (LinearOrdering.extendBottom_lt_self v₂ hb₁)
      have hx' : x = a₁ ∨ x = b ∨ x = aₙ := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
      rcases hx' with hxa | hxb | hxₙ
      · rw [hxa] at hsat
        cases k with
        | first => exact absurd c1.1 (hsat w₁ hw1m)
        | second => exact absurd (atTripleRank_congr_set w₂ a₁
            (by ext y; simp; tauto) .second |>.mp c2.2.1) (hsat w₂ hw2m)
        | third => exact absurd (atTripleRank_congr_set w₃ a₁
            (by ext y; simp; tauto) .third |>.mp c3.2.2) (hsat w₃ hw3m)
      · rw [hxb] at hsat
        cases k with
        | first => exact absurd (atTripleRank_congr_set w₂ b
            (by ext y; simp; tauto) .first |>.mp c2.1) (hsat w₂ hw2m)
        | second => exact absurd c1.2.1 (hsat w₁ hw1m)
        | third =>
            have hwb : AtTripleRank w b a₁ b aₙ .third := by
              rw [atTripleRank_third_iff]
              refine ⟨by simp, fun y hy hny ↦ ?_⟩
              rcases hy with hya | hyb | hyₙ
              · exact hya ▸ hbot a₁ (Ne.symm hb₁)
              · exact absurd hyb hny
              · exact (Set.mem_singleton_iff.mp hyₙ) ▸ hbot aₙ (Ne.symm hbₙ)
            exact absurd hwb (hsat w (Set.mem_insert _ _))
      · rw [hxₙ] at hsat
        cases k with
        | first => exact absurd (atTripleRank_congr_set w₄ aₙ
            (by ext y; simp; tauto) .first |>.mp c4.1) (hsat w₄ hw4m)
        | second => exact absurd (atTripleRank_congr_set w₃ aₙ
            (by ext y; simp; tauto) .second |>.mp c3.2.1) (hsat w₃ hw3m)
        | third => exact absurd c1.2.2 (hsat w₁ hw1m)

/-- **Theorem 1 (Maximality, repaired)**: Full sufficiency theorem combining Condorcetness and
maximality on finite alternative sets. -/
theorem nlJoin_isMaximal {α : Type*} [Finite α] {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    (hD₁ : IsMaximal D₁) (hD₂ : IsMaximal D₂) (hA₁ : IsAmple D₁) (hA₂ : IsAmple D₂)
    (hE : IsCondorcet (joinInterior a₁ aₙ D₁ D₂))
    (hno₁ : ∀ i j : {x : α // x ≠ aₙ}, i ≠ j → i.1 ≠ a₁ → j.1 ≠ a₁ →
      ¬IsRightObstruction D₁ ⟨a₁, hne⟩ i j)
    (hno₂ : ∀ i j : {x : α // x ≠ a₁}, i ≠ j → i.1 ≠ aₙ → j.1 ≠ aₙ →
      ¬IsRightObstruction D₂ ⟨aₙ, hne.symm⟩ i j)
    (hnn₁ : ∀ i j : {x : α // x ≠ aₙ}, i ≠ j → i.1 ≠ a₁ → j.1 ≠ a₁ →
      ¬SatisfiesNever D₁ ⟨a₁, hne⟩ ⟨a₁, hne⟩ i j .third)
    (hnn₂ : ∀ i j : {x : α // x ≠ a₁}, i ≠ j → i.1 ≠ aₙ → j.1 ≠ aₙ →
      ¬SatisfiesNever D₂ ⟨aₙ, hne.symm⟩ ⟨aₙ, hne.symm⟩ i j .third) :
    IsMaximal (nlJoin a₁ aₙ D₁ D₂) :=
  nlJoin_isMaximal_of_isCondorcet hne
    (nlJoin_isCondorcet hne hE hno₁ hno₂ hnn₁ hnn₂)
    hD₁ hD₂ hA₁ hA₂

end Maximality

section Copiousness

/-- **Theorem 1 (Copiousness from Ampleness and Condorcetness)**: If `nlJoin a₁ aₙ D₁ D₂` is
Condorcet and `D₁, D₂` are copious and ample, then `nlJoin a₁ aₙ D₁ D₂` is copious. -/
theorem nlJoin_isCopious_of_isAmple_of_isCondorcet {α : Type*} {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    (hcond : IsCondorcet (nlJoin a₁ aₙ D₁ D₂))
    (hcop₁ : IsCopious D₁) (hcop₂ : IsCopious D₂) (hA₁ : IsAmple D₁) (hA₂ : IsAmple D₂) :
    IsCopious (nlJoin a₁ aₙ D₁ D₂) := by
  classical
  rw [isCopious_def]
  intro x y z hxy hxz hyz
  refine le_antisymm (encard_restrictSet_triple_le_four hcond hxy hxz hyz) ?_
  by_cases hₙ : x = aₙ ∨ y = aₙ ∨ z = aₙ
  · by_cases h1 : x = a₁ ∨ y = a₁ ∨ z = a₁
    · obtain ⟨j, hj_mem, hj1, hjₙ⟩ : ∃ j ∈ ({x, y, z} : Set α), j ≠ a₁ ∧ j ≠ aₙ := by
        rcases h1 with rfl | rfl | rfl <;> rcases hₙ with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact ⟨z, by simp, hxz.symm, hyz.symm⟩
        · exact ⟨y, by simp, hxy.symm, hyz⟩
        · exact ⟨z, by simp, hyz.symm, hxz.symm⟩
        · exact absurd rfl hne
        · exact ⟨x, by simp, hxy, hxz⟩
        · exact ⟨y, by simp, hyz, hxy.symm⟩
        · exact ⟨x, by simp, hxz, hxy⟩
        · exact absurd rfl hne
      have ha₁_mem : a₁ ∈ ({x, y, z} : Set α) := by rcases h1 with rfl | rfl | rfl <;> simp
      have haₙ_mem : aₙ ∈ ({x, y, z} : Set α) := by rcases hₙ with rfl | rfl | rfl <;> simp
      rw [isAmple_def] at hA₁ hA₂
      obtain ⟨u₁, hu₁, h1j⟩ := hA₁ ⟨a₁, hne⟩ ⟨j, hjₙ⟩ (fun h ↦ hj1 (congrArg Subtype.val h).symm)
      obtain ⟨u₂, hu₂, hj1'⟩ := hA₁ ⟨j, hjₙ⟩ ⟨a₁, hne⟩ (fun h ↦ hj1 (congrArg Subtype.val h))
      obtain ⟨v₁, hv₁, hjₙ'⟩ := hA₂ ⟨j, hj1⟩ ⟨aₙ, hne.symm⟩ (fun h ↦ hjₙ (congrArg Subtype.val h))
      obtain ⟨v₂, hv₂, hₙj⟩ :=
        hA₂ ⟨aₙ, hne.symm⟩ ⟨j, hj1⟩ (fun h ↦ hjₙ (congrArg Subtype.val h).symm)
      let r₁ := (LinearOrdering.extendBottom aₙ u₁).restrict ({x, y, z} : Set α)
      let r₂ := (LinearOrdering.extendBottom aₙ u₂).restrict ({x, y, z} : Set α)
      let r₃ := (LinearOrdering.extendBottom a₁ v₁).restrict ({x, y, z} : Set α)
      let r₄ := (LinearOrdering.extendBottom a₁ v₂).restrict ({x, y, z} : Set α)
      have hr₁ : r₁ ∈ restrictSet ({x, y, z} : Set α) (nlJoin a₁ aₙ D₁ D₂) :=
        (mem_restrictSet _ _ _).mpr
          ⟨_, (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inl ⟨u₁, hu₁, rfl⟩), rfl⟩
      have hr₂ : r₂ ∈ restrictSet ({x, y, z} : Set α) (nlJoin a₁ aₙ D₁ D₂) :=
        (mem_restrictSet _ _ _).mpr
          ⟨_, (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inl ⟨u₂, hu₂, rfl⟩), rfl⟩
      have hr₃ : r₃ ∈ restrictSet ({x, y, z} : Set α) (nlJoin a₁ aₙ D₁ D₂) :=
        (mem_restrictSet _ _ _).mpr
          ⟨_, (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inr ⟨v₁, hv₁, rfl⟩), rfl⟩
      have hr₄ : r₄ ∈ restrictSet ({x, y, z} : Set α) (nlJoin a₁ aₙ D₁ D₂) :=
        (mem_restrictSet _ _ _).mpr
          ⟨_, (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inr ⟨v₂, hv₂, rfl⟩), rfl⟩
      let S₄ : Finset (LinearOrdering ({x, y, z} : Set α)) := {r₁, r₂, r₃, r₄}
      have h12 : r₁ ≠ r₂ := fun h ↦ by
        have := congrArg (fun r : LinearOrdering ({x, y, z} : Set α) ↦
          r.lt ⟨a₁, ha₁_mem⟩ ⟨j, hj_mem⟩) h
        simp only [r₁, r₂, LinearOrdering.restrict_lt,
          LinearOrdering.extendBottom_lt_of_ne _ hne hjₙ] at this
        exact u₂.asymm hj1' (this.mp h1j)
      have h13 : r₁ ≠ r₃ := fun h ↦ by
        have := congrArg (fun r : LinearOrdering ({x, y, z} : Set α) ↦
          r.lt ⟨a₁, ha₁_mem⟩ ⟨aₙ, haₙ_mem⟩) h
        simp only [r₁, r₃, LinearOrdering.restrict_lt,
          LinearOrdering.extendBottom_lt_self u₁ hne] at this
        exact LinearOrdering.not_extendBottom_lt_self a₁ v₁ aₙ (this.mp trivial)
      have h14 : r₁ ≠ r₄ := fun h ↦ by
        have := congrArg (fun r : LinearOrdering ({x, y, z} : Set α) ↦
          r.lt ⟨a₁, ha₁_mem⟩ ⟨aₙ, haₙ_mem⟩) h
        simp only [r₁, r₄, LinearOrdering.restrict_lt,
          LinearOrdering.extendBottom_lt_self u₁ hne] at this
        exact LinearOrdering.not_extendBottom_lt_self a₁ v₂ aₙ (this.mp trivial)
      have h23 : r₂ ≠ r₃ := fun h ↦ by
        have := congrArg (fun r : LinearOrdering ({x, y, z} : Set α) ↦
          r.lt ⟨a₁, ha₁_mem⟩ ⟨aₙ, haₙ_mem⟩) h
        simp only [r₂, r₃, LinearOrdering.restrict_lt,
          LinearOrdering.extendBottom_lt_self u₂ hne] at this
        exact LinearOrdering.not_extendBottom_lt_self a₁ v₁ aₙ (this.mp trivial)
      have h24 : r₂ ≠ r₄ := fun h ↦ by
        have := congrArg (fun r : LinearOrdering ({x, y, z} : Set α) ↦
          r.lt ⟨a₁, ha₁_mem⟩ ⟨aₙ, haₙ_mem⟩) h
        simp only [r₂, r₄, LinearOrdering.restrict_lt,
          LinearOrdering.extendBottom_lt_self u₂ hne] at this
        exact LinearOrdering.not_extendBottom_lt_self a₁ v₂ aₙ (this.mp trivial)
      have h34 : r₃ ≠ r₄ := fun h ↦ by
        have := congrArg (fun r : LinearOrdering ({x, y, z} : Set α) ↦
          r.lt ⟨j, hj_mem⟩ ⟨aₙ, haₙ_mem⟩) h
        simp only [r₃, r₄, LinearOrdering.restrict_lt,
          LinearOrdering.extendBottom_lt_of_ne _ hj1 hne.symm] at this
        exact v₂.asymm hₙj (this.mp hjₙ')
      have hcard4 : S₄.card = 4 := by
        dsimp only [S₄]
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_insert_of_notMem (by simp [h34]),
          Finset.card_singleton]
      have hsub : (S₄ : Set (LinearOrdering ({x, y, z} : Set α))) ⊆
          restrictSet ({x, y, z} : Set α) (nlJoin a₁ aₙ D₁ D₂) := by
        intro r hr
        simp only [S₄, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> assumption
      calc (4 : ℕ∞) = (S₄.card : ℕ∞) := by simp [hcard4]
        _ = (S₄ : Set (LinearOrdering ({x, y, z} : Set α))).encard :=
            (Set.encard_coe_eq_coe_finsetCard S₄).symm
        _ ≤ (restrictSet ({x, y, z} : Set α) (nlJoin a₁ aₙ D₁ D₂)).encard :=
            Set.encard_le_encard hsub
    · push Not at h1
      let x' : {t : α // t ≠ a₁} := ⟨x, h1.1⟩
      let y' : {t : α // t ≠ a₁} := ⟨y, h1.2.1⟩
      let z' : {t : α // t ≠ a₁} := ⟨z, h1.2.2⟩
      let e : ({x', y', z'} : Set {t : α // t ≠ a₁}) ≃ ({x, y, z} : Set α) :=
        { toFun := fun t ↦ ⟨t.1.1, by
            have ht : t.1 = x' ∨ t.1 = y' ∨ t.1 = z' := by
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [ht, x', y', z']⟩
          invFun := fun t ↦ ⟨⟨t.1, by
            have ht : t.1 = x ∨ t.1 = y ∨ t.1 = z := by
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [ht, h1.1, h1.2.1, h1.2.2]⟩, by
            have ht : t.1 = x ∨ t.1 = y ∨ t.1 = z := by
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [ht, x', y', z']⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have h4 := (isCopious_def _).mp hcop₂ x' y' z'
        (fun h ↦ hxy (congrArg Subtype.val h))
        (fun h ↦ hxz (congrArg Subtype.val h))
        (fun h ↦ hyz (congrArg Subtype.val h))
      have hsub : LinearOrdering.map e '' restrictSet ({x', y', z'} : Set {t : α // t ≠ a₁}) D₂ ⊆
          restrictSet ({x, y, z} : Set α) (nlJoin a₁ aₙ D₁ D₂) := by
        rintro _ ⟨_, hv', rfl⟩
        rw [mem_restrictSet] at hv'; rcases hv' with ⟨v, hv, rfl⟩
        refine (mem_restrictSet _ _ _).mpr ⟨LinearOrdering.extendBottom a₁ v,
          (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inr ⟨v, hv, rfl⟩), ?_⟩
        ext a b
        have ha1 : a.1 ≠ a₁ := by
          have ha : a.1 = x ∨ a.1 = y ∨ a.1 = z := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using a.2
          rcases ha with ha | ha | ha <;> simp [ha, h1.1, h1.2.1, h1.2.2]
        have hb1 : b.1 ≠ a₁ := by
          have hb : b.1 = x ∨ b.1 = y ∨ b.1 = z := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using b.2
          rcases hb with hb | hb | hb <;> simp [hb, h1.1, h1.2.1, h1.2.2]
        simp only [LinearOrdering.restrict_lt, LinearOrdering.map_lt,
          LinearOrdering.extendBottom_lt_of_ne v ha1 hb1]
        rfl
      rw [← h4, ← (LinearOrdering.map_injective e).encard_image]
      exact Set.encard_le_encard hsub
  · push Not at hₙ
    let x' : {t : α // t ≠ aₙ} := ⟨x, hₙ.1⟩
    let y' : {t : α // t ≠ aₙ} := ⟨y, hₙ.2.1⟩
    let z' : {t : α // t ≠ aₙ} := ⟨z, hₙ.2.2⟩
    let e : ({x', y', z'} : Set {t : α // t ≠ aₙ}) ≃ ({x, y, z} : Set α) :=
      { toFun := fun t ↦ ⟨t.1.1, by
          have ht : t.1 = x' ∨ t.1 = y' ∨ t.1 = z' := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
          rcases ht with ht | ht | ht <;> simp [ht, x', y', z']⟩
        invFun := fun t ↦ ⟨⟨t.1, by
          have ht : t.1 = x ∨ t.1 = y ∨ t.1 = z := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
          rcases ht with ht | ht | ht <;> simp [ht, hₙ.1, hₙ.2.1, hₙ.2.2]⟩, by
          have ht : t.1 = x ∨ t.1 = y ∨ t.1 = z := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
          rcases ht with ht | ht | ht <;> simp [ht, x', y', z']⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h4 := (isCopious_def _).mp hcop₁ x' y' z'
      (fun h ↦ hxy (congrArg Subtype.val h))
      (fun h ↦ hxz (congrArg Subtype.val h))
      (fun h ↦ hyz (congrArg Subtype.val h))
    have hsub : LinearOrdering.map e '' restrictSet ({x', y', z'} : Set {t : α // t ≠ aₙ}) D₁ ⊆
        restrictSet ({x, y, z} : Set α) (nlJoin a₁ aₙ D₁ D₂) := by
      rintro _ ⟨_, hu', rfl⟩
      rw [mem_restrictSet] at hu'; rcases hu' with ⟨u, hu, rfl⟩
      refine (mem_restrictSet _ _ _).mpr ⟨LinearOrdering.extendBottom aₙ u,
        (mem_nlJoin_iff a₁ aₙ D₁ D₂ _).mpr (Or.inl ⟨u, hu, rfl⟩), ?_⟩
      ext a b
      have haₙ : a.1 ≠ aₙ := by
        have ha : a.1 = x ∨ a.1 = y ∨ a.1 = z := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using a.2
        rcases ha with ha | ha | ha <;> simp [ha, hₙ.1, hₙ.2.1, hₙ.2.2]
      have hbₙ : b.1 ≠ aₙ := by
        have hb : b.1 = x ∨ b.1 = y ∨ b.1 = z := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using b.2
        rcases hb with hb | hb | hb <;> simp [hb, hₙ.1, hₙ.2.1, hₙ.2.2]
      simp only [LinearOrdering.restrict_lt, LinearOrdering.map_lt,
        LinearOrdering.extendBottom_lt_of_ne u haₙ hbₙ]
      rfl
    rw [← h4, ← (LinearOrdering.map_injective e).encard_image]
    exact Set.encard_le_encard hsub

private theorem three_le_card_sub_of_four_le_card {α : Type*} (hcard : 4 ≤ ENat.card α) (a : α) :
    3 ≤ ENat.card {t : α // t ≠ a} := by
  rw [card_eq_one_add_card_sub a] at hcard
  by_contra hlt
  push Not at hlt
  have hle2 : ENat.card {t : α // t ≠ a} ≤ 2 := Order.le_of_lt_add_one hlt
  have hle3 : 1 + ENat.card {t : α // t ≠ a} ≤ 3 :=
    (add_le_add (le_rfl : (1 : ℕ∞) ≤ 1) hle2).trans (by decide)
  exact absurd (hcard.trans hle3) (by decide)

/-- **Theorem 1 (Copiousness from Condorcetness when `4 ≤ |α|`)**: When `4 ≤ ENat.card α`,
copiousness of `D₁, D₂` and Condorcetness of `nlJoin a₁ aₙ D₁ D₂` imply copiousness of
`nlJoin a₁ aₙ D₁ D₂`. -/
theorem nlJoin_isCopious_of_isCondorcet {α : Type*} (hcard : 4 ≤ ENat.card α)
    {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    (hcond : IsCondorcet (nlJoin a₁ aₙ D₁ D₂)) (hcop₁ : IsCopious D₁) (hcop₂ : IsCopious D₂) :
    IsCopious (nlJoin a₁ aₙ D₁ D₂) :=
  nlJoin_isCopious_of_isAmple_of_isCondorcet hne hcond hcop₁ hcop₂
    (isAmple_of_isCopious hcop₁ (three_le_card_sub_of_four_le_card hcard aₙ))
    (isAmple_of_isCopious hcop₂ (three_le_card_sub_of_four_le_card hcard a₁))

/-- **Theorem 1 (Copiousness, repaired)**: Full sufficiency theorem combining Condorcetness and
copiousness when `4 ≤ ENat.card α`. -/
theorem nlJoin_isCopious {α : Type*} (hcard : 4 ≤ ENat.card α)
    {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    (hcop₁ : IsCopious D₁) (hcop₂ : IsCopious D₂)
    (hE : IsCondorcet (joinInterior a₁ aₙ D₁ D₂))
    (hno₁ : ∀ i j : {x : α // x ≠ aₙ}, i ≠ j → i.1 ≠ a₁ → j.1 ≠ a₁ →
      ¬IsRightObstruction D₁ ⟨a₁, hne⟩ i j)
    (hno₂ : ∀ i j : {x : α // x ≠ a₁}, i ≠ j → i.1 ≠ aₙ → j.1 ≠ aₙ →
      ¬IsRightObstruction D₂ ⟨aₙ, hne.symm⟩ i j)
    (hnn₁ : ∀ i j : {x : α // x ≠ aₙ}, i ≠ j → i.1 ≠ a₁ → j.1 ≠ a₁ →
      ¬SatisfiesNever D₁ ⟨a₁, hne⟩ ⟨a₁, hne⟩ i j .third)
    (hnn₂ : ∀ i j : {x : α // x ≠ a₁}, i ≠ j → i.1 ≠ aₙ → j.1 ≠ aₙ →
      ¬SatisfiesNever D₂ ⟨aₙ, hne.symm⟩ ⟨aₙ, hne.symm⟩ i j .third) :
    IsCopious (nlJoin a₁ aₙ D₁ D₂) :=
  nlJoin_isCopious_of_isCondorcet hcard hne
    (nlJoin_isCondorcet hne hE hno₁ hno₂ hnn₁ hnn₂) hcop₁ hcop₂

end Copiousness

end Papers.arxiv_2412_09852

end
