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

public import Papers.arxiv_2412_09852.NlJoinNat

import Mathlib.Tactic.FinCases

/-!
# Small Domains, `D_{3,i}` Classification, and `Theorem 1` Counterexamples

This module formalizes the small-domain examples of Section 1 (`(1) ◇ (2)`, `D_{3,1}`,
`D_{3,2}`, `D_{3,3} = ((1) ◇ (2)) ◇ ((2) ◇ (3))`, non-reducibility of `D_{3,1}` and `D_{3,2}`)
together with explicit counterexamples to the unguarded Condorcetness (`n = 4`) and
copiousness (`n = 3`) claims of literal `Theorem 1`.

## Main declarations

- `small2Join_eq_univ`, `list31`, `list32`, `list33`, `domainAlt3_list31_eq_triple31`,
  `domainAlt3_list32_eq_triple32`, `domainAlt3_list33_eq_triple33`
- `triple33_eq_nested_nlJoinNat`, `triple31_ne_nlJoin`, `triple32_ne_nlJoin`
- `ce1LeftList`, `ce1RightList`, `thm1_condorcet_counterexample`,
  `thm1_copious_counterexample`, `thm1_literal_interior_subscript_mismatch`

## Source correspondence

Corresponds to Section 1 of `NLjoins.tex` (`arXiv:2412.09852v1`,
`L117–L127`, `L152–L166`).

## Formalization Notes

Documents and proves counterexamples to literal `Theorem 1` (`NLjoins.tex:152–156`) when the
non-never-third boundary hypotheses (`n = 4`) or `4 ≤ n` / ampleness (`n = 3`) hypotheses are
omitted, as well as the swapped interior subscript `(D₁)_{-(n-1)} ∪ (D₂)_{-1}` (`L154`).
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section SmallDomains

private def trivialLinearOrdering {α : Type*} [Subsingleton α] : LinearOrdering α where
  toLT := ⟨fun _ _ ↦ False⟩
  isStrictTotalOrder :=
    { irrefl := fun _ h ↦ h
      trans := fun _ _ _ h _ ↦ h
      trichotomous := fun a b _ _ ↦ Subsingleton.elim a b }

private theorem alt2_eq_one_or_two (x : Alt 2) :
    x = alt 2 1 le_rfl (by decide) ∨ x = alt 2 2 (by decide) le_rfl := by
  rcases x with ⟨k, hk⟩
  rw [Finset.mem_Icc] at hk
  have h : k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem icc23_eq_two_or_three (x : Finset.Icc 2 3) :
    x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  rcases x with ⟨k, hk⟩
  rw [Finset.mem_Icc] at hk
  have h : k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- On `{1, 2}`, `(1) ◇ (2)` equals the full 2-element domain `{12, 21}`. -/
theorem small2Join_eq_univ :
    nlJoinNat (by decide : 2 ≤ 2)
      (Set.univ : Set (LinearOrdering (Alt 1)))
      (Set.univ : Set (LinearOrdering (Finset.Icc 2 2))) =
      (Set.univ : Set (LinearOrdering (Alt 2))) := by
  refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
  rw [nlJoinNat_def, mem_nlJoin_iff]
  have h12 : alt 2 1 le_rfl (by decide) ≠ alt 2 2 (by decide) le_rfl := by decide
  have _ : Subsingleton (Alt 1) := ⟨fun x y ↦ Subtype.ext (by
    have hx := Finset.mem_Icc.mp x.2; have hy := Finset.mem_Icc.mp y.2; omega)⟩
  have _ : Subsingleton (Finset.Icc 2 2) := ⟨fun x y ↦ Subtype.ext (by
    have hx := Finset.mem_Icc.mp x.2; have hy := Finset.mem_Icc.mp y.2; omega)⟩
  rcases w.lt_or_gt_of_ne h12 with hlt | hlt
  · left
    let u₀ : LinearOrdering {x : Alt 2 // x ≠ alt 2 2 (by decide) le_rfl} :=
      (trivialLinearOrdering : LinearOrdering (Alt 1)).map (altEraseTopEquiv (by decide : 2 ≤ 2))
    refine ⟨u₀, ⟨trivialLinearOrdering, trivial, rfl⟩, ?_⟩
    ext x y
    rcases alt2_eq_one_or_two x with rfl | rfl <;>
      rcases alt2_eq_one_or_two y with rfl | rfl
    · exact iff_of_false ((LinearOrdering.extendBottom _ u₀).irrefl _) (w.irrefl _)
    · exact iff_of_true (LinearOrdering.extendBottom_lt_self u₀ h12) hlt
    · exact iff_of_false (LinearOrdering.not_extendBottom_lt_self _ u₀ _) (w.asymm hlt)
    · exact iff_of_false ((LinearOrdering.extendBottom _ u₀).irrefl _) (w.irrefl _)
  · right
    let v₀ : LinearOrdering {x : Alt 2 // x ≠ alt 2 1 le_rfl (by decide)} :=
      (trivialLinearOrdering : LinearOrdering (Finset.Icc 2 2)).map
        (altEraseOneEquiv (by decide : 2 ≤ 2))
    refine ⟨v₀, ⟨trivialLinearOrdering, trivial, rfl⟩, ?_⟩
    ext x y
    rcases alt2_eq_one_or_two x with rfl | rfl <;>
      rcases alt2_eq_one_or_two y with rfl | rfl
    · exact iff_of_false ((LinearOrdering.extendBottom _ v₀).irrefl _) (w.irrefl _)
    · exact iff_of_false (LinearOrdering.not_extendBottom_lt_self _ v₀ _) (w.asymm hlt)
    · exact iff_of_true (LinearOrdering.extendBottom_lt_self v₀ h12.symm) hlt
    · exact iff_of_false ((LinearOrdering.extendBottom _ v₀).irrefl _) (w.irrefl _)

/-- On `{2, 3}`, `(2) ◇ (3)` equals the full 2-element domain `{23, 32}`. -/
theorem join23_eq_univ :
    nlJoin (⟨2, by decide⟩ : Finset.Icc 2 3) ⟨3, by decide⟩
      (Set.univ : Set (LinearOrdering {x : Finset.Icc 2 3 // x ≠ ⟨3, by decide⟩}))
      (Set.univ : Set (LinearOrdering {x : Finset.Icc 2 3 // x ≠ ⟨2, by decide⟩})) =
      (Set.univ : Set (LinearOrdering (Finset.Icc 2 3))) := by
  refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
  rw [mem_nlJoin_iff]
  have h23 : (⟨2, by decide⟩ : Finset.Icc 2 3) ≠ ⟨3, by decide⟩ := by decide
  have _ : Subsingleton {x : Finset.Icc 2 3 // x ≠ ⟨3, by decide⟩} :=
    ⟨fun x y ↦ Subtype.ext (by
      rcases icc23_eq_two_or_three x.1 with h1 | h2 <;>
        rcases icc23_eq_two_or_three y.1 with h3 | h4
      · rw [h1, h3]
      · exact absurd h4 y.2
      · exact absurd h2 x.2
      · exact absurd h4 y.2)⟩
  have _ : Subsingleton {x : Finset.Icc 2 3 // x ≠ ⟨2, by decide⟩} :=
    ⟨fun x y ↦ Subtype.ext (by
      rcases icc23_eq_two_or_three x.1 with h1 | h2 <;>
        rcases icc23_eq_two_or_three y.1 with h3 | h4
      · exact absurd h1 x.2
      · exact absurd h1 x.2
      · exact absurd h3 y.2
      · rw [h2, h4])⟩
  rcases w.lt_or_gt_of_ne h23 with hlt | hlt
  · left
    let u₀ : LinearOrdering {x : Finset.Icc 2 3 // x ≠ ⟨3, by decide⟩} := trivialLinearOrdering
    refine ⟨u₀, trivial, ?_⟩
    ext x y
    rcases icc23_eq_two_or_three x with rfl | rfl <;>
      rcases icc23_eq_two_or_three y with rfl | rfl
    · exact iff_of_false ((LinearOrdering.extendBottom _ u₀).irrefl _) (w.irrefl _)
    · exact iff_of_true (LinearOrdering.extendBottom_lt_self u₀ h23) hlt
    · exact iff_of_false (LinearOrdering.not_extendBottom_lt_self _ u₀ _) (w.asymm hlt)
    · exact iff_of_false ((LinearOrdering.extendBottom _ u₀).irrefl _) (w.irrefl _)
  · right
    let v₀ : LinearOrdering {x : Finset.Icc 2 3 // x ≠ ⟨2, by decide⟩} := trivialLinearOrdering
    refine ⟨v₀, trivial, ?_⟩
    ext x y
    rcases icc23_eq_two_or_three x with rfl | rfl <;>
      rcases icc23_eq_two_or_three y with rfl | rfl
    · exact iff_of_false ((LinearOrdering.extendBottom _ v₀).irrefl _) (w.irrefl _)
    · exact iff_of_false (LinearOrdering.not_extendBottom_lt_self _ v₀ _) (w.asymm hlt)
    · exact iff_of_true (LinearOrdering.extendBottom_lt_self v₀ h23.symm) hlt
    · exact iff_of_false ((LinearOrdering.extendBottom _ v₀).irrefl _) (w.irrefl _)

/-- The canonical maximal domain `D_{3,1} = {123, 312, 132, 321}` on `Fin 3`. -/
@[expose] def list31 : List PermTuple3 :=
  [⟨0, 1, 2, by decide⟩, ⟨2, 0, 1, by decide⟩, ⟨0, 2, 1, by decide⟩, ⟨2, 1, 0, by decide⟩]

/-- The canonical maximal domain `D_{3,2} = {123, 231, 132, 321}` on `Fin 3`. -/
@[expose] def list32 : List PermTuple3 :=
  [⟨0, 1, 2, by decide⟩, ⟨1, 2, 0, by decide⟩, ⟨0, 2, 1, by decide⟩, ⟨2, 1, 0, by decide⟩]

/-- The canonical maximal domain `D_{3,3} = {123, 213, 231, 321}` on `Fin 3`. -/
@[expose] def list33 : List PermTuple3 :=
  [⟨0, 1, 2, by decide⟩, ⟨1, 0, 2, by decide⟩, ⟨1, 2, 0, by decide⟩, ⟨2, 1, 0, by decide⟩]

/-- `D_{3,1}` equals `triple31 1 2 3` on `Alt 3`. -/
theorem domainAlt3_list31_eq_triple31 :
    domainAlt3 list31 = triple31 (alt 3 1) (alt 3 2) (alt 3 3) := by
  rw [triple31_def]
  exact domainAlt3_eq_neverTripleDomain_of_bool list31 1 0 1 2 .first (by decide)

/-- `D_{3,2}` equals `triple32 1 2 3` on `Alt 3`. -/
theorem domainAlt3_list32_eq_triple32 :
    domainAlt3 list32 = triple32 (alt 3 1) (alt 3 2) (alt 3 3) := by
  rw [triple32_def]
  exact domainAlt3_eq_neverTripleDomain_of_bool list32 0 0 1 2 .second (by decide)

/-- `D_{3,3}` equals `triple33 1 2 3` on `Alt 3`. -/
theorem domainAlt3_list33_eq_triple33 :
    domainAlt3 list33 = triple33 (alt 3 1) (alt 3 2) (alt 3 3) := by
  rw [triple33_def]
  exact domainAlt3_eq_neverTripleDomain_of_bool list33 1 0 1 2 .third (by decide)

private theorem alt3_cov (y : Alt 3) :
    y = alt 3 1 ∨ y = alt 3 2 ∨ y = alt 3 3 := by
  rcases y with ⟨k, hk⟩
  rw [Finset.mem_Icc] at hk
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

/-- `D_{3,1}(1, 2, 3)` is a maximal Condorcet domain of cardinality `4`. -/
theorem isMaximal_triple31_alt3 : IsMaximal (triple31 (alt 3 1) (alt 3 2) (alt 3 3)) :=
  isMaximal_triple31 (by decide) (by decide) (by decide) alt3_cov

/-- `D_{3,2}(1, 2, 3)` is a maximal Condorcet domain of cardinality `4`. -/
theorem isMaximal_triple32_alt3 : IsMaximal (triple32 (alt 3 1) (alt 3 2) (alt 3 3)) :=
  isMaximal_triple32 (by decide) (by decide) (by decide) alt3_cov

/-- `D_{3,3}(1, 2, 3)` is a maximal Condorcet domain of cardinality `4`. -/
theorem isMaximal_triple33_alt3 : IsMaximal (triple33 (alt 3 1) (alt 3 2) (alt 3 3)) :=
  isMaximal_triple33 (by decide) (by decide) (by decide) alt3_cov

/-- Cardinality of `D_{3,1}(1, 2, 3)` is `4`. -/
theorem encard_triple31_alt3 : (triple31 (alt 3 1) (alt 3 2) (alt 3 3)).encard = 4 :=
  encard_triple31_eq_four (by decide) (by decide) (by decide) alt3_cov

/-- Cardinality of `D_{3,2}(1, 2, 3)` is `4`. -/
theorem encard_triple32_alt3 : (triple32 (alt 3 1) (alt 3 2) (alt 3 3)).encard = 4 :=
  encard_triple32_eq_four (by decide) (by decide) (by decide) alt3_cov

/-- Cardinality of `D_{3,3}(1, 2, 3)` is `4`. -/
theorem encard_triple33_alt3 : (triple33 (alt 3 1) (alt 3 2) (alt 3 3)).encard = 4 :=
  encard_triple33_eq_four (by decide) (by decide) (by decide) alt3_cov

private theorem extendBottom_erase_local {α : Type*} {a : α} {w : LinearOrdering α}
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
      · rw [hx, hy] at hlt; exact absurd hlt (w.irrefl a)
      · exact absurd (hbot y hy) (w.asymm (hx ▸ hlt))
    · refine ⟨hx, ?_⟩
      by_cases hy : y = a
      · exact Or.inr hy
      · exact Or.inl ⟨hy, by simpa [LinearOrdering.erase_lt] using hlt⟩

/-- `D_{3,3}(1, 2, 3) = ((1) ◇ (2)) ◇ ((2) ◇ (3))`. -/
theorem triple33_eq_nested_nlJoinNat :
    triple33 (alt 3 1) (alt 3 2) (alt 3 3) =
      nlJoinNat (by decide : 2 ≤ 3)
        (nlJoinNat (by decide : 2 ≤ 2) Set.univ Set.univ)
        (nlJoin (⟨2, by decide⟩ : Finset.Icc 2 3) ⟨3, by decide⟩ Set.univ Set.univ) := by
  rw [small2Join_eq_univ, join23_eq_univ]
  ext w
  rw [mem_triple33, nlJoinNat_def, mem_nlJoin_iff]
  have h13 : alt 3 1 ≠ alt 3 3 := by decide
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · have hn3 : ¬(w.lt (alt 3 1) (alt 3 2) ∧ w.lt (alt 3 3) (alt 3 2)) := by
      rintro ⟨h12, h32⟩
      apply hnot
      rw [atTripleRank_third_iff]
      refine ⟨by simp, fun y hy hne ↦ ?_⟩
      rcases hy with rfl | rfl | rfl
      · exact h12
      · exact absurd rfl hne
      · exact h32
    rcases w.lt_or_gt_of_ne h13 with h13_lt | h31_lt
    · have h23 : w.lt (alt 3 2) (alt 3 3) := by
        rcases w.lt_or_gt_of_ne (by decide : alt 3 2 ≠ alt 3 3) with h | h
        · exact h
        · exact absurd ⟨w.trans h13_lt h, h⟩ hn3
      have hbot3 : ∀ x : Alt 3, x ≠ alt 3 3 → w.lt x (alt 3 3) := fun x hx ↦ by
        rcases alt3_cov x with rfl | rfl | rfl
        · exact h13_lt
        · exact h23
        · exact absurd rfl hx
      left
      let e := altEraseTopEquiv (by decide : 2 ≤ 3)
      refine ⟨((w.erase (alt 3 3)).map e.symm).map e,
        ⟨(w.erase (alt 3 3)).map e.symm, trivial, rfl⟩, ?_⟩
      rw [LinearOrdering.map_trans]
      simpa using extendBottom_erase_local hbot3
    · have h21 : w.lt (alt 3 2) (alt 3 1) := by
        rcases w.lt_or_gt_of_ne (by decide : alt 3 2 ≠ alt 3 1) with h | h
        · exact h
        · exact absurd ⟨h, w.trans h31_lt h⟩ hn3
      have hbot1 : ∀ x : Alt 3, x ≠ alt 3 1 → w.lt x (alt 3 1) := fun x hx ↦ by
        rcases alt3_cov x with rfl | rfl | rfl
        · exact absurd rfl hx
        · exact h21
        · exact h31_lt
      right
      let e := altEraseOneEquiv (by decide : 2 ≤ 3)
      refine ⟨((w.erase (alt 3 1)).map e.symm).map e,
        ⟨(w.erase (alt 3 1)).map e.symm, trivial, rfl⟩, ?_⟩
      rw [LinearOrdering.map_trans]
      simpa using extendBottom_erase_local hbot1
  · rintro (⟨u, _, rfl⟩ | ⟨v, _, rfl⟩)
    · rw [atTripleRank_third_iff]
      rintro ⟨_, hlt⟩
      exact LinearOrdering.not_extendBottom_lt_self (alt 3 3) u (alt 3 2)
        (hlt (alt 3 3) (by simp) (by decide))
    · rw [atTripleRank_third_iff]
      rintro ⟨_, hlt⟩
      exact LinearOrdering.not_extendBottom_lt_self (alt 3 1) v (alt 3 2)
        (hlt (alt 3 1) (by simp) (by decide))

private theorem nlJoin_bottom_eq {α : Type*} {a₁ aₙ : α}
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    {w : LinearOrdering α} (hw : w ∈ nlJoin a₁ aₙ D₁ D₂)
    (b : α) (hb : ∀ x : α, x ≠ b → w.lt x b) : b = a₁ ∨ b = aₙ := by
  rw [mem_nlJoin_iff] at hw
  rcases hw with ⟨u, _, rfl⟩ | ⟨v, _, rfl⟩
  · right
    by_contra hne
    exact LinearOrdering.not_extendBottom_lt_self aₙ u b (hb aₙ (Ne.symm hne))
  · left
    by_contra hne
    exact LinearOrdering.not_extendBottom_lt_self a₁ v b (hb a₁ (Ne.symm hne))

/-- `D_{3,1}(1, 2, 3)` cannot be represented as any never-last composition `nlJoin a₁ aₙ D₁ D₂`. -/
theorem triple31_ne_nlJoin (a₁ aₙ : Alt 3)
    (D₁ : Set (LinearOrdering {x : Alt 3 // x ≠ aₙ}))
    (D₂ : Set (LinearOrdering {x : Alt 3 // x ≠ a₁})) :
    triple31 (alt 3 1) (alt 3 2) (alt 3 3) ≠ nlJoin a₁ aₙ D₁ D₂ := by
  intro heq
  have h123 : mkAlt3 ⟨0, 1, 2, by decide⟩ ∈ nlJoin a₁ aₙ D₁ D₂ := by
    rw [← heq, ← domainAlt3_list31_eq_triple31, mem_domainAlt3_iff]; simp [list31]
  have h312 : mkAlt3 ⟨2, 0, 1, by decide⟩ ∈ nlJoin a₁ aₙ D₁ D₂ := by
    rw [← heq, ← domainAlt3_list31_eq_triple31, mem_domainAlt3_iff]; simp [list31]
  have h321 : mkAlt3 ⟨2, 1, 0, by decide⟩ ∈ nlJoin a₁ aₙ D₁ D₂ := by
    rw [← heq, ← domainAlt3_list31_eq_triple31, mem_domainAlt3_iff]; simp [list31]
  have hb3 : alt 3 3 = a₁ ∨ alt 3 3 = aₙ := nlJoin_bottom_eq h123 (alt 3 3) fun x hx ↦ by
    rw [mkAlt3_lt_iff]
    rcases alt3_cov x with rfl | rfl | rfl
    · decide
    · decide
    · exact absurd rfl hx
  have hb2 : alt 3 2 = a₁ ∨ alt 3 2 = aₙ := nlJoin_bottom_eq h312 (alt 3 2) fun x hx ↦ by
    rw [mkAlt3_lt_iff]
    rcases alt3_cov x with rfl | rfl | rfl
    · decide
    · exact absurd rfl hx
    · decide
  have hb1 : alt 3 1 = a₁ ∨ alt 3 1 = aₙ := nlJoin_bottom_eq h321 (alt 3 1) fun x hx ↦ by
    rw [mkAlt3_lt_iff]
    rcases alt3_cov x with rfl | rfl | rfl
    · exact absurd rfl hx
    · decide
    · decide
  rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3
  · exact absurd (h1.trans h2.symm) (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)
  · exact absurd (h1.trans h3.symm) (by decide)
  · exact absurd (h2.trans h3.symm) (by decide)
  · exact absurd (h2.trans h3.symm) (by decide)
  · exact absurd (h1.trans h3.symm) (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)

/-- `D_{3,2}(1, 2, 3)` cannot be represented as any never-last composition `nlJoin a₁ aₙ D₁ D₂`. -/
theorem triple32_ne_nlJoin (a₁ aₙ : Alt 3)
    (D₁ : Set (LinearOrdering {x : Alt 3 // x ≠ aₙ}))
    (D₂ : Set (LinearOrdering {x : Alt 3 // x ≠ a₁})) :
    triple32 (alt 3 1) (alt 3 2) (alt 3 3) ≠ nlJoin a₁ aₙ D₁ D₂ := by
  intro heq
  have h123 : mkAlt3 ⟨0, 1, 2, by decide⟩ ∈ nlJoin a₁ aₙ D₁ D₂ := by
    rw [← heq, ← domainAlt3_list32_eq_triple32, mem_domainAlt3_iff]; simp [list32]
  have h132 : mkAlt3 ⟨0, 2, 1, by decide⟩ ∈ nlJoin a₁ aₙ D₁ D₂ := by
    rw [← heq, ← domainAlt3_list32_eq_triple32, mem_domainAlt3_iff]; simp [list32]
  have h231 : mkAlt3 ⟨1, 2, 0, by decide⟩ ∈ nlJoin a₁ aₙ D₁ D₂ := by
    rw [← heq, ← domainAlt3_list32_eq_triple32, mem_domainAlt3_iff]; simp [list32]
  have hb3 : alt 3 3 = a₁ ∨ alt 3 3 = aₙ := nlJoin_bottom_eq h123 (alt 3 3) fun x hx ↦ by
    rw [mkAlt3_lt_iff]
    rcases alt3_cov x with rfl | rfl | rfl
    · decide
    · decide
    · exact absurd rfl hx
  have hb2 : alt 3 2 = a₁ ∨ alt 3 2 = aₙ := nlJoin_bottom_eq h132 (alt 3 2) fun x hx ↦ by
    rw [mkAlt3_lt_iff]
    rcases alt3_cov x with rfl | rfl | rfl
    · decide
    · exact absurd rfl hx
    · decide
  have hb1 : alt 3 1 = a₁ ∨ alt 3 1 = aₙ := nlJoin_bottom_eq h231 (alt 3 1) fun x hx ↦ by
    rw [mkAlt3_lt_iff]
    rcases alt3_cov x with rfl | rfl | rfl
    · exact absurd rfl hx
    · decide
    · decide
  rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3
  · exact absurd (h1.trans h2.symm) (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)
  · exact absurd (h1.trans h3.symm) (by decide)
  · exact absurd (h2.trans h3.symm) (by decide)
  · exact absurd (h2.trans h3.symm) (by decide)
  · exact absurd (h1.trans h3.symm) (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)

end SmallDomains

section Theorem1Errata

/-- Left factor `{123, 213, 231, 321}` on `{1, 2, 3}` for the `n = 4` counterexample to
literal `Theorem 1`. -/
@[expose] def ce1LeftList : List PermTuple3 := list33

/-- Right factor `{243, 423, 342, 432}` on `{2, 3, 4}` for the `n = 4` counterexample to
literal `Theorem 1`. -/
@[expose] def ce1RightList : List PermTuple3 :=
  [⟨0, 2, 1, by decide⟩, ⟨2, 0, 1, by decide⟩, ⟨1, 2, 0, by decide⟩, ⟨2, 1, 0, by decide⟩]

private theorem icc24_cov (y : Finset.Icc 2 4) :
    y = ⟨2, by decide⟩ ∨ y = ⟨3, by decide⟩ ∨ y = ⟨4, by decide⟩ := by
  rcases y with ⟨k, hk⟩
  rw [Finset.mem_Icc] at hk
  have h : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr rfl)]

private theorem domainTail4_ce1Right_eq_triple33 :
    domainTail4 ce1RightList =
      triple33 (⟨2, by decide⟩ : Finset.Icc 2 4) ⟨4, by decide⟩ ⟨3, by decide⟩ := by
  rw [triple33_def]
  exact domainTail4_eq_neverTripleDomain_of_bool ce1RightList 2 0 2 1 .third (by decide)

private theorem isCondorcet_of_le_two {α : Type*}
    (h : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → False) (D : Set (LinearOrdering α)) :
    IsCondorcet D :=
  isCondorcet_iff_forall_hasNeverCondition.mpr fun a b c hab hac hbc ↦
    False.elim (h a b c hab hac hbc)

private theorem isCopious_of_le_two {α : Type*}
    (h : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → False) (D : Set (LinearOrdering α)) :
    IsCopious D :=
  (isCopious_def D).mpr fun a b c hab hac hbc ↦ False.elim (h a b c hab hac hbc)

/-- Counterexample (`n = 4`) refuting the literal Condorcetness (and hence maximality and
copiousness) conclusion of `Theorem 1` (`NLjoins.tex:154–155`) when the non-never-third
hypotheses are omitted. -/
theorem thm1_condorcet_counterexample :
    ∃ (D₁ : Set (LinearOrdering (Alt 3))) (D₂ : Set (LinearOrdering (Finset.Icc 2 4))),
      IsCondorcet D₁ ∧ IsCondorcet D₂ ∧
      IsMaximal D₁ ∧ IsMaximal D₂ ∧
      IsAmple D₁ ∧ IsAmple D₂ ∧
      IsCopious D₁ ∧ IsCopious D₂ ∧
      IsCondorcet (joinInteriorNat (by decide : 2 ≤ 4) D₁ D₂) ∧
      (∀ i j : Alt 3, i ≠ j → i ≠ alt 3 1 → j ≠ alt 3 1 →
        ¬IsRightObstruction D₁ (alt 3 1) i j) ∧
      (∀ i j : Finset.Icc 2 4, i ≠ j → i ≠ ⟨4, by decide⟩ → j ≠ ⟨4, by decide⟩ →
        ¬IsRightObstruction D₂ ⟨4, by decide⟩ i j) ∧
      ¬IsCondorcet (nlJoinNat (by decide : 2 ≤ 4) D₁ D₂) ∧
      ¬IsMaximal (nlJoinNat (by decide : 2 ≤ 4) D₁ D₂) ∧
      ¬IsCopious (nlJoinNat (by decide : 2 ≤ 4) D₁ D₂) := by
  refine ⟨domainAlt3 ce1LeftList, domainTail4 ce1RightList, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ce1LeftList, domainAlt3_list33_eq_triple33]; exact isMaximal_triple33_alt3.isCondorcet
  · rw [domainTail4_ce1Right_eq_triple33]
    exact isCondorcet_triple33 fun y ↦ by
      rcases icc24_cov y with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h);
        exact Or.inr (Or.inl h)]
  · rw [ce1LeftList, domainAlt3_list33_eq_triple33]; exact isMaximal_triple33_alt3
  · rw [domainTail4_ce1Right_eq_triple33]
    exact isMaximal_triple33 (by decide) (by decide) (by decide) fun y ↦ by
      rcases icc24_cov y with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h);
        exact Or.inr (Or.inl h)]
  · rw [ce1LeftList, domainAlt3_list33_eq_triple33]
    exact isAmple_triple33 (by decide) (by decide) (by decide) alt3_cov
  · rw [domainTail4_ce1Right_eq_triple33]
    exact isAmple_triple33 (by decide) (by decide) (by decide) fun y ↦ by
      rcases icc24_cov y with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h);
        exact Or.inr (Or.inl h)]
  · rw [ce1LeftList, domainAlt3_list33_eq_triple33]
    exact isCopious_triple33 (by decide) (by decide) (by decide) alt3_cov
  · rw [domainTail4_ce1Right_eq_triple33]
    exact isCopious_triple33 (by decide) (by decide) (by decide) fun y ↦ by
      rcases icc24_cov y with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h);
        exact Or.inr (Or.inl h)]
  · refine isCondorcet_of_le_two (fun a b c hab hac hbc ↦ ?_) _
    have ha := Finset.mem_Icc.mp a.2
    have hb := Finset.mem_Icc.mp b.2
    have hc := Finset.mem_Icc.mp c.2
    have h1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have h2 : a.1 ≠ c.1 := fun h ↦ hac (Subtype.ext h)
    have h3 : b.1 ≠ c.1 := fun h ↦ hbc (Subtype.ext h)
    omega
  · intro i j hij hi1 hj1 hobs
    have hne : ∀ (i j : Fin 3), i ≠ j → i ≠ 0 → j ≠ 0 →
        isRightObstruction3Bool ce1LeftList 0 i j = false := by decide
    have h0 : alt 3 1 = (altEquivFin 3).symm 0 := by decide
    rw [h0, ← (altEquivFin 3).symm_apply_apply i, ← (altEquivFin 3).symm_apply_apply j,
      isRightObstruction_domainAlt3_iff (by decide : isCondorcet3Bool ce1LeftList = true)] at hobs
    have hi0 : altEquivFin 3 i ≠ 0 :=
      fun h ↦ hi1 (by rw [h0, ← h, (altEquivFin 3).symm_apply_apply])
    have hj0 : altEquivFin 3 j ≠ 0 :=
      fun h ↦ hj1 (by rw [h0, ← h, (altEquivFin 3).symm_apply_apply])
    have hij' : altEquivFin 3 i ≠ altEquivFin 3 j := (altEquivFin 3).injective.ne hij
    rw [hne _ _ hij' hi0 hj0] at hobs
    exact Bool.false_ne_true hobs
  · intro i j hij hi4 hj4 hobs
    have hne : ∀ (i j : Fin 3), i ≠ j → i ≠ 2 → j ≠ 2 →
        isRightObstruction3Bool ce1RightList 2 i j = false := by decide
    have h4 : (⟨4, by decide⟩ : Finset.Icc 2 4) = tail4Equiv 2 := rfl
    rw [h4, ← tail4Equiv.apply_symm_apply i, ← tail4Equiv.apply_symm_apply j,
      isRightObstruction_domainTail4_iff (by decide : isCondorcet3Bool ce1RightList = true)] at hobs
    have hi2 : tail4Equiv.symm i ≠ 2 := fun h ↦ hi4 (by rw [h4, ← h, tail4Equiv.apply_symm_apply])
    have hj2 : tail4Equiv.symm j ≠ 2 := fun h ↦ hj4 (by rw [h4, ← h, tail4Equiv.apply_symm_apply])
    have hij' : tail4Equiv.symm i ≠ tail4Equiv.symm j := tail4Equiv.symm.injective.ne hij
    rw [hne _ _ hij' hi2 hj2] at hobs
    exact Bool.false_ne_true hobs
  · rw [nlJoinNat4_eq_domainAlt4, isCondorcet_domainAlt4_iff]
    decide
  · intro hmax
    have hcond := hmax.isCondorcet
    rw [nlJoinNat4_eq_domainAlt4, isCondorcet_domainAlt4_iff] at hcond
    have hfalse : isCondorcet4Bool
        (ce1LeftList.map extendBottom3To4Top ++ ce1RightList.map extendBottom3To4One) = false := by
      decide
    rw [hfalse] at hcond
    exact Bool.false_ne_true hcond
  · rw [nlJoinNat4_eq_domainAlt4, isCopious_domainAlt4_iff]
    decide

/-- Counterexample (`n = 3`) refuting the literal copiousness claim of `Theorem 1`
(`NLjoins.tex:155`) when `4 ≤ n` (or ampleness) is omitted, even though all Condorcetness
hypotheses (and `IsCondorcet (D₁ ◇ D₂)`) hold. -/
theorem thm1_copious_counterexample :
    ∃ (D₁ : Set (LinearOrdering (Alt 2))) (D₂ : Set (LinearOrdering (Finset.Icc 2 3))),
      IsCondorcet D₁ ∧ IsCondorcet D₂ ∧
      IsCopious D₁ ∧ IsCopious D₂ ∧
      IsCondorcet (joinInteriorNat (by decide : 2 ≤ 3) D₁ D₂) ∧
      (∀ i j : Alt 2, i ≠ j → i ≠ alt 2 1 → j ≠ alt 2 1 →
        ¬IsRightObstruction D₁ (alt 2 1) i j) ∧
      (∀ i j : Finset.Icc 2 3, i ≠ j → i ≠ ⟨3, by decide⟩ → j ≠ ⟨3, by decide⟩ →
        ¬IsRightObstruction D₂ ⟨3, by decide⟩ i j) ∧
      (∀ i j : Alt 2, i ≠ j → i ≠ alt 2 1 → j ≠ alt 2 1 →
        ¬SatisfiesNever D₁ (alt 2 1) (alt 2 1) i j .third) ∧
      (∀ i j : Finset.Icc 2 3, i ≠ j → i ≠ ⟨3, by decide⟩ → j ≠ ⟨3, by decide⟩ →
        ¬SatisfiesNever D₂ ⟨3, by decide⟩ ⟨3, by decide⟩ i j .third) ∧
      IsCondorcet (nlJoinNat (by decide : 2 ≤ 3) D₁ D₂) ∧
      ¬IsCopious (nlJoinNat (by decide : 2 ≤ 3) D₁ D₂) := by
  let u₀ : LinearOrdering (Alt 2) := LinearOrdering.ofEquiv (altEquivFin 2).symm
  let v₀ : LinearOrdering (Finset.Icc 2 3) :=
    LinearOrdering.ofEquiv
      { toFun := fun i : Fin 2 ↦ ⟨i.1 + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        invFun := fun y : Finset.Icc 2 3 ↦ ⟨y.1 - 2, by have hy := Finset.mem_Icc.mp y.2; omega⟩
        left_inv := fun i ↦ by ext; simp
        right_inv := fun y ↦ by ext; dsimp; have hy := Finset.mem_Icc.mp y.2; omega }
  let D₁ : Set (LinearOrdering (Alt 2)) := {u₀}
  let D₂ : Set (LinearOrdering (Finset.Icc 2 3)) := {v₀}
  have h2_le_alt2 : ∀ a b c : Alt 2, a ≠ b → a ≠ c → b ≠ c → False := fun a b c hab hac hbc ↦ by
    rcases alt2_eq_one_or_two a with rfl | rfl <;>
      rcases alt2_eq_one_or_two b with rfl | rfl <;>
      rcases alt2_eq_one_or_two c with rfl | rfl <;> tauto
  have h2_le_icc23 : ∀ a b c : Finset.Icc 2 3, a ≠ b → a ≠ c → b ≠ c → False :=
    fun a b c hab hac hbc ↦ by
      rcases icc23_eq_two_or_three a with rfl | rfl <;>
        rcases icc23_eq_two_or_three b with rfl | rfl <;>
        rcases icc23_eq_two_or_three c with rfl | rfl <;> tauto
  have hcond1 : IsCondorcet D₁ := isCondorcet_of_le_two h2_le_alt2 D₁
  have hcond2 : IsCondorcet D₂ := isCondorcet_of_le_two h2_le_icc23 D₂
  have hcop1 : IsCopious D₁ := isCopious_of_le_two h2_le_alt2 D₁
  have hcop2 : IsCopious D₂ := isCopious_of_le_two h2_le_icc23 D₂
  have hcondE : IsCondorcet (joinInteriorNat (by decide : 2 ≤ 3) D₁ D₂) :=
    isCondorcet_of_le_two (fun a b _ hab _ _ ↦ by
      have ha := Finset.mem_Icc.mp a.2; have hb := Finset.mem_Icc.mp b.2
      exact hab (Subtype.ext (by omega))) _
  have hno1 : ∀ i j : Alt 2, i ≠ j → i ≠ alt 2 1 → j ≠ alt 2 1 →
      ¬IsRightObstruction D₁ (alt 2 1) i j :=
    fun i j hij hi hj _ ↦ h2_le_alt2 (alt 2 1) i j hi.symm hj.symm hij
  have hno2 : ∀ i j : Finset.Icc 2 3, i ≠ j → i ≠ ⟨3, by decide⟩ → j ≠ ⟨3, by decide⟩ →
      ¬IsRightObstruction D₂ ⟨3, by decide⟩ i j :=
    fun i j hij hi hj _ ↦ h2_le_icc23 ⟨3, by decide⟩ i j hi.symm hj.symm hij
  have hnn1 : ∀ i j : Alt 2, i ≠ j → i ≠ alt 2 1 → j ≠ alt 2 1 →
      ¬SatisfiesNever D₁ (alt 2 1) (alt 2 1) i j .third :=
    fun i j hij hi hj _ ↦ h2_le_alt2 (alt 2 1) i j hi.symm hj.symm hij
  have hnn2 : ∀ i j : Finset.Icc 2 3, i ≠ j → i ≠ ⟨3, by decide⟩ → j ≠ ⟨3, by decide⟩ →
      ¬SatisfiesNever D₂ ⟨3, by decide⟩ ⟨3, by decide⟩ i j .third :=
    fun i j hij hi hj _ ↦ h2_le_icc23 ⟨3, by decide⟩ i j hi.symm hj.symm hij
  refine ⟨D₁, D₂, hcond1, hcond2, hcop1, hcop2, hcondE, hno1, hno2, hnn1, hnn2, ?_, ?_⟩
  · exact nlJoinNat_isCondorcet (by decide : 2 ≤ 3) hcondE hno1 hno2 hnn1 hnn2
  · intro hcop
    have h4 := (isCopious_def _).mp hcop (alt 3 1) (alt 3 2) (alt 3 3)
      (by decide) (by decide) (by decide)
    let w₁ := LinearOrdering.extendBottom (alt 3 3) (u₀.map (altEraseTopEquiv (by decide : 2 ≤ 3)))
    let w₂ := LinearOrdering.extendBottom (alt 3 1) (v₀.map (altEraseOneEquiv (by decide : 2 ≤ 3)))
    have hsub :
        nlJoinNat (by decide : 2 ≤ 3) D₁ D₂ ⊆ ({w₁, w₂} : Set (LinearOrdering (Alt 3))) := by
      intro w hw
      rw [nlJoinNat_def, mem_nlJoin_iff] at hw
      rcases hw with ⟨u, ⟨u', hu', rfl⟩, rfl⟩ | ⟨v, ⟨v', hv', rfl⟩, rfl⟩
      · have : u' = u₀ := hu'
        subst this; left; rfl
      · have : v' = v₀ := hv'
        subst this; right; rfl
    have hcard_join : (nlJoinNat (by decide : 2 ≤ 3) D₁ D₂).encard ≤ 2 := by
      calc (nlJoinNat (by decide : 2 ≤ 3) D₁ D₂).encard
          ≤ ({w₁, w₂} : Set (LinearOrdering (Alt 3))).encard := Set.encard_le_encard hsub
        _ ≤ ({w₂} : Set (LinearOrdering (Alt 3))).encard + 1 := Set.encard_insert_le {w₂} w₁
        _ = 2 := by rw [Set.encard_singleton]; exact one_add_one_eq_two
    have hcard_res :
        (restrictSet ({alt 3 1, alt 3 2, alt 3 3} : Set (Alt 3))
          (nlJoinNat (by decide : 2 ≤ 3) D₁ D₂)).encard ≤
        (nlJoinNat (by decide : 2 ≤ 3) D₁ D₂).encard := by
      rw [restrictSet_def]
      exact Set.encard_image_le _ _
    have hbad : (4 : ℕ∞) ≤ 2 := by rw [← h4]; exact hcard_res.trans hcard_join
    exact absurd hbad (by decide)

/-- At `n ≥ 4`, the literal interior expression `(D₁)_{-(n-1)} ∪ (D₂)_{-1}` (`NLjoins.tex:154`)
refers to distinct alternative sets `{1, ..., n - 2}` and `{2, ..., n}` (`1` lies in the first
but not the second, while `n` lies in the second but not the first). -/
theorem thm1_literal_interior_subscript_mismatch {n : ℕ} (hn : 4 ≤ n) :
    {k : ℕ | 1 ≤ k ∧ k ≤ n - 1 ∧ k ≠ n - 1} ≠ {k : ℕ | 2 ≤ k ∧ k ≤ n ∧ k ≠ 1} := by
  intro h
  have h1 : (1 : ℕ) ∈ {k : ℕ | 1 ≤ k ∧ k ≤ n - 1 ∧ k ≠ n - 1} := ⟨le_rfl, by omega, by omega⟩
  rw [h] at h1
  simp only [Set.mem_ofPred_eq] at h1
  omega

end Theorem1Errata

end Papers.arxiv_2412_09852

end
