module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfie Davies, Vishal Yadav, "Invertibility
   in the Misère Multiverse", arXiv:2410.06924v1, https://arxiv.org/abs/2410.06924, DOI:
   https://doi.org/10.37236/13504. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06924.Basic

import Mathlib.Data.Finset.Powerset

/-!
# Day-One Augmented Forms, Disintegrators, Starkillers, and Super Starkillers

This module formalizes Section 4 and Appendix A of Alfie Davies and Vishal Yadav, *"Invertibility
in the Misère Multiverse"* (`arXiv:2410.06924`, *The Electronic Journal of Combinatorics*, DOI
`10.37236/13504`), under standard Lean axioms:

1. **Day-1 augmented forms, simplest-form reduction, and Open Problem `prob:rank1`**
   (`dayOneForms`, `tombZeroLeft`, `tombStarLeft`, `tombStarBoth`,
   `simplestForm_formalBirthday_one_cases`, `RankOneInvertibleQuestion`,
   `BoundedBirthdayInvertibleQuestion`).
2. **Repaired birthday-1 strength characterization (`prop_birth1`)**: over any hereditary set
   $\mathcal{A}$ and $G \in \mathcal{M}_{\mathrm{aug}}$ of formal birthday $1$,
   $G + \overline{G} \equiv_{\mathcal{A}} 0$ iff $G + \overline{G}$ is both Left and Right
   $\mathcal{A}$-strong, reducing to Left $\mathcal{A}$-strength when `IsConjClosedSet A`.
3. **Disintegrators, Starkillers, Super Starkillers, and Appendix A** (`IsDisintegrator`,
   `IsStarkiller`, `IsSuperStarkiller`, `lem_disintegrator`, `lem_not_disintegrator`,
   `lem_starkiller`, `lem_not_starkiller`, `lem_super_starkiller`, `lem_not_super_starkiller`,
   `minusOne_mem_of_subset_deadEnding_ne_dicot`, `comparison_table_witnesses`,
   `dreamCounterexample_nonclosure`).
4. **Remaining day-1 forms** (`misereEquiv_tombZeroLeft_add_conj_zero`,
   `misereEquiv_tombStarBoth_add_self_zero`).

## Source discrepancies

1. `prop:birth1` (`paper.tex`, lines 1043–1048): over a general hereditary set $\mathcal{A}$ not
   closed under conjugation, $G + \overline{G} \equiv_{\mathcal{A}} 0$ requires both Left and
   Right $\mathcal{A}$-strength (`prop_birth1`); see `Papers.«arxiv-2410.06924».Errata`.
2. Comparison table row 3 (`paper.tex`, line 1223): under misère play, $\mathrm{o}^L(\overline{1})
   = \mathscr{L}$ gives $\mathrm{o}^R(\{* \mid \overline{1}\}) = \mathscr{L}$, so
   $\{\cdot \mid \{* \mid \overline{1}\}\}$ is neither a starkiller nor a super starkiller
   (`tableGameThreeUnamended_classification`); replacing $\overline{1}$ by $1$ yields
   `tableGameThree = {· | {* | 1}}`, which satisfies all three predicates.
-/

public section

namespace Papers.arxiv_2410_06924

open SetTheory SetTheory.AugGame

/-! ### 1. Day-One Augmented Forms, Canonical Simplest-Form Reduction, and `prob:rank1` -/

private theorem isLeftEnd_iff_leftOpts {G : AugGame} : G.IsLeftEnd ↔ G.leftOpts = ∅ := by
  rw [← mk_eta G, isLeftEnd_mk, leftOpts_mk]

private theorem eq_zero_of_formalBirthday_zero {G : AugGame} (hb : G.formalBirthday = 0) :
    G = 0 := by
  have hL : G.leftOpts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have := formalBirthday_lt_of_mem_left hx; omega
  have hR : G.rightOpts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
    have := formalBirthday_lt_of_mem_right hy; omega
  have ht : G.hasLeftTomb = false ∧ G.hasRightTomb = false := by
    have hm := hb; rw [← mk_eta G, formalBirthday_mk] at hm
    cases htL : G.hasLeftTomb <;> cases htR : G.hasRightTomb
    · exact ⟨rfl, rfl⟩
    all_goals simp [htL, htR] at hm
  rw [zero_def]; apply AugGame.ext <;> simp [hL, hR, ht.1, ht.2]

private theorem subset_singleton_zero_iff {S : Finset AugGame} :
    S ⊆ {0} ↔ S = ∅ ∨ S = {0} := by
  refine ⟨fun hS ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  by_cases hEmpty : S = ∅
  · exact Or.inl hEmpty
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    obtain rfl : x = 0 := Finset.mem_singleton.mp (hS hx)
    exact Or.inr (Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr hx))

/-- The canonical augmented day-1 form `{■, 0 | ·}` (`mk {0} ∅ true false`). -/
noncomputable def tombZeroLeft : AugGame := mk {0} ∅ true false
theorem tombZeroLeft_def : tombZeroLeft = mk {0} ∅ true false := by rfl
@[simp] theorem leftOpts_tombZeroLeft : tombZeroLeft.leftOpts = {0} := by simp [tombZeroLeft_def]
@[simp] theorem rightOpts_tombZeroLeft : tombZeroLeft.rightOpts = ∅ := by simp [tombZeroLeft_def]
@[simp] theorem hasLeftTomb_tombZeroLeft : tombZeroLeft.hasLeftTomb = true := by
  simp [tombZeroLeft_def]
@[simp] theorem hasRightTomb_tombZeroLeft : tombZeroLeft.hasRightTomb = false := by
  simp [tombZeroLeft_def]
@[simp] theorem formalBirthday_tombZeroLeft : tombZeroLeft.formalBirthday = 1 := by
  simp [tombZeroLeft_def, formalBirthday_mk]

/-- The canonical augmented day-1 form `{■, 0 | 0}` (`mk {0} {0} true false`). -/
noncomputable def tombStarLeft : AugGame := mk {0} {0} true false
theorem tombStarLeft_def : tombStarLeft = mk {0} {0} true false := by rfl
@[simp] theorem leftOpts_tombStarLeft : tombStarLeft.leftOpts = {0} := by simp [tombStarLeft_def]
@[simp] theorem rightOpts_tombStarLeft : tombStarLeft.rightOpts = {0} := by
  simp [tombStarLeft_def]
@[simp] theorem hasLeftTomb_tombStarLeft : tombStarLeft.hasLeftTomb = true := by
  simp [tombStarLeft_def]
@[simp] theorem hasRightTomb_tombStarLeft : tombStarLeft.hasRightTomb = false := by
  simp [tombStarLeft_def]
@[simp] theorem formalBirthday_tombStarLeft : tombStarLeft.formalBirthday = 1 := by
  simp [tombStarLeft_def, formalBirthday_mk]

/-- The canonical self-conjugate augmented day-1 form `{■, 0 | 0, ■}` (`mk {0} {0} true true`). -/
noncomputable def tombStarBoth : AugGame := mk {0} {0} true true
theorem tombStarBoth_def : tombStarBoth = mk {0} {0} true true := by rfl
@[simp] theorem leftOpts_tombStarBoth : tombStarBoth.leftOpts = {0} := by simp [tombStarBoth_def]
@[simp] theorem rightOpts_tombStarBoth : tombStarBoth.rightOpts = {0} := by
  simp [tombStarBoth_def]
@[simp] theorem hasLeftTomb_tombStarBoth : tombStarBoth.hasLeftTomb = true := by
  simp [tombStarBoth_def]
@[simp] theorem hasRightTomb_tombStarBoth : tombStarBoth.hasRightTomb = true := by
  simp [tombStarBoth_def]
@[simp] theorem formalBirthday_tombStarBoth : tombStarBoth.formalBirthday = 1 := by
  simp [tombStarBoth_def, formalBirthday_mk]
@[simp] theorem conj_tombStarBoth : conj tombStarBoth = tombStarBoth := by simp [tombStarBoth_def]

@[simp] theorem formalBirthday_one : one.formalBirthday = 1 := by
  simp [one_def, formalBirthday_mk]
@[simp] theorem formalBirthday_minusOne : minusOne.formalBirthday = 1 := by
  simp [minusOne_def, formalBirthday_mk]
@[simp] theorem formalBirthday_star : star.formalBirthday = 1 := by
  simp [star_def, formalBirthday_mk]

private theorem one_isPlain : one.IsPlain := by rw [one_def, isPlain_mk_iff]; simp
private theorem minusOne_isPlain : minusOne.IsPlain := by rw [minusOne_def, isPlain_mk_iff]; simp
private theorem star_isPlain : star.IsPlain := by rw [star_def, isPlain_mk_iff]; simp

private noncomputable def dayOneEmb :
    ((Finset AugGame × Finset AugGame) × Bool × Bool) ↪ AugGame where
  toFun p := mk p.1.1 p.1.2 p.2.1 p.2.2
  inj' := by
    rintro ⟨⟨L₁, R₁⟩, ⟨tL₁, tR₁⟩⟩ ⟨⟨L₂, R₂⟩, ⟨tL₂, tR₂⟩⟩ h
    rcases mk_eq_mk_iff.mp h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem dayOneEmb_apply (p : (Finset AugGame × Finset AugGame) × Bool × Bool) :
    dayOneEmb p = mk p.1.1 p.1.2 p.2.1 p.2.2 := rfl

/-- The finite set of all `16` augmented game forms born by day `1` (`formalBirthday ≤ 1`). -/
noncomputable def dayOneForms : Finset AugGame :=
  ((({0} : Finset AugGame).powerset ×ˢ ({0} : Finset AugGame).powerset) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))).map dayOneEmb

/-- There are exactly `16` augmented game forms of formal birthday at most `1`. -/
@[simp] theorem card_dayOneForms : dayOneForms.card = 16 := by simp [dayOneForms]

/-- An augmented game form belongs to `dayOneForms` iff its formal birthday is at most `1`. -/
theorem mem_dayOneForms_iff {G : AugGame} :
    G ∈ dayOneForms ↔ G.formalBirthday ≤ 1 := by
  simp only [dayOneForms, Finset.mem_map, Finset.mem_product, Finset.mem_powerset,
    Finset.mem_univ, and_true, Prod.exists, dayOneEmb_apply]
  refine ⟨?_, fun hb ↦ ⟨G.leftOpts, G.rightOpts, G.hasLeftTomb, G.hasRightTomb, ⟨?_, ?_⟩,
    mk_eta G⟩⟩
  · rintro ⟨L, R, tL, tR, ⟨hL, hR⟩, rfl⟩
    rw [formalBirthday_mk]
    exact max_le (max_le
      (Finset.sup_le fun x hx ↦ by rw [Finset.mem_singleton.mp (hL hx), formalBirthday_zero])
      (Finset.sup_le fun y hy ↦ by rw [Finset.mem_singleton.mp (hR hy), formalBirthday_zero]))
      (by split_ifs <;> omega)
  · exact fun x hx ↦ Finset.mem_singleton.mpr (eq_zero_of_formalBirthday_zero
      (by have := formalBirthday_lt_of_mem_left hx; omega))
  · exact fun y hy ↦ Finset.mem_singleton.mpr (eq_zero_of_formalBirthday_zero
      (by have := formalBirthday_lt_of_mem_right hy; omega))

/-- Every plain game of formal birthday `1` is equal to `one`, `minusOne`, or `star`. -/
theorem isPlain_formalBirthday_one_cases {G : AugGame}
    (hPlain : G.IsPlain) (hb : G.formalBirthday = 1) :
    G = one ∨ G = minusOne ∨ G = star := by
  have hDay := mem_dayOneForms_iff.mpr hb.le
  simp only [dayOneForms, Finset.mem_map, Finset.mem_product, Finset.mem_powerset,
    Finset.mem_univ, and_true, Prod.exists, dayOneEmb_apply] at hDay
  rcases hDay with ⟨L, R, tL, tR, ⟨hL, hR⟩, rfl⟩
  rcases isPlain_mk_iff.mp hPlain with ⟨rfl, rfl, -, -⟩
  rcases subset_singleton_zero_iff.mp hL with rfl | rfl <;>
    rcases subset_singleton_zero_iff.mp hR with rfl | rfl
  · rw [← zero_def, formalBirthday_zero] at hb; omega
  all_goals simp [one_def, minusOne_def, star_def]

private theorem hasLeftTomb_false_of_simplest_empty {U : MisereUniverse} {G : AugGame}
    (hS : IsSimplestForm U G) (hL : G.leftOpts = ∅) : G.hasLeftTomb = false :=
  Bool.eq_false_iff.mpr fun ht ↦ (isSimplestForm_iff.mp hS).2.2.2.2.1
    ⟨ht, isLeftStrong_of_isLeftEndLike (by rw [isLeftEndLike_mk]; exact Or.inl hL)⟩

private theorem hasRightTomb_false_of_simplest_empty {U : MisereUniverse} {G : AugGame}
    (hS : IsSimplestForm U G) (hR : G.rightOpts = ∅) : G.hasRightTomb = false :=
  Bool.eq_false_iff.mpr fun ht ↦ (isSimplestForm_iff.mp hS).2.2.2.2.2.1
    ⟨ht, isRightStrong_of_isRightEndLike (by rw [isRightEndLike_mk]; exact Or.inl hR)⟩

/-- Every `U`-simplest augmented form of formal birthday `1` is equal, up to conjugation (`G` or
`conj G`), to one of `one`, `star`, `tombZeroLeft`, `tombStarLeft`, or `tombStarBoth`. -/
theorem simplestForm_formalBirthday_one_cases {U : MisereUniverse} {G : AugGame}
    (hb : G.formalBirthday = 1) (hS : IsSimplestForm U G) :
    G = one ∨ conj G = one ∨ G = star ∨
      G = tombZeroLeft ∨ conj G = tombZeroLeft ∨
      G = tombStarLeft ∨ conj G = tombStarLeft ∨
      G = tombStarBoth := by
  have hDay := mem_dayOneForms_iff.mpr hb.le
  simp only [dayOneForms, Finset.mem_map, Finset.mem_product, Finset.mem_powerset,
    Finset.mem_univ, and_true, Prod.exists, dayOneEmb_apply] at hDay
  rcases hDay with ⟨L, R, tL, tR, ⟨hL, hR⟩, hEq⟩; subst hEq
  rcases subset_singleton_zero_iff.mp hL with rfl | rfl <;>
    rcases subset_singleton_zero_iff.mp hR with rfl | rfl
  · obtain rfl : tL = false := by simpa using hasLeftTomb_false_of_simplest_empty hS (by simp)
    obtain rfl : tR = false := by simpa using hasRightTomb_false_of_simplest_empty hS (by simp)
    rw [← zero_def, formalBirthday_zero] at hb; omega
  · obtain rfl : tL = false := by simpa using hasLeftTomb_false_of_simplest_empty hS (by simp)
    cases tR <;> simp [one_def, tombZeroLeft_def]
  · obtain rfl : tR = false := by simpa using hasRightTomb_false_of_simplest_empty hS (by simp)
    cases tL <;> simp [one_def, tombZeroLeft_def]
  · cases tL <;> cases tR <;> simp [star_def, tombStarLeft_def, tombStarBoth_def]

private theorem not_winsLeft_mk_zero {R : Finset AugGame} :
    ¬ (mk {0} R false false).winsLeft := by
  rw [winsLeft_iff, isLeftEndLike_mk, leftOpts_mk]
  rintro ((hEmpty | hTomb) | ⟨x, hx, hNotWin⟩)
  · exact Finset.singleton_ne_empty 0 hEmpty
  · cases hTomb
  · rw [Finset.mem_singleton] at hx; subst hx; exact hNotWin winsRight_zero

private theorem not_winsLeft_star : ¬ star.winsLeft := by
  rw [star_def]; exact not_winsLeft_mk_zero

private theorem not_winsRight_star : ¬ star.winsRight := by
  rw [← winsLeft_conj_iff, conj_star]; exact not_winsLeft_star

private theorem not_misereEquiv_zero_of_zero_mem_leftOpts (U : MisereUniverse) {G : AugGame}
    (h0 : (0 : AugGame) ∈ G.leftOpts) : ¬ MisereEquiv U G 0 := fun hEq ↦ by
  have hLE := hEq.2 star U.mk_zero_zero_mem
  rw [zero_add, outcome_le_outcome_iff, outcomeL_le_outcomeL_iff] at hLE
  refine not_winsLeft_star (hLE.1 (winsLeft_iff.mpr (Or.inr ⟨star, ?_, not_winsRight_star⟩)))
  rw [leftOpts_add]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, h0, zero_add star⟩)

theorem not_misereEquiv_zero_one (U : MisereUniverse) : ¬ MisereEquiv U one 0 :=
  not_misereEquiv_zero_of_zero_mem_leftOpts U (by simp)
theorem not_misereEquiv_zero_star (U : MisereUniverse) : ¬ MisereEquiv U star 0 :=
  not_misereEquiv_zero_of_zero_mem_leftOpts U (by simp)
theorem not_misereEquiv_zero_tombZeroLeft (U : MisereUniverse) :
    ¬ MisereEquiv U tombZeroLeft 0 := not_misereEquiv_zero_of_zero_mem_leftOpts U (by simp)
theorem not_misereEquiv_zero_tombStarLeft (U : MisereUniverse) :
    ¬ MisereEquiv U tombStarLeft 0 := not_misereEquiv_zero_of_zero_mem_leftOpts U (by simp)
theorem not_misereEquiv_zero_tombStarBoth (U : MisereUniverse) :
    ¬ MisereEquiv U tombStarBoth 0 := not_misereEquiv_zero_of_zero_mem_leftOpts U (by simp)

/-- No plain game of formal birthday `1` is equivalent to `0` modulo any misère universe `U`. -/
theorem not_misereEquiv_zero_of_isPlain_formalBirthday_one (U : MisereUniverse) {G : AugGame}
    (hPlain : G.IsPlain) (hb : G.formalBirthday = 1) : ¬ MisereEquiv U G 0 := by
  rcases isPlain_formalBirthday_one_cases hPlain hb with rfl | rfl | rfl
  · exact not_misereEquiv_zero_one U
  · intro hEq
    have hEq' := (misereEquiv_conj_iff U.conjClosed).mpr hEq
    rw [conj_minusOne, conj_zero] at hEq'
    exact not_misereEquiv_zero_one U hEq'
  · exact not_misereEquiv_zero_star U

/-- A misère universe `U` fails to be reduced iff it contains a `U`-invertible game not equivalent
to `0` modulo `U`. -/
theorem not_isReducedUniverse_iff {U : MisereUniverse} :
    ¬ IsReducedUniverse U ↔ ∃ G ∈ U, ¬ MisereEquiv U G 0 ∧ IsMisereInvertible U G := by
  rw [isReducedUniverse_iff]; push Not
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm

/-- Open problem asking whether there exists a misère universe `U` that is not reduced yet
contains no `U`-invertible game `G ∈ U` of formal birthday `1`. -/
def RankOneInvertibleQuestion : Prop :=
  ∃ U : MisereUniverse, ¬ IsReducedUniverse U ∧
    ∀ G ∈ U, G.formalBirthday = 1 → ¬ IsMisereInvertible U G

theorem rankOneInvertibleQuestion_def :
    RankOneInvertibleQuestion =
      (∃ U : MisereUniverse, ¬ IsReducedUniverse U ∧
        ∀ G ∈ U, G.formalBirthday = 1 → ¬ IsMisereInvertible U G) := by rfl

@[simp] theorem rankOneInvertibleQuestion_iff :
    RankOneInvertibleQuestion ↔
      ∃ U : MisereUniverse, ¬ IsReducedUniverse U ∧
        ∀ G ∈ U, G.formalBirthday = 1 → ¬ IsMisereInvertible U G := by rfl

/-- Bounded-birthday generalization asking whether, for a given `n : ℕ`, there exists a misère
universe `U` that is not reduced yet contains no non-zero (`¬ G ≡[U] 0`) `U`-invertible game
`G ∈ U` of formal birthday at most `n`. -/
def BoundedBirthdayInvertibleQuestion (n : ℕ) : Prop :=
  ∃ U : MisereUniverse, ¬ IsReducedUniverse U ∧
    ∀ G ∈ U, ¬ MisereEquiv U G 0 → G.formalBirthday ≤ n → ¬ IsMisereInvertible U G

@[simp] theorem boundedBirthdayInvertibleQuestion_iff (n : ℕ) :
    BoundedBirthdayInvertibleQuestion n ↔
      ∃ U : MisereUniverse, ¬ IsReducedUniverse U ∧
        ∀ G ∈ U, ¬ MisereEquiv U G 0 → G.formalBirthday ≤ n → ¬ IsMisereInvertible U G := by
  rfl

/-- At bound `n = 1`, `BoundedBirthdayInvertibleQuestion 1` is equivalent to
`RankOneInvertibleQuestion`. -/
theorem boundedBirthdayInvertibleQuestion_one_iff :
    BoundedBirthdayInvertibleQuestion 1 ↔ RankOneInvertibleQuestion := by
  simp only [boundedBirthdayInvertibleQuestion_iff, rankOneInvertibleQuestion_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ⟨fun h G hGU hb1 ↦
    h G hGU (not_misereEquiv_zero_of_isPlain_formalBirthday_one U (U.isPlain hGU) hb1) hb1.le,
    fun h G hGU hNe0 hbLe ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbLe with hb0 | hb1
  · rw [eq_zero_of_formalBirthday_zero hb0] at hNe0; exact absurd (misereEquiv_refl U 0) hNe0
  · exact h G hGU hb1

/-! ### 2. Repaired Birthday-1 Strength Characterization (`prop_birth1`) -/

/-- **Birthday-1 Strength Characterization**: for any hereditary set `A : Set AugGame` and any
augmented form `G` of formal birthday `1`:
1. `G + conj G` is both Left `A`-strong and Right `A`-strong iff `G + conj G ≡[A] 0`.
2. When `IsConjClosedSet A` holds, `G + conj G ≡[A] 0` iff `G + conj G` is Left `A`-strong. -/
theorem prop_birth1 {A : Set AugGame} (hHer : IsHereditarySet A) {G : AugGame}
    (hb : G.formalBirthday = 1) :
    ((IsLeftStrong A (G + conj G) ∧ IsRightStrong A (G + conj G)) ↔
      MisereEquiv A (G + conj G) 0) ∧
    (IsConjClosedSet A →
      (MisereEquiv A (G + conj G) 0 ↔ IsLeftStrong A (G + conj G))) := by
  have hL0 : ∀ x ∈ G.leftOpts, x = 0 := fun _ hx ↦
    eq_zero_of_formalBirthday_zero (by have := formalBirthday_lt_of_mem_left hx; omega)
  have hR0 : ∀ y ∈ G.rightOpts, y = 0 := fun _ hy ↦
    eq_zero_of_formalBirthday_zero (by have := formalBirthday_lt_of_mem_right hy; omega)
  have hMain : (IsLeftStrong A (G + conj G) ∧ IsRightStrong A (G + conj G)) ↔
      MisereEquiv A (G + conj G) 0 := by
    refine ⟨fun ⟨hLS, hRS⟩ ↦ ⟨?_, ?_⟩, fun hEq ↦
      ⟨isLeftStrong_of_misereLE hEq.1 isLeftEndLike_zero,
       isRightStrong_of_misereLE hEq.2 isRightEndLike_zero⟩⟩
    · refine misereLE_of_maintained_and_strong hHer ?_ (by intro H' hH'; simp at hH')
        (fun _ ↦ hLS) (fun _ ↦ isRightStrong_of_isRightEndLike isRightEndLike_zero)
      intro w hw
      rw [rightOpts_add, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      right
      rcases hw with ⟨y, hy, rfl⟩ | ⟨y', hy', rfl⟩
      · obtain rfl := hR0 y hy; rw [zero_add]
        exact ⟨0, by rw [leftOpts_conj, Finset.mem_image]; exact ⟨0, hy, conj_zero⟩,
          misereLE_refl A 0⟩
      · rw [rightOpts_conj, Finset.mem_image] at hy'; rcases hy' with ⟨x, hx, rfl⟩
        obtain rfl := hL0 x hx; rw [conj_zero, add_zero]; exact ⟨0, hx, misereLE_refl A 0⟩
    · refine misereLE_of_maintained_and_strong hHer (by intro G' hG'; simp at hG')
        ?_ (fun _ ↦ isLeftStrong_of_isLeftEndLike isLeftEndLike_zero) (fun _ ↦ hRS)
      intro w hw
      rw [leftOpts_add, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      right
      rcases hw with ⟨x, hx, rfl⟩ | ⟨x', hx', rfl⟩
      · obtain rfl := hL0 x hx; rw [zero_add]
        exact ⟨0, by rw [rightOpts_conj, Finset.mem_image]; exact ⟨0, hx, conj_zero⟩,
          misereLE_refl A 0⟩
      · rw [leftOpts_conj, Finset.mem_image] at hx'; rcases hx' with ⟨y, hy, rfl⟩
        obtain rfl := hR0 y hy; rw [conj_zero, add_zero]; exact ⟨0, hy, misereLE_refl A 0⟩
  refine ⟨hMain, fun hConj ↦ ?_⟩
  have hSelfConj : conj (G + conj G) = G + conj G := by rw [conj_add, conj_conj, add_comm]
  have hRiff : IsRightStrong A (G + conj G) ↔ IsLeftStrong A (G + conj G) := by
    have h := isRightStrong_conj_iff (G := G + conj G) hConj
    rwa [hSelfConj] at h
  rw [← hMain, hRiff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- Specialization of `prop_birth1` to any misère universe `U`. -/
theorem misereEquiv_add_conj_zero_iff_isLeftStrong (U : MisereUniverse) {G : AugGame}
    (hb : G.formalBirthday = 1) :
    MisereEquiv U (G + conj G) 0 ↔ IsLeftStrong U (G + conj G) :=
  (prop_birth1 U.hereditary hb).2 U.conjClosed

/-- Sufficiency half of birthday-1 `U`-invertibility on $\hat{\mathcal{U}}$. -/
theorem isMisereInvertible_of_hasExpansion_formalBirthday_one_isLeftStrong {U : MisereUniverse}
    {G : AugGame} (hExp : HasExpansion U G) (hb : G.formalBirthday = 1)
    (hLS : IsLeftStrong U (G + conj G)) : IsMisereInvertible U G := by
  have hEq0 := (misereEquiv_add_conj_zero_iff_isLeftStrong U hb).mpr hLS
  obtain ⟨H, hHU, hConjH⟩ := equiv_mem_of_hasExpansion hExp.conj
  refine isMisereInvertible_iff.mpr ⟨H, hHU, ?_⟩
  have hCongr := hasExpansion_add_congr (hasExpansion_of_mem hHU) hExp.conj hExp
    (misereEquiv_symm hConjH)
  rw [add_comm H G, add_comm (conj G) G] at hCongr
  exact misereEquiv_trans hCongr hEq0

/-- If `G ∈ \hat{U}` is `U`-invertible and `¬ G ≡[U] 0`, then `U` is not reduced. -/
theorem not_isReducedUniverse_of_hasExpansion_isMisereInvertible {U : MisereUniverse}
    {G : AugGame} (hExp : HasExpansion U G) (hNe0 : ¬ MisereEquiv U G 0)
    (hInv : IsMisereInvertible U G) : ¬ IsReducedUniverse U := by
  obtain ⟨G', hG'U, hGG'⟩ := equiv_mem_of_hasExpansion hExp
  obtain ⟨H, hHU, hGH0⟩ := isMisereInvertible_iff.mp hInv
  refine not_isReducedUniverse_iff.mpr ⟨G', hG'U, fun h0 ↦ hNe0 (misereEquiv_trans hGG' h0), ?_⟩
  exact isMisereInvertible_iff.mpr ⟨H, hHU, misereEquiv_trans
    (hasExpansion_add_congr (hasExpansion_of_mem hG'U) hExp (hasExpansion_of_mem hHU)
      (misereEquiv_symm hGG')) hGH0⟩

private theorem isLeftStrong_iff_no_leftEnd {U : MisereUniverse} {H : AugGame}
    {P : AugGame → Prop}
    (hStep : ∀ X ∈ U, X.IsLeftEnd → ((H + X).winsLeft ↔ ¬ P X)) :
    IsLeftStrong U H ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ P X :=
  ⟨fun hLS ⟨X, hXU, hXLE, hPX⟩ ↦ (hStep X hXU hXLE).mp (hLS X hXU hXLE.isLeftEndLike) hPX,
   fun hNo X hXU hXLEL ↦
    let hXLE := isLeftEnd_iff_leftOpts.mpr (leftOpts_eq_empty_of_mem_and_isLeftEndLike hXU hXLEL)
    (hStep X hXU hXLE).mpr fun hPX ↦ hNo ⟨X, hXU, hXLE, hPX⟩⟩

/-! ### 3. Disintegrators, Starkillers, Super Starkillers, and Unified Appendix A Play Engine -/

/-- A plain game `G ∈ M` is a *disintegrator* if it has a Right option `y` that is not a Left end
such that every Left option `z` of `y` satisfies `z.outcomeL = MisereOutcome.R` or is recursively
a disintegrator. -/
def IsDisintegrator (G : AugGame) : Prop :=
  G.IsPlain ∧ ∃ y : {y // y ∈ G.rightOpts}, ¬ y.1.IsLeftEnd ∧
    ∀ z : {z // z ∈ y.1.leftOpts}, z.1.outcomeL = MisereOutcome.R ∨ IsDisintegrator z.1
termination_by G.formalBirthday
decreasing_by
  exact lt_trans (formalBirthday_lt_of_mem_left z.2) (formalBirthday_lt_of_mem_right y.2)

theorem isDisintegrator_iff {G : AugGame} :
    IsDisintegrator G ↔
      G.IsPlain ∧ ∃ y ∈ G.rightOpts, ¬ y.IsLeftEnd ∧
        ∀ z ∈ y.leftOpts, z.outcomeL = MisereOutcome.R ∨ IsDisintegrator z := by
  conv_lhs => rw [IsDisintegrator]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨⟨y, hy⟩, h1, h2⟩ ↦ ⟨y, hy, h1, fun z hz ↦ h2 ⟨z, hz⟩⟩,
     fun ⟨y, hy, h1, h2⟩ ↦ ⟨⟨y, hy⟩, h1, fun ⟨z, hz⟩ ↦ h2 z hz⟩⟩

theorem IsDisintegrator.isPlain {G : AugGame} (h : IsDisintegrator G) : G.IsPlain :=
  (isDisintegrator_iff.mp h).1

/-- A plain game `G ∈ M` is a *starkiller* if it has a Right option `y` with
`y.outcomeR = MisereOutcome.R` such that every Left option `z` of `y` satisfies
`z.outcomeL = MisereOutcome.R` or is recursively a starkiller. -/
def IsStarkiller (G : AugGame) : Prop :=
  G.IsPlain ∧ ∃ y : {y // y ∈ G.rightOpts}, y.1.outcomeR = MisereOutcome.R ∧
    ∀ z : {z // z ∈ y.1.leftOpts}, z.1.outcomeL = MisereOutcome.R ∨ IsStarkiller z.1
termination_by G.formalBirthday
decreasing_by
  exact lt_trans (formalBirthday_lt_of_mem_left z.2) (formalBirthday_lt_of_mem_right y.2)

theorem isStarkiller_iff {G : AugGame} :
    IsStarkiller G ↔
      G.IsPlain ∧ ∃ y ∈ G.rightOpts, y.outcomeR = MisereOutcome.R ∧
        ∀ z ∈ y.leftOpts, z.outcomeL = MisereOutcome.R ∨ IsStarkiller z := by
  conv_lhs => rw [IsStarkiller]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨⟨y, hy⟩, h1, h2⟩ ↦ ⟨y, hy, h1, fun z hz ↦ h2 ⟨z, hz⟩⟩,
     fun ⟨y, hy, h1, h2⟩ ↦ ⟨⟨y, hy⟩, h1, fun ⟨z, hz⟩ ↦ h2 z hz⟩⟩

theorem IsStarkiller.isPlain {G : AugGame} (h : IsStarkiller G) : G.IsPlain :=
  (isStarkiller_iff.mp h).1

/-- A plain game `G ∈ M` is a *super starkiller* if it has a Right option `y` that is not a Left
end and satisfies `y.outcomeR = MisereOutcome.R`, such that every Left option `z` of `y` satisfies
`z.outcomeL = MisereOutcome.R` or is recursively a super starkiller. -/
def IsSuperStarkiller (G : AugGame) : Prop :=
  G.IsPlain ∧ ∃ y : {y // y ∈ G.rightOpts}, ¬ y.1.IsLeftEnd ∧
    y.1.outcomeR = MisereOutcome.R ∧
    ∀ z : {z // z ∈ y.1.leftOpts}, z.1.outcomeL = MisereOutcome.R ∨ IsSuperStarkiller z.1
termination_by G.formalBirthday
decreasing_by
  exact lt_trans (formalBirthday_lt_of_mem_left z.2) (formalBirthday_lt_of_mem_right y.2)

theorem isSuperStarkiller_iff {G : AugGame} :
    IsSuperStarkiller G ↔
      G.IsPlain ∧ ∃ y ∈ G.rightOpts, ¬ y.IsLeftEnd ∧ y.outcomeR = MisereOutcome.R ∧
        ∀ z ∈ y.leftOpts, z.outcomeL = MisereOutcome.R ∨ IsSuperStarkiller z := by
  conv_lhs => rw [IsSuperStarkiller]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨⟨y, hy⟩, h1, h2, h3⟩ ↦ ⟨y, hy, h1, h2, fun z hz ↦ h3 ⟨z, hz⟩⟩,
     fun ⟨y, hy, h1, h2, h3⟩ ↦ ⟨⟨y, hy⟩, h1, h2, fun ⟨z, hz⟩ ↦ h3 z hz⟩⟩

theorem IsSuperStarkiller.isPlain {G : AugGame} (h : IsSuperStarkiller G) : G.IsPlain :=
  (isSuperStarkiller_iff.mp h).1

/-- Every super starkiller is a disintegrator. -/
theorem IsSuperStarkiller.isDisintegrator {G : AugGame} (h : IsSuperStarkiller G) :
    IsDisintegrator G := by
  rcases isSuperStarkiller_iff.mp h with ⟨hGP, y, hy, hyNotLE, _, hyL⟩
  exact isDisintegrator_iff.mpr ⟨hGP, y, hy, hyNotLE, fun z hz ↦
    (hyL z hz).imp id fun hzS ↦ hzS.isDisintegrator⟩
termination_by G.formalBirthday
decreasing_by
  exact lt_trans (formalBirthday_lt_of_mem_left hz) (formalBirthday_lt_of_mem_right hy)

/-- Every super starkiller is a starkiller. -/
theorem IsSuperStarkiller.isStarkiller {G : AugGame} (h : IsSuperStarkiller G) :
    IsStarkiller G := by
  rcases isSuperStarkiller_iff.mp h with ⟨hGP, y, hy, _, hyOutR, hyL⟩
  exact isStarkiller_iff.mpr ⟨hGP, y, hy, hyOutR, fun z hz ↦
    (hyL z hz).imp id fun hzS ↦ hzS.isStarkiller⟩
termination_by G.formalBirthday
decreasing_by
  exact lt_trans (formalBirthday_lt_of_mem_left hz) (formalBirthday_lt_of_mem_right hy)

private noncomputable def probeGame : Bool → Bool → AugGame
  | true, false => minusOne
  | false, true => star
  | true, true => tombStarLeft
  | false, false => 0

private def KillerRec : Bool → Bool → AugGame → Prop
  | true, false => IsDisintegrator
  | false, true => IsStarkiller
  | true, true => IsSuperStarkiller
  | false, false => fun _ ↦ False

private def KillerPred (reqNE reqWR : Bool) (G : AugGame) : Prop :=
  G.IsPlain ∧ ∃ y ∈ G.rightOpts,
    (reqNE = true → ¬ y.IsLeftEnd) ∧
    (reqWR = true → y.outcomeR = MisereOutcome.R) ∧
    ∀ z ∈ y.leftOpts, z.outcomeL = MisereOutcome.R ∨ KillerRec reqNE reqWR z

private theorem probeGame_rightOpts {reqNE reqWR : Bool} (h : reqNE = true ∨ reqWR = true) :
    (probeGame reqNE reqWR).rightOpts = {0} := by
  cases reqNE <;> cases reqWR <;> simp_all [probeGame]

private theorem probeGame_not_isRightEndLike {reqNE reqWR : Bool}
    (h : reqNE = true ∨ reqWR = true) : ¬ (probeGame reqNE reqWR).IsRightEndLike := by
  cases reqNE <;> cases reqWR <;>
    simp_all [probeGame, minusOne_def, star_def, tombStarLeft_def, Finset.singleton_ne_empty]

private theorem probeGame_isLeftEndLike_iff {reqNE reqWR : Bool}
    (h : reqNE = true ∨ reqWR = true) : (probeGame reqNE reqWR).IsLeftEndLike ↔ reqNE = true := by
  cases reqNE <;> cases reqWR <;>
    simp_all [probeGame, minusOne_def, star_def, tombStarLeft_def, Finset.singleton_ne_empty]

private theorem probeGame_leftOpts {reqNE reqWR : Bool} (h : reqNE = true ∨ reqWR = true) :
    (probeGame reqNE reqWR).leftOpts = if reqWR then {0} else ∅ := by
  cases reqNE <;> cases reqWR <;> simp_all [probeGame]

private theorem killerRec_iff_killerPred {reqNE reqWR : Bool} (h : reqNE = true ∨ reqWR = true)
    (G : AugGame) : KillerRec reqNE reqWR G ↔ KillerPred reqNE reqWR G := by
  cases reqNE <;> cases reqWR <;> simp at h
  · rw [KillerRec, isStarkiller_iff, KillerPred]; simp [KillerRec]
  · rw [KillerRec, isDisintegrator_iff, KillerPred]; simp [KillerRec]
  · rw [KillerRec, isSuperStarkiller_iff, KillerPred]; simp [KillerRec]

private theorem lem_killer_gen {reqNE reqWR : Bool} (hValid : reqNE = true ∨ reqWR = true)
    {X : AugGame} (hX : KillerRec reqNE reqWR X) :
    (probeGame reqNE reqWR + X).outcomeR = MisereOutcome.R := by
  rcases (killerRec_iff_killerPred hValid X).mp hX with ⟨hXP, y, hy, hyNE, hyWR, hyL⟩
  have hyP : y.IsPlain := (isPlain_iff.mp hXP).2.2.2 y hy
  rw [outcomeR_eq_R_iff, winsRight_iff]
  refine Or.inr ⟨probeGame reqNE reqWR + y, ?_, ?_⟩
  · rw [rightOpts_add]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  · rw [winsLeft_iff]
    rintro (hEnd | ⟨w, hw, hNotWinR⟩)
    · rw [isLeftEndLike_add, probeGame_isLeftEndLike_iff hValid,
        isLeftEndLike_iff_empty_or_tomb (G := y), (isPlain_iff.mp hyP).1, Bool.false_eq_true,
        or_false] at hEnd
      exact hyNE hEnd.1 (isLeftEnd_iff_leftOpts.mpr hEnd.2)
    · rw [leftOpts_add, probeGame_leftOpts hValid, Finset.mem_union, Finset.mem_image,
        Finset.mem_image] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨z, hz, rfl⟩
      · cases reqWR
        · simp at hu
        · simp only [↓reduceIte, Finset.mem_singleton] at hu
          subst hu; rw [zero_add] at hNotWinR
          exact hNotWinR (outcomeR_eq_R_iff.mp (hyWR rfl))
      · rcases hyL z hz with hzOut | hzK
        · refine hNotWinR (winsRight_iff.mpr (Or.inr ⟨z, ?_, outcomeL_eq_R_iff.mp hzOut⟩))
          rw [rightOpts_add, probeGame_rightOpts hValid]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, zero_add z⟩)
        · exact hNotWinR (outcomeR_eq_R_iff.mp (lem_killer_gen hValid hzK))
termination_by X.formalBirthday
decreasing_by
  exact lt_trans (formalBirthday_lt_of_mem_left hz) (formalBirthday_lt_of_mem_right hy)

private theorem lem_not_killer_gen {reqNE reqWR : Bool} (hValid : reqNE = true ∨ reqWR = true)
    {X : AugGame} (hPlain : X.IsPlain) (hOut : X.outcomeL = MisereOutcome.L)
    (hNot : ¬ KillerRec reqNE reqWR X) :
    (probeGame reqNE reqWR + X).outcomeR = MisereOutcome.L := by
  rw [outcomeR_eq_L_iff, winsRight_iff]
  rintro (hEnd | ⟨w, hw, hNotWinL⟩)
  · exact probeGame_not_isRightEndLike hValid (isRightEndLike_add.mp hEnd).1
  · rw [rightOpts_add, probeGame_rightOpts hValid, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [Finset.mem_singleton] at hu; subst hu; rw [zero_add] at hNotWinL
      exact hNotWinL (outcomeL_eq_L_iff.mp hOut)
    · have hyP : y.IsPlain := (isPlain_iff.mp hPlain).2.2.2 y hy
      by_cases hyCond1 : reqNE = true → ¬ y.IsLeftEnd
      · by_cases hyCond2 : reqWR = true → y.outcomeR = MisereOutcome.R
        · have hEx : ∃ z ∈ y.leftOpts,
              z.outcomeL ≠ MisereOutcome.R ∧ ¬ KillerRec reqNE reqWR z := by
            by_contra hAll; push Not at hAll
            exact hNot ((killerRec_iff_killerPred hValid X).mpr
              ⟨hPlain, y, hy, hyCond1, hyCond2, fun z hz ↦ or_iff_not_imp_left.mpr (hAll z hz)⟩)
          rcases hEx with ⟨z, hz, hzNotR, hzNotK⟩
          have hzP : z.IsPlain := (isPlain_iff.mp hyP).2.2.1 z hz
          have hzOutL : z.outcomeL = MisereOutcome.L :=
            outcomeL_eq_L_iff.mpr (by by_contra hn; exact hzNotR (outcomeL_eq_R_iff.mpr hn))
          have ih := outcomeR_eq_L_iff.mp (lem_not_killer_gen hValid hzP hzOutL hzNotK)
          refine hNotWinL (winsLeft_iff.mpr (Or.inr ⟨probeGame reqNE reqWR + z, ?_, ih⟩))
          rw [leftOpts_add]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
        · push Not at hyCond2; rcases hyCond2 with ⟨rfl, hyNotR⟩
          refine hNotWinL (winsLeft_iff.mpr (Or.inr ⟨y, ?_,
            fun hWR ↦ hyNotR (outcomeR_eq_R_iff.mpr hWR)⟩))
          rw [leftOpts_add, probeGame_leftOpts hValid]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, zero_add y⟩)
      · push Not at hyCond1; rcases hyCond1 with ⟨rfl, hyLE⟩
        exact hNotWinL (winsLeft_iff.mpr (Or.inl (isLeftEndLike_add.mpr
          ⟨(probeGame_isLeftEndLike_iff hValid).mpr rfl, hyLE.isLeftEndLike⟩)))
termination_by X.formalBirthday
decreasing_by
  exact lt_trans (formalBirthday_lt_of_mem_left hz) (formalBirthday_lt_of_mem_right hy)

/-! ### 4. Disintegrators, Starkillers, and Dead-Ending Subuniverses -/

/-- Any plain game having a Right option of the form `{star | R}` is a disintegrator. -/
theorem isDisintegrator_of_mk_star_mem_rightOpts {G : AugGame} {R : Finset AugGame}
    (hPlain : G.IsPlain) (hMem : mk {star} R false false ∈ G.rightOpts) :
    IsDisintegrator G := by
  refine isDisintegrator_iff.mpr ⟨hPlain, mk {star} R false false, hMem,
    by simp [Finset.singleton_ne_empty], fun z hz ↦ ?_⟩
  rw [leftOpts_mk, Finset.mem_singleton] at hz; subst hz
  exact Or.inl (outcomeL_eq_R_iff.mpr not_winsLeft_star)

/-- If `X` is a disintegrator, then Right wins `minusOne + X` moving first (`o^R(1̄ + X) = R`). -/
theorem lem_disintegrator {X : AugGame} (hX : IsDisintegrator X) :
    (minusOne + X).outcomeR = MisereOutcome.R :=
  lem_killer_gen (reqNE := true) (reqWR := false) (Or.inl rfl) hX

/-- If a plain game `X` satisfies `o^L(X) = L` and is not a disintegrator, then Right loses
`minusOne + X` moving first (`o^R(1̄ + X) = L`). -/
theorem lem_not_disintegrator {X : AugGame} (hPlain : X.IsPlain)
    (hOut : X.outcomeL = MisereOutcome.L) (hNot : ¬ IsDisintegrator X) :
    (minusOne + X).outcomeR = MisereOutcome.L :=
  lem_not_killer_gen (reqNE := true) (reqWR := false) (Or.inl rfl) hPlain hOut hNot

private theorem isLeftStrong_probe_pair_iff (U : MisereUniverse) {A B : AugGame}
    (hOpts : ∀ X : AugGame, X.leftOpts = ∅ → (A + B + X).leftOpts = {B + X})
    (hNotLEL : ∀ X : AugGame, ¬ (A + B + X).IsLeftEndLike)
    {P : AugGame → Prop}
    (hW : ∀ {X}, P X → (B + X).outcomeR = MisereOutcome.R)
    (hNW : ∀ {X}, X.IsPlain → X.outcomeL = MisereOutcome.L → ¬ P X →
      (B + X).outcomeR = MisereOutcome.L) :
    IsLeftStrong U (A + B) ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ P X := by
  refine isLeftStrong_iff_no_leftEnd fun X hXU hXLE ↦ ?_
  rw [winsLeft_iff, hOpts X (isLeftEnd_iff_leftOpts.mp hXLE)]
  simp only [hNotLEL X, false_or, Finset.mem_singleton, exists_eq_left]
  exact ⟨fun hNW' hPX ↦ hNW' (outcomeR_eq_R_iff.mp (hW hPX)), fun hNPX ↦
    outcomeR_eq_L_iff.mp (hNW (U.isPlain hXU)
      (outcomeL_eq_L_iff.mpr (winsLeft_iff.mpr (Or.inl hXLE.isLeftEndLike))) hNPX)⟩

/-- Over any misère universe `U`, `one + minusOne` is Left `U`-strong iff `U` contains no Left end
that is a disintegrator. -/
theorem isLeftStrong_one_add_minusOne_iff (U : MisereUniverse) :
    IsLeftStrong U (one + minusOne) ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsDisintegrator X :=
  isLeftStrong_probe_pair_iff U
    (fun X hX0 ↦ by ext w; simp [leftOpts_add, hX0])
    (fun X ↦ by
      rw [isLeftEndLike_add, isLeftEndLike_add, one_def, isLeftEndLike_mk]
      rintro ⟨⟨hEmpty | hTomb, _⟩, _⟩ <;> [exact Finset.singleton_ne_empty 0 hEmpty; cases hTomb])
    lem_disintegrator lem_not_disintegrator

/-- Over any misère universe `U`, `one + minusOne ≡[U] 0` iff `U` contains no Left end that is a
disintegrator. -/
theorem misereEquiv_one_add_minusOne_zero_iff (U : MisereUniverse) :
    MisereEquiv U (one + minusOne) 0 ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsDisintegrator X := by
  have h := misereEquiv_add_conj_zero_iff_isLeftStrong U formalBirthday_one
  rw [conj_one] at h; exact h.trans (isLeftStrong_one_add_minusOne_iff U)

/-- If `X` is a starkiller, then Right wins `star + X` moving first (`o^R(* + X) = R`). -/
theorem lem_starkiller {X : AugGame} (hX : IsStarkiller X) :
    (star + X).outcomeR = MisereOutcome.R :=
  lem_killer_gen (reqNE := false) (reqWR := true) (Or.inr rfl) hX

/-- If a plain game `X` satisfies `o^L(X) = L` and is not a starkiller, then Right loses
`star + X` moving first (`o^R(* + X) = L`). -/
theorem lem_not_starkiller {X : AugGame} (hPlain : X.IsPlain)
    (hOut : X.outcomeL = MisereOutcome.L) (hNot : ¬ IsStarkiller X) :
    (star + X).outcomeR = MisereOutcome.L :=
  lem_not_killer_gen (reqNE := false) (reqWR := true) (Or.inr rfl) hPlain hOut hNot

/-- Over any misère universe `U`, `star + star` is Left `U`-strong iff `U` contains no Left end
that is a starkiller. -/
theorem isLeftStrong_star_add_star_iff (U : MisereUniverse) :
    IsLeftStrong U (star + star) ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsStarkiller X :=
  isLeftStrong_probe_pair_iff U
    (fun X hX0 ↦ by ext w; simp [leftOpts_add, hX0])
    (fun X ↦ by
      rw [isLeftEndLike_add, isLeftEndLike_add, star_def, isLeftEndLike_mk]
      rintro ⟨⟨hEmpty | hTomb, _⟩, _⟩ <;> [exact Finset.singleton_ne_empty 0 hEmpty; cases hTomb])
    lem_starkiller lem_not_starkiller

/-- Over any misère universe `U`, `star + star ≡[U] 0` iff `U` contains no Left end that is a
starkiller. -/
theorem misereEquiv_star_add_star_zero_iff (U : MisereUniverse) :
    MisereEquiv U (star + star) 0 ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsStarkiller X := by
  have h := misereEquiv_add_conj_zero_iff_isLeftStrong U formalBirthday_star
  rw [conj_star] at h; exact h.trans (isLeftStrong_star_add_star_iff U)

/-- Every plain game with `0` as a Right option is a starkiller. -/
theorem isStarkiller_of_zero_mem_rightOpts {G : AugGame} (hPlain : G.IsPlain)
    (h0 : (0 : AugGame) ∈ G.rightOpts) : IsStarkiller G :=
  isStarkiller_iff.mpr ⟨hPlain, 0, h0, outcomeR_eq_R_iff.mpr winsRight_zero, by simp⟩

/-- `minusOne = {· | 0}` is a starkiller. -/
theorem minusOne_isStarkiller : IsStarkiller minusOne :=
  isStarkiller_of_zero_mem_rightOpts minusOne_isPlain (by simp)

private theorem eq_minusOne_of_deadEnding_leftEnd {H : AugGame}
    (hDead : MisereUniverse.IsDeadEnding H) (hLEmpty : H.leftOpts = ∅)
    (hRNe : H.rightOpts.Nonempty) (hRDic : ∀ y ∈ H.rightOpts, MisereUniverse.IsDicotic y) :
    H = minusOne := by
  have hHP := (MisereUniverse.isDeadEnding_iff.mp hDead).1
  have hAllZero : ∀ y ∈ H.rightOpts, y = 0 := fun y hy ↦ by
    have hyLEmpty := (MisereUniverse.isDeadEnding_iff.mp hDead).2.1 hLEmpty y hy
    rcases (MisereUniverse.isDicotic_iff.mp (hRDic y hy)).2.1 with hy0 | ⟨hLNe, _⟩
    · exact hy0
    · exact absurd hyLEmpty hLNe.ne_empty
  rcases hRNe with ⟨y₀, hy₀⟩; obtain rfl := hAllZero y₀ hy₀
  have hREq : H.rightOpts = {0} := Finset.Subset.antisymm
    (fun y hy ↦ Finset.mem_singleton.mpr (hAllZero y hy)) (Finset.singleton_subset_iff.mpr hy₀)
  rw [minusOne_def]
  apply AugGame.ext <;> simp [hLEmpty, hREq, (isPlain_iff.mp hHP).1, (isPlain_iff.mp hHP).2.1]

private theorem minusOne_mem_of_not_isDicotic {U : MisereUniverse}
    (hDE : (U : Set AugGame) ⊆ (MisereUniverse.deadEnding : Set AugGame))
    {G : AugGame} (hGU : G ∈ U) (hNotDic : ¬ MisereUniverse.IsDicotic G) :
    minusOne ∈ U := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    by_cases hExL : ∃ x ∈ G.leftOpts, ¬ MisereUniverse.IsDicotic x
    · rcases hExL with ⟨x, hx, hxNot⟩; exact ihL x hx (U.leftOpts_mem hGU hx) hxNot
    · by_cases hExR : ∃ y ∈ G.rightOpts, ¬ MisereUniverse.IsDicotic y
      · rcases hExR with ⟨y, hy, hyNot⟩; exact ihR y hy (U.rightOpts_mem hGU hy) hyNot
      · push Not at hExL hExR
        have hGP := U.isPlain hGU
        have hG0 : G ≠ 0 := fun h0 ↦ by subst h0; exact hNotDic MisereUniverse.isDicotic_zero
        have hNotBoth : ¬ (G.leftOpts.Nonempty ∧ G.rightOpts.Nonempty) := fun hBoth ↦
          hNotDic (MisereUniverse.isDicotic_iff.mpr ⟨hGP, Or.inr hBoth, hExL, hExR⟩)
        have hDeadG := MisereUniverse.mem_deadEnding_iff.mp (hDE hGU)
        by_cases hLEmpty : G.leftOpts = ∅
        · have hRNe : G.rightOpts.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hREmpty ↦
            hG0 <| by rw [zero_def]; apply AugGame.ext <;>
              simp [hLEmpty, hREmpty, (isPlain_iff.mp hGP).1, (isPlain_iff.mp hGP).2.1]
          rwa [← eq_minusOne_of_deadEnding_leftEnd hDeadG hLEmpty hRNe hExR]
        · have hLNe := Finset.nonempty_iff_ne_empty.mpr hLEmpty
          have hREmpty : G.rightOpts = ∅ := by
            by_contra hRNe; exact hNotBoth ⟨hLNe, Finset.nonempty_iff_ne_empty.mpr hRNe⟩
          have hConjEq : conj G = minusOne :=
            eq_minusOne_of_deadEnding_leftEnd (MisereUniverse.isDeadEnding_conj hDeadG)
              (by simp [hREmpty]) (by simpa [rightOpts_conj] using hLNe) fun y hy ↦ by
                rw [rightOpts_conj, Finset.mem_image] at hy; rcases hy with ⟨x, hx, rfl⟩
                exact MisereUniverse.isDicotic_conj (hExL x hx)
          exact hConjEq ▸ U.conj_mem hGU

/-- Every dead-ending misère subuniverse `U ⊆ E` strictly larger than `D` contains `minusOne`. -/
theorem minusOne_mem_of_subset_deadEnding_ne_dicot {U : MisereUniverse}
    (hDE : (U : Set AugGame) ⊆ (MisereUniverse.deadEnding : Set AugGame))
    (hNe : U ≠ MisereUniverse.dicot) : minusOne ∈ U := by
  have hNotSub : ¬ (U : Set AugGame) ⊆ (MisereUniverse.dicot : Set AugGame) := fun hSub ↦
    hNe (SetLike.ext' (Set.Subset.antisymm hSub (MisereUniverse.dicot_le U)))
  obtain ⟨G, hGU, hNotDicMem⟩ := Set.not_subset.mp hNotSub
  exact minusOne_mem_of_not_isDicotic hDE hGU (mt MisereUniverse.mem_dicot_iff.mpr hNotDicMem)

/-- The dicot universe `D` contains no Left end that is a starkiller. -/
theorem dicot_no_leftEnd_starkiller :
    ¬ ∃ X ∈ MisereUniverse.dicot, X.IsLeftEnd ∧ IsStarkiller X := by
  rintro ⟨X, hXD, hXLE, hSk⟩
  rcases (MisereUniverse.isDicotic_iff.mp (MisereUniverse.mem_dicot_iff.mp hXD)).2.1 with
      rfl | ⟨hLNe, _⟩
  · rcases isStarkiller_iff.mp hSk with ⟨_, y, hy, _⟩; simp at hy
  · exact hLNe.ne_empty (isLeftEnd_iff_leftOpts.mp hXLE)

/-- For any dead-ending misère subuniverse `U ⊆ E`, `star` is conjugate `U`-invertible iff
`U = MisereUniverse.dicot`. -/
theorem isConjInvertible_star_subset_deadEnding_iff {U : MisereUniverse}
    (hDE : (U : Set AugGame) ⊆ (MisereUniverse.deadEnding : Set AugGame)) :
    IsConjInvertible U star ↔ U = MisereUniverse.dicot := by
  rw [isConjInvertible_iff, conj_star, misereEquiv_star_add_star_zero_iff]
  have hStarU : star ∈ (U : Set AugGame) := by rw [star_def]; exact U.mk_zero_zero_mem
  refine ⟨fun ⟨_, hNo⟩ ↦ ?_, ?_⟩
  · by_contra hNe
    exact hNo ⟨minusOne, minusOne_mem_of_subset_deadEnding_ne_dicot hDE hNe,
      by simp [isLeftEnd_iff_leftOpts], minusOne_isStarkiller⟩
  · rintro rfl; exact ⟨hStarU, dicot_no_leftEnd_starkiller⟩

/-! ### 5. Super Starkiller Play Lemmas and `{■, 0 | 0}` Dominance -/

/-- If `X` is a super starkiller, then Right wins `tombStarLeft + X` moving first
(`o^R({■, 0 | 0} + X) = R`). -/
theorem lem_super_starkiller {X : AugGame} (hX : IsSuperStarkiller X) :
    (tombStarLeft + X).outcomeR = MisereOutcome.R :=
  lem_killer_gen (reqNE := true) (reqWR := true) (Or.inl rfl) hX

/-- If a plain game `X` satisfies `o^L(X) = L` and is not a super starkiller, then Right loses
`tombStarLeft + X` moving first (`o^R({■, 0 | 0} + X) = L`). -/
theorem lem_not_super_starkiller {X : AugGame} (hPlain : X.IsPlain)
    (hOut : X.outcomeL = MisereOutcome.L) (hNot : ¬ IsSuperStarkiller X) :
    (tombStarLeft + X).outcomeR = MisereOutcome.L :=
  lem_not_killer_gen (reqNE := true) (reqWR := true) (Or.inl rfl) hPlain hOut hNot

/-- Full-misère dominance `{■, 0 | 0} ≥[M] {0 | 0, ■}`. -/
theorem misereLE_full_tombStarLeft_conj :
    MisereLE MisereUniverse.full tombStarLeft (conj tombStarLeft) := by
  refine misereLE_of_maintained_and_strong MisereUniverse.full.hereditary ?_ ?_ ?_ ?_
  · intro y hy; rw [rightOpts_tombStarLeft, Finset.mem_singleton] at hy; subst hy
    exact Or.inl ⟨0, by simp [tombStarLeft_def], misereLE_refl _ 0⟩
  · intro x hx
    rw [leftOpts_conj, rightOpts_tombStarLeft, Finset.image_singleton, conj_zero,
      Finset.mem_singleton] at hx; subst hx
    exact Or.inl ⟨0, by simp, misereLE_refl _ 0⟩
  · intro hEnd; rw [isLeftEndLike_conj, tombStarLeft_def, isRightEndLike_mk] at hEnd
    rcases hEnd with hEmpty | hTomb
    · exact absurd hEmpty (Finset.singleton_ne_empty 0)
    · cases hTomb
  · intro hEnd; rw [tombStarLeft_def, isRightEndLike_mk] at hEnd
    rcases hEnd with hEmpty | hTomb
    · exact absurd hEmpty (Finset.singleton_ne_empty 0)
    · cases hTomb

/-- Full-misère simplification `{■, 0 | 0} + {0 | 0, ■} ≡[M] {{■, 0 | 0} | {0 | 0, ■}}`. -/
theorem misereEquiv_full_tombStarLeft_add_conj :
    MisereEquiv MisereUniverse.full (tombStarLeft + conj tombStarLeft)
      (mk {tombStarLeft} {conj tombStarLeft} false false) := by
  have hNLE : ¬ (tombStarLeft + conj tombStarLeft).IsLeftEndLike := by
    rw [isLeftEndLike_add, isLeftEndLike_conj, tombStarLeft_def, isRightEndLike_mk]
    rintro ⟨_, hEmpty | hTomb⟩ <;> [exact Finset.singleton_ne_empty 0 hEmpty; cases hTomb]
  have hNRE : ¬ (tombStarLeft + conj tombStarLeft).IsRightEndLike := by
    rw [isRightEndLike_add, tombStarLeft_def, isRightEndLike_mk]
    rintro ⟨hEmpty | hTomb, _⟩ <;> [exact Finset.singleton_ne_empty 0 hEmpty; cases hTomb]
  refine ⟨misereLE_of_maintained_and_strong MisereUniverse.full.hereditary ?_ ?_
    (by simp [Finset.singleton_ne_empty]) (fun h ↦ absurd h hNRE),
    misereLE_of_maintained_and_strong MisereUniverse.full.hereditary ?_ ?_
      (fun h ↦ absurd h hNLE) (by simp [Finset.singleton_ne_empty])⟩
  · intro w hw
    rw [rightOpts_add, rightOpts_tombStarLeft, rightOpts_conj, leftOpts_tombStarLeft] at hw
    simp only [Finset.image_singleton, conj_zero, zero_add, add_zero, Finset.mem_union,
      Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Or.inl ⟨conj tombStarLeft, by simp, misereLE_refl _ _⟩
    · exact Or.inl ⟨conj tombStarLeft, by simp, misereLE_full_tombStarLeft_conj⟩
  · intro x hx; rw [leftOpts_mk, Finset.mem_singleton] at hx; subst hx
    refine Or.inl ⟨tombStarLeft, ?_, misereLE_refl _ _⟩; rw [leftOpts_add]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, by simp [tombStarLeft_def],
      add_zero tombStarLeft⟩)
  · intro y hy; rw [rightOpts_mk, Finset.mem_singleton] at hy; subst hy
    refine Or.inl ⟨conj tombStarLeft, ?_, misereLE_refl _ _⟩; rw [rightOpts_add]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, zero_add _⟩)
  · intro w hw
    rw [leftOpts_add, leftOpts_tombStarLeft, leftOpts_conj, rightOpts_tombStarLeft] at hw
    simp only [Finset.image_singleton, conj_zero, zero_add, add_zero, Finset.mem_union,
      Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Or.inl ⟨tombStarLeft, by simp, misereLE_full_tombStarLeft_conj⟩
    · exact Or.inl ⟨tombStarLeft, by simp, misereLE_refl _ _⟩

/-- Over any misère universe `U`, `tombStarLeft + conj tombStarLeft` is Left `U`-strong iff `U`
contains no Left end that is a super starkiller. -/
theorem isLeftStrong_tombStarLeft_add_conj_iff (U : MisereUniverse) :
    IsLeftStrong U (tombStarLeft + conj tombStarLeft) ↔
      ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsSuperStarkiller X := by
  refine isLeftStrong_iff_no_leftEnd fun X hXU hXLE ↦ ?_
  have hXP := U.isPlain hXU
  have hX0 := isLeftEnd_iff_leftOpts.mp hXLE
  have hNotLEL : ¬ (tombStarLeft + conj tombStarLeft + X).IsLeftEndLike := by
    rw [isLeftEndLike_add, isLeftEndLike_add, isLeftEndLike_conj, tombStarLeft_def,
      isRightEndLike_mk]
    rintro ⟨⟨_, hEmpty | hTomb⟩, _⟩ <;> [exact Finset.singleton_ne_empty 0 hEmpty; cases hTomb]
  have hOpts : (tombStarLeft + conj tombStarLeft + X).leftOpts =
      {conj tombStarLeft + X, tombStarLeft + X} := by
    ext w; simp [leftOpts_add, tombStarLeft_def, hX0]
  have hDom : ¬ (conj tombStarLeft + X).winsRight → ¬ (tombStarLeft + X).winsRight := by
    intro hNotConj hWin
    have hLE := misereLE_full_tombStarLeft_conj X (MisereUniverse.mem_full_iff.mpr hXP)
    rw [outcome_le_outcome_iff, outcomeR_le_outcomeR_iff] at hLE
    exact hNotConj (hLE.2 hWin)
  rw [winsLeft_iff, hOpts]
  simp only [hNotLEL, false_or, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  rw [show (¬ (conj tombStarLeft + X).winsRight ∨ ¬ (tombStarLeft + X).winsRight) ↔
      ¬ (tombStarLeft + X).winsRight from ⟨fun h ↦ h.elim hDom id, Or.inr⟩]
  exact ⟨fun hNW hSsk ↦ hNW (outcomeR_eq_R_iff.mp (lem_super_starkiller hSsk)),
    fun hNSsk ↦ outcomeR_eq_L_iff.mp (lem_not_super_starkiller hXP
      (outcomeL_eq_L_iff.mpr (winsLeft_iff.mpr (Or.inl hXLE.isLeftEndLike))) hNSsk)⟩

/-- Over any misère universe `U`, `tombStarLeft + conj tombStarLeft ≡[U] 0` iff `U` contains no
Left end that is a super starkiller. -/
theorem misereEquiv_tombStarLeft_add_conj_zero_iff (U : MisereUniverse) :
    MisereEquiv U (tombStarLeft + conj tombStarLeft) 0 ↔
      ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsSuperStarkiller X :=
  (misereEquiv_add_conj_zero_iff_isLeftStrong U formalBirthday_tombStarLeft).trans
    (isLeftStrong_tombStarLeft_add_conj_iff U)

/-! ### 6. Concrete Comparison Table Witnesses and Non-Closure Counterexample -/

private inductive PlainTree : Type where
  | mk : List PlainTree → List PlainTree → PlainTree

private def PlainTree.depth : PlainTree → ℕ
  | .mk L R => 1 + max (L.foldr (fun x m ↦ max (depth x) m) 0)
                       (R.foldr (fun y m ↦ max (depth y) m) 0)

private theorem PlainTree.depth_le_foldr {x : PlainTree} {L : List PlainTree} (hx : x ∈ L) :
    x.depth ≤ L.foldr (fun a m ↦ max a.depth m) 0 := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

private theorem PlainTree.depth_lt_left {x : PlainTree} {L R : List PlainTree} (hx : x ∈ L) :
    x.depth < (PlainTree.mk L R).depth := by
  have := le_trans (PlainTree.depth_le_foldr hx)
    (le_max_left _ (R.foldr (fun y m ↦ max y.depth m) 0))
  rw [PlainTree.depth]; omega

private theorem PlainTree.depth_lt_right {y : PlainTree} {L R : List PlainTree} (hy : y ∈ R) :
    y.depth < (PlainTree.mk L R).depth := by
  have := le_trans (PlainTree.depth_le_foldr hy)
    (le_max_right (L.foldr (fun x m ↦ max x.depth m) 0) _)
  rw [PlainTree.depth]; omega

private noncomputable def PlainTree.toAug : PlainTree → AugGame
  | .mk L R => AugGame.mk (L.map toAug).toFinset (R.map toAug).toFinset false false
termination_by t => t.depth
decreasing_by
  · exact PlainTree.depth_lt_left ‹_›
  · exact PlainTree.depth_lt_right ‹_›

private theorem PlainTree.toAug_mk (L R : List PlainTree) :
    (PlainTree.mk L R).toAug =
      AugGame.mk (L.map PlainTree.toAug).toFinset
        (R.map PlainTree.toAug).toFinset false false := by
  rw [PlainTree.toAug]

private theorem PlainTree.toAug_isPlain (t : PlainTree) : t.toAug.IsPlain := by
  rcases t with ⟨L, R⟩
  rw [PlainTree.toAug_mk, isPlain_mk_iff]
  refine ⟨rfl, rfl, fun _ hx ↦ ?_, fun _ hy ↦ ?_⟩
  · rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩; exact PlainTree.toAug_isPlain a
  · rw [List.mem_toFinset, List.mem_map] at hy
    rcases hy with ⟨b, hb, rfl⟩; exact PlainTree.toAug_isPlain b
termination_by t.depth
decreasing_by
  · exact PlainTree.depth_lt_left ha
  · exact PlainTree.depth_lt_right hb

private def PlainTree.ok : ℕ → PlainTree → Bool
  | 0, _ => false
  | n + 1, .mk L R => L.all (PlainTree.ok n) && R.all (PlainTree.ok n)

private def PlainTree.add : ℕ → PlainTree → PlainTree → PlainTree
  | 0, g, _ => g
  | n + 1, g@(.mk GL GR), h@(.mk HL HR) =>
    .mk (GL.map (PlainTree.add n · h) ++ HL.map (PlainTree.add n g ·))
        (GR.map (PlainTree.add n · h) ++ HR.map (PlainTree.add n g ·))

private theorem map_append_toFinset_eq {g h : PlainTree} {GOpts HOpts : List PlainTree}
    {n : ℕ} (hg : ∀ x ∈ GOpts, (PlainTree.add n x h).toAug = x.toAug + h.toAug)
    (hh : ∀ x ∈ HOpts, (PlainTree.add n g x).toAug = g.toAug + x.toAug) :
    ((GOpts.map (PlainTree.add n · h) ++ HOpts.map (PlainTree.add n g ·)).map
      PlainTree.toAug).toFinset =
    (GOpts.map PlainTree.toAug).toFinset.image (· + h.toAug) ∪
      (HOpts.map PlainTree.toAug).toFinset.image (g.toAug + ·) := by
  ext z
  simp only [List.mem_toFinset, List.mem_map, List.mem_append, Finset.mem_union, Finset.mem_image]
  exact ⟨by
    rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨x, hx, rfl⟩, (hg x hx).symm⟩
    · exact Or.inr ⟨_, ⟨x, hx, rfl⟩, (hh x hx).symm⟩, by
    rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · exact ⟨_, Or.inl ⟨x, hx, rfl⟩, hg x hx⟩
    · exact ⟨_, Or.inr ⟨x, hx, rfl⟩, hh x hx⟩⟩

private theorem PlainTree.add_toAug {k : ℕ} :
    ∀ {a b : ℕ} {g h : PlainTree},
      PlainTree.ok a g = true → PlainTree.ok b h = true → a + b ≤ k + 1 →
        (PlainTree.add k g h).toAug = g.toAug + h.toAug := by
  induction k with
  | zero =>
    intro a b _ _ hg hh hk
    cases a with
    | zero => cases hg
    | succ _ => cases b with | zero => cases hh | succ _ => omega
  | succ k ih =>
    intro a b g h hg hh hk
    cases a with
    | zero => cases hg
    | succ a =>
      cases b with
      | zero => cases hh
      | succ b =>
        rcases g with ⟨GL, GR⟩; rcases h with ⟨HL, HR⟩
        have hg' := hg; have hh' := hh
        simp only [PlainTree.ok, Bool.and_eq_true, List.all_eq_true] at hg' hh'
        rw [PlainTree.add, PlainTree.toAug_mk]
        apply AugGame.ext
        · rw [leftOpts_mk, leftOpts_add, PlainTree.toAug_mk GL GR, PlainTree.toAug_mk HL HR,
            leftOpts_mk, leftOpts_mk, ← PlainTree.toAug_mk GL GR, ← PlainTree.toAug_mk HL HR]
          exact map_append_toFinset_eq (fun x hx ↦ ih (hg'.1 x hx) hh (by omega))
            (fun x hx ↦ ih hg (hh'.1 x hx) (by omega))
        · rw [rightOpts_mk, rightOpts_add, PlainTree.toAug_mk GL GR, PlainTree.toAug_mk HL HR,
            rightOpts_mk, rightOpts_mk, ← PlainTree.toAug_mk GL GR, ← PlainTree.toAug_mk HL HR]
          exact map_append_toFinset_eq (fun y hy ↦ ih (hg'.2 y hy) hh (by omega))
            (fun y hy ↦ ih hg (hh'.2 y hy) (by omega))
        · simp [PlainTree.toAug_mk, hasLeftTomb_add]
        · simp [PlainTree.toAug_mk, hasRightTomb_add]

private def PlainTree.wins : ℕ → PlainTree → Bool × Bool
  | 0, _ => (false, false)
  | n + 1, .mk L R =>
    (L.isEmpty || L.any (fun x ↦ !(PlainTree.wins n x).2),
     R.isEmpty || R.any (fun y ↦ !(PlainTree.wins n y).1))

private theorem PlainTree.wins_iff {n : ℕ} :
    ∀ {t : PlainTree}, PlainTree.ok n t = true →
      (t.toAug.winsLeft ↔ (PlainTree.wins n t).1 = true) ∧
      (t.toAug.winsRight ↔ (PlainTree.wins n t).2 = true) := by
  induction n with
  | zero => intro _ h; cases h
  | succ n ih =>
    rintro ⟨L, R⟩ hOk
    simp only [PlainTree.ok, Bool.and_eq_true, List.all_eq_true] at hOk
    refine ⟨?_, ?_⟩
    · rw [PlainTree.toAug_mk, PlainTree.wins, winsLeft_iff, isLeftEndLike_mk, leftOpts_mk]
      simp only [Bool.false_eq_true, or_false, List.toFinset_eq_empty_iff, List.map_eq_nil_iff,
        List.mem_toFinset, List.mem_map, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true,
        Bool.not_eq_true']
      exact or_congr Iff.rfl
        ⟨fun ⟨_, ⟨x, hx, rfl⟩, hN⟩ ↦ ⟨x, hx, Bool.eq_false_iff.mpr fun h ↦
          hN ((ih (hOk.1 x hx)).2.mpr h)⟩,
         fun ⟨x, hx, hF⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, fun h ↦
          Bool.eq_false_iff.mp hF ((ih (hOk.1 x hx)).2.mp h)⟩⟩
    · rw [PlainTree.toAug_mk, PlainTree.wins, winsRight_iff, isRightEndLike_mk, rightOpts_mk]
      simp only [Bool.false_eq_true, or_false, List.toFinset_eq_empty_iff, List.map_eq_nil_iff,
        List.mem_toFinset, List.mem_map, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true,
        Bool.not_eq_true']
      exact or_congr Iff.rfl
        ⟨fun ⟨_, ⟨y, hy, rfl⟩, hN⟩ ↦ ⟨y, hy, Bool.eq_false_iff.mpr fun h ↦
          hN ((ih (hOk.2 y hy)).1.mpr h)⟩,
         fun ⟨y, hy, hF⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, fun h ↦
          Bool.eq_false_iff.mp hF ((ih (hOk.2 y hy)).1.mp h)⟩⟩

private def PlainTree.isKiller (reqNE reqWR : Bool) : ℕ → PlainTree → Bool
  | 0, _ => false
  | 1, _ => false
  | n + 2, .mk _ R => R.any fun y ↦
      match y with
      | .mk yL _ =>
        ((!reqNE) || (!yL.isEmpty)) &&
        ((!reqWR) || (PlainTree.wins (n + 1) y).2) &&
        yL.all fun z ↦ (!(PlainTree.wins n z).1) || PlainTree.isKiller reqNE reqWR n z

private theorem PlainTree.isKiller_iff (reqNE reqWR : Bool) (n : ℕ)
    (hValid : reqNE = true ∨ reqWR = true) :
    ∀ {t : PlainTree}, PlainTree.ok n t = true →
      (KillerRec reqNE reqWR t.toAug ↔ PlainTree.isKiller reqNE reqWR n t = true) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => intro _ h; cases h
    | succ m =>
      cases m with
      | zero =>
        rintro ⟨L, R⟩ hOk
        simp only [PlainTree.ok, Bool.and_eq_true, List.all_eq_true] at hOk
        have hREmpty : R = [] := by
          cases R with | nil => rfl | cons y _ => cases hOk.2 y (by simp)
        subst hREmpty
        rw [killerRec_iff_killerPred hValid, KillerPred, PlainTree.toAug_mk]
        simp [PlainTree.isKiller]
      | succ k =>
        rintro ⟨L, R⟩ hOk
        simp only [PlainTree.ok, Bool.and_eq_true, List.all_eq_true] at hOk
        rw [killerRec_iff_killerPred hValid, KillerPred]
        simp only [PlainTree.toAug_isPlain, true_and]
        rw [PlainTree.toAug_mk, rightOpts_mk]
        simp only [List.mem_toFinset, List.mem_map, PlainTree.isKiller, List.any_eq_true]
        have hStep : ∀ y ∈ R,
            ((reqNE = true → ¬ y.toAug.IsLeftEnd) ∧
             (reqWR = true → y.toAug.outcomeR = MisereOutcome.R) ∧
             ∀ w ∈ y.toAug.leftOpts, w.outcomeL = MisereOutcome.R ∨ KillerRec reqNE reqWR w) ↔
            (match y with
             | .mk yL _ =>
               ((!reqNE) || (!yL.isEmpty)) &&
               ((!reqWR) || (PlainTree.wins (k + 1) y).2) &&
               yL.all fun z ↦ (!(PlainTree.wins k z).1) ||
                 PlainTree.isKiller reqNE reqWR k z) = true := by
          rintro ⟨yL, yR⟩ hy
          have hyOk : PlainTree.ok (k + 1) (.mk yL yR) = true := hOk.2 _ hy
          have hyOk' := hyOk
          simp only [PlainTree.ok, Bool.and_eq_true, List.all_eq_true] at hyOk'
          simp only [Bool.and_eq_true, List.all_eq_true, and_assoc]
          refine and_congr ?_ (and_congr ?_ ?_)
          · cases reqNE <;> simp [PlainTree.toAug_mk, isLeftEnd_mk, List.toFinset_eq_empty_iff,
              List.map_eq_nil_iff]
          · cases reqWR <;> simp [outcomeR_eq_R_iff, (PlainTree.wins_iff hyOk).2]
          · simp only [PlainTree.toAug_mk, leftOpts_mk, List.mem_toFinset, List.mem_map,
              forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            exact forall₂_congr fun z hz ↦ by
              rw [Bool.or_eq_true_iff, outcomeL_eq_R_iff, (PlainTree.wins_iff (hyOk'.1 z hz)).1,
                Bool.not_eq_true', Bool.not_eq_true, ih k (by omega) (hyOk'.1 z hz)]
        exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hC⟩ ↦ ⟨y, hy, (hStep y hy).mp hC⟩,
          fun ⟨y, hy, hB⟩ ↦ ⟨y.toAug, ⟨y, hy, rfl⟩, (hStep y hy).mpr hB⟩⟩

private def zeroT : PlainTree := .mk [] []
private def oneT : PlainTree := .mk [zeroT] []
private def minusOneT : PlainTree := .mk [] [zeroT]
private def starT : PlainTree := .mk [zeroT] [zeroT]

private theorem zeroT_toAug : zeroT.toAug = 0 := by simp [zeroT, PlainTree.toAug_mk, zero_def]
private theorem oneT_toAug : oneT.toAug = one := by
  simp [oneT, PlainTree.toAug_mk, zeroT_toAug, one_def]
private theorem minusOneT_toAug : minusOneT.toAug = minusOne := by
  simp [minusOneT, PlainTree.toAug_mk, zeroT_toAug, minusOne_def]
private theorem starT_toAug : starT.toAug = star := by
  simp [starT, PlainTree.toAug_mk, zeroT_toAug, star_def]

/-- First comparison-table Left end `{· | {star | 0}}`. -/
noncomputable def tableGameOne : AugGame := mk ∅ {mk {star} {0} false false} false false
theorem tableGameOne_def : tableGameOne = mk ∅ {mk {star} {0} false false} false false := by rfl

/-- Repaired third comparison-table Left end `{· | {star | one}}`. -/
noncomputable def tableGameThree : AugGame := mk ∅ {mk {star} {one} false false} false false
theorem tableGameThree_def : tableGameThree = mk ∅ {mk {star} {one} false false} false false := by
  rfl

/-- Literal third comparison-table Left end `{· | {star | minusOne}}` from the unamended table. -/
noncomputable def tableGameThreeUnamended : AugGame :=
  mk ∅ {mk {star} {minusOne} false false} false false
theorem tableGameThreeUnamended_def :
    tableGameThreeUnamended = mk ∅ {mk {star} {minusOne} false false} false false := by rfl

private def tableOneT : PlainTree := .mk [] [.mk [starT] [zeroT]]
private def tableThreeT : PlainTree := .mk [] [.mk [starT] [oneT]]
private def tableThreeUnamendedT : PlainTree := .mk [] [.mk [starT] [minusOneT]]

private theorem tables_toAug :
    tableOneT.toAug = tableGameOne ∧
    tableThreeT.toAug = tableGameThree ∧
    tableThreeUnamendedT.toAug = tableGameThreeUnamended :=
  ⟨by simp [tableOneT, PlainTree.toAug_mk, starT_toAug, zeroT_toAug, tableGameOne_def],
   by simp [tableThreeT, PlainTree.toAug_mk, starT_toAug, oneT_toAug, tableGameThree_def],
   by simp [tableThreeUnamendedT, PlainTree.toAug_mk, starT_toAug, minusOneT_toAug,
     tableGameThreeUnamended_def]⟩

private theorem check_triple {n : ℕ} {t : PlainTree} (hOk : PlainTree.ok n t = true) :
    (IsDisintegrator t.toAug ↔ PlainTree.isKiller true false n t = true) ∧
    (IsStarkiller t.toAug ↔ PlainTree.isKiller false true n t = true) ∧
    (IsSuperStarkiller t.toAug ↔ PlainTree.isKiller true true n t = true) :=
  ⟨PlainTree.isKiller_iff true false n (Or.inl rfl) hOk,
   PlainTree.isKiller_iff false true n (Or.inr rfl) hOk,
   PlainTree.isKiller_iff true true n (Or.inl rfl) hOk⟩

/-- Complete verification of the three-row comparison table separating `IsDisintegrator`,
`IsStarkiller`, and `IsSuperStarkiller` on plain Left ends:
1. `tableGameOne = {· | {* | 0}}`: disintegrator, not starkiller, not super starkiller.
2. `minusOne = {· | 0}`: not disintegrator, starkiller, not super starkiller.
3. `tableGameThree = {· | {* | 1}}`: disintegrator, starkiller, and super starkiller. -/
theorem comparison_table_witnesses :
    (IsDisintegrator tableGameOne ∧ ¬ IsStarkiller tableGameOne ∧
      ¬ IsSuperStarkiller tableGameOne) ∧
    (¬ IsDisintegrator minusOne ∧ IsStarkiller minusOne ∧ ¬ IsSuperStarkiller minusOne) ∧
    (IsDisintegrator tableGameThree ∧ IsStarkiller tableGameThree ∧
      IsSuperStarkiller tableGameThree) := by
  have h1 := check_triple (n := 10) (t := tableOneT) (by decide)
  have h2 := check_triple (n := 10) (t := minusOneT) (by decide)
  have h3 := check_triple (n := 10) (t := tableThreeT) (by decide)
  rw [← tables_toAug.1, ← minusOneT_toAug, ← tables_toAug.2.1,
    h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
  decide

/-- Classification of the literal unamended third-row game `tableGameThreeUnamended =
{· | {* | 1̄}}`: because `o^L(1̄) = L` under misère play, `o^R({* | 1̄}) = L ≠ R`, so it is a
disintegrator that is neither a starkiller nor a super starkiller. -/
theorem tableGameThreeUnamended_classification :
    IsDisintegrator tableGameThreeUnamended ∧
    ¬ IsStarkiller tableGameThreeUnamended ∧
    ¬ IsSuperStarkiller tableGameThreeUnamended := by
  have h := check_triple (n := 10) (t := tableThreeUnamendedT) (by decide)
  rw [← tables_toAug.2.2, h.1, h.2.1, h.2.2]
  decide

/-- The shared plain Left end `{· | ({1 | 0, 1̄} + {1̄, 1 | ·})}` witnessing failure of additive
closure of non-disintegrators, non-starkillers, and non-super-starkillers. -/
noncomputable def dreamCounterexample : AugGame :=
  mk ∅ {mk {one} {0, minusOne} false false + mk {minusOne, one} ∅ false false} false false

theorem dreamCounterexample_def :
    dreamCounterexample =
      mk ∅ {mk {one} {0, minusOne} false false + mk {minusOne, one} ∅ false false}
        false false := by
  rfl

private def dreamAT : PlainTree := .mk [oneT] [zeroT, minusOneT]
private def dreamBT : PlainTree := .mk [minusOneT, oneT] []
private def dreamT : PlainTree := .mk [] [PlainTree.add 8 dreamAT dreamBT]

private theorem dreamT_toAug : dreamT.toAug = dreamCounterexample := by
  have hA : dreamAT.toAug = mk {one} {0, minusOne} false false := by
    simp [dreamAT, PlainTree.toAug_mk, oneT_toAug, zeroT_toAug, minusOneT_toAug]
  have hB : dreamBT.toAug = mk {minusOne, one} ∅ false false := by
    simp [dreamBT, PlainTree.toAug_mk, minusOneT_toAug, oneT_toAug]
  have hSum := PlainTree.add_toAug (k := 8) (a := 4) (b := 4) (g := dreamAT) (h := dreamBT)
    (by decide) (by decide) (by omega)
  rw [dreamT, PlainTree.toAug_mk, List.map_nil, List.toFinset_nil, List.map_cons, List.map_nil,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, hSum, hA, hB]
  rfl

/-- `dreamCounterexample` is a plain Left end that is neither a disintegrator, a starkiller, nor a
super starkiller, whereas `dreamCounterexample + dreamCounterexample` is simultaneously a
disintegrator, a starkiller, and a super starkiller. -/
theorem dreamCounterexample_nonclosure :
    dreamCounterexample.IsPlain ∧
    dreamCounterexample.IsLeftEnd ∧
    ¬ IsDisintegrator dreamCounterexample ∧
    IsDisintegrator (dreamCounterexample + dreamCounterexample) ∧
    ¬ IsStarkiller dreamCounterexample ∧
    IsStarkiller (dreamCounterexample + dreamCounterexample) ∧
    ¬ IsSuperStarkiller dreamCounterexample ∧
    IsSuperStarkiller (dreamCounterexample + dreamCounterexample) := by
  have hAdd := PlainTree.add_toAug (k := 16) (a := 7) (b := 7) (g := dreamT) (h := dreamT)
    (by decide) (by decide) (by omega)
  rw [dreamT_toAug] at hAdd
  have h1 := check_triple (n := 16) (t := dreamT) (by decide)
  have h2 := check_triple (n := 16) (t := PlainTree.add 16 dreamT dreamT) (by decide)
  refine ⟨by rw [← dreamT_toAug]; exact PlainTree.toAug_isPlain dreamT, ?_, ?_⟩
  · rw [dreamCounterexample_def, isLeftEnd_mk]
  · rw [← hAdd, ← dreamT_toAug, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
    decide

/-! ### 7. The Remaining Day-One Forms (`tombZeroLeft` and `tombStarBoth`) -/

/-- `tombZeroLeft + conj tombZeroLeft` is Left `U`-strong for every misère universe `U`. -/
theorem isLeftStrong_tombZeroLeft_add_conj (U : MisereUniverse) :
    IsLeftStrong U (tombZeroLeft + conj tombZeroLeft) := by
  refine isLeftStrong_of_isLeftEndLike (isLeftEndLike_add.mpr ⟨?_, ?_⟩)
  · rw [tombZeroLeft_def, isLeftEndLike_mk]; exact Or.inr rfl
  · rw [isLeftEndLike_conj, tombZeroLeft_def, isRightEndLike_mk]; exact Or.inl rfl

/-- Unconditional modulo-`U` cancellation `{■, 0 | ·} + {· | 0, ■} ≡[U] 0` for every misère
universe `U`. -/
theorem misereEquiv_tombZeroLeft_add_conj_zero (U : MisereUniverse) :
    MisereEquiv U (tombZeroLeft + conj tombZeroLeft) 0 :=
  (misereEquiv_add_conj_zero_iff_isLeftStrong U formalBirthday_tombZeroLeft).mpr
    (isLeftStrong_tombZeroLeft_add_conj U)

/-- `tombStarBoth + tombStarBoth` is Left `U`-strong for every misère universe `U`. -/
theorem isLeftStrong_tombStarBoth_add_self (U : MisereUniverse) :
    IsLeftStrong U (tombStarBoth + tombStarBoth) := by
  have hEnd : tombStarBoth.IsLeftEndLike := by
    rw [tombStarBoth_def, isLeftEndLike_mk]; exact Or.inr rfl
  exact isLeftStrong_of_isLeftEndLike (isLeftEndLike_add.mpr ⟨hEnd, hEnd⟩)

/-- Unconditional modulo-`U` cancellation `2 · {■, 0 | 0, ■} ≡[U] 0` for every misère universe
`U`. -/
theorem misereEquiv_tombStarBoth_add_self_zero (U : MisereUniverse) :
    MisereEquiv U (tombStarBoth + tombStarBoth) 0 := by
  have h := misereEquiv_add_conj_zero_iff_isLeftStrong U formalBirthday_tombStarBoth
  rw [conj_tombStarBoth] at h
  exact h.mpr (isLeftStrong_tombStarBoth_add_self U)

/-- In any reduced misère universe `U`, neither `tombZeroLeft` nor `tombStarBoth` admits a
`U`-expansion (`{■, 0 | ·} ∉ \hat{U}` and `{■, 0 | 0, ■} ∉ \hat{U}`). -/
theorem reduced_not_hasExpansion_remaining_forms {U : MisereUniverse}
    (hRed : IsReducedUniverse U) :
    ¬ HasExpansion U tombZeroLeft ∧ ¬ HasExpansion U tombStarBoth := by
  refine ⟨fun hExp ↦ ?_, fun hExp ↦ ?_⟩
  · exact not_isReducedUniverse_of_hasExpansion_isMisereInvertible hExp
      (not_misereEquiv_zero_tombZeroLeft U)
      (isMisereInvertible_of_hasExpansion_formalBirthday_one_isLeftStrong hExp
        formalBirthday_tombZeroLeft (isLeftStrong_tombZeroLeft_add_conj U)) hRed
  · refine not_isReducedUniverse_of_hasExpansion_isMisereInvertible hExp
      (not_misereEquiv_zero_tombStarBoth U)
      (isMisereInvertible_of_hasExpansion_formalBirthday_one_isLeftStrong hExp
        formalBirthday_tombStarBoth ?_) hRed
    rw [conj_tombStarBoth]
    exact isLeftStrong_tombStarBoth_add_self U

end Papers.arxiv_2410_06924
