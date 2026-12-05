module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jany, Alberto Ravagnani,
   "$t$-Balanced Codes with the Kendall-$\tau$ Metric", arXiv:2405.14228 (arXiv:2405.14228v1,
   2024-05-23), https://arxiv.org/abs/2405.14228v1. Original paper copyright (c) 2024 Benjamin Jany,
   Alberto Ravagnani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14228.Puncturing

/-!
# Boundary Puncturing Weight Formulas, Distance Preservation, and Code Slices (`arXiv:2405.14228v1`)

This module formalizes boundary puncturing of weights and Kendall-$\tau$ distances together with
fixed-entry code slices from Section 3 (`lines 214–263`) of Benjamin Jany and Alberto Ravagnani,
*$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`).

## Main declarations

* `Papers.arxiv_2405_14228.val_apply_zero_le_kendallWeight`,
  `Papers.arxiv_2405_14228.sub_val_apply_last_le_kendallWeight`,
  `Papers.arxiv_2405_14228.kendallWeight_punctureErase_zero`,
  `Papers.arxiv_2405_14228.kendallWeight_punctureErase_last`,
  `Papers.arxiv_2405_14228.kendallWeight_puncturePerm_erase_zero`,
  `Papers.arxiv_2405_14228.kendallWeight_puncturePerm_erase_last`:
  exact weight shifts under puncturing at the first (`0`) or last (`Fin.last n`) coordinate.
* `Papers.arxiv_2405_14228.kendallTauDist_punctureErase_zero`,
  `Papers.arxiv_2405_14228.kendallTauDist_punctureErase_last`,
  `Papers.arxiv_2405_14228.kendallTauDist_puncturePerm_erase_zero`,
  `Papers.arxiv_2405_14228.kendallTauDist_puncturePerm_erase_last`:
  boundary puncturing preserves Kendall-$\tau$ distance between permutations sharing their first or
  last entry.
* `Papers.arxiv_2405_14228.codeSlice`, `Papers.arxiv_2405_14228.sum_card_codeSlice`,
  `Papers.arxiv_2405_14228.card_image_punctureErase_codeSlice_zero`,
  `Papers.arxiv_2405_14228.card_image_punctureErase_codeSlice_last`:
  the slice $\mathcal{C}^{i, j} = \{\sigma \in \mathcal{C} \mid \sigma(i) = j\}$, cardinality
  partition across values `j`, and injectivity of boundary puncturing on slices.

## Source correspondence

* `main.tex` (`arXiv:2405.14228v1`, Section 3, `lines 214–263`):
  - Proposition (`\label{prop:weightpunct}`, `lines 217–222`):
    `kendallWeight_punctureErase_zero`, `kendallWeight_punctureErase_last`,
    `kendallWeight_puncturePerm_erase_zero`, `kendallWeight_puncturePerm_erase_last`
  - Proposition (`\label{prop:distpuncS1}`, `lines 232–235`):
    `kendallTauDist_punctureErase_zero`, `kendallTauDist_punctureErase_last`,
    `kendallTauDist_puncturePerm_erase_zero`, `kendallTauDist_puncturePerm_erase_last`
  - Notation (`\label{nott}`, `lines 260–262`):
    `codeSlice`, `sum_card_codeSlice`, `card_image_punctureErase_codeSlice_zero`,
    `card_image_punctureErase_codeSlice_last`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14228

open Equiv Equiv.Perm

section BoundaryWeightAndDistance

variable {n : ℕ}

private lemma permInvSetAt_zero (σ : Perm (Fin (n + 1))) :
    permInvSetAt σ (σ 0) =
      (Finset.univ.filter fun l : Fin (n + 1) ↦ l < σ 0).map
        ⟨fun l ↦ (σ 0, l), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
  ext ⟨a, b⟩
  simp only [mem_permInvSetAt_iff, mem_permInvSet_iff, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hba, hinv⟩, ha | hb⟩
    · subst ha
      exact ⟨b, hba, rfl⟩
    · subst hb
      have h0 : σ⁻¹ a < (0 : Fin (n + 1)) := by
        have : σ⁻¹ (σ 0) = 0 := by simp
        rwa [this] at hinv
      exact (Fin.not_lt_zero _ h0).elim
  · rintro ⟨l, hl, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨⟨hl, ?_⟩, Or.inl rfl⟩
    have h0 : σ⁻¹ (σ 0) = 0 := by simp
    rw [h0]
    refine Fin.pos_iff_ne_zero.mpr fun h ↦ ?_
    have hl' : σ (σ⁻¹ l) = σ 0 := congrArg σ h
    rw [Perm.inv_def, Equiv.apply_symm_apply] at hl'
    exact hl.ne hl'

private lemma permInvSetAt_last (σ : Perm (Fin (n + 1))) :
    permInvSetAt σ (σ (Fin.last n)) =
      (Finset.univ.filter fun a : Fin (n + 1) ↦ σ (Fin.last n) < a).map
        ⟨fun a ↦ (a, σ (Fin.last n)), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
  ext ⟨a, b⟩
  simp only [mem_permInvSetAt_iff, mem_permInvSet_iff, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hba, hinv⟩, ha | hb⟩
    · subst ha
      have hlast : Fin.last n < σ⁻¹ b := by
        have h0 : σ⁻¹ (σ (Fin.last n)) = Fin.last n := by simp
        rwa [h0] at hinv
      exact absurd hlast (not_lt.mpr (Fin.le_last _))
    · subst hb
      exact ⟨a, hba, rfl⟩
  · rintro ⟨a, ha, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨⟨ha, ?_⟩, Or.inr rfl⟩
    have h0 : σ⁻¹ (σ (Fin.last n)) = Fin.last n := by simp
    rw [h0]
    refine lt_of_le_of_ne (Fin.le_last _) fun h ↦ ?_
    have ha' : σ (σ⁻¹ a) = σ (Fin.last n) := congrArg σ h
    rw [Perm.inv_def, Equiv.apply_symm_apply] at ha'
    exact ha.ne' ha'

/-- The first entry `(σ 0).val` never exceeds `kendallWeight σ`. -/
theorem val_apply_zero_le_kendallWeight (σ : Perm (Fin (n + 1))) :
    (σ 0).val ≤ kendallWeight σ := by
  rw [← card_permInvSet_eq_kendallWeight]
  have hle := Finset.card_le_card (permInvSetAt_subset_permInvSet σ (σ 0))
  rw [permInvSetAt_zero, Finset.card_map] at hle
  simp_rw [Fin.lt_def] at hle
  rwa [Fin.card_filter_val_lt, Nat.min_eq_right (σ 0).isLt.le] at hle

/-- The deficit `n - (σ (Fin.last n)).val` never exceeds `kendallWeight σ`. -/
theorem sub_val_apply_last_le_kendallWeight (σ : Perm (Fin (n + 1))) :
    n - (σ (Fin.last n)).val ≤ kendallWeight σ := by
  rw [← card_permInvSet_eq_kendallWeight]
  have hle := Finset.card_le_card (permInvSetAt_subset_permInvSet σ (σ (Fin.last n)))
  rw [permInvSetAt_last, Finset.card_map] at hle
  have hcomp : (Finset.univ.filter fun a : Fin (n + 1) ↦ σ (Fin.last n) < a).card +
      (Finset.univ.filter fun a : Fin (n + 1) ↦ ¬ σ (Fin.last n) < a).card = n + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun a : Fin (n + 1) ↦ ¬ σ (Fin.last n) < a) =
      Finset.univ.filter fun a : Fin (n + 1) ↦ a.val < (σ (Fin.last n)).val + 1 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_iff_val_le_val]
    omega
  rw [hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (σ (Fin.last n)).isLt] at hcomp
  omega

/-- Puncturing `σ : Perm (Fin (n + 1))` at coordinate `0` reduces `kendallWeight` by `(σ 0).val`
(`j - 1` in $1$-based notation). -/
theorem kendallWeight_punctureErase_zero (σ : Perm (Fin (n + 1))) :
    kendallWeight (punctureErase 0 σ) = kendallWeight σ - (σ 0).val := by
  rw [← card_permInvSet_eq_kendallWeight, ← card_permInvSet_eq_kendallWeight,
    (card_permInvSet_punctureErase 0 σ).1, permInvSetAt_zero, Finset.card_map]
  simp_rw [Fin.lt_def]
  rw [Fin.card_filter_val_lt, Nat.min_eq_right (σ 0).isLt.le]

/-- Additive form of `kendallWeight_punctureErase_zero` (subtraction-free). -/
theorem kendallWeight_punctureErase_zero_add (σ : Perm (Fin (n + 1))) :
    kendallWeight (punctureErase 0 σ) + (σ 0).val = kendallWeight σ := by
  rw [kendallWeight_punctureErase_zero, Nat.sub_add_cancel (val_apply_zero_le_kendallWeight σ)]

/-- Puncturing `σ : Perm (Fin (n + 1))` at `Fin.last n` reduces `kendallWeight` by
`n - (σ (Fin.last n)).val`. -/
theorem kendallWeight_punctureErase_last (σ : Perm (Fin (n + 1))) :
    kendallWeight (punctureErase (Fin.last n) σ) =
      kendallWeight σ - (n - (σ (Fin.last n)).val) := by
  rw [← card_permInvSet_eq_kendallWeight, ← card_permInvSet_eq_kendallWeight,
    (card_permInvSet_punctureErase (Fin.last n) σ).1, permInvSetAt_last, Finset.card_map]
  have hcomp : (Finset.univ.filter fun a : Fin (n + 1) ↦ σ (Fin.last n) < a).card +
      (Finset.univ.filter fun a : Fin (n + 1) ↦ ¬ σ (Fin.last n) < a).card = n + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hle : (Finset.univ.filter fun a : Fin (n + 1) ↦ ¬ σ (Fin.last n) < a) =
      Finset.univ.filter fun a : Fin (n + 1) ↦ a.val < (σ (Fin.last n)).val + 1 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_iff_val_le_val]
    omega
  rw [hle, Fin.card_filter_val_lt, Nat.min_eq_right (σ (Fin.last n)).isLt] at hcomp
  have heq : (Finset.univ.filter fun a : Fin (n + 1) ↦ σ (Fin.last n) < a).card =
      n - (σ (Fin.last n)).val := by omega
  rw [heq]

/-- Additive form of `kendallWeight_punctureErase_last` (subtraction-free on weight). -/
theorem kendallWeight_punctureErase_last_add (σ : Perm (Fin (n + 1))) :
    kendallWeight (punctureErase (Fin.last n) σ) + (n - (σ (Fin.last n)).val) =
      kendallWeight σ := by
  rw [kendallWeight_punctureErase_last,
    Nat.sub_add_cancel (sub_val_apply_last_le_kendallWeight σ)]

/-- Weight formula at coordinate `0` stated via `puncturePerm (Finset.univ.erase 0)`. -/
theorem kendallWeight_puncturePerm_erase_zero (σ : Perm (Fin (n + 1))) :
    kendallWeight (puncturePerm (Finset.univ.erase 0) σ) = kendallWeight σ - (σ 0).val := by
  rw [← card_permInvSet_eq_kendallWeight, (card_permInvSet_puncturePerm_erase 0 σ).1,
    ← (card_permInvSet_punctureErase 0 σ).1, card_permInvSet_eq_kendallWeight]
  exact kendallWeight_punctureErase_zero σ

/-- Weight formula at `Fin.last n` stated via `puncturePerm (Finset.univ.erase (Fin.last n))`. -/
theorem kendallWeight_puncturePerm_erase_last (σ : Perm (Fin (n + 1))) :
    kendallWeight (puncturePerm (Finset.univ.erase (Fin.last n)) σ) =
      kendallWeight σ - (n - (σ (Fin.last n)).val) := by
  rw [← card_permInvSet_eq_kendallWeight,
    (card_permInvSet_puncturePerm_erase (Fin.last n) σ).1,
    ← (card_permInvSet_punctureErase (Fin.last n) σ).1, card_permInvSet_eq_kendallWeight]
  exact kendallWeight_punctureErase_last σ

private lemma card_inter_permInvSetNe (i : Fin (n + 1)) (σ τ : Perm (Fin (n + 1)))
    (hστ : σ i = τ i) :
    (permInvSet (punctureErase i σ) ∩ permInvSet (punctureErase i τ)).card =
      (permInvSetNe σ (σ i) ∩ permInvSetNe τ (τ i)).card := by
  classical
  set j := σ i
  refine Finset.card_bij (fun p _ ↦ (j.succAbove p.1, j.succAbove p.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    rcases Finset.mem_inter.mp hp with ⟨hσ, hτ⟩
    rcases mem_permInvSet_iff.mp hσ with ⟨hba, hσinv⟩
    rcases mem_permInvSet_iff.mp hτ with ⟨-, hτinv⟩
    dsimp only at hba hσinv hτinv
    rw [punctureErase_inv_apply, punctureErase_inv_apply, psiMap_lt_psiMap_iff] at hσinv hτinv
    have hj : τ i = j := hστ.symm
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · exact mem_permInvSetNe_iff.mpr
        ⟨mem_permInvSet_iff.mpr ⟨Fin.succAbove_lt_succAbove_iff.mpr hba, hσinv⟩,
          Fin.succAbove_ne j a, Fin.succAbove_ne j b⟩
    · rw [hj]
      refine mem_permInvSetNe_iff.mpr
        ⟨mem_permInvSet_iff.mpr ⟨Fin.succAbove_lt_succAbove_iff.mpr hba, ?_⟩,
          Fin.succAbove_ne j a, Fin.succAbove_ne j b⟩
      simpa [j, hστ] using hτinv
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    exact Prod.ext (Fin.succAbove_right_injective (Prod.ext_iff.mp h).1)
      (Fin.succAbove_right_injective (Prod.ext_iff.mp h).2)
  · intro ⟨s, l⟩ hp
    rcases Finset.mem_inter.mp hp with ⟨hσ, hτ⟩
    rcases mem_permInvSetNe_iff.mp hσ with ⟨hsσ, hsne, hlne⟩
    rcases mem_permInvSetNe_iff.mp hτ with ⟨hsτ, -, -⟩
    rcases mem_permInvSet_iff.mp hsσ with ⟨hls, hσinv⟩
    rcases mem_permInvSet_iff.mp hsτ with ⟨-, hτinv⟩
    dsimp only at hls hσinv hτinv hsne hlne
    refine ⟨(psiMap j s hsne, psiMap j l hlne), Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
    · refine mem_permInvSet_iff.mpr ⟨(psiMap_lt_psiMap_iff hlne hsne).mpr hls, ?_⟩
      dsimp only
      rw [punctureErase_inv_apply, punctureErase_inv_apply, psiMap_lt_psiMap_iff,
        succAbove_psiMap, succAbove_psiMap]
      exact hσinv
    · refine mem_permInvSet_iff.mpr ⟨(psiMap_lt_psiMap_iff hlne hsne).mpr hls, ?_⟩
      dsimp only
      rw [punctureErase_inv_apply, punctureErase_inv_apply, psiMap_lt_psiMap_iff]
      have h1 : (τ i).succAbove (psiMap j s hsne) = s := by simp [j, hστ, succAbove_psiMap]
      have h2 : (τ i).succAbove (psiMap j l hlne) = l := by simp [j, hστ, succAbove_psiMap]
      rw [h1, h2]
      exact hτinv
    · ext <;> simp [succAbove_psiMap]

private lemma kendallTauDist_punctureErase_of_permInvSetAt_eq (i : Fin (n + 1))
    {σ τ : Perm (Fin (n + 1))} (hστ : σ i = τ i)
    (hat : permInvSetAt σ (σ i) = permInvSetAt τ (τ i)) :
    kendallTauDist (punctureErase i σ) (punctureErase i τ) = kendallTauDist σ τ := by
  classical
  have hsdiff_card : ∀ (A B : Finset (Fin n × Fin n)),
      ((A ∪ B) \ (A ∩ B)).card = A.card + B.card - 2 * (A ∩ B).card := by
    intro A B
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_union]
    have h := Finset.card_union_add_card_inter A B
    omega
  have hsdiff_card' : ∀ (A B : Finset (Fin (n + 1) × Fin (n + 1))),
      ((A ∪ B) \ (A ∩ B)).card = A.card + B.card - 2 * (A ∩ B).card := by
    intro A B
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_union]
    have h := Finset.card_union_add_card_inter A B
    omega
  rw [kendallTauDist_eq_card_symmDiff_permInvSet, kendallTauDist_eq_card_symmDiff_permInvSet,
    hsdiff_card, hsdiff_card']
  have h1 := (card_permInvSet_punctureErase i σ).2
  have h2 := (card_permInvSet_punctureErase i τ).2
  have h3 := card_inter_permInvSetNe i σ τ hστ
  have hsplit : ∀ ρ : Perm (Fin (n + 1)),
      (permInvSet ρ).card = (permInvSetNe ρ (ρ i)).card + (permInvSetAt ρ (ρ i)).card := by
    intro ρ
    rw [card_permInvSetNe_eq,
      Nat.sub_add_cancel (Finset.card_le_card (permInvSetAt_subset_permInvSet _ _))]
  have hinter_split :
      (permInvSet σ ∩ permInvSet τ).card =
        (permInvSetNe σ (σ i) ∩ permInvSetNe τ (τ i)).card + (permInvSetAt σ (σ i)).card := by
    have heq : permInvSet σ ∩ permInvSet τ =
        (permInvSetNe σ (σ i) ∩ permInvSetNe τ (τ i)) ∪ permInvSetAt σ (σ i) := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_union, mem_permInvSetNe_iff, mem_permInvSetAt_iff]
      constructor
      · rintro ⟨hσp, hτp⟩
        by_cases hmem : p ∈ permInvSetAt σ (σ i)
        · exact Or.inr (mem_permInvSetAt_iff.mp hmem)
        · have hmemτ : p ∉ permInvSetAt τ (τ i) := hat ▸ hmem
          rw [mem_permInvSetAt_iff] at hmem hmemτ
          exact Or.inl ⟨⟨hσp, not_or.mp fun h ↦ hmem ⟨hσp, h⟩⟩,
            ⟨hτp, not_or.mp fun h ↦ hmemτ ⟨hτp, h⟩⟩⟩
      · rintro (⟨⟨hσp, -⟩, ⟨hτp, -⟩⟩ | hp)
        · exact ⟨hσp, hτp⟩
        · have hp' : p ∈ permInvSetAt τ (τ i) := hat ▸ (mem_permInvSetAt_iff.mpr hp)
          exact ⟨(mem_permInvSetAt_iff.mp (mem_permInvSetAt_iff.mpr hp)).1,
            (mem_permInvSetAt_iff.mp hp').1⟩
    have hdisj : Disjoint (permInvSetNe σ (σ i) ∩ permInvSetNe τ (τ i))
        (permInvSetAt σ (σ i)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hp1' := (Finset.mem_inter.mp hp1).1
      rw [mem_permInvSetNe_iff] at hp1'
      rcases (mem_permInvSetAt_iff.mp hp2).2 with h | h
      · exact hp1'.2.1 h
      · exact hp1'.2.2 h
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hle_inter : (permInvSetNe σ (σ i) ∩ permInvSetNe τ (τ i)).card ≤
      (permInvSetNe σ (σ i)).card := Finset.card_le_card Finset.inter_subset_left
  have hle_inter2 : (permInvSetNe σ (σ i) ∩ permInvSetNe τ (τ i)).card ≤
      (permInvSetNe τ (τ i)).card := Finset.card_le_card Finset.inter_subset_right
  rw [h1, h2, h3, hsplit σ, hsplit τ, hinter_split, ← hat]
  omega

/-- Puncturing at coordinate `0` preserves Kendall-$\tau$ distance when `σ 0 = τ 0`. -/
theorem kendallTauDist_punctureErase_zero {σ τ : Perm (Fin (n + 1))} (h : σ 0 = τ 0) :
    kendallTauDist (punctureErase 0 σ) (punctureErase 0 τ) = kendallTauDist σ τ := by
  apply kendallTauDist_punctureErase_of_permInvSetAt_eq 0 h
  rw [permInvSetAt_zero, permInvSetAt_zero, h]

/-- Puncturing at `Fin.last n` preserves Kendall-$\tau$ distance when
`σ (Fin.last n) = τ (Fin.last n)`. -/
theorem kendallTauDist_punctureErase_last {σ τ : Perm (Fin (n + 1))}
    (h : σ (Fin.last n) = τ (Fin.last n)) :
    kendallTauDist (punctureErase (Fin.last n) σ) (punctureErase (Fin.last n) τ) =
      kendallTauDist σ τ := by
  apply kendallTauDist_punctureErase_of_permInvSetAt_eq (Fin.last n) h
  rw [permInvSetAt_last, permInvSetAt_last, h]

private lemma kendallTauDist_permCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) (σ τ : Perm (Fin m₁)) :
    kendallTauDist (Equiv.permCongr (finCongr h) σ) (Equiv.permCongr (finCongr h) τ) =
      kendallTauDist σ τ := by
  subst h
  have hr : (Equiv.permCongr (finCongr rfl) σ) = σ := by
    ext x; simp
  have hr2 : (Equiv.permCongr (finCongr rfl) τ) = τ := by
    ext x; simp
  rw [hr, hr2]

/-- Distance preservation at coordinate `0` stated via `puncturePerm (Finset.univ.erase 0)`. -/
theorem kendallTauDist_puncturePerm_erase_zero {σ τ : Perm (Fin (n + 1))} (h : σ 0 = τ 0) :
    kendallTauDist (puncturePerm (Finset.univ.erase 0) σ)
        (puncturePerm (Finset.univ.erase 0) τ) =
      kendallTauDist σ τ := by
  rw [puncturePerm_erase_eq, puncturePerm_erase_eq, kendallTauDist_permCongr]
  exact kendallTauDist_punctureErase_zero h

/-- Distance preservation at `Fin.last n` stated via
`puncturePerm (Finset.univ.erase (Fin.last n))`. -/
theorem kendallTauDist_puncturePerm_erase_last {σ τ : Perm (Fin (n + 1))}
    (h : σ (Fin.last n) = τ (Fin.last n)) :
    kendallTauDist (puncturePerm (Finset.univ.erase (Fin.last n)) σ)
        (puncturePerm (Finset.univ.erase (Fin.last n)) τ) = kendallTauDist σ τ := by
  rw [puncturePerm_erase_eq, puncturePerm_erase_eq, kendallTauDist_permCongr]
  exact kendallTauDist_punctureErase_last h

end BoundaryWeightAndDistance

section CodeSlices

/-- The slice $\mathcal{C}^{i, j} = \{\sigma \in \mathcal{C} \mid \sigma(i) = j\}$ of a code
`C : Finset (Perm (Fin n))`. -/
def codeSlice {n : ℕ} (C : Finset (Perm (Fin n))) (i j : Fin n) : Finset (Perm (Fin n)) :=
  C.filter fun σ ↦ σ i = j

/-- Unfolding equation for `codeSlice`. -/
theorem codeSlice_def {n : ℕ} (C : Finset (Perm (Fin n))) (i j : Fin n) :
    codeSlice C i j = C.filter fun σ ↦ σ i = j := by rfl

/-- Membership characterization for `codeSlice C i j`. -/
@[simp, grind =]
theorem mem_codeSlice_iff {n : ℕ} {C : Finset (Perm (Fin n))} {i j : Fin n} {σ : Perm (Fin n)} :
    σ ∈ codeSlice C i j ↔ σ ∈ C ∧ σ i = j := by
  simp [codeSlice_def]

/-- Partitioning `C` by the value at position `i` decomposes `C.card` as
`∑ j : Fin n, (codeSlice C i j).card`. -/
theorem sum_card_codeSlice {n : ℕ} (C : Finset (Perm (Fin n))) (i : Fin n) :
    (∑ j : Fin n, (codeSlice C i j).card) = C.card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_codeSlice_iff]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨σ i, h, rfl⟩⟩
  · intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun σ h₁ h₂ ↦
      hne ((mem_codeSlice_iff.mp h₁).2.symm.trans (mem_codeSlice_iff.mp h₂).2)

/-- Puncturing a `0`-slice at coordinate `0` preserves cardinality. -/
theorem card_image_punctureErase_codeSlice_zero {n : ℕ} (C : Finset (Perm (Fin (n + 1))))
    (j : Fin (n + 1)) :
    ((codeSlice C 0 j).image (punctureErase 0)).card = (codeSlice C 0 j).card := by
  refine Finset.card_image_of_injOn fun σ hσ τ hτ hp ↦ ?_
  have h0 : σ 0 = τ 0 := (mem_codeSlice_iff.mp hσ).2.trans (mem_codeSlice_iff.mp hτ).2.symm
  exact punctureErase_injective_of_apply_eq h0 hp

/-- Puncturing a `Fin.last n`-slice at `Fin.last n` preserves cardinality. -/
theorem card_image_punctureErase_codeSlice_last {n : ℕ} (C : Finset (Perm (Fin (n + 1))))
    (j : Fin (n + 1)) :
    ((codeSlice C (Fin.last n) j).image (punctureErase (Fin.last n))).card =
      (codeSlice C (Fin.last n) j).card := by
  refine Finset.card_image_of_injOn fun σ hσ τ hτ hp ↦ ?_
  have hl : σ (Fin.last n) = τ (Fin.last n) :=
    (mem_codeSlice_iff.mp hσ).2.trans (mem_codeSlice_iff.mp hτ).2.symm
  exact punctureErase_injective_of_apply_eq hl hp

end CodeSlices

end Papers.arxiv_2405_14228
