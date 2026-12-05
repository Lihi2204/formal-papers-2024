module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

import Papers.arxiv_2401_16210.BitPosetBridge
public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice
public import Papers.arxiv_2401_16210.TightLattice
public import Papers.arxiv_2401_16210.Variants

import Mathlib.Tactic.FinCases

/-!
# Tight Intersection Lattice $L_5$ (`fig:complex`)

This module formalizes the 7-set tight intersection lattice $L_5$ on 12 elements
(`preliminaries.tex` `fig:complex`, `conj.tex` `expl:conj-expls`, `tight.tex`, `final.tex`):

- `Papers.arxiv_2401_16210.exampleL5_tight_and_witness`: verifies non-triviality, tightness, all
  Möbius values (`{a}` as unique cancelling intersection with `posetMu = 0`), and the left-linear,
  polarity-matched witnessing tree from `figures/Lcomplextree.tex`.

## Source correspondence

- `preliminaries.tex`, `conj.tex`,
  `tight.tex`, `final.tex`: `Papers.arxiv_2401_16210.exampleL5_tight_and_witness`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_16210

public section

private def mL5 : Fin 13 → ℕ
  | 0 => 4095
  | 1 => 2049
  | 2 => 1025
  | 3 => 531
  | 4 => 269
  | 5 => 149
  | 6 => 75
  | 7 => 39
  | 8 => 17
  | 9 => 9
  | 10 => 5
  | 11 => 3
  | 12 => 1

private theorem mL5_inj : Function.Injective mL5 := by
  intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide

private theorem mL5_bnd : ∀ i, mL5 i < 2 ^ 12 := by
  intro i; fin_cases i <;> decide

private theorem mL5_closed : ∀ i j : Fin 13, ∃ r : Fin 13, mL5 r = mL5 i &&& mL5 j := by
  have h : (List.finRange 13).all (fun i ↦ (List.finRange 13).all fun j ↦
      (List.finRange 13).any fun r ↦ mL5 r == (mL5 i &&& mL5 j)) = true := by
    rw [List.all_eq_true]; intro i _; fin_cases i <;> decide
  intro i j
  have hi := List.all_eq_true.1 h i (List.mem_finRange i)
  have hj := List.all_eq_true.1 hi j (List.mem_finRange j)
  obtain ⟨r, _, hr⟩ := List.any_eq_true.1 hj
  exact ⟨r, eq_of_beq hr⟩

private def repIdxL5 : Fin 12 → Fin 13
  | 0 => 12 | 1 => 11 | 2 => 10 | 3 => 9 | 4 => 8 | 5 => 7
  | 6 => 6 | 7 => 5 | 8 => 4 | 9 => 3 | 10 => 2 | 11 => 1

private theorem repIdxL5_inj : Function.Injective repIdxL5 := by
  have h : (List.finRange 12).all (fun x ↦ (List.finRange 12).all fun y ↦
      !(repIdxL5 x == repIdxL5 y) || (x == y)) = true := by decide
  intro x y heq
  have hx := List.all_eq_true.1 h x (List.mem_finRange x)
  have hy := List.all_eq_true.1 hx y (List.mem_finRange y)
  rw [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hy
  rcases hy with hne | hxy
  · exact absurd heq hne
  · exact eq_of_beq hxy

private theorem mL5_0_testBit : ∀ x : Fin 12, (mL5 0).testBit x.1 = true := by decide

private theorem mL5_repIdx_testBit :
    ∀ x : Fin 12, (mL5 (repIdxL5 x)).testBit x.1 = true := by
  decide

private theorem mL5_rep_unique : ∀ (x : Fin 12) (j : Fin 13),
    (mL5 j &&& mL5 (repIdxL5 x)) = mL5 j →
    (mL5 j).testBit x.1 = true → j ≠ 0 → j = repIdxL5 x := by
  have h : (List.finRange 12).all (fun x ↦ (List.finRange 13).all fun j ↦
      !((mL5 j &&& mL5 (repIdxL5 x) == mL5 j) && (mL5 j).testBit x.1 && (j != 0)) ||
        (j == repIdxL5 x)) = true := by decide
  intro x j hle hbit hne0
  have hx := List.all_eq_true.1 h x (List.mem_finRange x)
  have hj := List.all_eq_true.1 hx j (List.mem_finRange j)
  have hcond : ((mL5 j &&& mL5 (repIdxL5 x) == mL5 j) &&
      (mL5 j).testBit x.1 && (j != 0)) = true := by
    simp [hle, hbit, hne0]
  rw [hcond] at hj
  exact eq_of_beq (by simpa using hj)

private theorem posetMu_mL5_values :
    posetMu (⟨1⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = -1 ∧
    posetMu (⟨2⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = -1 ∧
    posetMu (⟨3⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = -1 ∧
    posetMu (⟨4⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = -1 ∧
    posetMu (⟨5⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = -1 ∧
    posetMu (⟨6⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = -1 ∧
    posetMu (⟨7⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = -1 ∧
    posetMu (⟨8⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = 1 ∧
    posetMu (⟨9⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = 1 ∧
    posetMu (⟨10⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = 2 ∧
    posetMu (⟨11⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = 2 ∧
    posetMu (⟨12⟩ : BitPoset mL5 mL5_inj) ⟨0⟩ = 0 := by
  let P := BitPoset mL5 mL5_inj
  let topP : P := ⟨0⟩
  have hmu1 : posetMu (⟨1⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu2 : posetMu (⟨2⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu3 : posetMu (⟨3⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu4 : posetMu (⟨4⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu5 : posetMu (⟨5⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu6 : posetMu (⟨6⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu7 : posetMu (⟨7⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu8 : posetMu (⟨8⟩ : P) topP = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨8⟩ : P)) (topP := topP)
      (s := {⟨3⟩, ⟨5⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu3, hmu5]; norm_num
  have hmu9 : posetMu (⟨9⟩ : P) topP = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨9⟩ : P)) (topP := topP)
      (s := {⟨4⟩, ⟨6⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu4, hmu6]; norm_num
  have hmu10 : posetMu (⟨10⟩ : P) topP = 2 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨10⟩ : P)) (topP := topP)
      (s := {⟨4⟩, ⟨5⟩, ⟨7⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hmu4, hmu5, hmu7]; norm_num
  have hmu11 : posetMu (⟨11⟩ : P) topP = 2 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨11⟩ : P)) (topP := topP)
      (s := {⟨3⟩, ⟨6⟩, ⟨7⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hmu3, hmu6, hmu7]; norm_num
  have hmu12 : posetMu (⟨12⟩ : P) topP = 0 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨12⟩ : P)) (topP := topP)
      (s := {⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩, ⟨10⟩, ⟨11⟩})
      (by decide) (by decide) (by decide)
    rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hmu1, hmu2, hmu3, hmu4, hmu5, hmu6, hmu7, hmu8, hmu9, hmu10, hmu11]
    norm_num
  exact ⟨hmu1, hmu2, hmu3, hmu4, hmu5, hmu6, hmu7, hmu8, hmu9, hmu10, hmu11, hmu12⟩

/-- **Example $L_5$** (`preliminaries.tex` `fig:complex`, `conj.tex` `expl:conj-expls`, `tight.tex`,
`final.tex`): the 7-set tight intersection lattice $L_5$ on `Fin 12` has `{0}` as its unique
cancelling intersection ($\mu(\{0\}, \hat{1}) = 0$), exact Möbius values matching `fig:complex`,
and admits the left-linear, polarity-matched witnessing tree from `figures/Lcomplextree.tex`. -/
theorem exampleL5_tight_and_witness :
    let Sag2 : Set (Fin 12) := {0, 11}
    let Sag : Set (Fin 12) := {0, 10}
    let Sabc2f2 : Set (Fin 12) := {0, 1, 4, 9}
    let Sab2cf : Set (Fin 12) := {0, 2, 3, 8}
    let Sab2c2e2 : Set (Fin 12) := {0, 2, 4, 7}
    let Sabce : Set (Fin 12) := {0, 1, 3, 6}
    let Sabb2d : Set (Fin 12) := {0, 1, 2, 5}
    let Sac2 : Set (Fin 12) := {0, 4}
    let Sac : Set (Fin 12) := {0, 3}
    let Sab2 : Set (Fin 12) := {0, 2}
    let Sab : Set (Fin 12) := {0, 1}
    let Sa : Set (Fin 12) := {0}
    let F : Finset (Set (Fin 12)) := {Sag2, Sag, Sabc2f2, Sab2cf, Sab2c2e2, Sabce, Sabb2d}
    let T : DotTree (Fin 12) :=
      .disjUnion [.sdiff (.disjUnion [.sdiff (.disjUnion [.sdiff (.disjUnion
        [.sdiff (.disjUnion [.sdiff (.disjUnion [.sdiff (.leaf Sabce) (.leaf Sab), .leaf Sabc2f2])
          (.leaf Sac2), .leaf Sag]) (.leaf Sac), .leaf Sab2cf]) (.leaf Sab2), .leaf Sag2])
          (.leaf Sab), .leaf Sabb2d]) (.leaf Sab2), .leaf Sab2c2e2]
    IsNonTrivialFamily F ∧ IsTight F ∧ Sa ∈ intersectionLatticeCarrier F ∧ Sa ∉ nci F ∧
      (∀ (h8 : Sac2 ∈ intersectionLatticeCarrier F) (h9 : Sac ∈ intersectionLatticeCarrier F)
        (h10 : Sab2 ∈ intersectionLatticeCarrier F) (h11 : Sab ∈ intersectionLatticeCarrier F)
        (h12 : Sa ∈ intersectionLatticeCarrier F),
        posetMu (⟨Sac2, h8⟩ : IntersectionLattice F) ⊤ = 1 ∧
        posetMu (⟨Sac, h9⟩ : IntersectionLattice F) ⊤ = 1 ∧
        posetMu (⟨Sab2, h10⟩ : IntersectionLattice F) ⊤ = 2 ∧
        posetMu (⟨Sab, h11⟩ : IntersectionLattice F) ⊤ = 2 ∧
        posetMu (⟨Sa, h12⟩ : IntersectionLattice F) ⊤ = 0) ∧
      T.IsValid (nci F : Set (Set (Fin 12))) ∧ T.eval = ⋃₀ (F : Set (Set (Fin 12))) ∧
      T.IsLeftLinear ∧ T.IsPolarityMatchedNci F := by
  intro Sag2 Sag Sabc2f2 Sab2cf Sab2c2e2 Sabce Sabb2d Sac2 Sac Sab2 Sab Sa F T
  have hm1 : maskToSet 12 (mL5 1) = Sag2 := by
    ext x; simp only [mem_maskToSet, Sag2, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm2 : maskToSet 12 (mL5 2) = Sag := by
    ext x; simp only [mem_maskToSet, Sag, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm3 : maskToSet 12 (mL5 3) = Sabc2f2 := by
    ext x; simp only [mem_maskToSet, Sabc2f2, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4 : maskToSet 12 (mL5 4) = Sab2cf := by
    ext x; simp only [mem_maskToSet, Sab2cf, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm5 : maskToSet 12 (mL5 5) = Sab2c2e2 := by
    ext x; simp only [mem_maskToSet, Sab2c2e2, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm6 : maskToSet 12 (mL5 6) = Sabce := by
    ext x; simp only [mem_maskToSet, Sabce, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm7 : maskToSet 12 (mL5 7) = Sabb2d := by
    ext x; simp only [mem_maskToSet, Sabb2d, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm8 : maskToSet 12 (mL5 8) = Sac2 := by
    ext x; simp only [mem_maskToSet, Sac2, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm9 : maskToSet 12 (mL5 9) = Sac := by
    ext x; simp only [mem_maskToSet, Sac, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm10 : maskToSet 12 (mL5 10) = Sab2 := by
    ext x; simp only [mem_maskToSet, Sab2, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm11 : maskToSet 12 (mL5 11) = Sab := by
    ext x; simp only [mem_maskToSet, Sab, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm12 : maskToSet 12 (mL5 12) = Sa := by
    ext x; simp only [mem_maskToSet, Sa, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hUnion : ⋃₀ (F : Set (Set (Fin 12))) = maskToSet 12 (mL5 0) := by
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert,
      Set.sUnion_singleton, ← hm1, ← hm2, ← hm3, ← hm4, ← hm5, ← hm6, ← hm7, ← maskToSet_or]
    congr 1
  have hFnt : IsNonTrivialFamily F := by
    refine isNonTrivialFamily_iff.2 ⟨⟨Sag2, by simp [F]⟩, fun X hX heq ↦ ?_⟩
    rw [hUnion] at heq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : (10 : Fin 12) ∈ Sag2 := heq ▸ mem_maskToSet.2 (by decide : (mL5 0).testBit 10 = true)
      simp [Sag2] at this
    · have : (11 : Fin 12) ∈ Sag := heq ▸ mem_maskToSet.2 (by decide : (mL5 0).testBit 11 = true)
      simp [Sag] at this
    · have : (10 : Fin 12) ∈ Sabc2f2 :=
        heq ▸ mem_maskToSet.2 (by decide : (mL5 0).testBit 10 = true)
      simp [Sabc2f2] at this
    · have : (10 : Fin 12) ∈ Sab2cf :=
        heq ▸ mem_maskToSet.2 (by decide : (mL5 0).testBit 10 = true)
      simp [Sab2cf] at this
    · have : (10 : Fin 12) ∈ Sab2c2e2 :=
        heq ▸ mem_maskToSet.2 (by decide : (mL5 0).testBit 10 = true)
      simp [Sab2c2e2] at this
    · have : (10 : Fin 12) ∈ Sabce :=
        heq ▸ mem_maskToSet.2 (by decide : (mL5 0).testBit 10 = true)
      simp [Sabce] at this
    · have : (10 : Fin 12) ∈ Sabb2d :=
        heq ▸ mem_maskToSet.2 (by decide : (mL5 0).testBit 10 = true)
      simp [Sabb2d] at this
  have hFsub : ∀ X ∈ F, ∃ i : Fin 13, maskToSet 12 (mL5 i) = X := by
    intro X hX
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, hm1⟩
    · exact ⟨2, hm2⟩
    · exact ⟨3, hm3⟩
    · exact ⟨4, hm4⟩
    · exact ⟨5, hm5⟩
    · exact ⟨6, hm6⟩
    · exact ⟨7, hm7⟩
  have h1c : Sag2 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h2c : Sag ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h3c : Sabc2f2 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h4c : Sab2cf ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h5c : Sab2c2e2 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h6c : Sabce ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h7c : Sabb2d ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h8c : Sac2 ∈ intersectionLatticeCarrier F := by
    have heq : Sabc2f2 ∩ Sab2c2e2 = Sac2 := by rw [← hm3, ← hm5, ← hm8, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h3c h5c
  have h9c : Sac ∈ intersectionLatticeCarrier F := by
    have heq : Sab2cf ∩ Sabce = Sac := by rw [← hm4, ← hm6, ← hm9, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h4c h6c
  have h10c : Sab2 ∈ intersectionLatticeCarrier F := by
    have heq : Sab2cf ∩ Sabb2d = Sab2 := by rw [← hm4, ← hm7, ← hm10, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h4c h7c
  have h11c : Sab ∈ intersectionLatticeCarrier F := by
    have heq : Sabce ∩ Sabb2d = Sab := by rw [← hm6, ← hm7, ← hm11, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h6c h7c
  have h12c : Sa ∈ intersectionLatticeCarrier F := by
    have heq : Sag2 ∩ Sag = Sa := by rw [← hm1, ← hm2, ← hm12, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c h2c
  have hreach : ∀ i : Fin 13, maskToSet 12 (mL5 i) ∈ intersectionLatticeCarrier F := by
    intro i; fin_cases i
    · change maskToSet 12 (mL5 0) ∈ _
      rw [← hUnion]; exact sUnion_mem_intersectionLatticeCarrier F
    · exact hm1.symm ▸ h1c
    · exact hm2.symm ▸ h2c
    · exact hm3.symm ▸ h3c
    · exact hm4.symm ▸ h4c
    · exact hm5.symm ▸ h5c
    · exact hm6.symm ▸ h6c
    · exact hm7.symm ▸ h7c
    · exact hm8.symm ▸ h8c
    · exact hm9.symm ▸ h9c
    · exact hm10.symm ▸ h10c
    · exact hm11.symm ▸ h11c
    · exact hm12.symm ▸ h12c
  let e := orderIsoBitPoset mL5 mL5_inj mL5_bnd F 0 hUnion hFsub mL5_closed hreach
  have he_top : e ⊤ = ⟨0⟩ :=
    orderIsoBitPoset_top hUnion hFsub mL5_closed hreach (fun i ↦ by fin_cases i <;> decide)
  have he_idx : ∀ (i : Fin 13) (hi : maskToSet 12 (mL5 i) ∈ intersectionLatticeCarrier F),
      e ⟨maskToSet 12 (mL5 i), hi⟩ = ⟨i⟩ :=
    orderIsoBitPoset_apply_idx hUnion hFsub mL5_closed hreach
  let P := BitPoset mL5 mL5_inj
  obtain ⟨hmu1, hmu2, hmu3, hmu4, hmu5, hmu6, hmu7, hmu8, hmu9, hmu10, hmu11, hmu12⟩ :=
    posetMu_mL5_values
  have hmu_eq : ∀ (i : Fin 13) (hi : maskToSet 12 (mL5 i) ∈ intersectionLatticeCarrier F),
      posetMu (⟨maskToSet 12 (mL5 i), hi⟩ : IntersectionLattice F) ⊤ = posetMu (⟨i⟩ : P) ⟨0⟩ :=
    fun i hi ↦ by rw [← posetMu_orderIso_map e, he_idx i hi, he_top]
  have hmu_set : ∀ (i : Fin 13) {S : Set (Fin 12)} (hm : maskToSet 12 (mL5 i) = S)
      (hS : S ∈ intersectionLatticeCarrier F),
      posetMu (⟨S, hS⟩ : IntersectionLattice F) ⊤ = posetMu (⟨i⟩ : P) ⟨0⟩ := by
    intro i S hm hS; subst hm; exact hmu_eq i hS
  have h12not : Sa ∉ nci F := by
    intro hmem
    obtain ⟨hcar, _, hne⟩ := mem_nci_iff.1 hmem
    exact hne ((hmu_set 12 hm12 hcar).trans hmu12)
  have h_nci : ∀ (i : Fin 13) (hi : maskToSet 12 (mL5 i) ∈ intersectionLatticeCarrier F),
      i ≠ 0 → posetMu (⟨i⟩ : P) ⟨0⟩ ≠ 0 → maskToSet 12 (mL5 i) ∈ nci F := by
    intro i hi hne0 hne
    refine mem_nci_iff.2 ⟨hi, fun heq ↦ hne0 ?_, by rwa [hmu_eq i hi]⟩
    have hL : (⟨maskToSet 12 (mL5 i), hi⟩ : IntersectionLattice F) = ⊤ := Subtype.ext heq
    have hR := congrArg e hL
    rw [he_idx i hi, he_top] at hR
    exact congrArg BitPoset.idx hR
  have h1n : maskToSet 12 (mL5 1) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 1 (hm1.symm ▸ h1c) (by decide) (by rw [hmu1]; norm_num)
  have h2n : maskToSet 12 (mL5 2) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 2 (hm2.symm ▸ h2c) (by decide) (by rw [hmu2]; norm_num)
  have h3n : maskToSet 12 (mL5 3) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 3 (hm3.symm ▸ h3c) (by decide) (by rw [hmu3]; norm_num)
  have h4n : maskToSet 12 (mL5 4) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 4 (hm4.symm ▸ h4c) (by decide) (by rw [hmu4]; norm_num)
  have h5n : maskToSet 12 (mL5 5) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 5 (hm5.symm ▸ h5c) (by decide) (by rw [hmu5]; norm_num)
  have h6n : maskToSet 12 (mL5 6) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 6 (hm6.symm ▸ h6c) (by decide) (by rw [hmu6]; norm_num)
  have h7n : maskToSet 12 (mL5 7) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 7 (hm7.symm ▸ h7c) (by decide) (by rw [hmu7]; norm_num)
  have h8n : maskToSet 12 (mL5 8) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 8 (hm8.symm ▸ h8c) (by decide) (by rw [hmu8]; norm_num)
  have h9n : maskToSet 12 (mL5 9) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 9 (hm9.symm ▸ h9c) (by decide) (by rw [hmu9]; norm_num)
  have h10n : maskToSet 12 (mL5 10) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 10 (hm10.symm ▸ h10c) (by decide) (by rw [hmu10]; norm_num)
  have h11n : maskToSet 12 (mL5 11) ∈ (nci F : Set (Set (Fin 12))) :=
    h_nci 11 (hm11.symm ▸ h11c) (by decide) (by rw [hmu11]; norm_num)
  have htight : IsTight F := by
    have hmin_pt : ∀ x : Fin 12, minContaining F x = e.symm ⟨repIdxL5 x⟩ := by
      intro x
      have hx : x ∈ ⋃₀ (F : Set (Set (Fin 12))) := by
        rw [hUnion]; exact mem_maskToSet.2 (mL5_0_testBit x)
      apply e.injective
      rw [e.apply_symm_apply]
      have hle : e (minContaining F x) ≤ ⟨repIdxL5 x⟩ := by
        rw [← he_idx (repIdxL5 x) (hreach _)]
        apply e.monotone
        rw [minContaining_le_iff hx]
        change x ∈ maskToSet 12 (mL5 (repIdxL5 x))
        exact mem_maskToSet.2 (mL5_repIdx_testBit x)
      have hmem_x : x ∈ (minContaining F x).1 := mem_minContaining hx
      have he_eq : maskToSet 12 (mL5 (e (minContaining F x)).idx) = (minContaining F x).1 := by
        rw [← orderIsoBitPoset_symm_val (hbnd := mL5_bnd) hUnion hFsub mL5_closed hreach
          (e (minContaining F x))]
        exact congrArg Subtype.val (e.symm_apply_apply _)
      rw [← he_eq] at hmem_x
      have hmem_bit : (mL5 (e (minContaining F x)).idx).testBit x.1 = true :=
        mem_maskToSet.1 hmem_x
      have hne0 : (e (minContaining F x)).idx ≠ 0 := by
        intro h0
        apply minContaining_ne_top hFnt hx
        apply e.injective
        rw [he_top]
        exact congrArg BitPoset.mk h0
      cases hp : e (minContaining F x) with
      | mk j =>
          rw [hp] at hle hmem_bit hne0
          rw [bitPoset_le_iff] at hle
          dsimp only at hle hmem_bit hne0
          exact congrArg BitPoset.mk (mL5_rep_unique x j hle hmem_bit hne0)
    rw [isTight_def]
    intro U hUne
    have hne0 : (e U).idx ≠ 0 := fun h0 ↦
      hUne (e.injective (he_top ▸ congrArg BitPoset.mk h0))
    have hcases : ∃ x : Fin 12, repIdxL5 x = (e U).idx := by
      cases hp : e U with
      | mk j =>
          rw [hp] at hne0
          dsimp only at hne0
          fin_cases j
          · exact absurd rfl hne0
          · exact ⟨11, rfl⟩
          · exact ⟨10, rfl⟩
          · exact ⟨9, rfl⟩
          · exact ⟨8, rfl⟩
          · exact ⟨7, rfl⟩
          · exact ⟨6, rfl⟩
          · exact ⟨5, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
    obtain ⟨x, hrx⟩ := hcases
    have hxU : x ∈ ⋃₀ (F : Set (Set (Fin 12))) := by
      rw [hUnion]; exact mem_maskToSet.2 (mL5_0_testBit x)
    refine ⟨x, mem_minFiber.2 ⟨hxU, ?_⟩, fun y hy ↦ ?_⟩
    · rw [hmin_pt x, hrx, e.symm_apply_apply]
    · have hmy := (mem_minFiber.1 hy).2
      rw [hmin_pt y] at hmy
      have heq := congrArg e hmy
      rw [e.apply_symm_apply] at heq
      exact repIdxL5_inj ((congrArg BitPoset.idx heq).trans hrx.symm)
  have hTvalid_eval : T.IsValid (nci F : Set (Set (Fin 12))) ∧
      T.eval = ⋃₀ (F : Set (Set (Fin 12))) := by
    dsimp only [T]
    rw [← hm6, ← hm11, ← hm3, ← hm8, ← hm2, ← hm9, ← hm4, ← hm10, ← hm1, ← hm7, ← hm5, hUnion]
    have s1 := isValid_sdiff_mask_num 72 ((DotTree.isValid_leaf _ _).2 h6n)
      (DotTree.eval_leaf _) h11n (by decide) (by decide)
    have s2 := isValid_pair_mask_num 603 s1.1 s1.2 h3n (by decide) (by decide)
    have s3 := isValid_sdiff_mask_num 586 s2.1 s2.2 h8n (by decide) (by decide)
    have s4 := isValid_pair_mask_num 1611 s3.1 s3.2 h2n (by decide) (by decide)
    have s5 := isValid_sdiff_mask_num 1602 s4.1 s4.2 h9n (by decide) (by decide)
    have s6 := isValid_pair_mask_num 1871 s5.1 s5.2 h4n (by decide) (by decide)
    have s7 := isValid_sdiff_mask_num 1866 s6.1 s6.2 h10n (by decide) (by decide)
    have s8 := isValid_pair_mask_num 3915 s7.1 s7.2 h1n (by decide) (by decide)
    have s9 := isValid_sdiff_mask_num 3912 s8.1 s8.2 h11n (by decide) (by decide)
    have s10 := isValid_pair_mask_num 3951 s9.1 s9.2 h7n (by decide) (by decide)
    have s11 := isValid_sdiff_mask_num 3946 s10.1 s10.2 h10n (by decide) (by decide)
    have s12 := isValid_pair_mask_num (mL5 0) s11.1 s11.2 h5n (by decide) (by decide)
    exact s12
  have hTlin : T.IsLeftLinear := by
    simp only [T, DotTree.isLeftLinear_disjUnion_pair_leaf, DotTree.isLeftLinear_sdiff_leaf,
      DotTree.isLeftLinear_leaf]
  have hTpol : T.IsPolarityMatchedNci F := by
    rw [DotTree.isPolarityMatchedNci_iff]
    intro p hp hU
    simp only [T, DotTree.leavesWithRightDepth_disjUnion, DotTree.leavesWithRightDepth_sdiff,
      DotTree.leavesWithRightDepth_leaf, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hmu := (hmu_set 6 hm6 hU).trans hmu6; simp [hmu]
    · have hmu := (hmu_set 11 hm11 hU).trans hmu11; simp [hmu]
    · have hmu := (hmu_set 3 hm3 hU).trans hmu3; simp [hmu]
    · have hmu := (hmu_set 8 hm8 hU).trans hmu8; simp [hmu]
    · have hmu := (hmu_set 2 hm2 hU).trans hmu2; simp [hmu]
    · have hmu := (hmu_set 9 hm9 hU).trans hmu9; simp [hmu]
    · have hmu := (hmu_set 4 hm4 hU).trans hmu4; simp [hmu]
    · have hmu := (hmu_set 10 hm10 hU).trans hmu10; simp [hmu]
    · have hmu := (hmu_set 1 hm1 hU).trans hmu1; simp [hmu]
    · have hmu := (hmu_set 11 hm11 hU).trans hmu11; simp [hmu]
    · have hmu := (hmu_set 7 hm7 hU).trans hmu7; simp [hmu]
    · have hmu := (hmu_set 10 hm10 hU).trans hmu10; simp [hmu]
    · have hmu := (hmu_set 5 hm5 hU).trans hmu5; simp [hmu]
  have hmus : ∀ (h8 : Sac2 ∈ intersectionLatticeCarrier F)
      (h9 : Sac ∈ intersectionLatticeCarrier F) (h10 : Sab2 ∈ intersectionLatticeCarrier F)
      (h11 : Sab ∈ intersectionLatticeCarrier F) (h12 : Sa ∈ intersectionLatticeCarrier F),
      posetMu (⟨Sac2, h8⟩ : IntersectionLattice F) ⊤ = 1 ∧
      posetMu (⟨Sac, h9⟩ : IntersectionLattice F) ⊤ = 1 ∧
      posetMu (⟨Sab2, h10⟩ : IntersectionLattice F) ⊤ = 2 ∧
      posetMu (⟨Sab, h11⟩ : IntersectionLattice F) ⊤ = 2 ∧
      posetMu (⟨Sa, h12⟩ : IntersectionLattice F) ⊤ = 0 :=
    fun h8 h9 h10 h11 h12 ↦
      ⟨(hmu_set 8 hm8 h8).trans hmu8, (hmu_set 9 hm9 h9).trans hmu9,
        (hmu_set 10 hm10 h10).trans hmu10, (hmu_set 11 hm11 h11).trans hmu11,
        (hmu_set 12 hm12 h12).trans hmu12⟩
  exact ⟨hFnt, htight, h12c, h12not, hmus, hTvalid_eval.1, hTvalid_eval.2, hTlin, hTpol⟩

end

end Papers.arxiv_2401_16210
