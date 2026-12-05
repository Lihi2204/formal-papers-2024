module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Yoshizawa, "Mutations of ordinary
   torsion theories and generalized torsion theories connected by a Serre subcategory",
   arXiv:2405.14152, https://arxiv.org/abs/2405.14152, DOI:
   https://doi.org/10.1080/00927872.2025.2580536. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14152.MiddleMutation

/-!
# Special Middle Mutations and Main Mutation Theorems

This module formalizes the unlabelled Section 4 corollary (identifying left and right mutations as
the special middle mutations $(\mathcal{U}, \mathcal{V}) = (0, \mathcal{S})$ and
$(\mathcal{S}, 0)$) together with the unified Section 1 main theorem and main corollary of Takeshi
Yoshizawa, *Mutations of ordinary torsion theories and generalized torsion theories connected by a
Serre subcategory* (`arXiv:2405.14152`).

## Main declarations

* `Papers.arxiv_2405_14152.middleSeparation_isZero_left_eq`,
  `Papers.arxiv_2405_14152.middleSeparation_isZero_right_eq`,
  `Papers.arxiv_2405_14152.isDicksonTorsionPair_middleSeparation_zero_tfae`,
  `Papers.arxiv_2405_14152.isMiddleHeartMutation_zero_tfae_of_wellPowered`,
  `Papers.arxiv_2405_14152.isMiddleHeartMutation_zero_tfae`,
  `Papers.arxiv_2405_14152.middleSeparation_zero_eq_of_isLeftCanonical_isRightCanonical`,
  `Papers.arxiv_2405_14152.middleSeparation_zero_eq_of_isMiddleHeartMutation_zero_left`,
  `Papers.arxiv_2405_14152.middleSeparation_zero_eq_of_isMiddleHeartMutation_zero_right`:
  the five-way equivalence and pair identifications showing how left and right mutations arise as
  middle mutations at $(0, \mathcal{S})$ and $(\mathcal{S}, 0)$.
* `Papers.arxiv_2405_14152.main_theorem_of_wellPowered`,
  `Papers.arxiv_2405_14152.main_theorem`: unified characterization of left, right, and middle
  mutations of an $\mathcal{S}$-torsion theory.
* `Papers.arxiv_2405_14152.main_corollary_of_wellPowered`,
  `Papers.arxiv_2405_14152.main_corollary`: unified characterization of left, right, and middle
  $\mathcal{S}$-mutations of an ordinary torsion theory.

## Source correspondence

* Section `\label{section-middle-mutation}` (`main.tex`,
  lines 1502–1525) and Introduction (lines 237–323):
  - Unlabelled Corollary (lines 1502–1525):
    `middleSeparation_isZero_left_eq`, `middleSeparation_isZero_right_eq`,
    `isDicksonTorsionPair_middleSeparation_zero_tfae`,
    `isMiddleHeartMutation_zero_tfae_of_wellPowered`, `isMiddleHeartMutation_zero_tfae`,
    `middleSeparation_zero_eq_of_isLeftCanonical_isRightCanonical`,
    `middleSeparation_zero_eq_of_isMiddleHeartMutation_zero_left`,
    `middleSeparation_zero_eq_of_isMiddleHeartMutation_zero_right`.
  - `\label{main-theorem}` (lines 237–272): `main_theorem_of_wellPowered`, `main_theorem`.
  - `\label{main-corollary}` (lines 290–323): `main_corollary_of_wellPowered`, `main_corollary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14152

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w v u

/-! ### Left and Right Mutations as Special Middle Mutations (Lines 1502–1525) -/

section MiddleZeroMutationCorollary

variable {C : Type*} [Category* C] [Abelian C]

private theorem isDicksonTorsionPair_iff_torsionTheory_wellPowered'
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {X Y : ObjectProperty C} :
    Abelian.IsDicksonTorsionPair X Y ↔ Abelian.TorsionTheory X Y := by
  refine ⟨Abelian.IsDicksonTorsionPair.torsionTheory, fun hXY ↦ ?_⟩
  have hXiso : X.IsClosedUnderIsomorphisms := by
    rw [← hXY.leftOrthogonal_eq]
    infer_instance
  rw [← hXY.rightOrthogonal_eq]
  exact (Abelian.isDicksonTorsionPair_iff_torsionTheory_of_wellPowered.{w} X).mpr
    (hXY.rightOrthogonal_eq.symm ▸ hXY)

omit [Abelian C] in
private lemma isClosedUnderIsomorphisms_inf' {P Q : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms] :
    (P ⊓ Q).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨P.prop_of_iso e h.1, Q.prop_of_iso e h.2⟩

/-- For an `S`-torsion theory `(T, F)`, `Ψ^M_{(S, 0, S)}(T, F) = (T ⊓ ^⊥ S, S * (S^⊥ ∩ F))`. -/
theorem middleSeparation_isZero_left_eq {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    middleSeparation S (IsZero (C := C)) S (T, F) =
      (T ⊓ S.leftOrthogonal, extensionSubcategory S (S.rightOrthogonal ⊓ F)) := by
  have := hTF.isClosedUnderIsomorphisms_left
  have := isClosedUnderIsomorphisms_inf' (P := T) (Q := S.leftOrthogonal)
  exact Prod.ext
    (by rw [middleSeparation_fst, extensionSubcategory_isZero])
    (middleSeparation_snd S IsZero S (T, F))

/-- For an `S`-torsion theory `(T, F)`, `Ψ^M_{(S, S, 0)}(T, F) = ((T ⊓ ^⊥ S) * S, S^⊥ ∩ F)`. -/
theorem middleSeparation_isZero_right_eq {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    middleSeparation S S (IsZero (C := C)) (T, F) =
      (extensionSubcategory (T ⊓ S.leftOrthogonal) S, S.rightOrthogonal ⊓ F) := by
  have := hTF.isClosedUnderIsomorphisms_right
  have := isClosedUnderIsomorphisms_inf' (P := S.rightOrthogonal) (Q := F)
  exact Prod.ext
    (middleSeparation_fst S S IsZero (T, F))
    (by rw [middleSeparation_snd, isZero_extensionSubcategory])

private lemma isZero_pair_heart_conds {S : ObjectProperty C} [S.IsSerreClass] :
    (∀ ⦃u v : C⦄ (φ : u ⟶ v), IsZero u → S v → φ = 0) ∧
      extensionSubcategory (IsZero (C := C)) S = S ∧
    (∀ ⦃u v : C⦄ (φ : u ⟶ v), S u → IsZero v → φ = 0) ∧
      extensionSubcategory S (IsZero (C := C)) = S :=
  ⟨fun _ _ φ hu _ ↦ hu.eq_of_src φ 0, isZero_extensionSubcategory S,
    fun _ _ φ _ hv ↦ hv.eq_of_tgt φ 0, extensionSubcategory_isZero S⟩

/-- Five-way equivalence for `(U, V) = (0, S)` and `(S, 0)` (Dickson torsion pair form in any
abelian category). -/
theorem isDicksonTorsionPair_middleSeparation_zero_tfae {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    List.TFAE [
      Abelian.IsDicksonTorsionPair
        (middleSeparation S (IsZero (C := C)) S (T, F)).1
        (middleSeparation S (IsZero (C := C)) S (T, F)).2,
      Abelian.IsDicksonTorsionPair
        (middleSeparation S S (IsZero (C := C)) (T, F)).1
        (middleSeparation S S (IsZero (C := C)) (T, F)).2,
      Abelian.IsDicksonTorsionPair (leftSeparation S (T, F)).1 (leftSeparation S (T, F)).2 ∧
        IsRightCanonicalHeart S F,
      Abelian.IsDicksonTorsionPair (rightSeparation S (T, F)).1 (rightSeparation S (T, F)).2 ∧
        IsLeftCanonicalHeart S T,
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F
    ] := by
  have := hTF.isSerreClass
  obtain ⟨h0S, he0S, hS0, heS0⟩ := isZero_pair_heart_conds (S := S)
  have h1 : Abelian.IsDicksonTorsionPair
      (middleSeparation S (IsZero (C := C)) S (T, F)).1
      (middleSeparation S (IsZero (C := C)) S (T, F)).2 ↔
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F := by
    rw [isDicksonTorsionPair_middleSeparation_iff hTF (fun _ hZ ↦ S.prop_of_isZero hZ) le_rfl]
    exact ⟨fun ⟨hC, hL, hR, _⟩ ↦ ⟨hC, hL, hR⟩, fun ⟨hC, hL, hR⟩ ↦ ⟨hC, hL, hR, h0S, he0S⟩⟩
  have h2 : Abelian.IsDicksonTorsionPair
      (middleSeparation S S (IsZero (C := C)) (T, F)).1
      (middleSeparation S S (IsZero (C := C)) (T, F)).2 ↔
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F := by
    rw [isDicksonTorsionPair_middleSeparation_iff hTF le_rfl (fun _ hZ ↦ S.prop_of_isZero hZ)]
    exact ⟨fun ⟨hC, hL, hR, _⟩ ↦ ⟨hC, hL, hR⟩, fun ⟨hC, hL, hR⟩ ↦ ⟨hC, hL, hR, hS0, heS0⟩⟩
  have h3 : Abelian.IsDicksonTorsionPair (leftSeparation S (T, F)).1
      (leftSeparation S (T, F)).2 ∧ IsRightCanonicalHeart S F ↔
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F := by
    rw [isDicksonTorsionPair_leftSeparation_iff hTF, and_assoc]
  have h4 : Abelian.IsDicksonTorsionPair (rightSeparation S (T, F)).1
      (rightSeparation S (T, F)).2 ∧ IsLeftCanonicalHeart S T ↔
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F := by
    rw [isDicksonTorsionPair_rightSeparation_iff hTF]
    tauto
  tfae_have 1 ↔ 5 := h1
  tfae_have 2 ↔ 5 := h2
  tfae_have 3 ↔ 5 := h3
  tfae_have 4 ↔ 5 := h4
  tfae_finish

/-- Five-way equivalence for `(U, V) = (0, S)` and `(S, 0)` in well-powered abelian categories
with coproducts. -/
theorem isMiddleHeartMutation_zero_tfae_of_wellPowered
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    List.TFAE [
      IsMiddleHeartMutation S (IsZero (C := C)) S (T, F),
      IsMiddleHeartMutation S S (IsZero (C := C)) (T, F),
      IsLeftHeartMutation S (T, F) ∧ IsRightCanonicalHeart S F,
      IsRightHeartMutation S (T, F) ∧ IsLeftCanonicalHeart S T,
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F
    ] := by
  have hTFAE := isDicksonTorsionPair_middleSeparation_zero_tfae hTF
  have h1 : IsMiddleHeartMutation S (IsZero (C := C)) S (T, F) ↔
      Abelian.IsDicksonTorsionPair
        (middleSeparation S (IsZero (C := C)) S (T, F)).1
        (middleSeparation S (IsZero (C := C)) S (T, F)).2 := by
    rw [isMiddleHeartMutation_def, isDicksonTorsionPair_iff_torsionTheory_wellPowered'.{w}]
  have h2 : IsMiddleHeartMutation S S (IsZero (C := C)) (T, F) ↔
      Abelian.IsDicksonTorsionPair
        (middleSeparation S S (IsZero (C := C)) (T, F)).1
        (middleSeparation S S (IsZero (C := C)) (T, F)).2 := by
    rw [isMiddleHeartMutation_def, isDicksonTorsionPair_iff_torsionTheory_wellPowered'.{w}]
  have h3 : IsLeftHeartMutation S (T, F) ∧ IsRightCanonicalHeart S F ↔
      Abelian.IsDicksonTorsionPair (leftSeparation S (T, F)).1 (leftSeparation S (T, F)).2 ∧
        IsRightCanonicalHeart S F := by
    rw [isLeftHeartMutation_def, isDicksonTorsionPair_iff_torsionTheory_wellPowered'.{w}]
  have h4 : IsRightHeartMutation S (T, F) ∧ IsLeftCanonicalHeart S T ↔
      Abelian.IsDicksonTorsionPair (rightSeparation S (T, F)).1 (rightSeparation S (T, F)).2 ∧
        IsLeftCanonicalHeart S T := by
    rw [isRightHeartMutation_def, isDicksonTorsionPair_iff_torsionTheory_wellPowered'.{w}]
  tfae_have 1 ↔ 5 := h1.trans (hTFAE.out 1 5)
  tfae_have 2 ↔ 5 := h2.trans (hTFAE.out 2 5)
  tfae_have 3 ↔ 5 := h3.trans (hTFAE.out 3 5)
  tfae_have 4 ↔ 5 := h4.trans (hTFAE.out 4 5)
  tfae_finish

/-- **Unlabelled Corollary (Section 4)** in `ModuleCat R`: five-way equivalence between the
special middle mutations `Ψ^M_{(S, 0, S)}` and `Ψ^M_{(S, S, 0)}`, left/right mutations with
dual canonicality of the heart, and `(T, F)` being canonical with left and right canonical heart. -/
theorem isMiddleHeartMutation_zero_tfae {R : Type u} [Ring R]
    {S T F : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F) :
    List.TFAE [
      IsMiddleHeartMutation S (IsZero (C := ModuleCat.{v} R)) S (T, F),
      IsMiddleHeartMutation S S (IsZero (C := ModuleCat.{v} R)) (T, F),
      IsLeftHeartMutation S (T, F) ∧ IsRightCanonicalHeart S F,
      IsRightHeartMutation S (T, F) ∧ IsLeftCanonicalHeart S T,
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F
    ] := by
  have hTFAE := isDicksonTorsionPair_middleSeparation_zero_tfae hTF
  have h1 : IsMiddleHeartMutation S (IsZero (C := ModuleCat.{v} R)) S (T, F) ↔
      Abelian.IsDicksonTorsionPair
        (middleSeparation S (IsZero (C := ModuleCat.{v} R)) S (T, F)).1
        (middleSeparation S (IsZero (C := ModuleCat.{v} R)) S (T, F)).2 := by
    rw [isMiddleHeartMutation_def, isDicksonTorsionPair_iff_torsionTheory_moduleCat]
  have h2 : IsMiddleHeartMutation S S (IsZero (C := ModuleCat.{v} R)) (T, F) ↔
      Abelian.IsDicksonTorsionPair
        (middleSeparation S S (IsZero (C := ModuleCat.{v} R)) (T, F)).1
        (middleSeparation S S (IsZero (C := ModuleCat.{v} R)) (T, F)).2 := by
    rw [isMiddleHeartMutation_def, isDicksonTorsionPair_iff_torsionTheory_moduleCat]
  have h3 : IsLeftHeartMutation S (T, F) ∧ IsRightCanonicalHeart S F ↔
      Abelian.IsDicksonTorsionPair (leftSeparation S (T, F)).1 (leftSeparation S (T, F)).2 ∧
        IsRightCanonicalHeart S F := by
    rw [isLeftHeartMutation_def, isDicksonTorsionPair_iff_torsionTheory_moduleCat]
  have h4 : IsRightHeartMutation S (T, F) ∧ IsLeftCanonicalHeart S T ↔
      Abelian.IsDicksonTorsionPair (rightSeparation S (T, F)).1 (rightSeparation S (T, F)).2 ∧
        IsLeftCanonicalHeart S T := by
    rw [isRightHeartMutation_def, isDicksonTorsionPair_iff_torsionTheory_moduleCat]
  tfae_have 1 ↔ 5 := h1.trans (hTFAE.out 1 5)
  tfae_have 2 ↔ 5 := h2.trans (hTFAE.out 2 5)
  tfae_have 3 ↔ 5 := h3.trans (hTFAE.out 3 5)
  tfae_have 4 ↔ 5 := h4.trans (hTFAE.out 4 5)
  tfae_finish

/-- When `S` is left and right canonical for an `S`-torsion theory `(T, F)`,
`Ψ^M_{(S, 0, S)}(T, F) = Ψ^L_S(T, F)` and `Ψ^M_{(S, S, 0)}(T, F) = Ψ^R_S(T, F)`. -/
theorem middleSeparation_zero_eq_of_isLeftCanonical_isRightCanonical
    {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    (hL : IsLeftCanonicalHeart S T) (hR : IsRightCanonicalHeart S F) :
    middleSeparation S (IsZero (C := C)) S (T, F) = leftSeparation S (T, F) ∧
      middleSeparation S S (IsZero (C := C)) (T, F) = rightSeparation S (T, F) := by
  refine ⟨?_, ?_⟩
  · rw [middleSeparation_isZero_left_eq hTF, leftSeparation_def]
    refine Prod.ext rfl ?_
    dsimp only
    conv_rhs => rw [← isRightCanonicalHeart_iff.mp hR, hTF.heart_inf_right]
  · rw [middleSeparation_isZero_right_eq hTF, rightSeparation_def]
    refine Prod.ext ?_ rfl
    dsimp only
    conv_rhs => rw [← isLeftCanonicalHeart_iff.mp hL, hTF.left_inf_heart]

/-- When `Ψ^M_{(S, 0, S)}(T, F)` is a torsion theory in `ModuleCat R`,
`Ψ^M_{(S, 0, S)}(T, F) = Ψ^L_S(T, F)` and `Ψ^M_{(S, S, 0)}(T, F) = Ψ^R_S(T, F)`. -/
theorem middleSeparation_zero_eq_of_isMiddleHeartMutation_zero_left {R : Type u} [Ring R]
    {S T F : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F)
    (hMut : IsMiddleHeartMutation S (IsZero (C := ModuleCat.{v} R)) S (T, F)) :
    middleSeparation S (IsZero (C := ModuleCat.{v} R)) S (T, F) = leftSeparation S (T, F) ∧
      middleSeparation S S (IsZero (C := ModuleCat.{v} R)) (T, F) = rightSeparation S (T, F) := by
  obtain ⟨_, hL, hR⟩ := ((isMiddleHeartMutation_zero_tfae hTF).out 1 5).mp hMut
  exact middleSeparation_zero_eq_of_isLeftCanonical_isRightCanonical hTF hL hR

/-- When `Ψ^M_{(S, S, 0)}(T, F)` is a torsion theory in `ModuleCat R`,
`Ψ^M_{(S, 0, S)}(T, F) = Ψ^L_S(T, F)` and `Ψ^M_{(S, S, 0)}(T, F) = Ψ^R_S(T, F)`. -/
theorem middleSeparation_zero_eq_of_isMiddleHeartMutation_zero_right {R : Type u} [Ring R]
    {S T F : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F)
    (hMut : IsMiddleHeartMutation S S (IsZero (C := ModuleCat.{v} R)) (T, F)) :
    middleSeparation S (IsZero (C := ModuleCat.{v} R)) S (T, F) = leftSeparation S (T, F) ∧
      middleSeparation S S (IsZero (C := ModuleCat.{v} R)) (T, F) = rightSeparation S (T, F) := by
  obtain ⟨_, hL, hR⟩ := ((isMiddleHeartMutation_zero_tfae hTF).out 2 5).mp hMut
  exact middleSeparation_zero_eq_of_isLeftCanonical_isRightCanonical hTF hL hR

end MiddleZeroMutationCorollary

/-! ### Main Theorem and Main Corollary -/

section MainResults

/-- **Main Theorem** in well-powered abelian categories with coproducts:
unified characterization of left, right, and middle mutations of an `S`-torsion theory `(T, F)`. -/
theorem main_theorem_of_wellPowered {C : Type*} [Category* C] [Abelian C]
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {S T F U V : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    (hU : U ≤ S) (hV : V ≤ S) :
    (IsLeftHeartMutation S (T, F) ↔ IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T) ∧
      (IsRightHeartMutation S (T, F) ↔ IsCanonicalPair T F ∧ IsRightCanonicalHeart S F) ∧
      (IsMiddleHeartMutation S U V (T, F) ↔
        IsCanonicalPair T F ∧ (IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F) ∧
          (∀ ⦃u v : C⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧ extensionSubcategory U V = S) := by
  refine ⟨isLeftHeartMutation_iff_of_wellPowered.{w} hTF,
    isRightHeartMutation_iff_of_wellPowered.{w} hTF, ?_⟩
  rw [isMiddleHeartMutation_iff_of_wellPowered.{w} hTF hU hV]
  tauto

/-- **Main Theorem** in `ModuleCat R`: unified characterization of left,
right, and middle mutations of an `S`-torsion theory `(T, F)`. -/
theorem main_theorem {R : Type u} [Ring R] {S T F U V : ObjectProperty (ModuleCat.{v} R)}
    (hTF : IsSerreTorsionTheory S T F) (hU : U ≤ S) (hV : V ≤ S) :
    (IsLeftHeartMutation S (T, F) ↔ IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T) ∧
      (IsRightHeartMutation S (T, F) ↔ IsCanonicalPair T F ∧ IsRightCanonicalHeart S F) ∧
      (IsMiddleHeartMutation S U V (T, F) ↔
        IsCanonicalPair T F ∧ (IsLeftCanonicalHeart S T ∧ IsRightCanonicalHeart S F) ∧
          (∀ ⦃u v : ModuleCat.{v} R⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧
          extensionSubcategory U V = S) := by
  refine ⟨isLeftHeartMutation_moduleCat_iff hTF,
    isRightHeartMutation_moduleCat_iff hTF, ?_⟩
  rw [isMiddleHeartMutation_moduleCat_iff hTF hU hV]
  tauto

/-- **Main Corollary** in well-powered abelian categories with
coproducts: unified characterization of left, right, and middle `S`-mutations of an ordinary
torsion theory `(X, Y)`. -/
theorem main_corollary_of_wellPowered {C : Type*} [Category* C] [Abelian C]
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {S X Y U V : ObjectProperty C} [S.IsSerreClass]
    (hU : U ≤ S) (hV : V ≤ S) (hXY : Abelian.TorsionTheory X Y) :
    (IsLeftSerreMutation S (X, Y) ↔ IsLeftCanonicalHeart S (serreConnection S (X, Y)).1) ∧
      (IsRightSerreMutation S (X, Y) ↔ IsRightCanonicalHeart S (serreConnection S (X, Y)).2) ∧
      (IsMiddleSerreMutation S U V (X, Y) ↔
        (IsLeftCanonicalHeart S (serreConnection S (X, Y)).1 ∧
          IsRightCanonicalHeart S (serreConnection S (X, Y)).2) ∧
          (∀ ⦃u v : C⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧ extensionSubcategory U V = S) := by
  refine ⟨isLeftSerreMutation_iff_of_wellPowered.{w} hXY,
    isRightSerreMutation_iff_of_wellPowered.{w} hXY, ?_⟩
  rw [isMiddleSerreMutation_iff_of_wellPowered.{w} hU hV hXY]
  tauto

/-- **Main Corollary** in `ModuleCat R`: unified characterization of
left, right, and middle `S`-mutations of an ordinary torsion theory `(X, Y)`. -/
theorem main_corollary {R : Type u} [Ring R]
    {S X Y U V : ObjectProperty (ModuleCat.{v} R)} [S.IsSerreClass]
    (hU : U ≤ S) (hV : V ≤ S) (hXY : Abelian.TorsionTheory X Y) :
    (IsLeftSerreMutation S (X, Y) ↔ IsLeftCanonicalHeart S (serreConnection S (X, Y)).1) ∧
      (IsRightSerreMutation S (X, Y) ↔ IsRightCanonicalHeart S (serreConnection S (X, Y)).2) ∧
      (IsMiddleSerreMutation S U V (X, Y) ↔
        (IsLeftCanonicalHeart S (serreConnection S (X, Y)).1 ∧
          IsRightCanonicalHeart S (serreConnection S (X, Y)).2) ∧
          (∀ ⦃u v : ModuleCat.{v} R⦄ (φ : u ⟶ v), U u → V v → φ = 0) ∧
          extensionSubcategory U V = S) := by
  refine ⟨isLeftSerreMutation_moduleCat_iff hXY,
    isRightSerreMutation_moduleCat_iff hXY, ?_⟩
  rw [isMiddleSerreMutation_moduleCat_iff hU hV hXY]
  tauto

end MainResults

end Papers.arxiv_2405_14152
