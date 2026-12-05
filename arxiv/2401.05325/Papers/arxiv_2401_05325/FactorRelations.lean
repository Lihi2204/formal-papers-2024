module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Diana Rodelo,
   "Categorical aspects of congruence distributivity", Theory and Applications of Categories
   (DOI: https://doi.org/10.70930/tac/ugrides5), arXiv:2401.05325 (v1),
   https://arxiv.org/abs/2401.05325v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05325.PermutabilityAndGumm

import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Factor Relations and the Factor Boolean Algebra in Barr-Exact Jónsson Categories

This module formalizes the factor-relation results of Subsection 3.1 of Michael Hoefnagel and
Diana Rodelo, *Categorical aspects of congruence distributivity* (`arXiv:2401.05325v1`), under
standard Lean axioms:

1. Factor relations (`IsFactorRel`) and complementary factor relations
   (`AreComplementaryFactorRels`), product-projection and lattice bounds, and the factor-relation
   distributivity formula `(F ∘ S) ⊓ (F ∘ T) = F ∘ (S ⊓ T)` in Jónsson categories of any order
   (`factorRel_relComp_inf_of_exists_isJonssonCategory`, `IsJonssonCategory.factorRel_relComp_inf`).
2. Uniqueness of complementary factor relations in Jónsson categories
   (`AreComplementaryFactorRels.unique_right_of_exists_isJonssonCategory`).
3. Bundled factor relations (`FactorRel A`), Barr-exact recognition of complementary factor
   relations from `E₁ ⊓ E₂ = ⊥` and `E₁ ∘ E₂ = ⊤`
   (`areComplementaryFactorRels_of_isBarrExact_of_inf_eq_bot_of_relComp_eq_top`), closure under `⊓`
   and relational composition, and the `BooleanAlgebra (FactorRel A)` structure
   (`FactorRel.booleanAlgebra`) in any Barr-exact Jónsson category, verified jointly on `(Type u)ᵒᵖ`
   with a strictly nontrivial 4-element Boolean algebra on `Opposite.op (ULift Bool)`.

## Main declarations
- `Papers.arxiv_2401_05325.AreComplementaryFactorRels`,
  `Papers.arxiv_2401_05325.IsFactorRel`,
  `Papers.arxiv_2401_05325.factorRel_relComp_inf_of_exists_isJonssonCategory`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.factorRel_relComp_inf`: factor relations,
  complementary factor relations, and the Jónsson factor-relation intersection formula.
- `Papers.arxiv_2401_05325.FactorRel`, `Papers.arxiv_2401_05325.FactorRel.booleanAlgebra`,
  `Papers.arxiv_2401_05325.isBarrExact_type_op`,
  `Papers.arxiv_2401_05325.exists_isBarrExact_isJonssonCategory_strict_factorRel_type_op`:
  Barr-exact recognition of complementary factor relations, the Boolean algebra of factor relations
  in Barr-exact Jónsson categories, and a non-degenerate `(Type u)ᵒᵖ` witness.

## Source correspondence
References labels in `main.tex` (`arXiv:2401.05325v1`):
- Unlabelled Definition of factor relations and complementary factor relations ↔
  `AreComplementaryFactorRels`, `IsFactorRel`
- `\label{proposition: factor-relation formula}` ↔
  `factorRel_relComp_inf_of_exists_isJonssonCategory`, `IsJonssonCategory.factorRel_relComp_inf`,
  `factorRel_relComp_inf_right_of_exists_isJonssonCategory`
- Unlabelled Proposition on the Boolean algebra of factor relations in a Barr-exact Jónsson
  category ↔ `FactorRel`, `FactorRel.booleanAlgebra`,
  `areComplementaryFactorRels_of_isBarrExact_of_inf_eq_bot_of_relComp_eq_top`,
  `areComplementaryFactorRels_iff_of_isBarrExact`, `isBarrExact_type_op`,
  `exists_isBarrExact_isJonssonCategory_strict_factorRel_type_op`,
  `AreComplementaryFactorRels.inf_relComp_of_isBarrExact_of_exists_isJonssonCategory`

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05325

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe v u

/-! ### Factor relations, complementary factor relations, and the Jónsson intersection formula -/

/-- Two internal equivalence relations `F, F' : EqRel A` are complementary factor relations on `A`
if there exist objects `X, Y : C` and morphisms `p : A ⟶ X`, `p' : A ⟶ Y` forming a binary product
cone `BinaryFan.mk p p'` with `F = EqRel.kerPair p` and `F' = EqRel.kerPair p'`. -/
def AreComplementaryFactorRels {C : Type u} [Category.{v} C] {A : C}
    [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C] (F F' : EqRel A) : Prop :=
  ∃ (X Y : C) (p : A ⟶ X) (p' : A ⟶ Y),
    Nonempty (IsLimit (BinaryFan.mk p p')) ∧ F = EqRel.kerPair p ∧ F' = EqRel.kerPair p'

/-- Definitional unfolding of `AreComplementaryFactorRels`. -/
lemma areComplementaryFactorRels_def {C : Type u} [Category.{v} C] {A : C}
    [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C] (F F' : EqRel A) :
    AreComplementaryFactorRels F F' =
      ∃ (X Y : C) (p : A ⟶ X) (p' : A ⟶ Y),
        Nonempty (IsLimit (BinaryFan.mk p p')) ∧ F = EqRel.kerPair p ∧ F' = EqRel.kerPair p' := rfl

/-- Existential characterization of `AreComplementaryFactorRels F F'`. -/
@[grind =]
lemma areComplementaryFactorRels_iff {C : Type u} [Category.{v} C] {A : C}
    [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C] (F F' : EqRel A) :
    AreComplementaryFactorRels F F' ↔
      ∃ (X Y : C) (p : A ⟶ X) (p' : A ⟶ Y),
        Nonempty (IsLimit (BinaryFan.mk p p')) ∧ F = EqRel.kerPair p ∧ F' = EqRel.kerPair p' :=
  Iff.rfl

/-- An internal equivalence relation `F : EqRel A` is a factor relation on `A` if it admits a
complementary factor relation `F' : EqRel A`. -/
def IsFactorRel {C : Type u} [Category.{v} C] {A : C}
    [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C] (F : EqRel A) : Prop :=
  ∃ F' : EqRel A, AreComplementaryFactorRels F F'

/-- Definitional unfolding of `IsFactorRel`. -/
lemma isFactorRel_def {C : Type u} [Category.{v} C] {A : C}
    [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C] (F : EqRel A) :
    IsFactorRel F = ∃ F' : EqRel A, AreComplementaryFactorRels F F' := rfl

/-- Existential characterization of `IsFactorRel F` via complementary factor relations. -/
@[grind =]
lemma isFactorRel_iff {C : Type u} [Category.{v} C] {A : C}
    [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C] (F : EqRel A) :
    IsFactorRel F ↔ ∃ F' : EqRel A, AreComplementaryFactorRels F F' := Iff.rfl

section FactorRelBasicAPI
variable {C : Type u} [Category.{v} C]

/-- Any limit binary fan `BinaryFan.mk p p'` with apex `A` induces complementary factor relations
`EqRel.kerPair p` and `EqRel.kerPair p'`. -/
lemma AreComplementaryFactorRels.of_isLimit_binaryFan {A X Y : C}
    [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C] {p : A ⟶ X} {p' : A ⟶ Y}
    (hc : IsLimit (BinaryFan.mk p p')) :
    AreComplementaryFactorRels (EqRel.kerPair p) (EqRel.kerPair p') :=
  ⟨X, Y, p, p', ⟨hc⟩, rfl, rfl⟩

/-- Symmetry of `AreComplementaryFactorRels`: if `F` and `F'` are complementary factor relations,
then `F'` and `F` are complementary factor relations. -/
lemma AreComplementaryFactorRels.symm {A : C} [HasBinaryProduct A A] [HasPullbacks C]
    [HasEqualizers C] {F F' : EqRel A} (h : AreComplementaryFactorRels F F') :
    AreComplementaryFactorRels F' F := by
  obtain ⟨X, Y, p, p', ⟨hc⟩, rfl, rfl⟩ := h
  exact ⟨Y, X, p', p, ⟨BinaryFan.isLimitFlip hc⟩, rfl, rfl⟩

/-- Left factor extraction from `AreComplementaryFactorRels F F'`. -/
lemma AreComplementaryFactorRels.isFactorRel_left {A : C} [HasBinaryProduct A A] [HasPullbacks C]
    [HasEqualizers C] {F F' : EqRel A} (h : AreComplementaryFactorRels F F') : IsFactorRel F :=
  ⟨F', h⟩

/-- Right factor extraction from `AreComplementaryFactorRels F F'`. -/
lemma AreComplementaryFactorRels.isFactorRel_right {A : C} [HasBinaryProduct A A] [HasPullbacks C]
    [HasEqualizers C] {F F' : EqRel A} (h : AreComplementaryFactorRels F F') : IsFactorRel F' :=
  h.symm.isFactorRel_left

/-- If `AreComplementaryFactorRels F F'` holds, then `F` is the kernel pair of a binary product
projection out of `A`. -/
lemma AreComplementaryFactorRels.isProductProjection_left {A : C} [HasBinaryProduct A A]
    [HasPullbacks C] [HasEqualizers C] {F F' : EqRel A} (h : AreComplementaryFactorRels F F') :
    ∃ (X : C) (p : A ⟶ X), IsProductProjection p ∧ F = EqRel.kerPair p := by
  obtain ⟨X, Y, p, p', ⟨hc⟩, rfl, _⟩ := h
  exact ⟨X, p, IsProductProjection.of_isLimit_left hc, rfl⟩

/-- The kernel pair of any binary product projection `p : A ⟶ X` is a factor relation on `A`. -/
lemma IsProductProjection.isFactorRel_kerPair {A X : C} [HasBinaryProduct A A] [HasPullbacks C]
    [HasEqualizers C] {p : A ⟶ X} (hp : IsProductProjection p) : IsFactorRel (EqRel.kerPair p) := by
  obtain ⟨Y, p', ⟨hc⟩⟩ := hp
  exact (AreComplementaryFactorRels.of_isLimit_binaryFan hc).isFactorRel_left

/-- An internal equivalence relation `F : EqRel A` is a factor relation if and only if it is the
kernel pair of a binary product projection out of `A`. -/
lemma isFactorRel_iff_exists_isProductProjection {A : C} [HasBinaryProduct A A] [HasPullbacks C]
    [HasEqualizers C] (F : EqRel A) :
    IsFactorRel F ↔ ∃ (X : C) (p : A ⟶ X), IsProductProjection p ∧ F = EqRel.kerPair p :=
  ⟨fun ⟨_, h⟩ ↦ h.isProductProjection_left,
    fun ⟨_, _, hp, hF⟩ ↦ hF ▸ hp.isFactorRel_kerPair⟩

/-- Complementary factor relations intersect in the diagonal equivalence relation `⊥`. -/
lemma AreComplementaryFactorRels.inf_eq_bot {A : C} [HasBinaryProduct A A] [HasPullbacks C]
    [HasEqualizers C] {F F' : EqRel A} (h : AreComplementaryFactorRels F F') : F ⊓ F' = ⊥ := by
  obtain ⟨_, _, p, p', ⟨hc⟩, rfl, rfl⟩ := h
  exact EqRel.kerPair_inf_of_isLimit_binaryFan hc

/-- When `C` has a terminal object, `⊥` and `⊤` are complementary factor relations on every object
`A` (witnessed by `𝟙 A` and `terminal.from A`). -/
lemma areComplementaryFactorRels_bot_top (A : C) [HasBinaryProduct A A] [HasPullbacks C]
    [HasEqualizers C] [HasTerminal C] : AreComplementaryFactorRels (⊥ : EqRel A) (⊤ : EqRel A) := by
  obtain ⟨hc⟩ := (BinaryFan.isLimit_iff_isIso_fst terminalIsTerminal
    (BinaryFan.mk (𝟙 A) (terminal.from A))).mpr (by dsimp; infer_instance)
  exact ⟨A, ⊤_ C, 𝟙 A, terminal.from A, ⟨hc⟩, (EqRel.kerPair_id A).symm,
    (EqRel.kerPair_terminal_from A).symm⟩

/-- When `C` has a terminal object, `⊥ : EqRel A` is a factor relation. -/
@[simp]
lemma isFactorRel_bot (A : C) [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C]
    [HasTerminal C] : IsFactorRel (⊥ : EqRel A) :=
  (areComplementaryFactorRels_bot_top A).isFactorRel_left

/-- When `C` has a terminal object, `⊤ : EqRel A` is a factor relation. -/
@[simp]
lemma isFactorRel_top (A : C) [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C]
    [HasTerminal C] : IsFactorRel (⊤ : EqRel A) :=
  (areComplementaryFactorRels_bot_top A).isFactorRel_right

end FactorRelBasicAPI

section FactorRelRegularAPI
variable {C : Type u} [Category.{v} C] [Regular C]

/-- In a regular category, the relational composite of complementary factor relations is `⊤`. -/
lemma AreComplementaryFactorRels.relComp_eq_top {A : C} {F F' : EqRel A}
    (h : AreComplementaryFactorRels F F') : relComp F.rel F'.rel = ⊤ := by
  obtain ⟨_, _, p, p', ⟨hc⟩, rfl, rfl⟩ := h
  exact kerPairRel_relComp_of_isLimit_binaryFan hc

/-- In a factor-permutable regular category, every factor relation `F : EqRel A` permutes under
relational composition with every equivalence relation `E : EqRel A`. -/
lemma IsFactorPermutable.relComp_comm_of_isFactorRel (hFP : IsFactorPermutable C) {A : C}
    {F : EqRel A} (hF : IsFactorRel F) (E : EqRel A) :
    relComp F.rel E.rel = relComp E.rel F.rel := by
  obtain ⟨X, p, hp, rfl⟩ := (isFactorRel_iff_exists_isProductProjection F).mp hF
  exact (hFP E p hp).symm

/-- In any Jónsson regular category of any order, composing on the left with a factor relation
`F : EqRel A` distributes over binary meets of equivalence relations:
`relComp F.rel S.rel ⊓ relComp F.rel T.rel = relComp F.rel (S ⊓ T).rel`. -/
theorem factorRel_relComp_inf_of_exists_isJonssonCategory (hJ : ∃ n : ℕ, IsJonssonCategory C n)
    {A : C} {F : EqRel A} (hF : IsFactorRel F) (S T : EqRel A) :
    relComp F.rel S.rel ⊓ relComp F.rel T.rel = relComp F.rel (S ⊓ T).rel := by
  refine le_antisymm ?_
    (le_inf (relComp_mono_right F.rel inf_le_left) (relComp_mono_right F.rel inf_le_right))
  obtain ⟨n, hC⟩ := hJ
  have hFP : IsFactorPermutable C := hC.isFactorPermutable
  let FS : EqRel A := EqRel.ofRelCompComm F S (hFP.relComp_comm_of_isFactorRel hF S)
  let U : EqRel A := EqRel.ofRelCompComm F (S ⊓ T) (hFP.relComp_comm_of_isFactorRel hF (S ⊓ T))
  have hFU : F.rel ≤ U.rel := EqRel.le_ofRelCompComm_left F (S ⊓ T) _
  have hSTU : (S ⊓ T).rel ≤ U.rel := EqRel.le_ofRelCompComm_right F (S ⊓ T) _
  change FS.rel ⊓ relComp F.rel T.rel ≤ U.rel
  refine (hC.inf_relComp_le FS F T).trans ?_
  refine altRelComp_le_of_isEquivRel U.isEquiv (inf_le_right.trans hFU) ?_ (n + 1)
  have hFST : (FS ⊓ T).rel ≤ U.rel := by
    change FS.rel ⊓ T.rel ≤ U.rel
    rw [inf_comm]
    refine (hC.inf_relComp_le T F S).trans ?_
    refine altRelComp_le_of_isEquivRel U.isEquiv (inf_le_right.trans hFU) ?_ (n + 1)
    change T.rel ⊓ S.rel ≤ U.rel
    rw [inf_comm]
    exact hSTU
  exact hFST

/-- Fixed-order specialization of the Jónsson factor-relation intersection formula:
`relComp F.rel S.rel ⊓ relComp F.rel T.rel = relComp F.rel (S ⊓ T).rel`. -/
theorem IsJonssonCategory.factorRel_relComp_inf {n : ℕ} (hC : IsJonssonCategory C n) {A : C}
    {F : EqRel A} (hF : IsFactorRel F) (S T : EqRel A) :
    relComp F.rel S.rel ⊓ relComp F.rel T.rel = relComp F.rel (S ⊓ T).rel :=
  factorRel_relComp_inf_of_exists_isJonssonCategory ⟨n, hC⟩ hF S T

/-- Right-hand counterpart of the Jónsson factor-relation intersection formula:
`relComp S.rel F.rel ⊓ relComp T.rel F.rel = relComp (S ⊓ T).rel F.rel`. -/
theorem factorRel_relComp_inf_right_of_exists_isJonssonCategory
    (hJ : ∃ n : ℕ, IsJonssonCategory C n) {A : C} {F : EqRel A} (hF : IsFactorRel F)
    (S T : EqRel A) :
    relComp S.rel F.rel ⊓ relComp T.rel F.rel = relComp (S ⊓ T).rel F.rel := by
  have hFP : IsFactorPermutable C := isFactorPermutable_of_exists_isJonssonCategory hJ
  rw [← hFP.relComp_comm_of_isFactorRel hF S, ← hFP.relComp_comm_of_isFactorRel hF T,
    ← hFP.relComp_comm_of_isFactorRel hF (S ⊓ T)]
  exact factorRel_relComp_inf_of_exists_isJonssonCategory hJ hF S T

/-- In a Jónsson regular category of any order, complementary factor relations of a given factor
relation `F : EqRel A` are unique. -/
theorem AreComplementaryFactorRels.unique_right_of_exists_isJonssonCategory
    (hJ : ∃ n : ℕ, IsJonssonCategory C n) {A : C} {F F₁ F₂ : EqRel A}
    (h₁ : AreComplementaryFactorRels F F₁) (h₂ : AreComplementaryFactorRels F F₂) :
    F₁ = F₂ := by
  obtain ⟨n, hC⟩ := hJ
  have hle {U V : EqRel A} (hU : AreComplementaryFactorRels F U)
      (hV : AreComplementaryFactorRels F V) : U ≤ V := by
    rw [EqRel.le_def]
    calc U.rel
      _ = U.rel ⊓ ⊤ := (inf_top_eq U.rel).symm
      _ = U.rel ⊓ relComp F.rel V.rel := by rw [hV.relComp_eq_top]
      _ ≤ altRelComp (U ⊓ F).rel (U ⊓ V).rel (n + 1) := hC.inf_relComp_le U F V
      _ ≤ V.rel := by
            have hUF : (U ⊓ F).rel ≤ V.rel := by
              rw [inf_comm, hU.inf_eq_bot, EqRel.bot_rel]
              exact (isReflRel_iff_diagRel_le V.rel).mp V.isRefl
            exact altRelComp_le_of_isEquivRel V.isEquiv hUF inf_le_right (n + 1)
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

end FactorRelRegularAPI

/-! ### Bundled factor relations and the Boolean algebra in Barr-exact Jónsson categories -/

/-- Bundled factor relation on an object `A : C`, consisting of an internal equivalence relation
`eqRel : EqRel A` together with a proof `isFactor : IsFactorRel eqRel`. -/
@[ext]
structure FactorRel {C : Type u} [Category.{v} C] (A : C)
    [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C] where
  /-- Underlying internal equivalence relation on `A`. -/
  eqRel : EqRel A
  /-- Proof that `eqRel` is a factor relation on `A`. -/
  isFactor : IsFactorRel eqRel

namespace FactorRel
section OrderStructure
variable {C : Type u} [Category.{v} C] {A : C}
  [HasBinaryProduct A A] [HasPullbacks C] [HasEqualizers C]

/-- Partial order on `FactorRel A` inherited from `EqRel A` via `FactorRel.eqRel`. -/
noncomputable instance instPartialOrder : PartialOrder (FactorRel A) :=
  PartialOrder.lift FactorRel.eqRel (fun _ _ ↦ FactorRel.ext)

lemma le_def {F G : FactorRel A} : F ≤ G ↔ F.eqRel ≤ G.eqRel := Iff.rfl

@[simp, grind =]
lemma mk_le_mk {E₁ E₂ : EqRel A} (h₁ : IsFactorRel E₁) (h₂ : IsFactorRel E₂) :
    (⟨E₁, h₁⟩ : FactorRel A) ≤ ⟨E₂, h₂⟩ ↔ E₁ ≤ E₂ := Iff.rfl

lemma eqRel_le_eqRel_iff {F G : FactorRel A} : F.eqRel ≤ G.eqRel ↔ F ≤ G := Iff.rfl

/-- Canonical order embedding of `FactorRel A` into `EqRel A`. -/
noncomputable def toEqRelOrderEmbedding : FactorRel A ↪o EqRel A where
  toFun := FactorRel.eqRel
  inj' _ _ := FactorRel.ext
  map_rel_iff' := Iff.rfl

lemma toEqRelOrderEmbedding_def :
    (toEqRelOrderEmbedding : FactorRel A ↪o EqRel A) =
      ⟨⟨FactorRel.eqRel, fun _ _ ↦ FactorRel.ext⟩, Iff.rfl⟩ := rfl

@[simp, grind =]
lemma toEqRelOrderEmbedding_apply (F : FactorRel A) : toEqRelOrderEmbedding F = F.eqRel := rfl

/-- Bounded order on `FactorRel A` with bottom `⊥` (`diagRel A`) and top `⊤` when `C` has a
terminal object. -/
noncomputable instance instBoundedOrder [HasTerminal C] : BoundedOrder (FactorRel A) where
  bot := ⟨⊥, isFactorRel_bot A⟩
  bot_le _ := le_def.mpr bot_le
  top := ⟨⊤, isFactorRel_top A⟩
  le_top _ := le_def.mpr le_top

noncomputable instance instInhabited [HasTerminal C] : Inhabited (FactorRel A) := ⟨⊥⟩

@[simp, grind =]
lemma bot_eqRel [HasTerminal C] : (⊥ : FactorRel A).eqRel = ⊥ := rfl

@[simp, grind =]
lemma top_eqRel [HasTerminal C] : (⊤ : FactorRel A).eqRel = ⊤ := rfl

end OrderStructure
end FactorRel

section BarrExactFactorBooleanAlgebra
variable {C : Type u} [Category.{v} C] [Regular C]

/-- Product recognition for equivalence relations in a Barr-exact category: if `E₁, E₂ : EqRel A`
satisfy `E₁ ⊓ E₂ = ⊥` and `relComp E₁.rel E₂.rel = ⊤`, then `E₁` and `E₂` are complementary factor
relations on `A` (realized as the kernel pairs of their regular-quotient projections). -/
theorem areComplementaryFactorRels_of_isBarrExact_of_inf_eq_bot_of_relComp_eq_top
    (hExact : IsBarrExact C) {A : C} {E₁ E₂ : EqRel A}
    (hInf : E₁ ⊓ E₂ = ⊥) (hComp : relComp E₁.rel E₂.rel = ⊤) :
    AreComplementaryFactorRels E₁ E₂ := by
  obtain ⟨Q₁, q₁, hq₁, rfl⟩ := hExact.exists_regularEpi_eq_kerPair E₁
  obtain ⟨Q₂, q₂, hq₂, rfl⟩ := hExact.exists_regularEpi_eq_kerPair E₂
  have : IsRegularEpi q₁ := hq₁; have : IsRegularEpi q₂ := hq₂
  have hUniq {W : C} {u v : W ⟶ A} (h₁ : u ≫ q₁ = v ≫ q₁) (h₂ : u ≫ q₂ = v ≫ q₂) : u = v := by
    have hRel : Relates (EqRel.kerPair q₁ ⊓ EqRel.kerPair q₂).rel u v :=
      (inf_relates _ _ u v).mpr
        ⟨(relates_kerPairRel_iff q₁ u v).mpr h₁, (relates_kerPairRel_iff q₂ u v).mpr h₂⟩
    rwa [hInf, EqRel.bot_rel, relates_diagRel_iff] at hRel
  have hLift {W : C} (f₁ : W ⟶ Q₁) (f₂ : W ⟶ Q₂) : ∃ l : W ⟶ A, l ≫ q₁ = f₁ ∧ l ≫ q₂ = f₂ := by
    let e₁ : pullback q₁ f₁ ⟶ W := pullback.snd q₁ f₁
    let a₁ : pullback q₁ f₁ ⟶ A := pullback.fst q₁ f₁
    let e₂ : pullback q₂ f₂ ⟶ W := pullback.snd q₂ f₂
    let a₂ : pullback q₂ f₂ ⟶ A := pullback.fst q₂ f₂
    let π₁ : pullback e₁ e₂ ⟶ pullback q₁ f₁ := pullback.fst e₁ e₂
    let π₂ : pullback e₁ e₂ ⟶ pullback q₂ f₂ := pullback.snd e₁ e₂
    have : IsRegularEpi e₁ := inferInstance; have : IsRegularEpi e₂ := inferInstance
    have : IsRegularEpi π₂ := inferInstance
    let e₀ : pullback e₁ e₂ ⟶ W := π₂ ≫ e₂
    have : IsRegularEpi e₀ := Regular.isRegularEpi_comp π₂ e₂
    have he₀ : π₁ ≫ e₁ = e₀ := pullback.condition
    have hTop : Relates (relComp (EqRel.kerPair q₁).rel (EqRel.kerPair q₂).rel)
        (π₁ ≫ a₁) (π₂ ≫ a₂) := hComp ▸ top_relates _ _
    obtain ⟨E, p, hp, m, hm₁, hm₂⟩ := (relates_relComp_iff _ _ (π₁ ≫ a₁) (π₂ ≫ a₂)).mp hTop
    have : IsRegularEpi p := hp
    let π : E ⟶ W := p ≫ e₀
    have hπ_reg : IsRegularEpi π := Regular.isRegularEpi_comp p e₀
    have : Epi π := hπ_reg.getStruct.epi
    have hmq₁ : m ≫ q₁ = π ≫ f₁ := by
      calc m ≫ q₁ = (p ≫ π₁ ≫ a₁) ≫ q₁ := ((relates_kerPairRel_iff q₁ _ m).mp hm₁).symm
        _ = p ≫ (π₁ ≫ e₁) ≫ f₁ := by simp only [a₁, e₁, assoc, pullback.condition (f := q₁)]
        _ = π ≫ f₁ := by rw [he₀, ← assoc]
    have hmq₂ : m ≫ q₂ = π ≫ f₂ := by
      calc m ≫ q₂ = (p ≫ π₂ ≫ a₂) ≫ q₂ := (relates_kerPairRel_iff q₂ m _).mp hm₂
        _ = p ≫ (π₂ ≫ e₂) ≫ f₂ := by simp only [a₂, e₂, assoc, pullback.condition (f := q₂)]
        _ = π ≫ f₂ := by simp only [π, e₀, assoc]
    let k₁ : pullback π π ⟶ E := pullback.fst π π
    let k₂ : pullback π π ⟶ E := pullback.snd π π
    have hk₁ : (k₁ ≫ m) ≫ q₁ = (k₁ ≫ π) ≫ f₁ := by rw [assoc, hmq₁, ← assoc]
    have hk₂ : (k₂ ≫ m) ≫ q₁ = (k₂ ≫ π) ≫ f₁ := by rw [assoc, hmq₁, ← assoc]
    have hk₁' : (k₁ ≫ m) ≫ q₂ = (k₁ ≫ π) ≫ f₂ := by rw [assoc, hmq₂, ← assoc]
    have hk₂' : (k₂ ≫ m) ≫ q₂ = (k₂ ≫ π) ≫ f₂ := by rw [assoc, hmq₂, ← assoc]
    have hkπ : k₁ ≫ π = k₂ ≫ π := pullback.condition
    have hkm : k₁ ≫ m = k₂ ≫ m :=
      hUniq (hk₁.trans (by rw [hkπ, ← hk₂])) (hk₁'.trans (by rw [hkπ, ← hk₂']))
    let hc_π : IsColimit (Cofork.ofπ π (pullback.condition (f := π) (g := π))) :=
      (effectiveEpiStructOfRegularEpi hπ_reg.getStruct).isColimitCoforkOfIsPullback
        (IsKernelPair.of_hasPullback π)
    let l : W ⟶ A := hc_π.desc (Cofork.ofπ m hkm)
    have hπl : π ≫ l = m := Cofork.IsColimit.π_desc hc_π
    exact ⟨l, (cancel_epi π).mp (by rw [← assoc, hπl, hmq₁]),
      (cancel_epi π).mp (by rw [← assoc, hπl, hmq₂])⟩
  choose liftFn hlift₁ hlift₂ using fun {W : C} (f₁ : W ⟶ Q₁) (f₂ : W ⟶ Q₂) ↦ hLift f₁ f₂
  exact AreComplementaryFactorRels.of_isLimit_binaryFan
    (BinaryFan.IsLimit.mk _ (fun f₁ f₂ ↦ liftFn f₁ f₂) (fun f₁ f₂ ↦ hlift₁ f₁ f₂)
      (fun f₁ f₂ ↦ hlift₂ f₁ f₂) (fun f₁ f₂ m hm₁ hm₂ ↦
        hUniq (hm₁.trans (hlift₁ f₁ f₂).symm) (hm₂.trans (hlift₂ f₁ f₂).symm)))

/-- Characterization of complementary factor relations in a Barr-exact category: two equivalence
relations `E₁, E₂ : EqRel A` are complementary factor relations if and only if `E₁ ⊓ E₂ = ⊥` and
`relComp E₁.rel E₂.rel = ⊤`. -/
theorem areComplementaryFactorRels_iff_of_isBarrExact (hExact : IsBarrExact C) {A : C}
    (E₁ E₂ : EqRel A) :
    AreComplementaryFactorRels E₁ E₂ ↔ E₁ ⊓ E₂ = ⊥ ∧ relComp E₁.rel E₂.rel = ⊤ :=
  ⟨fun h ↦ ⟨h.inf_eq_bot, h.relComp_eq_top⟩,
    fun ⟨hInf, hComp⟩ ↦
      areComplementaryFactorRels_of_isBarrExact_of_inf_eq_bot_of_relComp_eq_top hExact hInf hComp⟩

/-- Closure of complementary factor relations under meet and relational composition in a Barr-exact
Jónsson category: if `AreComplementaryFactorRels F F'` and `AreComplementaryFactorRels G G'` hold,
then `F ⊓ G` and `EqRel.ofRelCompComm F' G' ...` (`F' ∘ G'`) are complementary factor relations. -/
theorem AreComplementaryFactorRels.inf_relComp_of_isBarrExact_of_exists_isJonssonCategory
    (hExact : IsBarrExact C) (hJ : ∃ n : ℕ, IsJonssonCategory C n) {A : C}
    {F F' G G' : EqRel A} (hF : AreComplementaryFactorRels F F')
    (hG : AreComplementaryFactorRels G G') :
    AreComplementaryFactorRels (F ⊓ G)
      (EqRel.ofRelCompComm F' G'
        ((isFactorPermutable_of_exists_isJonssonCategory hJ).relComp_comm_of_isFactorRel
          hF.isFactorRel_right G')) := by
  have hFP : IsFactorPermutable C := isFactorPermutable_of_exists_isJonssonCategory hJ
  have hcomm : relComp F'.rel G'.rel = relComp G'.rel F'.rel :=
    hFP.relComp_comm_of_isFactorRel hF.isFactorRel_right G'
  refine areComplementaryFactorRels_of_isBarrExact_of_inf_eq_bot_of_relComp_eq_top hExact ?_ ?_
  · obtain ⟨n, hC⟩ := hJ
    refine eq_bot_iff.mpr ?_
    rw [EqRel.le_def, EqRel.inf_rel, EqRel.ofRelCompComm_rel, EqRel.bot_rel]
    refine (hC.inf_relComp_le (F ⊓ G) F' G').trans ?_
    have h₁ : F ⊓ G ⊓ F' = ⊥ := by
      calc F ⊓ G ⊓ F'
        _ = (F ⊓ F') ⊓ G := by ac_rfl
        _ = ⊥ := by rw [hF.inf_eq_bot, bot_inf_eq]
    have h₂ : F ⊓ G ⊓ G' = ⊥ := by
      calc F ⊓ G ⊓ G'
        _ = F ⊓ (G ⊓ G') := inf_assoc F G G'
        _ = ⊥ := by rw [hG.inf_eq_bot, inf_bot_eq]
    rw [h₁, h₂, EqRel.bot_rel]
    exact (altRelComp_self_of_isEquivRel (isEquivRel_diagRel A) (Nat.succ_pos n)).le
  · rw [EqRel.ofRelCompComm_rel, ← relComp_assoc,
      ← factorRel_relComp_inf_right_of_exists_isJonssonCategory hJ hF.isFactorRel_right F G,
      hF.relComp_eq_top, top_inf_eq, relComp_assoc, hcomm, ← relComp_assoc, hG.relComp_eq_top]
    exact eq_top_iff.mpr (le_relComp_of_isReflRel_right ⊤ F'.isRefl)

/-- Dual closure of complementary factor relations in a Barr-exact Jónsson category: if
`AreComplementaryFactorRels F F'` and `AreComplementaryFactorRels G G'` hold, then
`EqRel.ofRelCompComm F G ...` (`F ∘ G`) and `F' ⊓ G'` are complementary factor relations. -/
theorem AreComplementaryFactorRels.relComp_inf_of_isBarrExact_of_exists_isJonssonCategory
    (hExact : IsBarrExact C) (hJ : ∃ n : ℕ, IsJonssonCategory C n) {A : C}
    {F F' G G' : EqRel A} (hF : AreComplementaryFactorRels F F')
    (hG : AreComplementaryFactorRels G G') :
    AreComplementaryFactorRels
      (EqRel.ofRelCompComm F G
        ((isFactorPermutable_of_exists_isJonssonCategory hJ).relComp_comm_of_isFactorRel
          hF.isFactorRel_left G))
      (F' ⊓ G') :=
  (hF.symm.inf_relComp_of_isBarrExact_of_exists_isJonssonCategory hExact hJ hG.symm).symm

/-- Binary meet of bundled factor relations `F, G : FactorRel A` in a Barr-exact Jónsson category,
with underlying equivalence relation `F.eqRel ⊓ G.eqRel`. -/
noncomputable def FactorRel.inf (hExact : IsBarrExact C) (hJ : ∃ n : ℕ, IsJonssonCategory C n)
    {A : C} (F G : FactorRel A) : FactorRel A where
  eqRel := F.eqRel ⊓ G.eqRel
  isFactor :=
    (F.isFactor.choose_spec.inf_relComp_of_isBarrExact_of_exists_isJonssonCategory hExact hJ
      G.isFactor.choose_spec).isFactorRel_left

/-- Binary join of bundled factor relations `F, G : FactorRel A` in a Barr-exact Jónsson category,
given by relational composition `relComp F.eqRel.rel G.eqRel.rel`. -/
noncomputable def FactorRel.sup (hExact : IsBarrExact C) (hJ : ∃ n : ℕ, IsJonssonCategory C n)
    {A : C} (F G : FactorRel A) : FactorRel A where
  eqRel := EqRel.ofRelCompComm F.eqRel G.eqRel
    ((isFactorPermutable_of_exists_isJonssonCategory hJ).relComp_comm_of_isFactorRel
      F.isFactor G.eqRel)
  isFactor :=
    (F.isFactor.choose_spec.relComp_inf_of_isBarrExact_of_exists_isJonssonCategory hExact hJ
      G.isFactor.choose_spec).isFactorRel_left

/-- Chosen complementary factor relation of `F : FactorRel A`. -/
noncomputable def FactorRel.compl {A : C} (F : FactorRel A) : FactorRel A where
  eqRel := F.isFactor.choose
  isFactor := F.isFactor.choose_spec.isFactorRel_right

@[simp, grind =]
lemma FactorRel.inf_eqRel (hExact : IsBarrExact C) (hJ : ∃ n : ℕ, IsJonssonCategory C n)
    {A : C} (F G : FactorRel A) : (F.inf hExact hJ G).eqRel = F.eqRel ⊓ G.eqRel := rfl

@[simp, grind =]
lemma FactorRel.sup_rel (hExact : IsBarrExact C) (hJ : ∃ n : ℕ, IsJonssonCategory C n)
    {A : C} (F G : FactorRel A) :
    (F.sup hExact hJ G).eqRel.rel = relComp F.eqRel.rel G.eqRel.rel := rfl

lemma FactorRel.areComplementaryFactorRels_compl {A : C} (F : FactorRel A) :
    AreComplementaryFactorRels F.eqRel F.compl.eqRel :=
  F.isFactor.choose_spec

/-- The set of factor relations `FactorRel A` on any object `A` of a Barr-exact Jónsson category
forms a `BooleanAlgebra` under intersection `⊓` (`F.eqRel ⊓ G.eqRel`) and relational composition
`⊔` (`relComp F.eqRel.rel G.eqRel.rel`), extending `FactorRel.instBoundedOrder`. -/
@[instance_reducible]
noncomputable def FactorRel.booleanAlgebra (hExact : IsBarrExact C)
    (hJ : ∃ n : ℕ, IsJonssonCategory C n) (A : C) : BooleanAlgebra (FactorRel A) where
  __ := FactorRel.instPartialOrder
  __ := FactorRel.instBoundedOrder
  inf := FactorRel.inf hExact hJ
  inf_le_left _ _ := FactorRel.le_def.mpr inf_le_left
  inf_le_right _ _ := FactorRel.le_def.mpr inf_le_right
  le_inf _ _ _ h₁ h₂ := FactorRel.le_def.mpr (le_inf h₁ h₂)
  sup := FactorRel.sup hExact hJ
  le_sup_left F G := FactorRel.le_def.mpr (EqRel.le_ofRelCompComm_left F.eqRel G.eqRel
    ((isFactorPermutable_of_exists_isJonssonCategory hJ).relComp_comm_of_isFactorRel
      F.isFactor G.eqRel))
  le_sup_right F G := FactorRel.le_def.mpr (EqRel.le_ofRelCompComm_right F.eqRel G.eqRel
    ((isFactorPermutable_of_exists_isJonssonCategory hJ).relComp_comm_of_isFactorRel
      F.isFactor G.eqRel))
  sup_le F G H h₁ h₂ := FactorRel.le_def.mpr
    ((EqRel.ofRelCompComm_le_iff F.eqRel G.eqRel
      ((isFactorPermutable_of_exists_isJonssonCategory hJ).relComp_comm_of_isFactorRel
        F.isFactor G.eqRel) H.eqRel).mpr ⟨h₁, h₂⟩)
  le_sup_inf F G H :=
    (factorRel_relComp_inf_of_exists_isJonssonCategory hJ F.isFactor G.eqRel H.eqRel).le
  compl := FactorRel.compl
  sdiff F G := FactorRel.inf hExact hJ F G.compl
  himp F G := FactorRel.sup hExact hJ G F.compl
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  inf_compl_le_bot F := F.areComplementaryFactorRels_compl.inf_eq_bot.le
  top_le_sup_compl F := F.areComplementaryFactorRels_compl.relComp_eq_top.ge

/-- In `FactorRel.booleanAlgebra hExact hJ A`, `(F ⊓ G).eqRel = F.eqRel ⊓ G.eqRel`. -/
theorem FactorRel.booleanAlgebra_inf_eqRel (hExact : IsBarrExact C)
    (hJ : ∃ n : ℕ, IsJonssonCategory C n) {A : C} (F G : FactorRel A) :
    (let _ := FactorRel.booleanAlgebra hExact hJ A; (F ⊓ G).eqRel) = F.eqRel ⊓ G.eqRel := rfl

/-- In `FactorRel.booleanAlgebra hExact hJ A`,
`(F ⊔ G).eqRel.rel = relComp F.eqRel.rel G.eqRel.rel`. -/
theorem FactorRel.booleanAlgebra_sup_rel (hExact : IsBarrExact C)
    (hJ : ∃ n : ℕ, IsJonssonCategory C n) {A : C} (F G : FactorRel A) :
    (let _ := FactorRel.booleanAlgebra hExact hJ A; (F ⊔ G).eqRel.rel) =
      relComp F.eqRel.rel G.eqRel.rel := rfl

/-- In `FactorRel.booleanAlgebra hExact hJ A`, `F.eqRel` and `Fᶜ.eqRel` are complementary factor
relations on `A`. -/
theorem FactorRel.booleanAlgebra_areComplementaryFactorRels_compl (hExact : IsBarrExact C)
    (hJ : ∃ n : ℕ, IsJonssonCategory C n) {A : C} (F : FactorRel A) :
    AreComplementaryFactorRels F.eqRel
      (let _ := FactorRel.booleanAlgebra hExact hJ A; Fᶜ.eqRel) :=
  F.areComplementaryFactorRels_compl

end BarrExactFactorBooleanAlgebra

/-! ### Non-degenerate joint witness on `(Type u)ᵒᵖ` -/

section TypeOpBarrExactBenchmark

private lemma regular_type_op_aux : Regular (Type u)ᵒᵖ where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ g _ g'} hpb hreg ↦ by
    rw [MorphismProperty.regularEpi_iff, ← isRegularMono_unop_iff_isRegularEpi] at hreg ⊢
    have : IsRegularMono g.unop := hreg
    have : Mono g'.unop := Adhesive.mono_of_isPushout_of_mono_right hpb.unop
    exact IsRegularMonoCategory.regularMonoOfMono g'.unop⟩

/-- The opposite category `(Type u)ᵒᵖ` of types is Barr-exact: it is regular and every internal
equivalence relation on `Opposite.op X` is the kernel pair of the opposite of the subtype inclusion
`{x : X | r₁.unop x = r₂.unop x} ↪ X`. -/
theorem isBarrExact_type_op : IsBarrExact (Type u)ᵒᵖ := by
  refine ⟨⟨regular_type_op_aux⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
  let a₁ : X.unop ⟶ R.unop := r₁.unop
  let a₂ : X.unop ⟶ R.unop := r₂.unop
  let φ : R.unop ⟶ X.unop := δ.unop
  have hφ₁ : ∀ x : X.unop, φ (a₁ x) = x :=
    fun x ↦ ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hδ₁) x
  have hφ₂ : ∀ x : X.unop, φ (a₂ x) = x :=
    fun x ↦ ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hδ₂) x
  let S : Set X.unop := {x : X.unop | a₁ x = a₂ x}
  let f : X ⟶ Opposite.op S := (TypeCat.ofHom (Subtype.val : S → X.unop)).op
  have hw : r₁ ≫ f = r₂ ≫ f := Quiver.Hom.unop_inj (by ext ⟨x, hx⟩; exact hx)
  classical
  let liftFn (s : PullbackCone f f) : s.pt ⟶ R :=
    (TypeCat.ofHom fun q : R.unop ↦
      if ∃ x : X.unop, a₁ x = q then s.fst.unop (φ q) else s.snd.unop (φ q)).op
  have hfac₁ (s : PullbackCone f f) : liftFn s ≫ r₁ = s.fst := by
    apply Quiver.Hom.unop_inj
    ext x
    have hx : ∃ x' : X.unop, a₁ x' = a₁ x := ⟨x, rfl⟩
    change (if ∃ x' : X.unop, a₁ x' = a₁ x then s.fst.unop (φ (a₁ x))
      else s.snd.unop (φ (a₁ x))) = s.fst.unop x
    simp only [hx, ↓reduceIte, hφ₁]
  have hfac₂ (s : PullbackCone f f) : liftFn s ≫ r₂ = s.snd := by
    apply Quiver.Hom.unop_inj
    ext x
    change (if ∃ x' : X.unop, a₁ x' = a₂ x then s.fst.unop (φ (a₂ x))
      else s.snd.unop (φ (a₂ x))) = s.snd.unop x
    by_cases hx : ∃ x' : X.unop, a₁ x' = a₂ x
    · obtain ⟨x', hx'⟩ := hx
      have hxx : x' = x := by rw [← hφ₁ x', hx', hφ₂ x]
      have hxS : x ∈ S := hxx ▸ hx'
      have hcond : s.fst.unop x = s.snd.unop x :=
        ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop s.condition) ⟨x, hxS⟩
      have hx₀ : ∃ x'' : X.unop, a₁ x'' = a₂ x := ⟨x', hx'⟩
      simp only [hx₀, ↓reduceIte, hφ₂, hcond]
    · simp only [hx, ↓reduceIte, hφ₂]
  exact ⟨Opposite.op S, f, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw liftFn hfac₁ hfac₂
    (fun s m hm₁ hm₂ ↦ hr.hom_ext (hm₁.trans (hfac₁ s).symm) (hm₂.trans (hfac₂ s).symm))⟩⟩⟩

/-- Joint intended-domain non-vacuity witness: `(Type u)ᵒᵖ` is simultaneously a Barr-exact category
and a Jónsson regular category of order `1`, and on `Opposite.op (ULift.{u} Bool)` its Boolean
algebra of factor relations admits a strictly intermediate element `F` (`F ≠ ⊥`, `F ≠ ⊤`, `F ≠ Fᶜ`,
`F ⊓ Fᶜ = ⊥`, `F ⊔ Fᶜ = ⊤`), separating `⊥`, `F`, `Fᶜ`, and `⊤`. -/
theorem exists_isBarrExact_isJonssonCategory_strict_factorRel_type_op :
    IsBarrExact (Type u)ᵒᵖ ∧
      ∃ (hReg : Regular (Type u)ᵒᵖ) (hJ : ∃ n : ℕ, @IsJonssonCategory (Type u)ᵒᵖ _ hReg n)
        (F : FactorRel (Opposite.op (ULift.{u} Bool))),
        F ≠ ⊥ ∧ F ≠ ⊤ ∧
          (let _ := @FactorRel.booleanAlgebra (Type u)ᵒᵖ _ hReg isBarrExact_type_op hJ
            (Opposite.op (ULift.{u} Bool))
           F ≠ Fᶜ ∧ F ⊓ Fᶜ = ⊥ ∧ F ⊔ Fᶜ = ⊤) := by
  obtain ⟨hReg, hJ1, _, _⟩ := exists_regular_isJonssonCategory_one_not_zero_type_op.{u}
  have hJ : ∃ n : ℕ, @IsJonssonCategory (Type u)ᵒᵖ _ hReg n := ⟨1, hJ1 le_rfl⟩
  let p₁ : Opposite.op (ULift.{u} Bool) ⟶ Opposite.op PUnit.{u + 1} :=
    (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ ULift.up true).op
  let p₂ : Opposite.op (ULift.{u} Bool) ⟶ Opposite.op PUnit.{u + 1} :=
    (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ ULift.up false).op
  have hc : IsLimit (BinaryFan.mk p₁ p₂) :=
    BinaryFan.IsLimit.mk _
      (fun {W} f₁ f₂ ↦ (TypeCat.ofHom fun b : ULift.{u} Bool ↦
        if b.down then f₁.unop PUnit.unit else f₂.unop PUnit.unit).op)
      (fun {W} _ _ ↦ Quiver.Hom.unop_inj (by ext ⟨⟩; rfl))
      (fun {W} _ _ ↦ Quiver.Hom.unop_inj (by ext ⟨⟩; rfl))
      (fun {W} f₁ f₂ m hm₁ hm₂ ↦ Quiver.Hom.unop_inj (by
        ext ⟨b⟩
        cases b
        · exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hm₂) PUnit.unit
        · exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hm₁) PUnit.unit))
  let F : FactorRel (Opposite.op (ULift.{u} Bool)) :=
    ⟨EqRel.kerPair p₁, (AreComplementaryFactorRels.of_isLimit_binaryFan hc).isFactorRel_left⟩
  have hF_ne_bot : F ≠ ⊥ := by
    intro hEq
    let α : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun x ↦ x
    let β : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
    have hRel : Relates F.eqRel.rel α.op β.op :=
      (relates_kerPairRel_iff p₁ α.op β.op).mpr (Quiver.Hom.unop_inj (by ext ⟨⟩; rfl))
    rw [hEq, FactorRel.bot_eqRel, EqRel.bot_rel, relates_diagRel_iff] at hRel
    have hfg : α = β := congrArg Quiver.Hom.unop hRel
    have hfalse : (ULift.up false : ULift.{u} Bool) = ULift.up true :=
      ConcreteCategory.congr_hom hfg (ULift.up false : ULift.{u} Bool)
    exact Bool.false_ne_true (ULift.up.inj hfalse)
  have hF_ne_top : F ≠ ⊤ := by
    intro hEq
    let α : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun x ↦ x
    let β : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up false
    have hRel : Relates (⊤ : FactorRel (Opposite.op (ULift.{u} Bool))).eqRel.rel α.op β.op :=
      top_relates _ _
    rw [← hEq, EqRel.kerPair_rel, relates_kerPairRel_iff] at hRel
    have htrue : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
      ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hRel) PUnit.unit
    exact Bool.false_ne_true (ULift.up.inj htrue).symm
  refine ⟨isBarrExact_type_op, hReg, hJ, F, hF_ne_bot, hF_ne_top, ?_⟩
  let _ : BooleanAlgebra (FactorRel (Opposite.op (ULift.{u} Bool))) :=
    @FactorRel.booleanAlgebra (Type u)ᵒᵖ _ hReg isBarrExact_type_op hJ
      (Opposite.op (ULift.{u} Bool))
  refine ⟨fun hFc ↦ hF_ne_bot ?_, inf_compl_eq_bot, sup_compl_eq_top⟩
  calc F
    _ = F ⊓ F := (inf_idem F).symm
    _ = F ⊓ Fᶜ := by nth_rw 2 [hFc]
    _ = ⊥ := inf_compl_eq_bot

end TypeOpBarrExactBenchmark

end Papers.arxiv_2401_05325
