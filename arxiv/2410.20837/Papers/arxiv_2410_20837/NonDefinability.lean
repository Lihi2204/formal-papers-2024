module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Gruszczyński, Zhiguang Zhao, "Hybrid
   logic for strict betweenness", arXiv:2410.20837 (v1), https://arxiv.org/abs/2410.20837v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20837.Betweenness
public import Papers.arxiv_2410_20837.HybridSyntax
public import Papers.arxiv_2410_20837.FrameConstructions
public import Papers.arxiv_2410_20837.GoldblattThomason

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# Modal and Hybrid Non-Definability of Betweenness Frame Classes

This module formalizes Section 4.2 of Gruszczyński--Zhao (`arXiv:2410.20837v1`), proving that the
individual strict betweenness frame classes `(B1)`, `(B3)`--`(B6)`, as well as `LBWE` and `DLBWE`,
are not modally definable in $\mathcal{L}_\beta$, and that the density frame class `(B8)` is not
definable in $\mathcal{H}_\beta(@)$, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `b1FrameClass`--`b8FrameClass`, `b6FullFrameClass`: classes of `betaType`-frames satisfying each
  individual strict betweenness condition, together with `isFOSentenceFrameClass_*` and
  `isElementaryFrameClass_*` witnesses.
- `not_isModalDefinableOn_b1FrameClass`, `not_isModalDefinableOn_b3FrameClass`,
  `not_isModalDefinableOn_b4FrameClass`, `not_isModalDefinableOn_b5FrameClass`,
  `not_isModalDefinableOn_b6FullFrameClass`, `not_isModalDefinableOn_b6FrameClass`,
  `not_isHybridAtDefinableOn_b8FrameClass`, `not_isModalDefinableOn_b8FrameClass`,
  `non_definability_betweenness_axioms`: negative modal and `@`-hybrid definability theorems.
- `isBoundedMorphism_const_reflexiveSingleton_of_isB7`, `not_isModalDefinableOn_dlbweFrameClass`,
  `not_isModalDefinableOn_lbweFrameClass`: surjective bounded morphisms onto the reflexive
  singleton frame and modal non-definability of `DLBWE` and `LBWE`.

## Source correspondence

- Section 4.2, Theorem 4.15 (`\label{th:non-definability}`, `main.tex:628-725`, including Figure 1
  `\label{fig:enter-label}` at `main.tex:647-704` and standalone 6-disjunct linearity at
  `main.tex:715-720`): `not_isModalDefinableOn_b1FrameClass`,
  `not_isModalDefinableOn_b3FrameClass`, `not_isModalDefinableOn_b4FrameClass`,
  `not_isModalDefinableOn_b5FrameClass`, `not_isModalDefinableOn_b6FullFrameClass`,
  `not_isModalDefinableOn_b6FrameClass`, `not_isHybridAtDefinableOn_b8FrameClass`,
  `not_isModalDefinableOn_b8FrameClass`, and `non_definability_betweenness_axioms`.
- Section 4.2, Corollary 4.16 (`main.tex:729-737`):
  `isBoundedMorphism_const_reflexiveSingleton_of_isB7`,
  `not_isModalDefinableOn_dlbweFrameClass`, and `not_isModalDefinableOn_lbweFrameClass`.

## Formalization Notes

None in Section 4.2. Both the standalone 6-disjunct linearity condition (`b6FullFrameClass`)
introduced in Section 4.2 and the 3-disjunct condition (`b6FrameClass`) are proved modally
undefinable via binary disjoint unions.
-/

public section

namespace Papers.arxiv_2410_20837

open FirstOrder FirstOrder.Language

universe u v v' w

/-! ### Individual betweenness frame classes and first-order definability -/

section IndividualFrameClasses

/-- Class of `betaType`-frames whose ternary relation satisfies strictness (`IsB1`). -/
def b1FrameClass : Set (Frame.{0, w} betaType) := {F | IsB1 F.toBetweenness}
theorem b1FrameClass_def :
    b1FrameClass.{w} = {F : Frame.{0, w} betaType | IsB1 F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b1FrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b1FrameClass ↔ IsB1 F.toBetweenness := by rfl

/-- Class of `betaType`-frames whose ternary relation satisfies outer symmetry (`IsB2`). -/
def b2FrameClass : Set (Frame.{0, w} betaType) := {F | IsB2 F.toBetweenness}
theorem b2FrameClass_def :
    b2FrameClass.{w} = {F : Frame.{0, w} betaType | IsB2 F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b2FrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b2FrameClass ↔ IsB2 F.toBetweenness := by rfl

/-- Class of `betaType`-frames whose ternary relation satisfies second-third asymmetry (`IsB3`). -/
def b3FrameClass : Set (Frame.{0, w} betaType) := {F | IsB3 F.toBetweenness}
theorem b3FrameClass_def :
    b3FrameClass.{w} = {F : Frame.{0, w} betaType | IsB3 F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b3FrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b3FrameClass ↔ IsB3 F.toBetweenness := by rfl

/-- Class of `betaType`-frames whose ternary relation satisfies outer transitivity (`IsB4`). -/
def b4FrameClass : Set (Frame.{0, w} betaType) := {F | IsB4 F.toBetweenness}
theorem b4FrameClass_def :
    b4FrameClass.{w} = {F : Frame.{0, w} betaType | IsB4 F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b4FrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b4FrameClass ↔ IsB4 F.toBetweenness := by rfl

/-- Class of `betaType`-frames whose ternary relation satisfies inner transitivity (`IsB5`). -/
def b5FrameClass : Set (Frame.{0, w} betaType) := {F | IsB5 F.toBetweenness}
theorem b5FrameClass_def :
    b5FrameClass.{w} = {F : Frame.{0, w} betaType | IsB5 F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b5FrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b5FrameClass ↔ IsB5 F.toBetweenness := by rfl

/-- Class of `betaType`-frames whose ternary relation satisfies three-disjunct linearity
(`IsB6`). -/
def b6FrameClass : Set (Frame.{0, w} betaType) := {F | IsB6 F.toBetweenness}
theorem b6FrameClass_def :
    b6FrameClass.{w} = {F : Frame.{0, w} betaType | IsB6 F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b6FrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b6FrameClass ↔ IsB6 F.toBetweenness := by rfl

/-- Class of `betaType`-frames whose ternary relation satisfies standalone six-disjunct linearity
(`IsB6Full`). -/
def b6FullFrameClass : Set (Frame.{0, w} betaType) := {F | IsB6Full F.toBetweenness}
theorem b6FullFrameClass_def :
    b6FullFrameClass.{w} = {F : Frame.{0, w} betaType | IsB6Full F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b6FullFrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b6FullFrameClass ↔ IsB6Full F.toBetweenness := by rfl

/-- Class of `betaType`-frames whose ternary relation satisfies unboundedness (`IsB7`). -/
def b7FrameClass : Set (Frame.{0, w} betaType) := {F | IsB7 F.toBetweenness}
theorem b7FrameClass_def :
    b7FrameClass.{w} = {F : Frame.{0, w} betaType | IsB7 F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b7FrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b7FrameClass ↔ IsB7 F.toBetweenness := by rfl

/-- Class of `betaType`-frames whose ternary relation satisfies density (`IsB8`). -/
def b8FrameClass : Set (Frame.{0, w} betaType) := {F | IsB8 F.toBetweenness}
theorem b8FrameClass_def :
    b8FrameClass.{w} = {F : Frame.{0, w} betaType | IsB8 F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_b8FrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ b8FrameClass ↔ IsB8 F.toBetweenness := by rfl

private def foBetaSym : (frameLanguage betaType).Relations 3 := ⟨PUnit.unit, rfl⟩
private def foBet {α : Type} (a b c : α) : (frameLanguage betaType).Formula α :=
  Relations.formula foBetaSym ![Term.var b, Term.var a, Term.var c]
private def foEq {α : Type} (a b : α) : (frameLanguage betaType).Formula α :=
  Term.equal (Term.var a) (Term.var b)

private theorem realize_foBet (F : Frame.{0, w} betaType) {α : Type} (a b c : α)
    (v : α → F.World) : @Formula.Realize (frameLanguage betaType) F.World F.toStructure α
      (foBet a b c) v ↔ F.toBetweenness (v a) (v b) (v c) := by
  let _ := F.toStructure; rw [foBet, Formula.realize_rel, Frame.relMap_iff]
  have hargs : (fun j : Fin 2 ↦ Term.realize (L := frameLanguage betaType) v
      ((![Term.var b, Term.var a, Term.var c] : Fin 3 → (frameLanguage betaType).Term α)
        ⟨j.1 + 1, by omega⟩)) = ![v a, v c] := funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  rw [hargs]; rfl

private theorem realize_foEq (F : Frame.{0, w} betaType) {α : Type} (a b : α) (v : α → F.World) :
    @Formula.Realize (frameLanguage betaType) F.World F.toStructure α (foEq a b) v ↔ v a = v b :=
  by let _ := F.toStructure; rw [foEq, Formula.realize_equal, Term.realize_var, Term.realize_var]

private noncomputable def foUniv {β : Type} [Finite β]
    (φ : (frameLanguage betaType).Formula β) : (frameLanguage betaType).Sentence :=
  Formula.iAlls β (φ.relabel Sum.inr)

private theorem realize_foUniv (F : Frame.{0, w} betaType) {β : Type} [Finite β]
    (φ : (frameLanguage betaType).Formula β) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure (foUniv φ) ↔
      ∀ v : β → F.World, @Formula.Realize (frameLanguage betaType) F.World F.toStructure β φ v := by
  let _ := F.toStructure; rw [foUniv, Sentence.Realize, Formula.realize_iAlls]
  exact forall_congr' fun v ↦ by rw [Formula.realize_relabel]; rfl

private noncomputable def foSentB1 : (frameLanguage betaType).Sentence := foUniv (β := Fin 3)
  ((foBet 0 1 2).imp ((foEq 0 1).not ⊓ ((foEq 0 2).not ⊓ (foEq 1 2).not)))
private noncomputable def foSentB2 : (frameLanguage betaType).Sentence :=
  foUniv (β := Fin 3) ((foBet 0 1 2).imp (foBet 2 1 0))
private noncomputable def foSentB3 : (frameLanguage betaType).Sentence :=
  foUniv (β := Fin 3) ((foBet 0 1 2).imp (foBet 0 2 1).not)
private noncomputable def foSentB4 : (frameLanguage betaType).Sentence :=
  foUniv (β := Fin 4) ((foBet 0 1 2).imp ((foBet 1 2 3).imp (foBet 0 1 3)))
private noncomputable def foSentB5 : (frameLanguage betaType).Sentence :=
  foUniv (β := Fin 4) ((foBet 0 1 2).imp ((foBet 1 3 2).imp (foBet 0 1 3)))
private noncomputable def foSentB6 : (frameLanguage betaType).Sentence :=
  foUniv (β := Fin 3) (((foEq 0 1).not ⊓ ((foEq 0 2).not ⊓ (foEq 1 2).not)).imp
    (foBet 0 1 2 ⊔ (foBet 0 2 1 ⊔ foBet 1 0 2)))
private noncomputable def foSentB6Full : (frameLanguage betaType).Sentence :=
  foUniv (β := Fin 3) (((foEq 0 1).not ⊓ ((foEq 0 2).not ⊓ (foEq 1 2).not)).imp
    (foBet 0 1 2 ⊔ (foBet 0 2 1 ⊔ (foBet 1 0 2 ⊔
      (foBet 1 2 0 ⊔ (foBet 2 0 1 ⊔ foBet 2 1 0))))))
private noncomputable def foSentB7 : (frameLanguage betaType).Sentence :=
  foUniv (β := Unit) (Formula.iExs (Fin 2) (foBet (Sum.inr 0) (Sum.inl ()) (Sum.inr 1)))
private noncomputable def foSentB8 : (frameLanguage betaType).Sentence := foUniv (β := Fin 2)
  ((foEq 0 1).not.imp (Formula.iExs Unit (foBet (Sum.inl 0) (Sum.inr ()) (Sum.inl 1))))

/-- The strictness frame class `b1FrameClass` is defined by a single first-order sentence. -/
theorem isFOSentenceFrameClass_b1FrameClass : IsFOSentenceFrameClass (b1FrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB1, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [mem_b1FrameClass_iff, foSentB1, realize_foUniv F, isB1_iff]
  have hF (v : Fin 3 → F.World) :
      ((foBet 0 1 2).imp ((foEq 0 1).not ⊓ ((foEq 0 2).not ⊓ (foEq 1 2).not))).Realize v ↔
        (F.toBetweenness (v 0) (v 1) (v 2) → PairwiseDistinct (v 0) (v 1) (v 2)) := by
    rw [Formula.realize_imp, realize_foBet F, Formula.realize_inf, Formula.realize_inf,
      Formula.realize_not, Formula.realize_not, Formula.realize_not, realize_foEq F,
      realize_foEq F, realize_foEq F, pairwiseDistinct_iff]
  simp only [hF]; exact ⟨fun h xs ↦ h (xs 0) (xs 1) (xs 2), fun h x y z ↦ h ![x, y, z]⟩

/-- The strictness frame class `b1FrameClass` is elementary. -/
theorem isElementaryFrameClass_b1FrameClass : IsElementaryFrameClass (b1FrameClass.{w}) :=
  isFOSentenceFrameClass_b1FrameClass.isElementaryFrameClass

/-- The outer-symmetry frame class `b2FrameClass` is defined by a single first-order sentence. -/
theorem isFOSentenceFrameClass_b2FrameClass : IsFOSentenceFrameClass (b2FrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB2, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [mem_b2FrameClass_iff, foSentB2, realize_foUniv F, isB2_iff]
  simp only [Formula.realize_imp, realize_foBet F]
  exact ⟨fun h xs ↦ h (xs 0) (xs 1) (xs 2), fun h x y z ↦ h ![x, y, z]⟩

/-- The outer-symmetry frame class `b2FrameClass` is elementary. -/
theorem isElementaryFrameClass_b2FrameClass : IsElementaryFrameClass (b2FrameClass.{w}) :=
  isFOSentenceFrameClass_b2FrameClass.isElementaryFrameClass

/-- The asymmetry frame class `b3FrameClass` is defined by a single first-order sentence. -/
theorem isFOSentenceFrameClass_b3FrameClass : IsFOSentenceFrameClass (b3FrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB3, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [mem_b3FrameClass_iff, foSentB3, realize_foUniv F, isB3_iff]
  simp only [Formula.realize_imp, Formula.realize_not, realize_foBet F]
  exact ⟨fun h xs ↦ h (xs 0) (xs 1) (xs 2), fun h x y z ↦ h ![x, y, z]⟩

/-- The asymmetry frame class `b3FrameClass` is elementary. -/
theorem isElementaryFrameClass_b3FrameClass : IsElementaryFrameClass (b3FrameClass.{w}) :=
  isFOSentenceFrameClass_b3FrameClass.isElementaryFrameClass

/-- The outer-transitivity frame class `b4FrameClass` is defined by a single first-order
sentence. -/
theorem isFOSentenceFrameClass_b4FrameClass : IsFOSentenceFrameClass (b4FrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB4, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [mem_b4FrameClass_iff, foSentB4, realize_foUniv F, isB4_iff]
  simp only [Formula.realize_imp, realize_foBet F]
  exact ⟨fun h xs ↦ h (xs 0) (xs 1) (xs 2) (xs 3), fun h x y z u ↦ h ![x, y, z, u]⟩

/-- The outer-transitivity frame class `b4FrameClass` is elementary. -/
theorem isElementaryFrameClass_b4FrameClass : IsElementaryFrameClass (b4FrameClass.{w}) :=
  isFOSentenceFrameClass_b4FrameClass.isElementaryFrameClass

/-- The inner-transitivity frame class `b5FrameClass` is defined by a single first-order
sentence. -/
theorem isFOSentenceFrameClass_b5FrameClass : IsFOSentenceFrameClass (b5FrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB5, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [mem_b5FrameClass_iff, foSentB5, realize_foUniv F, isB5_iff]
  simp only [Formula.realize_imp, realize_foBet F]
  exact ⟨fun h xs ↦ h (xs 0) (xs 1) (xs 2) (xs 3), fun h x y z u ↦ h ![x, y, z, u]⟩

/-- The inner-transitivity frame class `b5FrameClass` is elementary. -/
theorem isElementaryFrameClass_b5FrameClass : IsElementaryFrameClass (b5FrameClass.{w}) :=
  isFOSentenceFrameClass_b5FrameClass.isElementaryFrameClass

/-- The three-disjunct linearity frame class `b6FrameClass` is defined by a single first-order
sentence. -/
theorem isFOSentenceFrameClass_b6FrameClass : IsFOSentenceFrameClass (b6FrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB6, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [mem_b6FrameClass_iff, foSentB6, realize_foUniv F, isB6_iff]
  have hF (v : Fin 3 → F.World) :
      (((foEq 0 1).not ⊓ ((foEq 0 2).not ⊓ (foEq 1 2).not)).imp
        (foBet 0 1 2 ⊔ (foBet 0 2 1 ⊔ foBet 1 0 2))).Realize v ↔
        (PairwiseDistinct (v 0) (v 1) (v 2) → F.toBetweenness (v 0) (v 1) (v 2) ∨
          F.toBetweenness (v 0) (v 2) (v 1) ∨ F.toBetweenness (v 1) (v 0) (v 2)) := by
    rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
      Formula.realize_not, Formula.realize_not, realize_foEq F, realize_foEq F, realize_foEq F,
      Formula.realize_sup, Formula.realize_sup, realize_foBet F, realize_foBet F,
      realize_foBet F, pairwiseDistinct_iff]
  simp only [hF]; exact ⟨fun h xs ↦ h (xs 0) (xs 1) (xs 2), fun h x y z ↦ h ![x, y, z]⟩

/-- The three-disjunct linearity frame class `b6FrameClass` is elementary. -/
theorem isElementaryFrameClass_b6FrameClass : IsElementaryFrameClass (b6FrameClass.{w}) :=
  isFOSentenceFrameClass_b6FrameClass.isElementaryFrameClass

/-- The six-disjunct linearity frame class `b6FullFrameClass` is defined by a single first-order
sentence. -/
theorem isFOSentenceFrameClass_b6FullFrameClass :
    IsFOSentenceFrameClass (b6FullFrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB6Full, fun F ↦ ?_⟩
  let _ := F.toStructure
  rw [mem_b6FullFrameClass_iff, foSentB6Full, realize_foUniv F, isB6Full_iff]
  have hF (v : Fin 3 → F.World) :
      (((foEq 0 1).not ⊓ ((foEq 0 2).not ⊓ (foEq 1 2).not)).imp
        (foBet 0 1 2 ⊔ (foBet 0 2 1 ⊔ (foBet 1 0 2 ⊔
          (foBet 1 2 0 ⊔ (foBet 2 0 1 ⊔ foBet 2 1 0)))))).Realize v ↔
        (PairwiseDistinct (v 0) (v 1) (v 2) →
          F.toBetweenness (v 0) (v 1) (v 2) ∨ F.toBetweenness (v 0) (v 2) (v 1) ∨
          F.toBetweenness (v 1) (v 0) (v 2) ∨ F.toBetweenness (v 1) (v 2) (v 0) ∨
          F.toBetweenness (v 2) (v 0) (v 1) ∨ F.toBetweenness (v 2) (v 1) (v 0)) := by
    rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
      Formula.realize_not, Formula.realize_not, realize_foEq F, realize_foEq F, realize_foEq F,
      Formula.realize_sup, Formula.realize_sup, Formula.realize_sup, Formula.realize_sup,
      Formula.realize_sup, realize_foBet F, realize_foBet F, realize_foBet F, realize_foBet F,
      realize_foBet F, realize_foBet F, pairwiseDistinct_iff]
  simp only [hF]; exact ⟨fun h xs ↦ h (xs 0) (xs 1) (xs 2), fun h x y z ↦ h ![x, y, z]⟩

/-- The six-disjunct linearity frame class `b6FullFrameClass` is elementary. -/
theorem isElementaryFrameClass_b6FullFrameClass : IsElementaryFrameClass (b6FullFrameClass.{w}) :=
  isFOSentenceFrameClass_b6FullFrameClass.isElementaryFrameClass

/-- The unboundedness frame class `b7FrameClass` is defined by a single first-order sentence. -/
theorem isFOSentenceFrameClass_b7FrameClass : IsFOSentenceFrameClass (b7FrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB7, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [mem_b7FrameClass_iff, foSentB7, realize_foUniv F, isB7_iff]
  simp only [Formula.realize_iExs, realize_foBet F, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h v ↦ let ⟨x, z, hB⟩ := h (v ()); ⟨![x, z], hB⟩,
    fun h y ↦ let ⟨w, hw⟩ := h (fun _ ↦ y); ⟨w 0, w 1, hw⟩⟩

/-- The unboundedness frame class `b7FrameClass` is elementary. -/
theorem isElementaryFrameClass_b7FrameClass : IsElementaryFrameClass (b7FrameClass.{w}) :=
  isFOSentenceFrameClass_b7FrameClass.isElementaryFrameClass

/-- The density frame class `b8FrameClass` is defined by a single first-order sentence. -/
theorem isFOSentenceFrameClass_b8FrameClass : IsFOSentenceFrameClass (b8FrameClass.{w}) := by
  refine isFOSentenceFrameClass_iff.mpr ⟨foSentB8, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [mem_b8FrameClass_iff, foSentB8, realize_foUniv F, isB8_iff]
  simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_iExs,
    realize_foEq F, realize_foBet F, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h v hv ↦ let ⟨y, hy⟩ := h (v 0) (v 1) hv; ⟨fun _ ↦ y, hy⟩,
    fun h x z hxz ↦ let ⟨w, hw⟩ := h ![x, z] hxz; ⟨w (), hw⟩⟩

/-- The density frame class `b8FrameClass` is elementary. -/
theorem isElementaryFrameClass_b8FrameClass : IsElementaryFrameClass (b8FrameClass.{w}) :=
  isFOSentenceFrameClass_b8FrameClass.isElementaryFrameClass

end IndividualFrameClasses

/-! ### Modal and hybrid non-definability of betweenness frame classes -/

section NonDefinability

/-- From any `betaType`-frame satisfying unboundedness (`IsB7`), the constant map onto the
reflexive singleton frame is a surjective bounded morphism. -/
theorem isBoundedMorphism_const_reflexiveSingleton_of_isB7 {F : Frame.{0, w} betaType}
    (h7 : IsB7 F.toBetweenness) :
    IsBoundedMorphism F (Frame.ofBetweenness (fun _ _ _ : ULift.{w} Unit ↦ True))
      (fun _ ↦ ULift.up ()) ∧
      Function.Surjective (fun _ : F.World ↦ ULift.up ()) := by
  refine ⟨⟨fun _ _ _ _ ↦ trivial, fun Δ w ys _ ↦ ?_⟩,
    fun ⟨()⟩ ↦ ⟨Classical.arbitrary F.World, rfl⟩⟩
  obtain ⟨⟩ := Δ
  obtain ⟨x, z, hB⟩ := (isB7_iff _).mp h7 w
  exact ⟨![x, z], fun j ↦ by cases ys j with | up u => cases u; rfl, hB⟩

private theorem not_isB1_reflexiveSingleton :
    ¬ IsB1 (fun _ _ _ : ULift.{w} Unit ↦ True) := by
  rw [isB1_iff]
  intro h
  exact ((pairwiseDistinct_iff _ _ _).mp
    (h (ULift.up ()) (ULift.up ()) (ULift.up ()) trivial)).1 rfl

private theorem not_isB3_reflexiveSingleton :
    ¬ IsB3 (fun _ _ _ : ULift.{w} Unit ↦ True) := by
  rw [isB3_iff]
  intro h
  exact h (ULift.up ()) (ULift.up ()) (ULift.up ()) trivial trivial

/-- The strictness frame class `b1FrameClass` is not modally definable in $\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_b1FrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (b1FrameClass.{w}) P Ω := by
  intro hdef
  let B : ULift.{w} (Fin 3) → ULift.{w} (Fin 3) → ULift.{w} (Fin 3) → Prop :=
    fun a b c ↦ PairwiseDistinct a b c
  let F : Frame.{0, w} betaType := Frame.ofBetweenness B
  have hF1 : F ∈ b1FrameClass.{w} := by
    rw [mem_b1FrameClass_iff, Frame.toBetweenness_ofBetweenness, isB1_iff]
    exact fun _ _ _ h ↦ h
  have hF7 : IsB7 F.toBetweenness := by
    have hdec : ∀ y : Fin 3, ∃ x z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z := by decide
    rw [Frame.toBetweenness_ofBetweenness, isB7_iff]
    rintro ⟨y⟩
    obtain ⟨x, z, hxy, hxz, hyz⟩ := hdec y
    exact ⟨ULift.up x, ULift.up z, (pairwiseDistinct_iff _ _ _).mpr
      ⟨fun h ↦ hxy (ULift.up.inj h), fun h ↦ hxz (ULift.up.inj h), fun h ↦ hyz (ULift.up.inj h)⟩⟩
  obtain ⟨hbm, hsurj⟩ := isBoundedMorphism_const_reflexiveSingleton_of_isB7 hF7
  have hG := mem_b1FrameClass_iff.mp (hdef.closed_surjective_boundedMorphism hbm hsurj hF1)
  exact not_isB1_reflexiveSingleton hG

/-- The asymmetry frame class `b3FrameClass` is not modally definable in $\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_b3FrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (b3FrameClass.{w}) P Ω := by
  intro hdef
  let B : ULift.{w} Bool → ULift.{w} Bool → ULift.{w} Bool → Prop :=
    fun a b c ↦ a = b ∧ a ≠ c
  let F : Frame.{0, w} betaType := Frame.ofBetweenness B
  have hF3 : F ∈ b3FrameClass.{w} := by
    rw [mem_b3FrameClass_iff, Frame.toBetweenness_ofBetweenness, isB3_iff]
    rintro a b c ⟨rfl, hac⟩ ⟨rfl, _⟩
    exact hac rfl
  have hF7 : IsB7 F.toBetweenness := by
    rw [Frame.toBetweenness_ofBetweenness, isB7_iff]
    rintro ⟨b⟩
    cases b
    · exact ⟨ULift.up false, ULift.up true, rfl, by decide⟩
    · exact ⟨ULift.up true, ULift.up false, rfl, by decide⟩
  obtain ⟨hbm, hsurj⟩ := isBoundedMorphism_const_reflexiveSingleton_of_isB7 hF7
  have hG := mem_b3FrameClass_iff.mp (hdef.closed_surjective_boundedMorphism hbm hsurj hF3)
  exact not_isB3_reflexiveSingleton hG

private inductive B4LadderWorld : Type
  | x : ℕ → B4LadderWorld
  | y : ℕ → B4LadderWorld
  | z : ℕ → B4LadderWorld
  | u : {m : ℕ // 0 < m} → B4LadderWorld

private inductive B4TargetWorld : Type
  | x | y | z | u

private def b4LadderUSucc (n : ℕ) : B4LadderWorld := .u ⟨n + 1, Nat.succ_pos n⟩

private def b4LadderRel (a b c : B4LadderWorld) : Prop :=
  (∃ n : ℕ, a = .x n ∧ b = .y n ∧ c = .z n) ∨
    (∃ n : ℕ, a = .y (n + 1) ∧ b = .z n ∧ c = b4LadderUSucc n)

private def b4TargetRel (a b c : B4TargetWorld) : Prop :=
  (a = .x ∧ b = .y ∧ c = .z) ∨ (a = .y ∧ b = .z ∧ c = .u)

private def b4ClusterMap : B4LadderWorld → B4TargetWorld
  | .x _ => .x
  | .y _ => .y
  | .z _ => .z
  | .u _ => .u

private theorem isB4_b4LadderRel : IsB4 b4LadderRel := by
  rw [isB4_iff]
  intro a b c d habc hbcd
  rcases habc with ⟨n, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩
  · rcases hbcd with ⟨m, h1, _, _⟩ | ⟨m, h1, h2, _⟩
    · cases h1
    · injection h1 with hnm1
      injection h2 with hnm2
      omega
  · rcases hbcd with ⟨m, h1, _, _⟩ | ⟨m, h1, _, _⟩ <;> cases h1

/-- The outer-transitivity frame class `b4FrameClass` is not modally definable in
$\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_b4FrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (b4FrameClass.{w}) P Ω := by
  intro hdef
  have _ : Nonempty (ULift.{w} B4LadderWorld) := ⟨ULift.up (.x 0)⟩
  have _ : Nonempty (ULift.{w} B4TargetWorld) := ⟨ULift.up .x⟩
  let F : Frame.{0, w} betaType :=
    Frame.ofBetweenness (fun a b c : ULift.{w} B4LadderWorld ↦ b4LadderRel a.down b.down c.down)
  let G : Frame.{0, w} betaType :=
    Frame.ofBetweenness (fun a b c : ULift.{w} B4TargetWorld ↦ b4TargetRel a.down b.down c.down)
  let f : ULift.{w} B4LadderWorld → ULift.{w} B4TargetWorld :=
    fun w ↦ ULift.up (b4ClusterMap w.down)
  have hF4 : F ∈ b4FrameClass.{w} := by
    rw [mem_b4FrameClass_iff, Frame.toBetweenness_ofBetweenness, isB4_iff]
    exact fun a b c d h1 h2 ↦ (isB4_iff _).mp isB4_b4LadderRel a.down b.down c.down d.down h1 h2
  have hbm : IsBoundedMorphism F G f := by
    rw [isBoundedMorphism_ofBetweenness_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ (⟨n, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    · rintro ⟨a'⟩ ⟨w⟩ ⟨c'⟩ (⟨rfl, hfw, rfl⟩ | ⟨rfl, hfw, rfl⟩)
      · cases w with
        | y n => exact ⟨ULift.up (.x n), ULift.up (.z n), rfl, rfl, Or.inl ⟨n, rfl, rfl, rfl⟩⟩
        | x _ | z _ | u _ => cases hfw
      · cases w with
        | z n =>
            exact ⟨ULift.up (.y (n + 1)), ULift.up (b4LadderUSucc n), rfl, rfl,
              Or.inr ⟨n, rfl, rfl, rfl⟩⟩
        | x _ | y _ | u _ => cases hfw
  have hsurj : Function.Surjective f := by
    rintro ⟨t⟩
    cases t
    · exact ⟨ULift.up (.x 0), rfl⟩
    · exact ⟨ULift.up (.y 0), rfl⟩
    · exact ⟨ULift.up (.z 0), rfl⟩
    · exact ⟨ULift.up (b4LadderUSucc 0), rfl⟩
  have hG4 := (mem_b4FrameClass_iff.mp (hdef.closed_surjective_boundedMorphism hbm hsurj hF4))
  rw [Frame.toBetweenness_ofBetweenness, isB4_iff] at hG4
  have hbad := hG4 (ULift.up .x) (ULift.up .y) (ULift.up .z) (ULift.up .u)
    (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
  rcases hbad with ⟨_, _, hzu⟩ | ⟨hxy, _, _⟩ <;> [cases hzu; cases hxy]

private inductive B5SourceWorld : Type
  | x0 | y0 | u0 | z0 | z1

private inductive B5TargetWorld : Type
  | x | y | z | u

private def b5SourceRel (a b c : B5SourceWorld) : Prop :=
  (a = .x0 ∧ b = .y0 ∧ c = .z0) ∨ (a = .y0 ∧ b = .u0 ∧ c = .z1)

private def b5TargetRel (a b c : B5TargetWorld) : Prop :=
  (a = .x ∧ b = .y ∧ c = .z) ∨ (a = .y ∧ b = .u ∧ c = .z)

private def b5Map : B5SourceWorld → B5TargetWorld
  | .x0 => .x
  | .y0 => .y
  | .u0 => .u
  | .z0 => .z
  | .z1 => .z

/-- The inner-transitivity frame class `b5FrameClass` is not modally definable in
$\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_b5FrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (b5FrameClass.{w}) P Ω := by
  intro hdef
  have _ : Nonempty (ULift.{w} B5SourceWorld) := ⟨ULift.up .x0⟩
  have _ : Nonempty (ULift.{w} B5TargetWorld) := ⟨ULift.up .x⟩
  let F : Frame.{0, w} betaType :=
    Frame.ofBetweenness (fun a b c : ULift.{w} B5SourceWorld ↦ b5SourceRel a.down b.down c.down)
  let G : Frame.{0, w} betaType :=
    Frame.ofBetweenness (fun a b c : ULift.{w} B5TargetWorld ↦ b5TargetRel a.down b.down c.down)
  let f : ULift.{w} B5SourceWorld → ULift.{w} B5TargetWorld := fun w ↦ ULift.up (b5Map w.down)
  have hF5 : F ∈ b5FrameClass.{w} := by
    rw [mem_b5FrameClass_iff, Frame.toBetweenness_ofBetweenness, isB5_iff]
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) h2
    · rcases h2 with ⟨h, _, _⟩ | ⟨_, _, h⟩ <;> cases h
    · rcases h2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> cases h
  have hbm : IsBoundedMorphism F G f := by
    rw [isBoundedMorphism_ofBetweenness_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    · rintro ⟨a'⟩ ⟨w⟩ ⟨c'⟩ (⟨rfl, hfw, rfl⟩ | ⟨rfl, hfw, rfl⟩)
      · cases w with
        | y0 => exact ⟨ULift.up .x0, ULift.up .z0, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
        | x0 | u0 | z0 | z1 => cases hfw
      · cases w with
        | u0 => exact ⟨ULift.up .y0, ULift.up .z1, rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
        | x0 | y0 | z0 | z1 => cases hfw
  have hsurj : Function.Surjective f := by
    rintro ⟨t⟩
    cases t
    · exact ⟨ULift.up .x0, rfl⟩
    · exact ⟨ULift.up .y0, rfl⟩
    · exact ⟨ULift.up .z0, rfl⟩
    · exact ⟨ULift.up .u0, rfl⟩
  have hG5 := mem_b5FrameClass_iff.mp (hdef.closed_surjective_boundedMorphism hbm hsurj hF5)
  rw [Frame.toBetweenness_ofBetweenness, isB5_iff] at hG5
  have hbad := hG5 (ULift.up .x) (ULift.up .y) (ULift.up .z) (ULift.up .u)
    (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
  rcases hbad with ⟨_, _, hzu⟩ | ⟨hxy, _, _⟩ <;> [cases hzu; cases hxy]

private theorem isLeft_eq_of_toBetweenness_disjUnionPair {F₁ F₂ : Frame.{0, w} betaType}
    {x y z : F₁.World ⊕ F₂.World} (h : (disjUnionPair F₁ F₂).toBetweenness x y z) :
    Sum.isLeft x = Sum.isLeft y ∧ Sum.isLeft y = Sum.isLeft z := by
  rcases y with b | b <;> obtain ⟨xs, _, hxs⟩ := h <;>
    (have hx : x = _ := hxs 0; have hz : z = _ := hxs 1; rw [hx, hz]; exact ⟨rfl, rfl⟩)

/-- The standalone six-disjunct linearity frame class `b6FullFrameClass` is not modally definable
in $\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_b6FullFrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (b6FullFrameClass.{w}) P Ω := by
  intro hdef
  let B : ULift.{w} (Fin 3) → ULift.{w} (Fin 3) → ULift.{w} (Fin 3) → Prop :=
    fun a b c ↦ a.down = 0 ∧ b.down = 1 ∧ c.down = 2
  let F : Frame.{0, w} betaType := Frame.ofBetweenness B
  have hdec : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ z = 1 ∧ y = 2) ∨
      (y = 0 ∧ x = 1 ∧ z = 2) ∨ (y = 0 ∧ z = 1 ∧ x = 2) ∨
      (z = 0 ∧ x = 1 ∧ y = 2) ∨ (z = 0 ∧ y = 1 ∧ x = 2) := by decide
  have hF6 : F ∈ b6FullFrameClass.{w} := by
    rw [mem_b6FullFrameClass_iff, Frame.toBetweenness_ofBetweenness, isB6Full_iff]
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ hpd
    rw [pairwiseDistinct_iff] at hpd
    exact hdec x y z (fun h ↦ hpd.1 (congrArg ULift.up h))
      (fun h ↦ hpd.2.1 (congrArg ULift.up h)) (fun h ↦ hpd.2.2 (congrArg ULift.up h))
  have hU := mem_b6FullFrameClass_iff.mp (hdef.closed_disjUnionPair hF6 hF6)
  rw [isB6Full_iff] at hU
  have hpd : PairwiseDistinct
      (Sum.inl (ULift.up 0) : (disjUnionPair F F).World) (.inl (ULift.up 1)) (.inr (ULift.up 2)) :=
    (pairwiseDistinct_iff _ _ _).mpr ⟨by decide, nofun, nofun⟩
  rcases hU _ _ _ hpd with h | h | h | h | h | h <;>
    (have hs := isLeft_eq_of_toBetweenness_disjUnionPair h; simp at hs)

/-- The three-disjunct linearity frame class `b6FrameClass` is not modally definable in
$\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_b6FrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (b6FrameClass.{w}) P Ω := by
  intro hdef
  let F : Frame.{0, w} betaType :=
    Frame.ofBetweenness (fun a b c : ULift.{w} (Fin 3) ↦ betweenOfLt a.down b.down c.down)
  have hdec : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      ((x < y ∧ y < z) ∨ (z < y ∧ y < x)) ∨
      ((x < z ∧ z < y) ∨ (y < z ∧ z < x)) ∨
      ((y < x ∧ x < z) ∨ (z < x ∧ x < y)) := by decide
  have hF6 : F ∈ b6FrameClass.{w} := by
    rw [mem_b6FrameClass_iff, Frame.toBetweenness_ofBetweenness, isB6_iff]
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ hpd
    rw [pairwiseDistinct_iff] at hpd
    simp only [betweenOfLt_iff]
    exact hdec x y z (fun h ↦ hpd.1 (congrArg ULift.up h))
      (fun h ↦ hpd.2.1 (congrArg ULift.up h)) (fun h ↦ hpd.2.2 (congrArg ULift.up h))
  have hU := mem_b6FrameClass_iff.mp (hdef.closed_disjUnionPair hF6 hF6)
  rw [isB6_iff] at hU
  have hpd : PairwiseDistinct
      (Sum.inl (ULift.up 0) : (disjUnionPair F F).World) (.inl (ULift.up 1)) (.inr (ULift.up 2)) :=
    (pairwiseDistinct_iff _ _ _).mpr ⟨by decide, nofun, nofun⟩
  rcases hU _ _ _ hpd with h | h | h <;>
    (have hs := isLeft_eq_of_toBetweenness_disjUnionPair h; simp at hs)

private abbrev RatUnitInterval : Type := {q : ℚ // 0 ≤ q ∧ q ≤ 1}

/-- The density frame class `b8FrameClass` is not definable in $\mathcal{H}_\beta(@)$. -/
theorem not_isHybridAtDefinableOn_b8FrameClass (P : Type v) (Ω : Type v') :
    ¬ IsHybridAtDefinableOn (b8FrameClass.{w}) P Ω := by
  intro hdef
  let q0 : ULift.{w} RatUnitInterval := ULift.up ⟨0, le_rfl, zero_le_one⟩
  let q1 : ULift.{w} RatUnitInterval := ULift.up ⟨1, zero_le_one, le_rfl⟩
  have _ : Nonempty (ULift.{w} RatUnitInterval) := ⟨q0⟩
  let F : Frame.{0, w} betaType :=
    Frame.ofBetweenness (fun a b c : ULift.{w} RatUnitInterval ↦ betweenOfLt a.down b.down c.down)
  have hF8 : F ∈ b8FrameClass.{w} := by
    rw [mem_b8FrameClass_iff, Frame.toBetweenness_ofBetweenness, isB8_iff]
    rintro ⟨x, hx0, hx1⟩ ⟨z, hz0, hz1⟩ hxz
    have hne : x ≠ z := fun h ↦ hxz (congrArg ULift.up (Subtype.ext h))
    refine ⟨ULift.up ⟨(x + z) / 2, by constructor <;> linarith⟩, ?_⟩
    rw [betweenOfLt_iff, Subtype.mk_lt_mk, Subtype.mk_lt_mk, Subtype.mk_lt_mk, Subtype.mk_lt_mk]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  let W' : Set (ULift.{w} RatUnitInterval) := {q0, q1}
  have hgen : IsGeneratedSubcarrier F W' := by
    refine ⟨⟨q0, Or.inl rfl⟩, fun _ w xs hw hrel ↦ ?_⟩
    exfalso
    rw [Frame.ofBetweenness_rel, betweenOfLt_iff] at hrel
    rcases hw with rfl | rfl
    · rcases hrel with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact not_lt_of_ge (xs 0).down.2.1 (Subtype.mk_lt_mk.mp h1)
      · exact not_lt_of_ge (xs 1).down.2.1 (Subtype.mk_lt_mk.mp h1)
    · rcases hrel with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact not_lt_of_ge (xs 1).down.2.2 (Subtype.mk_lt_mk.mp h2)
      · exact not_lt_of_ge (xs 0).down.2.2 (Subtype.mk_lt_mk.mp h2)
  have hsub : IsGeneratedSubframe (F.induce W' hgen.nonempty) F := hgen.isGeneratedSubframe_induce
  have hF'8 := mem_b8FrameClass_iff.mp (hdef.closed_generatedSubframe hsub hF8)
  rw [isB8_iff] at hF'8
  let a : (F.induce W' hgen.nonempty).World := ⟨q0, Or.inl rfl⟩
  let c : (F.induce W' hgen.nonempty).World := ⟨q1, Or.inr rfl⟩
  have hac : a ≠ c := fun h ↦ by
    have hval : (0 : ℚ) = 1 := congrArg (fun u ↦ u.1.down.1) h
    norm_num at hval
  obtain ⟨⟨b, hb⟩, hbet⟩ := hF'8 a c hac
  change betweenOfLt q0.down b.down q1.down at hbet
  rw [betweenOfLt_iff] at hbet
  rcases hb with rfl | rfl <;>
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [exact lt_irrefl _ h1; exact lt_irrefl _ h2; exact lt_irrefl _ h2; exact lt_irrefl _ h1]

/-- The density frame class `b8FrameClass` is not modally definable in $\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_b8FrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (b8FrameClass.{w}) P Ω := by
  intro hdef
  obtain ⟨Φ, hmod, hspec⟩ := isModalDefinableOn_iff.mp hdef
  exact not_isHybridAtDefinableOn_b8FrameClass P Ω
    (isHybridAtDefinableOn_iff.mpr ⟨Φ, fun φ hφ ↦ (hmod φ hφ).isHybridAt, hspec⟩)

/-- Combined negative definability theorem for the individual betweenness frame classes: strictness,
asymmetry, outer transitivity, inner transitivity, and linearity (both six-disjunct and
three-disjunct) are not $\mathcal{L}_\beta$-definable, and density is not
$\mathcal{H}_\beta(@)$-definable. -/
theorem non_definability_betweenness_axioms (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (b1FrameClass.{w}) P Ω ∧
    ¬ IsModalDefinableOn (b3FrameClass.{w}) P Ω ∧
    ¬ IsModalDefinableOn (b4FrameClass.{w}) P Ω ∧
    ¬ IsModalDefinableOn (b5FrameClass.{w}) P Ω ∧
    ¬ IsModalDefinableOn (b6FullFrameClass.{w}) P Ω ∧
    ¬ IsModalDefinableOn (b6FrameClass.{w}) P Ω ∧
    ¬ IsHybridAtDefinableOn (b8FrameClass.{w}) P Ω :=
  ⟨not_isModalDefinableOn_b1FrameClass P Ω,
   not_isModalDefinableOn_b3FrameClass P Ω,
   not_isModalDefinableOn_b4FrameClass P Ω,
   not_isModalDefinableOn_b5FrameClass P Ω,
   not_isModalDefinableOn_b6FullFrameClass P Ω,
   not_isModalDefinableOn_b6FrameClass P Ω,
   not_isHybridAtDefinableOn_b8FrameClass P Ω⟩

private theorem isDLBWE_ulift_rat :
    IsDLBWE (fun x y z : ULift.{w} ℚ ↦ betweenOfLt x.down y.down z.down) := by
  have hQ : IsDLBWE (betweenOfLt : ℚ → ℚ → ℚ → Prop) := isDLBWE_betweenOfLt
  simp only [isDLBWE_iff, isLBWE_iff, isB1_iff, isB2_iff, isB3_iff, isB4_iff, isB5_iff,
    isB6_iff, isB7_iff, isB8_iff, pairwiseDistinct_iff] at hQ ⊢
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := hQ
  refine ⟨⟨?_, fun x y z ↦ h2 x.down y.down z.down, fun x y z ↦ h3 x.down y.down z.down,
    fun x y z u ↦ h4 x.down y.down z.down u.down, fun x y z u ↦ h5 x.down y.down z.down u.down,
    ?_, fun y ↦ let ⟨x, z, hb⟩ := h7 y.down; ⟨ULift.up x, ULift.up z, hb⟩⟩,
    fun x z hxz ↦ let ⟨y, hb⟩ := h8 x.down z.down (fun h ↦ hxz (congrArg ULift.up h));
      ⟨ULift.up y, hb⟩⟩
  · intro x y z hb
    obtain ⟨hxy, hxz, hyz⟩ := h1 x.down y.down z.down hb
    exact ⟨fun h ↦ hxy (congrArg ULift.down h), fun h ↦ hxz (congrArg ULift.down h),
      fun h ↦ hyz (congrArg ULift.down h)⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    exact h6 x.down y.down z.down ⟨fun h ↦ hxy (congrArg ULift.up h),
      fun h ↦ hxz (congrArg ULift.up h), fun h ↦ hyz (congrArg ULift.up h)⟩

/-- The class `dlbweFrameClass` of dense linear betweenness frames without endpoints is not
modally definable in $\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_dlbweFrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (dlbweFrameClass.{w}) P Ω := by
  intro hdef
  have _ : Nonempty (ULift.{w} ℚ) := ⟨ULift.up 0⟩
  let F : Frame.{0, w} betaType :=
    Frame.ofBetweenness (fun x y z : ULift.{w} ℚ ↦ betweenOfLt x.down y.down z.down)
  have hF : F ∈ dlbweFrameClass.{w} := by
    rw [mem_dlbweFrameClass_iff, Frame.toBetweenness_ofBetweenness]
    exact isDLBWE_ulift_rat
  obtain ⟨hbm, hsurj⟩ :=
    isBoundedMorphism_const_reflexiveSingleton_of_isB7 (mem_dlbweFrameClass_iff.mp hF).b7
  have hG := mem_dlbweFrameClass_iff.mp (hdef.closed_surjective_boundedMorphism hbm hsurj hF)
  exact not_isB1_reflexiveSingleton hG.b1

/-- The class `lbweFrameClass` of linear betweenness frames without endpoints is not modally
definable in $\mathcal{L}_\beta$. -/
theorem not_isModalDefinableOn_lbweFrameClass (P : Type v) (Ω : Type v') :
    ¬ IsModalDefinableOn (lbweFrameClass.{w}) P Ω := by
  intro hdef
  have _ : Nonempty (ULift.{w} ℚ) := ⟨ULift.up 0⟩
  let F : Frame.{0, w} betaType :=
    Frame.ofBetweenness (fun x y z : ULift.{w} ℚ ↦ betweenOfLt x.down y.down z.down)
  have hF : F ∈ lbweFrameClass.{w} := by
    rw [mem_lbweFrameClass_iff, Frame.toBetweenness_ofBetweenness]
    exact isDLBWE_ulift_rat.toIsLBWE
  obtain ⟨hbm, hsurj⟩ :=
    isBoundedMorphism_const_reflexiveSingleton_of_isB7 (mem_lbweFrameClass_iff.mp hF).b7
  have hG := mem_lbweFrameClass_iff.mp (hdef.closed_surjective_boundedMorphism hbm hsurj hF)
  exact not_isB1_reflexiveSingleton hG.b1

end NonDefinability

end Papers.arxiv_2410_20837

end
