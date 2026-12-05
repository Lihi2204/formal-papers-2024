module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Tataru, "Partial orders are the free
   conservative cocompletion of total orders", arXiv:2404.12924,
   https://arxiv.org/abs/2404.12924, DOI: https://doi.org/10.70930/tac/10wg15rg. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Limits.ConservativeCocompletion
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne

/-!
# Generating Colimit Diagrams in `SimplexCategory`

Constructs the explicit small colimit cocones in `SimplexCategory` used in the second half of
Section 3 of Calin Tataru's paper *"Partial orders are the free conservative cocompletion of total
orders"* (`arXiv:2404.12924`, `Posets.tex` lines 391–608), inside
`namespace Papers.arxiv_2404_12924`:

1. **Relation colimit (`lma:relation`)**: `relCocone` over `relDiagram : RelShape ⥤ SimplexCategory`
   with point `⦋1⦌` (`isColimitRelCocone`).
2. **Antisymmetry colimit (`lma:antisymmetry`)**: `antiCocone` over
   `antiDiagram : RelShape ⥤ SimplexCategory` with point `⦋0⦌` (`isColimitAntiCocone`).
3. **Spine colimits (`lma:chains`)**: `spineCocone n` over
   `spineDiagram n : SpineShape n ⥤ SimplexCategory` with point `⦋n + 2⦌` (`isColimitSpineCocone`).
4. **Transitivity colimit (`lma:transitivity`)**: the 3-edge `⦋2⦌` colimit cocone `transCocone`
   over `transDiagram : TransShape ⥤ SimplexCategory` (`isColimitTransCocone`), using the corrected
   `δ 0` morphism on the `v12 ≤ e12` leg.
5. **Countable generating family**: `simplexColimitCoconeFamily` bundling `relCocone`, `antiCocone`,
   and `spineCocone n` (`n : ℕ`) as a `Presheaf.ColimitCoconeFamily.{0} SimplexCategory`.

## Main declarations

- `Papers.arxiv_2404_12924.RelShape`, `Papers.arxiv_2404_12924.relDiagram`,
  `Papers.arxiv_2404_12924.relCocone`, `Papers.arxiv_2404_12924.isColimitRelCocone`:
  relation colimit cocone in `SimplexCategory`.
- `Papers.arxiv_2404_12924.antiDiagram`, `Papers.arxiv_2404_12924.antiCocone`,
  `Papers.arxiv_2404_12924.isColimitAntiCocone`: antisymmetry colimit cocone in `SimplexCategory`.
- `Papers.arxiv_2404_12924.SpineShape`, `Papers.arxiv_2404_12924.spineDiagram`,
  `Papers.arxiv_2404_12924.spineCocone`, `Papers.arxiv_2404_12924.isColimitSpineCocone`:
  spine colimit cocones in `SimplexCategory`.
- `Papers.arxiv_2404_12924.TransShape`, `Papers.arxiv_2404_12924.transDiagram`,
  `Papers.arxiv_2404_12924.transCocone`, `Papers.arxiv_2404_12924.isColimitTransCocone`:
  3-edge `⦋2⦌` colimit cocone in `SimplexCategory`.
- `Papers.arxiv_2404_12924.simplexColimitCoconeFamily`: countable generating family of colimit
  cocones in `SimplexCategory`.

## Source correspondence

Corresponds to the colimit diagrams in `SimplexCategory` within `Posets.tex` lines 391–608.

## Formalization Notes

In `Posets.tex` line 474, the rightmost vertical morphism `[0] → [1]`
is printed as `\delta_1`; `transDiagram` uses `\delta_0` so the colimit diagram commutes.
-/

public section

namespace Papers.arxiv_2404_12924

open CategoryTheory CategoryTheory.Limits Opposite

open scoped Simplicial

section SimplexColimitDiagrams

/-- Four-object shape for the relation and antisymmetry colimit diagrams in `SimplexCategory`:
two `⦋0⦌`-vertices `v0, v1` lying below two `⦋1⦌`-edges `eL, eR`. -/
inductive RelShape : Type 0
  | v0
  | v1
  | eL
  | eR
  deriving DecidableEq

/-- Poset order on `RelShape` putting `v0, v1` below `eL, eR`. -/
@[expose, instance_reducible]
def instPartialOrderRelShape : PartialOrder RelShape where
  le a b := a = b ∨ ((a = .v0 ∨ a = .v1) ∧ (b = .eL ∨ b = .eR))
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨ha, hb⟩
    · exact hbc
    · rcases hbc with rfl | ⟨hb', _⟩
      · exact Or.inr ⟨ha, hb⟩
      · exfalso
        rcases hb with rfl | rfl <;> rcases hb' with h | h <;> exact RelShape.noConfusion h
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨ha, hb⟩
    · rfl
    · rcases hba with rfl | ⟨hb', _⟩
      · rfl
      · exfalso
        rcases hb with rfl | rfl <;> rcases hb' with h | h <;> exact RelShape.noConfusion h

attribute [instance] instPartialOrderRelShape

/-- Small category structure on `RelShape` from its partial order. -/
@[expose, instance_reducible]
def instSmallCategoryRelShape : SmallCategory RelShape :=
  Preorder.smallCategory RelShape

attribute [instance] instSmallCategoryRelShape

/-- Object assignment for `relDiagram` and `antiDiagram`. -/
abbrev relDiagObj : RelShape → SimplexCategory
  | .v0 => ⦋0⦌
  | .v1 => ⦋0⦌
  | .eL => ⦋1⦌
  | .eR => ⦋1⦌

/-- Morphism assignment for `relDiagram`. -/
@[expose]
def relDiagMap : (x y : RelShape) → relDiagObj x ⟶ relDiagObj y
  | .v0, .v0 => 𝟙 ⦋0⦌
  | .v1, .v1 => 𝟙 ⦋0⦌
  | .eL, .eL => 𝟙 ⦋1⦌
  | .eR, .eR => 𝟙 ⦋1⦌
  | .v0, .eL => SimplexCategory.δ (1 : Fin 2)
  | .v0, .eR => SimplexCategory.δ (1 : Fin 2)
  | .v1, .eL => SimplexCategory.δ (0 : Fin 2)
  | .v1, .eR => SimplexCategory.δ (0 : Fin 2)
  | x, y => SimplexCategory.const (relDiagObj x) (relDiagObj y) 0

/-- Diagram for the `⦋1⦌` relation colimit (`lma:relation`) in `SimplexCategory`. -/
@[expose]
def relDiagram : RelShape ⥤ SimplexCategory where
  obj := relDiagObj
  map {x y} _ := relDiagMap x y
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    rcases hf with rfl | ⟨_, hy⟩
    · have hid : relDiagMap x x = 𝟙 _ := by cases x <;> rfl
      rw [hid, Category.id_comp]
    · rcases hg with rfl | ⟨hy', _⟩
      · have hid : relDiagMap y y = 𝟙 _ := by cases y <;> rfl
        rw [hid, Category.comp_id]
      · exfalso
        rcases hy with rfl | rfl <;> rcases hy' with h | h <;> exact RelShape.noConfusion h

/-- Cocone legs of `relCocone`. -/
@[expose]
def relCoconeApp : (x : RelShape) → relDiagObj x ⟶ ⦋1⦌
  | .v0 => SimplexCategory.δ (1 : Fin 2)
  | .v1 => SimplexCategory.δ (0 : Fin 2)
  | .eL => 𝟙 ⦋1⦌
  | .eR => 𝟙 ⦋1⦌

/-- Colimit cocone over `relDiagram` with point `⦋1⦌`. -/
@[expose]
def relCocone : Cocone relDiagram where
  pt := ⦋1⦌
  ι :=
    { app := relCoconeApp
      naturality {x y} f := by
        have hf := leOfHom f
        rcases hf with rfl | ⟨hx, hy⟩
        · dsimp only [relDiagram, Functor.const_obj_obj, Functor.const_obj_map]
          have hid : relDiagMap x x = 𝟙 _ := by cases x <;> rfl
          rw [hid, Category.id_comp, Category.comp_id]
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl }

/-- `relCocone` is a colimit cocone in `SimplexCategory`. -/
def isColimitRelCocone : IsColimit relCocone where
  desc s := s.ι.app .eL
  fac s x := by
    have h0L : SimplexCategory.δ (1 : Fin 2) ≫ s.ι.app .eL = s.ι.app .v0 :=
      s.w (homOfLE (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩) : .v0 ⟶ .eL)
    have h0R : SimplexCategory.δ (1 : Fin 2) ≫ s.ι.app .eR = s.ι.app .v0 :=
      s.w (homOfLE (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩) : .v0 ⟶ .eR)
    have h1L : SimplexCategory.δ (0 : Fin 2) ≫ s.ι.app .eL = s.ι.app .v1 :=
      s.w (homOfLE (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩) : .v1 ⟶ .eL)
    have h1R : SimplexCategory.δ (0 : Fin 2) ≫ s.ι.app .eR = s.ι.app .v1 :=
      s.w (homOfLE (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩) : .v1 ⟶ .eR)
    cases x
    · exact h0L
    · exact h1L
    · exact Category.id_comp _
    · refine SimplexCategory.Hom.ext_one_left _ _ ?_ ?_
      · exact congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) (h0L.trans h0R.symm)
      · exact congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) (h1L.trans h1R.symm)
  uniq s m hm := (Category.id_comp m).symm.trans (hm .eL)

/-- Morphism assignment for `antiDiagram`. -/
@[expose]
def antiDiagMap : (x y : RelShape) → relDiagObj x ⟶ relDiagObj y
  | .v0, .v0 => 𝟙 ⦋0⦌
  | .v1, .v1 => 𝟙 ⦋0⦌
  | .eL, .eL => 𝟙 ⦋1⦌
  | .eR, .eR => 𝟙 ⦋1⦌
  | .v0, .eL => SimplexCategory.δ (1 : Fin 2)
  | .v0, .eR => SimplexCategory.δ (0 : Fin 2)
  | .v1, .eL => SimplexCategory.δ (0 : Fin 2)
  | .v1, .eR => SimplexCategory.δ (1 : Fin 2)
  | x, y => SimplexCategory.const (relDiagObj x) (relDiagObj y) 0

/-- Diagram for the `⦋0⦌` antisymmetry colimit (`lma:antisymmetry`) in `SimplexCategory`. -/
@[expose]
def antiDiagram : RelShape ⥤ SimplexCategory where
  obj := relDiagObj
  map {x y} _ := antiDiagMap x y
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    rcases hf with rfl | ⟨_, hy⟩
    · have hid : antiDiagMap x x = 𝟙 _ := by cases x <;> rfl
      rw [hid, Category.id_comp]
    · rcases hg with rfl | ⟨hy', _⟩
      · have hid : antiDiagMap y y = 𝟙 _ := by cases y <;> rfl
        rw [hid, Category.comp_id]
      · exfalso
        rcases hy with rfl | rfl <;> rcases hy' with h | h <;> exact RelShape.noConfusion h

/-- Cocone legs of `antiCocone`. -/
@[expose]
def antiCoconeApp : (x : RelShape) → relDiagObj x ⟶ ⦋0⦌
  | .v0 => 𝟙 ⦋0⦌
  | .v1 => 𝟙 ⦋0⦌
  | .eL => SimplexCategory.σ (0 : Fin 1)
  | .eR => SimplexCategory.σ (0 : Fin 1)

/-- Colimit cocone over `antiDiagram` with point `⦋0⦌`. -/
@[expose]
def antiCocone : Cocone antiDiagram where
  pt := ⦋0⦌
  ι :=
    { app := antiCoconeApp
      naturality {x y} f := by
        have hf := leOfHom f
        rcases hf with rfl | ⟨hx, hy⟩
        · dsimp only [antiDiagram, Functor.const_obj_obj, Functor.const_obj_map]
          have hid : antiDiagMap x x = 𝟙 _ := by cases x <;> rfl
          rw [hid, Category.id_comp, Category.comp_id]
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            (dsimp only [antiDiagram, antiDiagMap, antiCoconeApp, Functor.const_obj_obj,
              Functor.const_obj_map]; decide) }

/-- `antiCocone` is a colimit cocone in `SimplexCategory`. -/
def isColimitAntiCocone : IsColimit antiCocone where
  desc s := s.ι.app .v0
  fac s x := by
    have h0L : SimplexCategory.δ (1 : Fin 2) ≫ s.ι.app .eL = s.ι.app .v0 :=
      s.w (homOfLE (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩) : .v0 ⟶ .eL)
    have h0R : SimplexCategory.δ (0 : Fin 2) ≫ s.ι.app .eR = s.ι.app .v0 :=
      s.w (homOfLE (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩) : .v0 ⟶ .eR)
    have h1L : SimplexCategory.δ (0 : Fin 2) ≫ s.ι.app .eL = s.ι.app .v1 :=
      s.w (homOfLE (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩) : .v1 ⟶ .eL)
    have h1R : SimplexCategory.δ (1 : Fin 2) ≫ s.ι.app .eR = s.ι.app .v1 :=
      s.w (homOfLE (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩) : .v1 ⟶ .eR)
    have e0L : (s.ι.app .eL).toOrderHom 0 = (s.ι.app .v0).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) h0L
    have e0R : (s.ι.app .eR).toOrderHom 1 = (s.ι.app .v0).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) h0R
    have e1L : (s.ι.app .eL).toOrderHom 1 = (s.ι.app .v1).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) h1L
    have e1R : (s.ι.app .eR).toOrderHom 0 = (s.ι.app .v1).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) h1R
    have hLmono : (s.ι.app .eL).toOrderHom 0 ≤ (s.ι.app .eL).toOrderHom 1 :=
      (s.ι.app .eL).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    have hRmono : (s.ι.app .eR).toOrderHom 0 ≤ (s.ι.app .eR).toOrderHom 1 :=
      (s.ι.app .eR).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    have hv : (s.ι.app .v0).toOrderHom 0 = (s.ι.app .v1).toOrderHom 0 := by
      apply le_antisymm
      · exact (e0L.symm.trans_le hLmono).trans_eq e1L
      · exact (e1R.symm.trans_le hRmono).trans_eq e0R
    cases x
    · exact Category.id_comp _
    · exact (Category.id_comp _).trans (SimplexCategory.Hom.ext_zero_left _ _ hv)
    · apply SimplexCategory.Hom.ext_one_left
      · exact e0L.symm
      · exact hv.trans e1L.symm
    · apply SimplexCategory.Hom.ext_one_left
      · exact hv.trans e1R.symm
      · exact e0R.symm
  uniq s m hm := (Category.id_comp m).symm.trans (hm .v0)

/-- Shape type for the spine colimit cocone (`lma:chains`) of length `n + 2`: `n + 2` edges
(`edge i`) glued along `n + 1` shared interior vertices (`vert j`). -/
inductive SpineShape (n : ℕ) : Type 0
  | edge (i : Fin (n + 2))
  | vert (j : Fin (n + 1))
  deriving DecidableEq

/-- Poset order on `SpineShape n`: `vert j` lies below `edge j.castSucc` and `edge j.succ`. -/
@[expose, instance_reducible]
def instPartialOrderSpineShape (n : ℕ) : PartialOrder (SpineShape n) where
  le a b := a = b ∨ ∃ j : Fin (n + 1), a = .vert j ∧ (b = .edge j.castSucc ∨ b = .edge j.succ)
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨j, rfl, hb⟩
    · exact hbc
    · rcases hbc with rfl | ⟨k, hk, _⟩
      · exact Or.inr ⟨j, rfl, hb⟩
      · exfalso
        rcases hb with rfl | rfl <;> cases hk
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨j, rfl, hb⟩
    · rfl
    · rcases hba with rfl | ⟨k, hk, _⟩
      · rfl
      · exfalso
        rcases hb with rfl | rfl <;> cases hk

attribute [instance] instPartialOrderSpineShape

/-- Small category structure on `SpineShape n`. -/
@[expose, instance_reducible]
def instSmallCategorySpineShape (n : ℕ) : SmallCategory (SpineShape n) :=
  Preorder.smallCategory (SpineShape n)

attribute [instance] instSmallCategorySpineShape

/-- Object assignment of `spineDiagram n`. -/
abbrev spineDiagObj {n : ℕ} : SpineShape n → SimplexCategory
  | .edge _ => ⦋1⦌
  | .vert _ => ⦋0⦌

/-- Morphism assignment of `spineDiagram n`. -/
@[expose]
def spineDiagMap {n : ℕ} : (x y : SpineShape n) → spineDiagObj x ⟶ spineDiagObj y
  | .edge _, .edge _ => 𝟙 ⦋1⦌
  | .vert _, .vert _ => 𝟙 ⦋0⦌
  | .vert j, .edge i =>
    if i = j.castSucc then SimplexCategory.δ (0 : Fin 2) else SimplexCategory.δ (1 : Fin 2)
  | x, y => SimplexCategory.const (spineDiagObj x) (spineDiagObj y) 0

/-- Spine diagram of length `n + 2` in `SimplexCategory`. -/
@[expose]
def spineDiagram (n : ℕ) : SpineShape n ⥤ SimplexCategory where
  obj := spineDiagObj
  map {x y} _ := spineDiagMap x y
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    rcases hf with rfl | ⟨j, rfl, hy⟩
    · have hid : spineDiagMap x x = 𝟙 _ := by cases x <;> rfl
      rw [hid, Category.id_comp]
    · rcases hg with rfl | ⟨k, hk, _⟩
      · have hid : spineDiagMap y y = 𝟙 _ := by cases y <;> rfl
        rw [hid, Category.comp_id]
      · exfalso
        rcases hy with rfl | rfl <;> cases hk

/-- Cocone legs of `spineCocone n`. -/
@[expose]
def spineCoconeApp (n : ℕ) : (x : SpineShape n) → spineDiagObj x ⟶ ⦋n + 2⦌
  | .edge i => SimplexCategory.mkOfSucc i
  | .vert j => SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j.castSucc.succ

/-- Colimit cocone over `spineDiagram n` with point `⦋n + 2⦌`. -/
@[expose]
def spineCocone (n : ℕ) : Cocone (spineDiagram n) where
  pt := ⦋n + 2⦌
  ι :=
    { app := spineCoconeApp n
      naturality {x y} f := by
        have hf := leOfHom f
        rcases hf with rfl | ⟨j, rfl, hy⟩
        · dsimp only [spineDiagram, Functor.const_obj_obj, Functor.const_obj_map]
          have hid : spineDiagMap x x = 𝟙 _ := by cases x <;> rfl
          rw [hid, Category.id_comp, Category.comp_id]
        · rcases hy with rfl | rfl
          · have hmap : spineDiagMap (.vert j) (.edge j.castSucc) =
                SimplexCategory.δ (0 : Fin 2) :=
              ite_eq_left_of_eq_true _ _ (eq_true rfl)
            change spineDiagMap (.vert j) (.edge j.castSucc) ≫
                SimplexCategory.mkOfSucc j.castSucc =
              SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j.castSucc.succ ≫ 𝟙 ⦋n + 2⦌
            rw [hmap, Category.comp_id, SimplexCategory.δ_zero_mkOfSucc]
          · have hne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
            have hmap : spineDiagMap (.vert j) (.edge j.succ) =
                SimplexCategory.δ (1 : Fin 2) :=
              ite_eq_right_of_eq_false _ _ (eq_false hne)
            change spineDiagMap (.vert j) (.edge j.succ) ≫ SimplexCategory.mkOfSucc j.succ =
              SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j.castSucc.succ ≫ 𝟙 ⦋n + 2⦌
            rw [hmap, Category.comp_id, SimplexCategory.δ_one_mkOfSucc, Fin.castSucc_succ] }

private lemma spineCoconeDescMono {n : ℕ} (s : Cocone (spineDiagram n)) :
    Monotone (Fin.cases ((s.ι.app (.edge 0)).toOrderHom 0)
      fun i : Fin (n + 2) ↦ (s.ι.app (.edge i)).toOrderHom 1) := by
  intro a b hab
  let f : Fin (n + 3) → Fin (s.pt.len + 1) :=
    Fin.cases ((s.ι.app (.edge 0)).toOrderHom 0) fun i ↦ (s.ι.app (.edge i)).toOrderHom 1
  have hlink : ∀ j : Fin (n + 1),
      (s.ι.app (.edge j.castSucc)).toOrderHom 1 = (s.ι.app (.edge j.succ)).toOrderHom 0 := by
    intro j
    have hL := congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
      (s.w (homOfLE (Or.inr ⟨j, rfl, Or.inl rfl⟩) : .vert j ⟶ .edge j.castSucc))
    have hR := congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
      (s.w (homOfLE (Or.inr ⟨j, rfl, Or.inr rfl⟩) : .vert j ⟶ .edge j.succ))
    have hne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
    have hL' : ((spineDiagram n).map
        (homOfLE (Or.inr ⟨j, rfl, Or.inl rfl⟩) : .vert j ⟶ .edge j.castSucc)) =
        SimplexCategory.δ (0 : Fin 2) :=
      ite_eq_left_of_eq_true _ _ (eq_true rfl)
    have hR' : ((spineDiagram n).map
        (homOfLE (Or.inr ⟨j, rfl, Or.inr rfl⟩) : .vert j ⟶ .edge j.succ)) =
        SimplexCategory.δ (1 : Fin 2) :=
      ite_eq_right_of_eq_false _ _ (eq_false hne)
    rw [hL'] at hL
    rw [hR'] at hR
    change (s.ι.app (.edge j.castSucc)).toOrderHom 1 = (s.ι.app (.vert j)).toOrderHom 0 at hL
    change (s.ι.app (.edge j.succ)).toOrderHom 0 = (s.ι.app (.vert j)).toOrderHom 0 at hR
    exact hL.trans hR.symm
  have hedge : ∀ i : Fin (n + 2),
      (s.ι.app (.edge i)).toOrderHom 0 ≤ (s.ι.app (.edge i)).toOrderHom 1 :=
    fun i ↦ (s.ι.app (.edge i)).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  have hsucc : ∀ k : Fin (n + 2), f k.castSucc ≤ f k.succ := by
    intro k
    induction k using Fin.cases with
    | zero => exact hedge 0
    | succ j =>
      change (s.ι.app (.edge j.castSucc)).toOrderHom 1 ≤ (s.ι.app (.edge j.succ)).toOrderHom 1
      rw [hlink j]
      exact hedge j.succ
  exact Fin.monotone_iff_le_succ.mpr hsucc hab

/-- `spineCocone n` is a colimit cocone in `SimplexCategory` for every `n : ℕ`. -/
def isColimitSpineCocone (n : ℕ) : IsColimit (spineCocone n) where
  desc s := SimplexCategory.Hom.mk
    ⟨fun k ↦ Fin.cases ((s.ι.app (.edge 0)).toOrderHom 0)
        (fun i ↦ (s.ι.app (.edge i)).toOrderHom 1) k,
      fun a b h ↦ spineCoconeDescMono s h⟩
  fac s x := by
    cases x with
    | edge i =>
      refine SimplexCategory.Hom.ext_one_left _ _ ?_ rfl
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        have hL := congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
          (s.w (homOfLE (Or.inr ⟨j, rfl, Or.inl rfl⟩) : .vert j ⟶ .edge j.castSucc))
        have hR := congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
          (s.w (homOfLE (Or.inr ⟨j, rfl, Or.inr rfl⟩) : .vert j ⟶ .edge j.succ))
        have hne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
        have hL' : ((spineDiagram n).map
            (homOfLE (Or.inr ⟨j, rfl, Or.inl rfl⟩) : .vert j ⟶ .edge j.castSucc)) =
            SimplexCategory.δ (0 : Fin 2) :=
          ite_eq_left_of_eq_true _ _ (eq_true rfl)
        have hR' : ((spineDiagram n).map
            (homOfLE (Or.inr ⟨j, rfl, Or.inr rfl⟩) : .vert j ⟶ .edge j.succ)) =
            SimplexCategory.δ (1 : Fin 2) :=
          ite_eq_right_of_eq_false _ _ (eq_false hne)
        rw [hL'] at hL
        rw [hR'] at hR
        exact hL.trans hR.symm
    | vert j =>
      apply SimplexCategory.Hom.ext_zero_left
      have hL := congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
        (s.w (homOfLE (Or.inr ⟨j, rfl, Or.inl rfl⟩) : .vert j ⟶ .edge j.castSucc))
      have hL' : ((spineDiagram n).map
          (homOfLE (Or.inr ⟨j, rfl, Or.inl rfl⟩) : .vert j ⟶ .edge j.castSucc)) =
          SimplexCategory.δ (0 : Fin 2) :=
        ite_eq_left_of_eq_true _ _ (eq_true rfl)
      rw [hL'] at hL
      exact hL
  uniq s m hm := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by
    cases k using Fin.cases with
    | zero => exact congrArg (fun g : ⦋1⦌ ⟶ s.pt ↦ g.toOrderHom 0) (hm (.edge 0))
    | succ i => exact congrArg (fun g : ⦋1⦌ ⟶ s.pt ↦ g.toOrderHom 1) (hm (.edge i))))

/-- Shape type for the 3-edge `⦋2⦌` colimit diagram (`lma:transitivity`, `Posets.tex`
lines 470–476). -/
inductive TransShape : Type 0
  | v01 | v02 | v12
  | e01 | e02 | e12
  deriving DecidableEq

/-- Poset order on `TransShape` with vertices `v01, v02, v12` lying below the incident edges
`e01, e02, e12`. -/
@[expose, instance_reducible]
def instPartialOrderTransShape : PartialOrder TransShape where
  le a b := a = b ∨
    (a = .v01 ∧ (b = .e01 ∨ b = .e02)) ∨
    (a = .v02 ∧ (b = .e01 ∨ b = .e12)) ∨
    (a = .v12 ∧ (b = .e02 ∨ b = .e12))
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · exact hbc
    all_goals
      rcases hbc with rfl | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
      · first
        | exact Or.inr (Or.inl ⟨rfl, hb⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨rfl, hb⟩))
      all_goals
        exfalso
        rcases hb with rfl | rfl <;> exact TransShape.noConfusion hc
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · rfl
    all_goals
      rcases hba with rfl | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
      · rfl
      all_goals
        exfalso
        rcases hb with rfl | rfl <;> exact TransShape.noConfusion hc

attribute [instance] instPartialOrderTransShape

/-- Small category structure on `TransShape`. -/
@[expose, instance_reducible]
def instSmallCategoryTransShape : SmallCategory TransShape :=
  Preorder.smallCategory TransShape

attribute [instance] instSmallCategoryTransShape

/-- Object assignment of `transDiagram`. -/
abbrev transDiagObj : TransShape → SimplexCategory
  | .v01 | .v02 | .v12 => ⦋0⦌
  | .e01 | .e02 | .e12 => ⦋1⦌

/-- Morphism assignment of `transDiagram`. -/
@[expose]
def transDiagMap : (x y : TransShape) → transDiagObj x ⟶ transDiagObj y
  | .v01, .v01 => 𝟙 ⦋0⦌
  | .v02, .v02 => 𝟙 ⦋0⦌
  | .v12, .v12 => 𝟙 ⦋0⦌
  | .e01, .e01 => 𝟙 ⦋1⦌
  | .e02, .e02 => 𝟙 ⦋1⦌
  | .e12, .e12 => 𝟙 ⦋1⦌
  | .v01, .e01 => SimplexCategory.δ (1 : Fin 2)
  | .v01, .e02 => SimplexCategory.δ (1 : Fin 2)
  | .v02, .e01 => SimplexCategory.δ (0 : Fin 2)
  | .v02, .e12 => SimplexCategory.δ (1 : Fin 2)
  | .v12, .e02 => SimplexCategory.δ (0 : Fin 2)
  | .v12, .e12 => SimplexCategory.δ (0 : Fin 2)
  | x, y => SimplexCategory.const (transDiagObj x) (transDiagObj y) 0

/-- Three-edge `⦋2⦌` colimit diagram from `lma:transitivity` (with corrected `δ 0` on
`v12 ≤ e12`). -/
@[expose]
def transDiagram : TransShape ⥤ SimplexCategory where
  obj := transDiagObj
  map {x y} _ := transDiagMap x y
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    rcases hf with rfl | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
    · have hid : transDiagMap x x = 𝟙 _ := by cases x <;> rfl
      rw [hid, Category.id_comp]
    all_goals
      rcases hg with rfl | ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩
      · have hid : transDiagMap y y = 𝟙 _ := by cases y <;> rfl
        rw [hid, Category.comp_id]
      all_goals
        exfalso
        rcases hy with rfl | rfl <;> exact TransShape.noConfusion hz

/-- Cocone legs of `transCocone`. -/
@[expose]
def transCoconeApp : (x : TransShape) → transDiagObj x ⟶ ⦋2⦌
  | .e01 => SimplexCategory.δ (2 : Fin 3)
  | .e02 => SimplexCategory.δ (1 : Fin 3)
  | .e12 => SimplexCategory.δ (0 : Fin 3)
  | .v01 => SimplexCategory.const ⦋0⦌ ⦋2⦌ 0
  | .v02 => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1
  | .v12 => SimplexCategory.const ⦋0⦌ ⦋2⦌ 2

/-- Colimit cocone over `transDiagram` with point `⦋2⦌`. -/
@[expose]
def transCocone : Cocone transDiagram where
  pt := ⦋2⦌
  ι :=
    { app := transCoconeApp
      naturality {x y} f := by
        have hf := leOfHom f
        rcases hf with rfl | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
        · dsimp only [transDiagram, Functor.const_obj_obj, Functor.const_obj_map]
          have hid : transDiagMap x x = 𝟙 _ := by cases x <;> rfl
          rw [hid, Category.id_comp, Category.comp_id]
        all_goals
          rcases hy with rfl | rfl <;>
            (dsimp only [transDiagram, transDiagMap, transCoconeApp, Functor.const_obj_obj,
              Functor.const_obj_map]; decide) }

private def transDescFun (s : Cocone transDiagram) : Fin 3 → Fin (s.pt.len + 1)
  | 0 => (s.ι.app .v01).toOrderHom 0
  | 1 => (s.ι.app .v02).toOrderHom 0
  | 2 => (s.ι.app .v12).toOrderHom 0

private lemma transDescMono (s : Cocone transDiagram) : Monotone (transDescFun s) := by
  have h01 : (s.ι.app .e01).toOrderHom 0 = (s.ι.app .v01).toOrderHom 0 :=
    congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
      (s.w (homOfLE (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) : .v01 ⟶ .e01))
  have h02 : (s.ι.app .e01).toOrderHom 1 = (s.ι.app .v02).toOrderHom 0 :=
    congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
      (s.w (homOfLE (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))) : .v02 ⟶ .e01))
  have h12a : (s.ι.app .e12).toOrderHom 0 = (s.ι.app .v02).toOrderHom 0 :=
    congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
      (s.w (homOfLE (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))) : .v02 ⟶ .e12))
  have h12b : (s.ι.app .e12).toOrderHom 1 = (s.ι.app .v12).toOrderHom 0 :=
    congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
      (s.w (homOfLE (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))) : .v12 ⟶ .e12))
  have ha : (s.ι.app .v01).toOrderHom 0 ≤ (s.ι.app .v02).toOrderHom 0 := by
    rw [← h01, ← h02]
    exact (s.ι.app .e01).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  have hb : (s.ι.app .v02).toOrderHom 0 ≤ (s.ι.app .v12).toOrderHom 0 := by
    rw [← h12a, ← h12b]
    exact (s.ι.app .e12).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact le_rfl
    | exact ha
    | exact hb
    | exact ha.trans hb

/-- `transCocone` is a colimit cocone in `SimplexCategory`. -/
def isColimitTransCocone : IsColimit transCocone where
  desc s := SimplexCategory.Hom.mk ⟨transDescFun s, transDescMono s⟩
  fac s x := by
    have h01a : (s.ι.app .e01).toOrderHom 0 = (s.ι.app .v01).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
        (s.w (homOfLE (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) : .v01 ⟶ .e01))
    have h01b : (s.ι.app .e01).toOrderHom 1 = (s.ι.app .v02).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
        (s.w (homOfLE (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))) : .v02 ⟶ .e01))
    have h02a : (s.ι.app .e02).toOrderHom 0 = (s.ι.app .v01).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
        (s.w (homOfLE (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)) : .v01 ⟶ .e02))
    have h02b : (s.ι.app .e02).toOrderHom 1 = (s.ι.app .v12).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
        (s.w (homOfLE (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))) : .v12 ⟶ .e02))
    have h12a : (s.ι.app .e12).toOrderHom 0 = (s.ι.app .v02).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
        (s.w (homOfLE (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))) : .v02 ⟶ .e12))
    have h12b : (s.ι.app .e12).toOrderHom 1 = (s.ι.app .v12).toOrderHom 0 :=
      congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0)
        (s.w (homOfLE (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))) : .v12 ⟶ .e12))
    cases x
    · exact SimplexCategory.Hom.ext_zero_left _ _ rfl
    · exact SimplexCategory.Hom.ext_zero_left _ _ rfl
    · exact SimplexCategory.Hom.ext_zero_left _ _ rfl
    · exact SimplexCategory.Hom.ext_one_left _ _ h01a.symm h01b.symm
    · exact SimplexCategory.Hom.ext_one_left _ _ h02a.symm h02b.symm
    · exact SimplexCategory.Hom.ext_one_left _ _ h12a.symm h12b.symm
  uniq s m hm := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by
    intro k
    have hk : ∀ j : Fin 3,
        m.toOrderHom j = transDescFun s j := fun j ↦ by
      fin_cases j
      · exact congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) (hm .v01)
      · exact congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) (hm .v02)
      · exact congrArg (fun g : ⦋0⦌ ⟶ s.pt ↦ g.toOrderHom 0) (hm .v12)
    exact hk k)))

/-- Countable family of colimit cocones in `SimplexCategory` generating all continuous
simplicial sets via Kelly's orthogonal reflection theorem: relation (`relCocone`), antisymmetry
(`antiCocone`), and spine colimits (`spineCocone n`, `n : ℕ`). -/
def simplexColimitCoconeFamily : Presheaf.ColimitCoconeFamily.{0} SimplexCategory where
  ι := Unit ⊕ Unit ⊕ ℕ
  J
    | .inl () => RelShape
    | .inr (.inl ()) => RelShape
    | .inr (.inr n) => SpineShape n
  catJ
    | .inl () => instSmallCategoryRelShape
    | .inr (.inl ()) => instSmallCategoryRelShape
    | .inr (.inr n) => instSmallCategorySpineShape n
  diag
    | .inl () => relDiagram
    | .inr (.inl ()) => antiDiagram
    | .inr (.inr n) => spineDiagram n
  cocone
    | .inl () => relCocone
    | .inr (.inl ()) => antiCocone
    | .inr (.inr n) => spineCocone n
  isColimit
    | .inl () => isColimitRelCocone
    | .inr (.inl ()) => isColimitAntiCocone
    | .inr (.inr n) => isColimitSpineCocone n

/-- Characterization of `simplexColimitCoconeFamily.IsContinuous` on a simplicial set
`X : SimplexCategoryᵒᵖ ⥤ Type 0` in terms of limit preservation on `relCocone`, `antiCocone`, and
`spineCocone n`. -/
theorem simplexColimitCoconeFamily_isContinuous_iff (X : SimplexCategoryᵒᵖ ⥤ Type 0) :
    simplexColimitCoconeFamily.IsContinuous X ↔
      Nonempty (IsLimit (X.mapCone relCocone.op)) ∧
        Nonempty (IsLimit (X.mapCone antiCocone.op)) ∧
        ∀ n : ℕ, Nonempty (IsLimit (X.mapCone (spineCocone n).op)) := by
  rw [Presheaf.ColimitCoconeFamily.isContinuous_iff]
  constructor
  · intro h
    exact ⟨h (.inl ()), h (.inr (.inl ())), fun n ↦ h (.inr (.inr n))⟩
  · rintro ⟨hRel, hAnti, hSpine⟩ (⟨⟩ | ⟨⟩ | n)
    · exact hRel
    · exact hAnti
    · exact hSpine n

end SimplexColimitDiagrams

end Papers.arxiv_2404_12924
