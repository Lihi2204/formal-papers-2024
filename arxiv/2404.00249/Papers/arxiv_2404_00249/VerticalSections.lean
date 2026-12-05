module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Abbott, Gioele Zardini, "Functor
   String Diagrams: A Novel Approach to Flexible Diagrams for Applied Category Theory",
   arXiv:2404.00249, https://arxiv.org/abs/2404.00249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ComposableArrows.Two
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Logic.Relation

/-!
# Vertical Section Decomposition and Functor Wires

This module formalizes the two foundational principles of functor string diagrams for categories,
functors, and natural transformations under standard Lean axioms:

1. **Vertical section decomposition**: A categorical string diagram from `x` to `y` in a category
   `C` decomposes into sequential vertical columns representing objects and morphisms, modeled as
   paths `VerticalDiagram C x y` (`Quiver.Path x y` in `CategoryTheory.Paths C`) and as finite
   chains `CategoryTheory.ComposableArrows C n`. Expressing identity morphisms as plain object
   wires and fusing adjacent morphism columns generates an explicit syntactic rewrite relation
   `SectionStep` whose equivalence closure `SectionEquiv` is proved to hold if and only if two
   diagrams evaluate via `composePath` (`evalDiagram`) to the same morphism in `C`. Consequently,
   vertical diagrams modulo `SectionEquiv` stand in canonical bijection (`verticalDiagramEquivHom`)
   with `x ⟶ y`, compatible with `CategoryTheory.quotientPathsEquiv C`.
2. **Equivalent expression for functors and natural transformations**: Placing a functor wire
   `F : C ⥤ D` above a vertical-section diagram acts syntactically via `mapDiagram F` while
   commuting with diagram evaluation (`composePath_mapDiagram`), horizontal concatenation
   (`mapDiagram_comp`), functor stacking (`mapDiagram_comp_functor`), and diagrammatic equivalence
   (`sectionEquiv_mapDiagram`). Natural transformations `α : F ⟶ G` slide freely along functor
   wires across arbitrary vertical-section diagrams (`natTrans_slide_diagram`,
   `sectionEquiv_natTrans_slide_diagram`) and composable-arrow chains
   (`natTrans_slide_composableArrows`), and respect vertical composition, whiskering, and
   horizontal interchange on stacked functor wires.

## Main declarations

* `Papers.arxiv_2404_00249.VerticalDiagram`: sequential vertical-section diagrams `x` to `y` in
  `C`, backed by `Quiver.Path x y`.
* `Papers.arxiv_2404_00249.evalDiagram`: categorical evaluation of a vertical-section diagram via
  `CategoryTheory.composePath`.
* `Papers.arxiv_2404_00249.SectionStep`: elementary syntactic diagrammatic moves (identity-wire
  absorption, adjacent composition fusion, and right-extension congruence).
* `Papers.arxiv_2404_00249.SectionEquiv`: equivalence closure of `SectionStep`.
* `Papers.arxiv_2404_00249.sectionEquiv_iff_composePath_eq`: syntactic diagrammatic equivalence
  coincides with equality of composed categorical morphisms.
* `Papers.arxiv_2404_00249.verticalDiagramEquivHom`: canonical bijection between
  `Quot SectionEquiv` and `x ⟶ y`, together with `quotSectionEquivEquivQuotientPathsHom` and
  `verticalDiagramEquivHom_eq_quotientPathsEquiv` linking to `CategoryTheory.quotientPathsEquiv`.
* `Papers.arxiv_2404_00249.sectionChainHom`, `sectionChain_mk₀`, `sectionChain_mk₁`,
  `sectionChain_mk₂`, `sectionChain_precomp`, `sectionChain_precomp_id`,
  `sectionChain_whisker_functor`, `chainToDiagram`: vertical-section chain operations on
  `CategoryTheory.ComposableArrows C n` and extraction to `VerticalDiagram`.
* `Papers.arxiv_2404_00249.mapDiagram`, `composePath_mapDiagram`, `mapDiagram_comp`,
  `mapDiagram_comp_functor`, `sectionEquiv_mapDiagram`, `quotMapDiagram`: functor wire action on
  vertical-section diagrams and descent to diagram equivalence classes.
* `Papers.arxiv_2404_00249.natTrans_slide_diagram`, `sectionEquiv_natTrans_slide_diagram`,
  `natTrans_slide_composableArrows`, `natTrans_slide_composableArrows_step`,
  `sectionEquiv_natTrans_vcomp_slide_diagram`, `whiskerLeft_slide_diagram`,
  `whiskerRight_slide_diagram`, `natTrans_hcomp_interchange_diagram`,
  `sectionEquiv_hcomp_interchange_diagram`, `sectionEquiv_hcomp_godement_diagram`: natural
  transformation sliding and stacked-wire interchange along vertical diagrams.
* `Papers.arxiv_2404_00249.finThreeRawDiagram`, `shiftOneFunctor`, `shiftTwoFunctor`,
  `doubleNatTrans`: concrete non-degenerate benchmark instances on `Fin 3` and `Fin 3 ⥤ Type`.

## Source correspondence

* Section 2, Subsection 2.1 ("Vertical Section Decomposition",
  Figure `\ref{fig:fsd}`) and Subsection 2.2 ("Equivalent Expression", Figures `\ref{fig:EE}` and
  `EE_nat.pdf`) of Vincent Abbott and Gioele Zardini, *Functor String Diagrams: A Novel Approach
  to Flexible Diagrams for Applied Category Theory*, `arXiv:2404.00249`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00249

open CategoryTheory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Vertical Section Decomposition and Diagrammatic Equivalence -/

section VerticalDecomposition

variable {C : Type u} [Category.{v} C]

/-- A vertical-section diagram from `x` to `y` in a category `C`, represented as a path of
sequential object and morphism columns in the underlying quiver of `C`. -/
abbrev VerticalDiagram (C : Type u) [Category.{v} C] (x y : C) :=
  Quiver.Path (V := C) x y

/-- Categorical evaluation of a vertical-section diagram `p` from `x` to `y` into its composed
morphism `x ⟶ y` in `C`, sending an empty object wire to `𝟙 x` and sequential columns to `≫`. -/
abbrev evalDiagram {x y : C} (p : VerticalDiagram C x y) : x ⟶ y :=
  composePath p

/-- Elementary syntactic rewrite step between vertical-section diagrams in `C`:
absorbing a trailing identity column into an object wire, fusing two adjacent morphism columns
via categorical composition, or applying a rewrite to the prefix of a diagram. -/
inductive SectionStep {C : Type u} [Category.{v} C] :
    ∀ {x y : C}, Quiver.Path x y → Quiver.Path x y → Prop
  /-- An identity morphism column is graphically identical to a plain object wire. -/
  | absorb_id {x y : C} (p : Quiver.Path x y) : SectionStep (p.cons (𝟙 y)) p
  /-- Two adjacent morphism columns fuse into a single composed morphism column. -/
  | fuse_comp {x y z w : C} (p : Quiver.Path x y) (f : y ⟶ z) (g : z ⟶ w) :
      SectionStep ((p.cons f).cons g) (p.cons (f ≫ g))
  /-- Contextual closure under appending a morphism column on the right. -/
  | whisker_right {x y z : C} {p q : Quiver.Path x y} (h : y ⟶ z) :
      SectionStep p q → SectionStep (p.cons h) (q.cons h)

/-- Equivalence relation on vertical-section diagrams generated by elementary diagrammatic
rewrite steps (`SectionStep`). -/
def SectionEquiv {C : Type u} [Category.{v} C] {x y : C}
    (p q : Quiver.Path x y) : Prop :=
  Relation.EqvGen SectionStep p q

/-- Unfolding characterization of `SectionEquiv` as `Relation.EqvGen SectionStep`. -/
theorem sectionEquiv_def {x y : C} (p q : Quiver.Path x y) :
    SectionEquiv p q ↔ Relation.EqvGen SectionStep p q :=
  Iff.rfl

/-- Any single syntactic rewrite step `SectionStep p q` induces `SectionEquiv p q`. -/
theorem SectionStep.toSectionEquiv {x y : C} {p q : Quiver.Path x y}
    (h : SectionStep p q) : SectionEquiv p q :=
  Relation.EqvGen.rel p q h

/-- Reflexivity of diagrammatic equivalence `SectionEquiv`. -/
@[refl]
theorem SectionEquiv.refl {x y : C} (p : Quiver.Path x y) : SectionEquiv p p :=
  Relation.EqvGen.refl p

/-- Symmetry of diagrammatic equivalence `SectionEquiv`. -/
@[symm]
theorem SectionEquiv.symm {x y : C} {p q : Quiver.Path x y}
    (h : SectionEquiv p q) : SectionEquiv q p :=
  Relation.EqvGen.symm p q h

/-- Transitivity of diagrammatic equivalence `SectionEquiv`. -/
@[trans]
theorem SectionEquiv.trans {x y : C} {p q r : Quiver.Path x y}
    (hpq : SectionEquiv p q) (hqr : SectionEquiv q r) : SectionEquiv p r :=
  Relation.EqvGen.trans p q r hpq hqr

/-- `SectionEquiv` is an equivalence relation on `VerticalDiagram C x y`. -/
theorem sectionEquiv_equivalence (x y : C) :
    Equivalence (SectionEquiv (C := C) (x := x) (y := y)) :=
  Relation.EqvGen.is_equivalence SectionStep

/-- The setoid of vertical-section diagrams from `x` to `y` modulo `SectionEquiv`. -/
@[instance_reducible]
def sectionEquivSetoid (x y : C) : Setoid (VerticalDiagram C x y) :=
  Relation.EqvGen.setoid SectionStep

/-- Appending a morphism column on the right preserves `SectionEquiv`. -/
theorem SectionEquiv.cons {x y z : C} {p q : Quiver.Path x y}
    (h : SectionEquiv p q) (f : y ⟶ z) : SectionEquiv (p.cons f) (q.cons f) := by
  induction h with
  | rel a b hab => exact (SectionStep.whisker_right f hab).toSectionEquiv
  | refl a => exact SectionEquiv.refl (a.cons f)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every elementary diagrammatic step preserves categorical evaluation `composePath`. -/
theorem SectionStep.composePath_eq {x y : C} {p q : Quiver.Path x y}
    (h : SectionStep p q) : composePath p = composePath q := by
  induction h with
  | absorb_id p => exact Category.comp_id (composePath p)
  | fuse_comp p f g => exact Category.assoc (composePath p) f g
  | whisker_right f _ ih => simp only [composePath_cons, ih]

/-- Every vertical-section diagram `p` reduces under `SectionEquiv` to the single-column normal
form `(composePath p).toPath`. -/
theorem sectionEquiv_toPath_composePath {x y : C} (p : Quiver.Path x y) :
    SectionEquiv p (composePath p).toPath := by
  induction p with
  | nil =>
    exact (SectionStep.absorb_id Quiver.Path.nil).toSectionEquiv.symm
  | cons p f ih =>
    exact (ih.cons f).trans
      (SectionStep.fuse_comp Quiver.Path.nil (composePath p) f).toSectionEquiv

/-- Coherence of vertical section decomposition: two vertical-section diagrams are syntactically
equivalent (`SectionEquiv`) if and only if they compose to the same morphism in `C`. -/
@[grind =]
theorem sectionEquiv_iff_composePath_eq {x y : C} (p q : Quiver.Path x y) :
    SectionEquiv p q ↔ composePath p = composePath q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ hs => exact hs.composePath_eq
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · have hp := sectionEquiv_toPath_composePath p
    rw [h] at hp
    exact hp.trans (sectionEquiv_toPath_composePath q).symm

/-- Horizontal concatenation (`Quiver.Path.comp`) of vertical-section diagrams respects
diagrammatic equivalence `SectionEquiv` in both arguments. -/
theorem SectionEquiv.comp {x y z : C} {p₁ p₂ : Quiver.Path x y} {q₁ q₂ : Quiver.Path y z}
    (hp : SectionEquiv p₁ p₂) (hq : SectionEquiv q₁ q₂) :
    SectionEquiv (p₁.comp q₁) (p₂.comp q₂) := by
  rw [sectionEquiv_iff_composePath_eq] at hp hq ⊢
  simp only [composePath_comp, hp, hq]

/-- The one-to-one correspondence between vertical-section diagrams modulo diagrammatic
equivalence (`SectionEquiv`) and morphisms `x ⟶ y` in `C`. -/
def verticalDiagramEquivHom (x y : C) :
    Quot (SectionEquiv (C := C) (x := x) (y := y)) ≃ (x ⟶ y) where
  toFun := Quot.lift composePath (fun _ _ h ↦ (sectionEquiv_iff_composePath_eq _ _).mp h)
  invFun f := Quot.mk SectionEquiv f.toPath
  left_inv := by exact Quot.ind fun p ↦ Quot.sound (sectionEquiv_toPath_composePath p).symm
  right_inv := by intro f; exact composePath_toPath f

@[simp, grind =]
theorem verticalDiagramEquivHom_mk {x y : C} (p : Quiver.Path x y) :
    verticalDiagramEquivHom x y (Quot.mk SectionEquiv p) = composePath p := by
  rfl

@[simp, grind =]
theorem verticalDiagramEquivHom_symm_apply {x y : C} (f : x ⟶ y) :
    (verticalDiagramEquivHom x y).symm f = Quot.mk SectionEquiv f.toPath := by
  rfl

/-- Two vertical-section diagrams determine the same class in `Quot SectionEquiv` if and only if
they are related by `SectionEquiv`. -/
@[grind =]
theorem quot_mk_sectionEquiv_eq_iff {x y : C} (p q : Quiver.Path x y) :
    Quot.mk SectionEquiv p = Quot.mk SectionEquiv q ↔ SectionEquiv p q := by
  refine ⟨fun h ↦ ?_, Quot.sound⟩
  have heval := congr_arg (verticalDiagramEquivHom x y) h
  simpa only [verticalDiagramEquivHom_mk, ← sectionEquiv_iff_composePath_eq] using heval

/-- Syntactic diagrammatic equivalence `SectionEquiv` coincides with `CategoryTheory.pathsHomRel`
on the path category `Paths C`. -/
theorem sectionEquiv_iff_pathsHomRel {x y : C} (p q : Quiver.Path x y) :
    SectionEquiv p q ↔ pathsHomRel C (X := x) (Y := y) p q := by
  rw [sectionEquiv_iff_composePath_eq]
  rfl

/-- Syntactic diagrammatic equivalence `SectionEquiv` coincides with the two-sided composition
closure `HomRel.CompClosure (pathsHomRel C)` defining hom-sets of `Quotient (pathsHomRel C)`. -/
theorem sectionEquiv_iff_compClosure_pathsHomRel {x y : C} (p q : Quiver.Path x y) :
    SectionEquiv p q ↔ HomRel.CompClosure (pathsHomRel C) (X := x) (Y := y) p q := by
  refine ⟨fun h ↦ HomRel.CompClosure.of ((sectionEquiv_iff_pathsHomRel p q).mp h), fun h ↦ ?_⟩
  rcases h with ⟨a, b, f, m₁, m₂, g, hm⟩
  have h1 := (pathComposition C).map_comp f (m₁ ≫ g)
  have h2 := (pathComposition C).map_comp m₁ g
  have h3 := (pathComposition C).map_comp m₂ g
  have h4 := (pathComposition C).map_comp f (m₂ ≫ g)
  have hmid : (pathComposition C).map (m₁ ≫ g) = (pathComposition C).map (m₂ ≫ g) :=
    h2.trans ((congr_arg (· ≫ (pathComposition C).map g) hm).trans h3.symm)
  exact (sectionEquiv_iff_composePath_eq _ _).mpr
    (h1.trans ((congr_arg ((pathComposition C).map f ≫ ·) hmid).trans h4.symm))

/-- Canonical bijection identifying `Quot SectionEquiv` with the hom-set `⟨x⟩ ⟶ ⟨y⟩` of the
path-category quotient `CategoryTheory.Quotient (pathsHomRel C)`. -/
def quotSectionEquivEquivQuotientPathsHom (x y : C) :
    Quot (SectionEquiv (C := C) (x := x) (y := y)) ≃
      ((⟨x⟩ : CategoryTheory.Quotient (pathsHomRel C)) ⟶ ⟨y⟩) where
  toFun := Quot.lift (Quot.mk _) fun p q h ↦
    Quot.sound ((sectionEquiv_iff_compClosure_pathsHomRel p q).mp h)
  invFun := Quot.lift (Quot.mk SectionEquiv) fun p q h ↦
    Quot.sound ((sectionEquiv_iff_compClosure_pathsHomRel p q).mpr h)
  left_inv := by exact Quot.ind fun _ ↦ rfl
  right_inv := by exact Quot.ind fun _ ↦ rfl

@[simp, grind =]
theorem quotSectionEquivEquivQuotientPathsHom_mk {x y : C} (p : Quiver.Path x y) :
    quotSectionEquivEquivQuotientPathsHom x y (Quot.mk SectionEquiv p) = Quot.mk _ p := by
  rfl

@[simp, grind =]
theorem quotSectionEquivEquivQuotientPathsHom_symm_mk {x y : C} (p : Quiver.Path x y) :
    (quotSectionEquivEquivQuotientPathsHom x y).symm (Quot.mk _ p) =
      Quot.mk SectionEquiv p := by
  rfl

/-- Compatibility of `verticalDiagramEquivHom` with the functor part of
`CategoryTheory.quotientPathsEquiv C`. -/
theorem verticalDiagramEquivHom_eq_quotientPathsEquiv (x y : C)
    (d : Quot (SectionEquiv (C := C) (x := x) (y := y))) :
    verticalDiagramEquivHom x y d =
      (quotientPathsEquiv C).functor.map (quotSectionEquivEquivQuotientPathsHom x y d) := by
  induction d using Quot.ind with
  | _ p => rfl

/-- Compatibility of `(verticalDiagramEquivHom x y).symm` with the inverse functor of
`CategoryTheory.quotientPathsEquiv C`. -/
theorem verticalDiagramEquivHom_symm_eq_quotientPathsEquiv {x y : C} (f : x ⟶ y) :
    (verticalDiagramEquivHom x y).symm f =
      (quotSectionEquivEquivQuotientPathsHom x y).symm
        ((quotientPathsEquiv C).inverse.map f) := by
  rfl

end VerticalDecomposition

/-! ### 2. Composable-Arrow Chains of Vertical Sections -/

section ComposableChains

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The composed morphism `S.left ⟶ S.right` across a chain `S : ComposableArrows C n` of `n`
composable vertical morphism sections. -/
abbrev sectionChainHom {n : ℕ} (S : ComposableArrows C n) : S.left ⟶ S.right :=
  S.hom

/-- Evaluating a `0`-morphism chain `ComposableArrows.mk₀ x` yields the identity wire `𝟙 x`. -/
theorem sectionChain_mk₀ (x : C) :
    (ComposableArrows.mk₀ x).hom = 𝟙 x := by
  rfl

/-- Evaluating a single-section chain `ComposableArrows.mk₁ f` yields `f`. -/
theorem sectionChain_mk₁ {x y : C} (f : x ⟶ y) :
    (ComposableArrows.mk₁ f).hom = f := by
  rfl

/-- Evaluating a two-section chain `ComposableArrows.mk₂ f g` yields the sequential composition
`f ≫ g`. -/
theorem sectionChain_mk₂ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (ComposableArrows.mk₂ f g).hom = f ≫ g := by
  rfl

/-- Prepending a morphism column `f : x ⟶ S.left` to a chain `S : ComposableArrows C n`
precomposes the evaluated morphism with `f`. -/
theorem sectionChain_precomp {n : ℕ} (S : ComposableArrows C n) {x : C} (f : x ⟶ S.left) :
    (S.precomp f).hom = f ≫ S.hom := by
  cases n with
  | zero =>
    change f = f ≫ S.map' 0 0
    rw [S.map'_self 0, Category.comp_id]
  | succ m =>
    rfl

/-- Prepending an identity wire `𝟙 S.left` to `S : ComposableArrows C n` leaves its evaluated
morphism unchanged. -/
theorem sectionChain_precomp_id {n : ℕ} (S : ComposableArrows C n) :
    (S.precomp (𝟙 S.left)).hom = S.hom := by
  rw [sectionChain_precomp, Category.id_comp]

/-- Applying a functor wire `F : C ⥤ D` by whiskering a chain `S : ComposableArrows C n` maps the
evaluated morphism by `F.map`. -/
theorem sectionChain_whisker_functor {n : ℕ} (S : ComposableArrows C n) (F : C ⥤ D) :
    ComposableArrows.hom (S ⋙ F) = F.map S.hom := by
  rfl

/-- Prefix extraction helper turning the first `k` steps of `S : ComposableArrows C n` into a
`Quiver.Path` from `S.obj' 0` to `S.obj' k`. -/
private def chainToDiagramAux {n : ℕ} (S : ComposableArrows C n) :
    (k : ℕ) → (hk : k ≤ n) → Quiver.Path (S.obj' 0) (S.obj' k)
  | 0, _ => Quiver.Path.nil
  | k + 1, hk =>
      (chainToDiagramAux S k (Nat.le_of_succ_le hk)).cons
        (S.map' k (k + 1) (Nat.le_succ k) hk)

private theorem chainToDiagramAux_length {n : ℕ} (S : ComposableArrows C n) :
    ∀ (k : ℕ) (hk : k ≤ n), (chainToDiagramAux S k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => congr_arg Nat.succ (chainToDiagramAux_length S k (Nat.le_of_succ_le hk))

private theorem composePath_chainToDiagramAux {n : ℕ} (S : ComposableArrows C n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      composePath (chainToDiagramAux S k hk) = S.map' 0 k (Nat.zero_le k) hk
  | 0, _ => (S.map'_self 0).symm
  | k + 1, hk => by
      simp only [chainToDiagramAux, composePath_cons,
        composePath_chainToDiagramAux S k (Nat.le_of_succ_le hk)]
      exact (S.map'_comp 0 k (k + 1) (Nat.zero_le k) (Nat.le_succ k) hk).symm

/-- Canonical extraction of an `n`-column `VerticalDiagram C S.left S.right` from a chain
`S : ComposableArrows C n`. -/
def chainToDiagram {n : ℕ} (S : ComposableArrows C n) : VerticalDiagram C S.left S.right :=
  chainToDiagramAux S n le_rfl

@[simp, grind =]
theorem chainToDiagram_length {n : ℕ} (S : ComposableArrows C n) :
    (chainToDiagram S).length = n :=
  chainToDiagramAux_length S n le_rfl

/-- Categorical evaluation of `chainToDiagram S` recovers the chain composite `S.hom`. -/
@[simp, grind =]
theorem composePath_chainToDiagram {n : ℕ} (S : ComposableArrows C n) :
    composePath (chainToDiagram S) = S.hom :=
  composePath_chainToDiagramAux S n le_rfl

end ComposableChains

/-! ### 3. Equivalent Expression: Functor Wires on Vertical Diagrams -/

section FunctorWires

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Placing a functor wire `F : C ⥤ D` above a vertical-section diagram `p` from `x` to `y`,
mapping each object column by `F.obj` and each morphism column by `F.map`. -/
def mapDiagram (F : C ⥤ D) {x y : C} (p : Quiver.Path x y) :
    Quiver.Path (F.obj x) (F.obj y) :=
  F.toPrefunctor.mapPath p

/-- Unfolding characterization of `mapDiagram` in terms of `Prefunctor.mapPath`. -/
theorem mapDiagram_def (F : C ⥤ D) {x y : C} (p : Quiver.Path x y) :
    mapDiagram F p = F.toPrefunctor.mapPath p := by
  rfl

@[simp, grind =]
theorem mapDiagram_nil (F : C ⥤ D) (x : C) :
    mapDiagram F (Quiver.Path.nil : Quiver.Path x x) = Quiver.Path.nil := by
  rfl

@[simp, grind =]
theorem mapDiagram_cons (F : C ⥤ D) {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z) :
    mapDiagram F (p.cons f) = (mapDiagram F p).cons (F.map f) := by
  rfl

@[simp, grind =]
theorem mapDiagram_toPath (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    mapDiagram F f.toPath = (F.map f).toPath := by
  rfl

@[simp, grind =]
theorem mapDiagram_length (F : C ⥤ D) {x y : C} (p : Quiver.Path x y) :
    (mapDiagram F p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p _ ih => exact congr_arg Nat.succ ih

/-- Equivalent-expression coherence for functor wires: evaluating `mapDiagram F p` in `D` equals
applying `F.map` to the evaluated morphism `composePath p` in `C`. -/
@[simp, grind =]
theorem composePath_mapDiagram (F : C ⥤ D) {x y : C} (p : Quiver.Path x y) :
    composePath (mapDiagram F p) = F.map (composePath p) := by
  induction p with
  | nil => exact (F.map_id x).symm
  | cons p f ih =>
    simp only [mapDiagram_cons, composePath_cons, ih, Functor.map_comp]

/-- Placing a functor wire `F` over horizontally concatenated diagrams equals concatenating the
functor-wired diagrams. -/
@[simp, grind =]
theorem mapDiagram_comp (F : C ⥤ D) {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    mapDiagram F (p.comp q) = (mapDiagram F p).comp (mapDiagram F q) :=
  F.toPrefunctor.mapPath_comp p q

/-- The identity functor wire `𝟭 C` leaves every vertical-section diagram syntactically
unchanged. -/
@[simp, grind =]
theorem mapDiagram_id {x y : C} (p : Quiver.Path x y) :
    mapDiagram (𝟭 C) p = p :=
  Prefunctor.mapPath_id p

/-- Stacking functor wires `F : C ⥤ D` and `G : D ⥤ E` over a vertical-section diagram `p` equals
applying the composite functor wire `F ⋙ G`. -/
@[simp, grind =]
theorem mapDiagram_comp_functor (F : C ⥤ D) (G : D ⥤ E) {x y : C} (p : Quiver.Path x y) :
    mapDiagram (F ⋙ G) p = mapDiagram G (mapDiagram F p) :=
  Prefunctor.mapPath_comp_apply F.toPrefunctor G.toPrefunctor p

/-- Placing a functor wire `F` over the diagram extracted from `S : ComposableArrows C n` agrees
syntactically with extracting the diagram of the whiskered chain `S ⋙ F`. -/
theorem mapDiagram_chainToDiagram (F : C ⥤ D) {n : ℕ} (S : ComposableArrows C n) :
    mapDiagram F (chainToDiagram S) = chainToDiagram (S ⋙ F) := by
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      mapDiagram F (chainToDiagramAux S k hk) = chainToDiagramAux (S ⋙ F) k hk from
    this n le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [chainToDiagramAux, mapDiagram_cons, ih (Nat.le_of_succ_le hk)]
    rfl

/-- Every single elementary diagrammatic rewrite step `SectionStep p q` lifts directly under a
functor wire `F : C ⥤ D`. -/
theorem SectionStep.mapDiagram (F : C ⥤ D) {x y : C} {p q : Quiver.Path x y}
    (h : SectionStep p q) : SectionStep (mapDiagram F p) (mapDiagram F q) := by
  induction h with
  | absorb_id p =>
    rw [Papers.arxiv_2404_00249.mapDiagram_cons, F.map_id]
    exact SectionStep.absorb_id (Papers.arxiv_2404_00249.mapDiagram F p)
  | fuse_comp p f g =>
    rw [Papers.arxiv_2404_00249.mapDiagram_cons, Papers.arxiv_2404_00249.mapDiagram_cons,
      Papers.arxiv_2404_00249.mapDiagram_cons, F.map_comp]
    exact SectionStep.fuse_comp (Papers.arxiv_2404_00249.mapDiagram F p) (F.map f) (F.map g)
  | whisker_right f _ ih =>
    exact SectionStep.whisker_right (F.map f) ih

/-- Functor wires preserve diagrammatic equivalence `SectionEquiv`. -/
theorem sectionEquiv_mapDiagram (F : C ⥤ D) {x y : C} {p q : Quiver.Path x y}
    (h : SectionEquiv p q) : SectionEquiv (mapDiagram F p) (mapDiagram F q) := by
  induction h with
  | rel _ _ hs => exact (hs.mapDiagram F).toSectionEquiv
  | refl p => exact SectionEquiv.refl (mapDiagram F p)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Action of a functor wire `F : C ⥤ D` descended to `SectionEquiv`-equivalence classes of
vertical-section diagrams. -/
def quotMapDiagram (F : C ⥤ D) {x y : C} :
    Quot (SectionEquiv (C := C) (x := x) (y := y)) →
      Quot (SectionEquiv (C := D) (x := F.obj x) (y := F.obj y)) :=
  Quot.lift (fun p ↦ Quot.mk SectionEquiv (mapDiagram F p))
    (fun _ _ h ↦ Quot.sound (sectionEquiv_mapDiagram F h))

@[simp, grind =]
theorem quotMapDiagram_mk (F : C ⥤ D) {x y : C} (p : Quiver.Path x y) :
    quotMapDiagram F (Quot.mk SectionEquiv p) = Quot.mk SectionEquiv (mapDiagram F p) := by
  rfl

/-- Evaluating a functor-wired quotient diagram commutes with `verticalDiagramEquivHom` and
`F.map`. -/
@[simp, grind =]
theorem verticalDiagramEquivHom_quotMapDiagram (F : C ⥤ D) {x y : C}
    (d : Quot (SectionEquiv (C := C) (x := x) (y := y))) :
    verticalDiagramEquivHom (F.obj x) (F.obj y) (quotMapDiagram F d) =
      F.map (verticalDiagramEquivHom x y d) := by
  induction d using Quot.ind with
  | _ p => exact composePath_mapDiagram F p

end FunctorWires

/-! ### 4. Natural Transformation Sliding and Stacked-Wire Interchange -/

section NaturalTransformations

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- A natural transformation `α : F ⟶ G` on a functor wire slides across the categorical evaluation
of any vertical-section diagram `p` from `x` to `y`. -/
@[reassoc]
theorem natTrans_slide_diagram {F G : C ⥤ D} (α : F ⟶ G) {x y : C} (p : Quiver.Path x y) :
    F.map (composePath p) ≫ α.app y = α.app x ≫ G.map (composePath p) :=
  α.naturality (composePath p)

/-- Diagrammatic form of natural transformation sliding: placing the component `α.app y` at the
right end of `mapDiagram F p` is diagrammatically equivalent (`SectionEquiv`) to placing `α.app x`
at the left end of `mapDiagram G p`. -/
theorem sectionEquiv_natTrans_slide_diagram {F G : C ⥤ D} (α : F ⟶ G)
    {x y : C} (p : Quiver.Path x y) :
    SectionEquiv ((mapDiagram F p).cons (α.app y))
      ((α.app x).toPath.comp (mapDiagram G p)) := by
  rw [sectionEquiv_iff_composePath_eq]
  simp only [composePath_cons, composePath_mapDiagram, composePath_comp, composePath_toPath]
  exact natTrans_slide_diagram α p

/-- Sliding a natural transformation `α : F ⟶ G` across the entire chain `S : ComposableArrows C n`
of composable vertical morphism sections. -/
@[reassoc]
theorem natTrans_slide_composableArrows {F G : C ⥤ D} (α : F ⟶ G)
    {n : ℕ} (S : ComposableArrows C n) :
    ComposableArrows.hom (S ⋙ F) ≫ α.app S.right =
      α.app S.left ≫ ComposableArrows.hom (S ⋙ G) :=
  α.naturality S.hom

/-- Sliding a natural transformation `α : F ⟶ G` across any intermediate slice `i ≤ j ≤ n` of a
chain `S : ComposableArrows C n`. -/
@[reassoc]
theorem natTrans_slide_composableArrows_step {F G : C ⥤ D} (α : F ⟶ G)
    {n : ℕ} (S : ComposableArrows C n) (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) :
    ComposableArrows.map' (S ⋙ F) i j hij hjn ≫ α.app (S.obj' j hjn) =
      α.app (S.obj' i (hij.trans hjn)) ≫ ComposableArrows.map' (S ⋙ G) i j hij hjn :=
  ComposableArrows.naturality' (Functor.whiskerLeft S α) i j hij hjn

/-- Vertical composition of natural transformations `α : F ⟶ G` and `β : G ⟶ H` on a functor wire
slides across `p` either jointly as `(α ≫ β)` or sequentially via `G`. -/
theorem sectionEquiv_natTrans_vcomp_slide_diagram {F G H : C ⥤ D}
    (α : F ⟶ G) (β : G ⟶ H) {x y : C} (p : Quiver.Path x y) :
    SectionEquiv ((mapDiagram F p).cons ((α ≫ β).app y))
      ((α.app x).toPath.comp ((mapDiagram G p).cons (β.app y))) := by
  rw [sectionEquiv_iff_composePath_eq]
  simp only [composePath_cons, composePath_mapDiagram, NatTrans.comp_app,
    composePath_comp, composePath_toPath, natTrans_slide_diagram_assoc]

/-- Left-whiskering a natural transformation `β : G₁ ⟶ G₂` onto an inner functor wire `F : C ⥤ D`
slides across stacked functor wires `F ⋙ G₁` and `F ⋙ G₂` over any vertical diagram `p`. -/
@[reassoc]
theorem whiskerLeft_slide_diagram (F : C ⥤ D) {G₁ G₂ : D ⥤ E} (β : G₁ ⟶ G₂)
    {x y : C} (p : Quiver.Path x y) :
    composePath (mapDiagram (F ⋙ G₁) p) ≫ (Functor.whiskerLeft F β).app y =
      (Functor.whiskerLeft F β).app x ≫ composePath (mapDiagram (F ⋙ G₂) p) := by
  simp only [composePath_mapDiagram]
  exact (Functor.whiskerLeft F β).naturality (composePath p)

/-- Placing an outer functor wire `G : D ⥤ E` over a single natural-transformation column
`α.app x` produces the right-whiskered component `(Functor.whiskerRight α G).app x`. -/
theorem mapDiagram_toPath_natTrans_app {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) (G : D ⥤ E) (x : C) :
    mapDiagram G (α.app x).toPath = ((Functor.whiskerRight α G).app x).toPath := by
  rfl

/-- Right-whiskering a natural transformation `α : F₁ ⟶ F₂` beneath an outer functor wire
`G : D ⥤ E` slides across stacked functor wires `F₁ ⋙ G` and `F₂ ⋙ G` over any diagram `p`. -/
@[reassoc]
theorem whiskerRight_slide_diagram {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) (G : D ⥤ E)
    {x y : C} (p : Quiver.Path x y) :
    composePath (mapDiagram (F₁ ⋙ G) p) ≫ (Functor.whiskerRight α G).app y =
      (Functor.whiskerRight α G).app x ≫ composePath (mapDiagram (F₂ ⋙ G) p) := by
  simp only [composePath_mapDiagram]
  exact (Functor.whiskerRight α G).naturality (composePath p)

/-- Horizontal composition (`α ◫ β`) of natural transformations on stacked functor wires
`F₁ ⋙ G₁` and `F₂ ⋙ G₂` slides across any vertical-section diagram `p` and factors equally through
either intermediate stacked wire `F₂ ⋙ G₁` or `F₁ ⋙ G₂`. -/
theorem natTrans_hcomp_interchange_diagram {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ E}
    (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) {x y : C} (p : Quiver.Path x y) :
    composePath (mapDiagram (F₁ ⋙ G₁) p) ≫ (α ◫ β).app y =
        (Functor.whiskerRight α G₁).app x ≫
          composePath (mapDiagram (F₂ ⋙ G₁) p) ≫
          (Functor.whiskerLeft F₂ β).app y ∧
      (Functor.whiskerRight α G₁).app x ≫
          composePath (mapDiagram (F₂ ⋙ G₁) p) ≫
          (Functor.whiskerLeft F₂ β).app y =
        (Functor.whiskerLeft F₁ β).app x ≫
          composePath (mapDiagram (F₁ ⋙ G₂) p) ≫
          (Functor.whiskerRight α G₂).app y ∧
      (Functor.whiskerLeft F₁ β).app x ≫
          composePath (mapDiagram (F₁ ⋙ G₂) p) ≫
          (Functor.whiskerRight α G₂).app y =
        (α ◫ β).app x ≫ composePath (mapDiagram (F₂ ⋙ G₂) p) := by
  simp only [NatTrans.hcomp_app, composePath_mapDiagram, Functor.comp_map,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  have hmid :
      G₁.map (α.app x) ≫ G₁.map (F₂.map (composePath p)) ≫ β.app (F₂.obj y) =
        β.app (F₁.obj x) ≫ G₂.map (F₁.map (composePath p)) ≫ G₂.map (α.app y) := by
    rw [← Category.assoc, ← G₁.map_comp, ← α.naturality, β.naturality, G₂.map_comp]
  refine ⟨?_, hmid, ?_⟩
  · rw [β.naturality_assoc, hmid]
  · rw [← G₂.map_comp, α.naturality, G₂.map_comp, Category.assoc]

/-- Syntactic diagrammatic equivalence expressing horizontal interchange on stacked functor wires:
sliding `α` across `p` on the inner wire before `β` on the outer wire is `SectionEquiv` to sliding
`β` on the outer wire before `α` on the inner wire (see `natTrans_hcomp_interchange_diagram` for the
equality of their composed morphisms with `(mapDiagram (F₁ ⋙ G₁) p).cons ((α ◫ β).app y)`). -/
theorem sectionEquiv_hcomp_interchange_diagram {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ E}
    (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) {x y : C} (p : Quiver.Path x y) :
    SectionEquiv
      (((Functor.whiskerRight α G₁).app x).toPath.comp
        ((mapDiagram (F₂ ⋙ G₁) p).cons ((Functor.whiskerLeft F₂ β).app y)))
      (((Functor.whiskerLeft F₁ β).app x).toPath.comp
        ((mapDiagram (F₁ ⋙ G₂) p).cons ((Functor.whiskerRight α G₂).app y))) := by
  rw [sectionEquiv_iff_composePath_eq]
  simp only [composePath_comp, composePath_toPath, composePath_cons]
  exact (natTrans_hcomp_interchange_diagram α β p).2.1

/-- Godement interchange law on stacked functor wires over a vertical-section diagram `p`. -/
theorem sectionEquiv_hcomp_godement_diagram {F₁ F₂ F₃ : C ⥤ D} {G₁ G₂ G₃ : D ⥤ E}
    (α₁ : F₁ ⟶ F₂) (α₂ : F₂ ⟶ F₃) (β₁ : G₁ ⟶ G₂) (β₂ : G₂ ⟶ G₃)
    {x y : C} (p : Quiver.Path x y) :
    SectionEquiv
      ((mapDiagram (F₁ ⋙ G₁) p).cons (((α₁ ≫ α₂) ◫ (β₁ ≫ β₂)).app y))
      ((((α₁ ◫ β₁).app x).toPath.comp (mapDiagram (F₂ ⋙ G₂) p)).cons ((α₂ ◫ β₂).app y)) := by
  rw [sectionEquiv_iff_composePath_eq, NatTrans.exchange]
  simp only [composePath_cons, composePath_mapDiagram, NatTrans.comp_app,
    composePath_comp, composePath_toPath, natTrans_slide_diagram_assoc, Category.assoc]

end NaturalTransformations

/-! ### 5. Concrete Non-Degenerate Benchmark Examples -/

section BenchmarkExamples

/-- First generating morphism `0 ⟶ 1` in the 3-object poset category `Fin 3`. -/
def finThreeStep₀₁ : (0 : Fin 3) ⟶ 1 :=
  homOfLE (by decide)

/-- Second generating morphism `1 ⟶ 2` in the 3-object poset category `Fin 3`. -/
def finThreeStep₁₂ : (1 : Fin 3) ⟶ 2 :=
  homOfLE (by decide)

/-- Unreduced 4-column vertical-section diagram `0 ⟶ 2` in `Fin 3` containing interleaved identity
columns and unfused sequential steps. -/
def finThreeRawDiagram : VerticalDiagram (Fin 3) 0 2 :=
  (((Quiver.Path.nil.cons (𝟙 (0 : Fin 3))).cons finThreeStep₀₁).cons
    (𝟙 (1 : Fin 3))).cons finThreeStep₁₂

/-- Single-column normal-form vertical-section diagram `0 ⟶ 2` in `Fin 3`. -/
def finThreeReducedDiagram : VerticalDiagram (Fin 3) 0 2 :=
  (finThreeStep₀₁ ≫ finThreeStep₁₂).toPath

/-- `finThreeRawDiagram` and `finThreeReducedDiagram` are distinct syntactic paths (`length 4` vs
`length 1`), witnessing that `SectionEquiv` is a proper quotient of `VerticalDiagram`. -/
theorem finThreeRawDiagram_ne_reduced : finThreeRawDiagram ≠ finThreeReducedDiagram := by
  intro h
  have hlen : finThreeRawDiagram.length = finThreeReducedDiagram.length :=
    congr_arg Quiver.Path.length h
  revert hlen
  decide

/-- `finThreeRawDiagram` reduces syntactically to `finThreeReducedDiagram` under `SectionEquiv`,
and `verticalDiagramEquivHom` evaluates its class to `finThreeStep₀₁ ≫ finThreeStep₁₂`. -/
theorem finThreeRawDiagram_sectionEquiv_and_eval :
    SectionEquiv finThreeRawDiagram finThreeReducedDiagram ∧
      verticalDiagramEquivHom (0 : Fin 3) 2 (Quot.mk SectionEquiv finThreeRawDiagram) =
        finThreeStep₀₁ ≫ finThreeStep₁₂ := by
  refine ⟨?_, ?_⟩
  · rw [sectionEquiv_iff_composePath_eq]
    simp only [finThreeRawDiagram, finThreeReducedDiagram, composePath_cons, composePath_nil,
      Category.id_comp, Category.comp_id, composePath_toPath]
  · simp only [verticalDiagramEquivHom_mk, finThreeRawDiagram, composePath_cons, composePath_nil,
      Category.id_comp, Category.comp_id]

/-- Non-thin functor `Fin 3 ⥤ Type` sending every object to `ℕ` and a morphism `i ⟶ j` (`i ≤ j`)
to translation `n ↦ n + (j - i)`. -/
@[expose, implicit_reducible]
def shiftOneFunctor : Fin 3 ⥤ Type where
  obj _ := ℕ
  map {i j} _ := TypeCat.ofHom (fun n ↦ n + (j.val - i.val))
  map_id i := by
    ext n
    simp
  map_comp {i j k} f g := by
    have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp (leOfHom f)
    have hjk : j.val ≤ k.val := Fin.le_iff_val_le_val.mp (leOfHom g)
    ext n
    change n + (k.val - i.val) = (n + (j.val - i.val)) + (k.val - j.val)
    omega

/-- Non-thin functor `Fin 3 ⥤ Type` sending every object to `ℕ` and a morphism `i ⟶ j` (`i ≤ j`)
to double translation `n ↦ n + 2 * (j - i)`. -/
@[expose, implicit_reducible]
def shiftTwoFunctor : Fin 3 ⥤ Type where
  obj _ := ℕ
  map {i j} _ := TypeCat.ofHom (fun n ↦ n + 2 * (j.val - i.val))
  map_id i := by
    ext n
    simp
  map_comp {i j k} f g := by
    have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp (leOfHom f)
    have hjk : j.val ≤ k.val := Fin.le_iff_val_le_val.mp (leOfHom g)
    ext n
    change n + 2 * (k.val - i.val) = (n + 2 * (j.val - i.val)) + 2 * (k.val - j.val)
    omega

/-- `shiftOneFunctor` and `shiftTwoFunctor` are genuinely distinct functors `Fin 3 ⥤ Type`. -/
theorem shiftOneFunctor_ne_shiftTwoFunctor : shiftOneFunctor ≠ shiftTwoFunctor := by
  intro h
  have hmap : HEq (shiftOneFunctor.map finThreeStep₀₁) (shiftTwoFunctor.map finThreeStep₀₁) := by
    rw [h]
  have h0 := congr_arg (fun f : (ℕ : Type) ⟶ (ℕ : Type) ↦ f 0) (eq_of_heq hmap)
  change 0 + (1 - 0) = 0 + 2 * (1 - 0) at h0
  omega

/-- Non-identity natural transformation `shiftOneFunctor ⟶ shiftTwoFunctor` given on each object
`i : Fin 3` by doubling `n ↦ 2 * n`. -/
@[expose, implicit_reducible]
def doubleNatTrans : shiftOneFunctor ⟶ shiftTwoFunctor where
  app _ := TypeCat.ofHom (fun (n : ℕ) ↦ 2 * n)
  naturality {i j} _ := by
    ext (n : ℕ)
    change 2 * (n + (j.val - i.val)) = 2 * n + 2 * (j.val - i.val)
    omega

/-- Concrete verification of `natTrans_slide_diagram` and `sectionEquiv_natTrans_slide_diagram`
for `doubleNatTrans` across the 4-column diagram `finThreeRawDiagram`, together with explicit
pointwise evaluation `n ↦ 2 * n + 4` in the non-thin target category `Type`. -/
theorem doubleNatTrans_slide_finThreeRawDiagram (n : ℕ) :
    SectionEquiv
        ((mapDiagram shiftOneFunctor finThreeRawDiagram).cons (doubleNatTrans.app 2))
        ((doubleNatTrans.app 0).toPath.comp (mapDiagram shiftTwoFunctor finThreeRawDiagram)) ∧
      (shiftOneFunctor.map (composePath finThreeRawDiagram) ≫ doubleNatTrans.app 2) n =
        2 * n + 4 ∧
      (doubleNatTrans.app 0 ≫ shiftTwoFunctor.map (composePath finThreeRawDiagram)) n =
        2 * n + 4 := by
  have hcomp : composePath finThreeRawDiagram = finThreeStep₀₁ ≫ finThreeStep₁₂ := by
    simp only [finThreeRawDiagram, composePath_cons, composePath_nil,
      Category.id_comp, Category.comp_id]
  have hslide :
      (shiftOneFunctor.map (composePath finThreeRawDiagram) ≫ doubleNatTrans.app 2) n =
        2 * n + 4 := by
    rw [hcomp]
    change 2 * (n + (2 - 0)) = 2 * n + 4
    omega
  refine ⟨sectionEquiv_natTrans_slide_diagram doubleNatTrans finThreeRawDiagram, hslide, ?_⟩
  rw [← natTrans_slide_diagram doubleNatTrans finThreeRawDiagram]
  exact hslide

/-- Non-commuting endomorphism diagrams in `Type` on `ℕ` are separated by `SectionEquiv`,
confirming that diagrammatic equivalence does not collapse distinct morphisms. -/
theorem not_sectionEquiv_noncomm_type_diagrams :
    let addOne : (ℕ : Type) ⟶ (ℕ : Type) := TypeCat.ofHom (fun n ↦ n + 1)
    let mulTwo : (ℕ : Type) ⟶ (ℕ : Type) := TypeCat.ofHom (fun n ↦ 2 * n)
    ¬ SectionEquiv (addOne.toPath.cons mulTwo) (mulTwo.toPath.cons addOne) := by
  intro addOne mulTwo h
  have heq := (sectionEquiv_iff_composePath_eq _ _).mp h
  simp only [composePath_cons, composePath_toPath] at heq
  have h0 : (addOne ≫ mulTwo) 0 = (mulTwo ≫ addOne) 0 := congr_arg (fun f ↦ f 0) heq
  change 2 * (0 + 1) = 2 * 0 + 1 at h0
  omega

end BenchmarkExamples

end Papers.arxiv_2404_00249
