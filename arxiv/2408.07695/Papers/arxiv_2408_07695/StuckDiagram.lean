module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Bondarenko, Jose Ceniceros,
   Mohamed Elhamdadi, Brooke Jones, "Generalized Quandle Polynomials and Their Applications to
   Stuquandles, Stuck Links, and RNA Folding", arXiv:2408.07695,
   https://arxiv.org/abs/2408.07695. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2408_07695.Stuquandle

/-!
# Oriented Stuck Link Diagrams and Fundamental Stuquandles

This module formalizes the diagrammatic and presentation-theoretic foundations in Sections 2 and 4
of Bondarenko, Ceniceros, Elhamdadi, and Jones (`arXiv:2408.07695`):

- Oriented stuck link diagrams with classical and stuck crossings and their stuquandle colorings
  (Section 2 and Section 4, Figure 9).
- The recursive word algebra `StuquandleWord`, free stuquandles `FreeStuquandle`, and the
  fundamental stuquandle `FundamentalStuquandle` of a stuck link diagram (`Definition 4.9`),
  together with the universal bijection `FundamentalStuquandle.homEquivColoring`, the image
  generation theorem `FundamentalStuquandle.range_eq_closure`, and the counting-invariant identity
  `FundamentalStuquandle.card_hom_eq_card_coloring`.

Oriented stuck Reidemeister equivalence, invariance theorems, RNA arc diagrams, and `Example 4.10`
are formalized in `Papers.arxiv_2408_07695.StuckReidemeister`.

## Main declarations

- `Papers.arxiv_2408_07695.StuckCrossing`, `Papers.arxiv_2408_07695.StuckLinkDiagram`,
  `Papers.arxiv_2408_07695.StuckLinkDiagram.Coloring`,
  `Papers.arxiv_2408_07695.StuckLinkDiagram.countingInvariant`.
- `Papers.arxiv_2408_07695.StuquandleWord`, `Papers.arxiv_2408_07695.PresentedStuquandle`,
  `Papers.arxiv_2408_07695.FreeStuquandle`,
  `Papers.arxiv_2408_07695.FundamentalStuquandle`,
  `Papers.arxiv_2408_07695.FundamentalStuquandle.homEquivColoring`,
  `Papers.arxiv_2408_07695.FundamentalStuquandle.range_eq_closure`,
  `Papers.arxiv_2408_07695.FundamentalStuquandle.card_hom_eq_card_coloring`.

## Source correspondence

`main.tex` (`arXiv:2408.07695`, Sections 2 and 4):
- Section 2 (`\label{RSK}`, Figure 2 `\label{StuckX}`): `StuckCrossing`, `StuckLinkDiagram`.
- Section 4 (`\label{sec4}`, Figure 9 `\label{newrule}`, Definition 4.9):
  `StuckCrossing.Satisfies`, `StuquandleWord`, `FreeStuquandle`, `FundamentalStuquandle`,
  `FundamentalStuquandle.homEquivColoring`, `FundamentalStuquandle.range_eq_closure`,
  `FundamentalStuquandle.card_hom_eq_card_coloring`.

## Formalization Notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2408_07695

/-! ### Oriented Stuck Crossings, Diagrams, and Colorings -/

/-- A crossing in an oriented stuck link diagram, recording incident arc/semiarc labels following
Figure 9 of `arXiv:2408.07695`. -/
inductive StuckCrossing (Arc : Type*) where
  /-- Positive classical crossing (Figure 9a): `outUnder = inUnder * over = over ◃ inUnder`. -/
  | posClassical (over inUnder outUnder : Arc)
  /-- Negative classical crossing (Figure 9b): `outUnder = inUnder \bar{*} over`. -/
  | negClassical (over inUnder outUnder : Arc)
  /-- Positive stuck crossing (Figure 9c): `outOver = R₁(inUnder, inOver)`,
  `outUnder = R₂(inUnder, inOver)`. -/
  | posStuck (inUnder inOver outOver outUnder : Arc)
  /-- Negative stuck crossing (Figure 9d): `outUnder = R₃(inUnder, inOver)`,
  `outOver = R₄(inUnder, inOver)`. -/
  | negStuck (inUnder inOver outUnder outOver : Arc)
  deriving DecidableEq

namespace StuckCrossing

/-- Relabel the incident arcs of a `StuckCrossing` along a function `f : α → β`. -/
def map {α β : Type*} (f : α → β) : StuckCrossing α → StuckCrossing β
  | .posClassical y x z => .posClassical (f y) (f x) (f z)
  | .negClassical y x z => .negClassical (f y) (f x) (f z)
  | .posStuck x y u v => .posStuck (f x) (f y) (f u) (f v)
  | .negStuck y x u v => .negStuck (f y) (f x) (f u) (f v)

/-- `map` on `posClassical`. -/
@[simp, grind =] theorem map_posClassical {α β : Type*} (f : α → β) (y x z : α) :
    map f (.posClassical y x z) = .posClassical (f y) (f x) (f z) := by rfl

/-- `map` on `negClassical`. -/
@[simp, grind =] theorem map_negClassical {α β : Type*} (f : α → β) (y x z : α) :
    map f (.negClassical y x z) = .negClassical (f y) (f x) (f z) := by rfl

/-- `map` on `posStuck`. -/
@[simp, grind =] theorem map_posStuck {α β : Type*} (f : α → β) (x y u v : α) :
    map f (.posStuck x y u v) = .posStuck (f x) (f y) (f u) (f v) := by rfl

/-- `map` on `negStuck`. -/
@[simp, grind =] theorem map_negStuck {α β : Type*} (f : α → β) (y x u v : α) :
    map f (.negStuck y x u v) = .negStuck (f y) (f x) (f u) (f v) := by rfl

/-- Mapping by the identity fixes every crossing. -/
@[simp] theorem map_id {α : Type*} (c : StuckCrossing α) : map id c = c := by
  cases c <;> rfl

/-- Functoriality of `StuckCrossing.map`. -/
@[simp] theorem map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (c : StuckCrossing α) :
    map g (map f c) = map (g ∘ f) c := by
  cases c <;> rfl

/-- The coloring condition imposed by a crossing `c` on a label assignment `col : Arc → X`
into an oriented stuquandle `X` (Figure 9). -/
def Satisfies {Arc X : Type*} [Stuquandle X] (c : StuckCrossing Arc) (col : Arc → X) : Prop :=
  match c with
  | .posClassical y x z => col z = col y ◃ col x
  | .negClassical y x z => col z = col y ◃⁻¹ col x
  | .posStuck x y u v =>
      col u = Singquandle.R₁ (col x) (col y) ∧ col v = Singquandle.R₂ (col x) (col y)
  | .negStuck y x u v =>
      col u = Stuquandle.R₃ (col y) (col x) ∧ col v = Stuquandle.R₄ (col y) (col x)

/-- Coloring condition at a positive classical crossing. -/
@[simp, grind =] theorem satisfies_posClassical {Arc X : Type*} [Stuquandle X]
    (y x z : Arc) (col : Arc → X) :
    (posClassical y x z).Satisfies col ↔ col z = col y ◃ col x := by rfl

/-- Coloring condition at a negative classical crossing. -/
@[simp, grind =] theorem satisfies_negClassical {Arc X : Type*} [Stuquandle X]
    (y x z : Arc) (col : Arc → X) :
    (negClassical y x z).Satisfies col ↔ col z = col y ◃⁻¹ col x := by rfl

/-- Coloring condition at a positive stuck crossing. -/
@[simp, grind =] theorem satisfies_posStuck {Arc X : Type*} [Stuquandle X]
    (x y u v : Arc) (col : Arc → X) :
    (posStuck x y u v).Satisfies col ↔
      col u = Singquandle.R₁ (col x) (col y) ∧ col v = Singquandle.R₂ (col x) (col y) := by rfl

/-- Coloring condition at a negative stuck crossing. -/
@[simp, grind =] theorem satisfies_negStuck {Arc X : Type*} [Stuquandle X]
    (y x u v : Arc) (col : Arc → X) :
    (negStuck y x u v).Satisfies col ↔
      col u = Stuquandle.R₃ (col y) (col x) ∧ col v = Stuquandle.R₄ (col y) (col x) := by rfl

/-- Pullback of crossing satisfaction along arc relabeling `StuckCrossing.map`. -/
@[simp] theorem satisfies_map_iff {α β X : Type*} [Stuquandle X]
    (f : α → β) (c : StuckCrossing α) (col : β → X) :
    (c.map f).Satisfies col ↔ c.Satisfies (col ∘ f) := by
  cases c <;> rfl

/-- Postcomposing a coloring with a `StuquandleHom` preserves crossing satisfaction. -/
theorem Satisfies.comp_hom {Arc X Y : Type*} [Stuquandle X] [Stuquandle Y]
    {c : StuckCrossing Arc} {col : Arc → X} (h : c.Satisfies col) (φ : StuquandleHom X Y) :
    c.Satisfies (φ ∘ col) := by
  cases c with
  | posClassical y x z =>
    simp only [satisfies_posClassical, Function.comp_apply] at h ⊢
    rw [h, φ.map_act]
  | negClassical y x z =>
    simp only [satisfies_negClassical, Function.comp_apply] at h ⊢
    rw [h, φ.map_invAct]
  | posStuck x y u v =>
    simp only [satisfies_posStuck, Function.comp_apply] at h ⊢
    exact ⟨by rw [h.1, φ.map_R₁], by rw [h.2, φ.map_R₂]⟩
  | negStuck y x u v =>
    simp only [satisfies_negStuck, Function.comp_apply] at h ⊢
    exact ⟨by rw [h.1, φ.map_R₃], by rw [h.2, φ.map_R₄]⟩

/-- Decidability of crossing satisfaction when the target stuquandle has decidable equality. -/
instance instDecidableSatisfies {Arc X : Type*} [Stuquandle X] [DecidableEq X]
    (c : StuckCrossing Arc) (col : Arc → X) : Decidable (c.Satisfies col) := by
  cases c <;> simp only [satisfies_posClassical, satisfies_negClassical,
    satisfies_posStuck, satisfies_negStuck] <;> infer_instance

end StuckCrossing

/-- An oriented stuck link diagram consists of a type of arc/semiarc labels `Arc` together with
a finite list of classical and stuck crossings. -/
structure StuckLinkDiagram where
  /-- Type of arc labels (at classical crossings) and semiarc labels (at stuck crossings). -/
  Arc : Type
  /-- Finite list of oriented classical and stuck crossings in the diagram. -/
  crossings : List (StuckCrossing Arc)

namespace StuckLinkDiagram

/-- A map `col : D.Arc → X` is a valid stuquandle coloring of `D` if it satisfies the crossing
relation at every crossing of `D`. -/
def IsColoring (D : StuckLinkDiagram) {X : Type*} [Stuquandle X] (col : D.Arc → X) : Prop :=
  ∀ c ∈ D.crossings, c.Satisfies col

/-- Definitional characterization of `StuckLinkDiagram.IsColoring`. -/
theorem isColoring_iff (D : StuckLinkDiagram) {X : Type*} [Stuquandle X] (col : D.Arc → X) :
    D.IsColoring col ↔ ∀ c ∈ D.crossings, c.Satisfies col := by rfl

/-- Decidability of `StuckLinkDiagram.IsColoring` when `X` has decidable equality. -/
instance instDecidableIsColoring (D : StuckLinkDiagram) {X : Type*} [Stuquandle X]
    [DecidableEq X] (col : D.Arc → X) : Decidable (D.IsColoring col) :=
  decidable_of_iff (∀ c ∈ D.crossings, c.Satisfies col) (isColoring_iff D col).symm

/-- The type of valid `X`-colorings of a stuck link diagram `D`. -/
abbrev Coloring (D : StuckLinkDiagram) (X : Type*) [Stuquandle X] :=
  {col : D.Arc → X // D.IsColoring col}

/-- The stuquandle coloring counting invariant `Col_X(D) = |Col_X(D)|`. -/
def countingInvariant (D : StuckLinkDiagram) (X : Type*) [Stuquandle X]
    [Fintype (D.Coloring X)] : ℕ :=
  Fintype.card (D.Coloring X)

/-- Definitional unfolding of `StuckLinkDiagram.countingInvariant`. -/
theorem countingInvariant_def (D : StuckLinkDiagram) (X : Type*) [Stuquandle X]
    [Fintype (D.Coloring X)] :
    D.countingInvariant X = Fintype.card (D.Coloring X) := by rfl

end StuckLinkDiagram

/-! ### Recursive Words, Free Stuquandle, and Fundamental Stuquandle (`Definition 4.9`) -/

/-- Recursive stuquandle words `W(S)` generated by a set `S` (Step 1 of Definition 4.9).
Here `act y x` represents `x * y = y ◃ x` and `invAct y x` represents `x \bar{*} y = y ◃⁻¹ x`. -/
inductive StuquandleWord (S : Type*) where
  /-- Generator word corresponding to an element of `S`. -/
  | var : S → StuquandleWord S
  /-- Quandle left-action word `y ◃ x` (paper notation `x * y`). -/
  | act : StuquandleWord S → StuquandleWord S → StuquandleWord S
  /-- Inverse quandle left-action word `y ◃⁻¹ x` (paper notation `x \bar{*} y`). -/
  | invAct : StuquandleWord S → StuquandleWord S → StuquandleWord S
  /-- Positive stuck operation `R₁`. -/
  | r₁ : StuquandleWord S → StuquandleWord S → StuquandleWord S
  /-- Positive stuck operation `R₂`. -/
  | r₂ : StuquandleWord S → StuquandleWord S → StuquandleWord S
  /-- Negative stuck operation `R₃`. -/
  | r₃ : StuquandleWord S → StuquandleWord S → StuquandleWord S
  /-- Negative stuck operation `R₄`. -/
  | r₄ : StuquandleWord S → StuquandleWord S → StuquandleWord S

namespace StuquandleWord

/-- Evaluate a stuquandle word in a target stuquandle `X` along a generator assignment `f`. -/
def eval {S X : Type*} [Stuquandle X] (f : S → X) : StuquandleWord S → X
  | .var s => f s
  | .act y x => eval f y ◃ eval f x
  | .invAct y x => eval f y ◃⁻¹ eval f x
  | .r₁ x y => Singquandle.R₁ (eval f x) (eval f y)
  | .r₂ x y => Singquandle.R₂ (eval f x) (eval f y)
  | .r₃ x y => Stuquandle.R₃ (eval f x) (eval f y)
  | .r₄ x y => Stuquandle.R₄ (eval f x) (eval f y)

/-- Evaluation of `StuquandleWord.var`. -/
@[simp, grind =] theorem eval_var {S X : Type*} [Stuquandle X] (f : S → X) (s : S) :
    eval f (.var s) = f s := by rfl

/-- Evaluation of `StuquandleWord.act`. -/
@[simp, grind =] theorem eval_act {S X : Type*} [Stuquandle X] (f : S → X)
    (y x : StuquandleWord S) : eval f (.act y x) = eval f y ◃ eval f x := by rfl

/-- Evaluation of `StuquandleWord.invAct`. -/
@[simp, grind =] theorem eval_invAct {S X : Type*} [Stuquandle X] (f : S → X)
    (y x : StuquandleWord S) : eval f (.invAct y x) = eval f y ◃⁻¹ eval f x := by rfl

/-- Evaluation of `StuquandleWord.r₁`. -/
@[simp, grind =] theorem eval_r₁ {S X : Type*} [Stuquandle X] (f : S → X)
    (x y : StuquandleWord S) : eval f (.r₁ x y) = Singquandle.R₁ (eval f x) (eval f y) := by rfl

/-- Evaluation of `StuquandleWord.r₂`. -/
@[simp, grind =] theorem eval_r₂ {S X : Type*} [Stuquandle X] (f : S → X)
    (x y : StuquandleWord S) : eval f (.r₂ x y) = Singquandle.R₂ (eval f x) (eval f y) := by rfl

/-- Evaluation of `StuquandleWord.r₃`. -/
@[simp, grind =] theorem eval_r₃ {S X : Type*} [Stuquandle X] (f : S → X)
    (x y : StuquandleWord S) : eval f (.r₃ x y) = Stuquandle.R₃ (eval f x) (eval f y) := by rfl

/-- Evaluation of `StuquandleWord.r₄`. -/
@[simp, grind =] theorem eval_r₄ {S X : Type*} [Stuquandle X] (f : S → X)
    (x y : StuquandleWord S) : eval f (.r₄ x y) = Stuquandle.R₄ (eval f x) (eval f y) := by rfl

end StuquandleWord

/-- Crossing relations in `StuquandleWord Arc` determined by a crossing `c` (Step 3 of
Definition 4.9). -/
def StuckCrossing.relations {Arc : Type*} (c : StuckCrossing Arc) :
    List (StuquandleWord Arc × StuquandleWord Arc) :=
  match c with
  | .posClassical y x z => [(.var z, .act (.var y) (.var x))]
  | .negClassical y x z => [(.var z, .invAct (.var y) (.var x))]
  | .posStuck x y u v =>
      [(.var u, .r₁ (.var x) (.var y)), (.var v, .r₂ (.var x) (.var y))]
  | .negStuck y x u v =>
      [(.var u, .r₃ (.var y) (.var x)), (.var v, .r₄ (.var y) (.var x))]

/-- Crossing relations of a positive classical crossing. -/
@[simp] theorem StuckCrossing.relations_posClassical {Arc : Type*} (y x z : Arc) :
    (StuckCrossing.posClassical y x z).relations = [(.var z, .act (.var y) (.var x))] := by rfl

/-- Crossing relations of a negative classical crossing. -/
@[simp] theorem StuckCrossing.relations_negClassical {Arc : Type*} (y x z : Arc) :
    (StuckCrossing.negClassical y x z).relations = [(.var z, .invAct (.var y) (.var x))] := by rfl

/-- Crossing relations of a positive stuck crossing. -/
@[simp] theorem StuckCrossing.relations_posStuck {Arc : Type*} (x y u v : Arc) :
    (StuckCrossing.posStuck x y u v).relations =
      [(.var u, .r₁ (.var x) (.var y)), (.var v, .r₂ (.var x) (.var y))] := by rfl

/-- Crossing relations of a negative stuck crossing. -/
@[simp] theorem StuckCrossing.relations_negStuck {Arc : Type*} (y x u v : Arc) :
    (StuckCrossing.negStuck y x u v).relations =
      [(.var u, .r₃ (.var y) (.var x)), (.var v, .r₄ (.var y) (.var x))] := by rfl

/-- Congruence relation on `StuquandleWord S` generated by the quandle, singquandle, and
stuquandle axioms together with a list of presentation relations `rels`. -/
inductive StuquandleRel {S : Type*} (rels : List (StuquandleWord S × StuquandleWord S)) :
    StuquandleWord S → StuquandleWord S → Prop where
  /-- Generating relation from `rels`. -/
  | of_mem {u v} : (u, v) ∈ rels → StuquandleRel rels u v
  /-- Reflexivity. -/
  | refl (u) : StuquandleRel rels u u
  /-- Symmetry. -/
  | symm {u v} : StuquandleRel rels u v → StuquandleRel rels v u
  /-- Transitivity. -/
  | trans {u v w} : StuquandleRel rels u v → StuquandleRel rels v w → StuquandleRel rels u w
  /-- Congruence for `act`. -/
  | act_congr {u₁ u₂ v₁ v₂} :
      StuquandleRel rels u₁ u₂ → StuquandleRel rels v₁ v₂ →
      StuquandleRel rels (.act u₁ v₁) (.act u₂ v₂)
  /-- Congruence for `invAct`. -/
  | invAct_congr {u₁ u₂ v₁ v₂} :
      StuquandleRel rels u₁ u₂ → StuquandleRel rels v₁ v₂ →
      StuquandleRel rels (.invAct u₁ v₁) (.invAct u₂ v₂)
  /-- Congruence for `r₁`. -/
  | r₁_congr {u₁ u₂ v₁ v₂} :
      StuquandleRel rels u₁ u₂ → StuquandleRel rels v₁ v₂ →
      StuquandleRel rels (.r₁ u₁ v₁) (.r₁ u₂ v₂)
  /-- Congruence for `r₂`. -/
  | r₂_congr {u₁ u₂ v₁ v₂} :
      StuquandleRel rels u₁ u₂ → StuquandleRel rels v₁ v₂ →
      StuquandleRel rels (.r₂ u₁ v₁) (.r₂ u₂ v₂)
  /-- Congruence for `r₃`. -/
  | r₃_congr {u₁ u₂ v₁ v₂} :
      StuquandleRel rels u₁ u₂ → StuquandleRel rels v₁ v₂ →
      StuquandleRel rels (.r₃ u₁ v₁) (.r₃ u₂ v₂)
  /-- Congruence for `r₄`. -/
  | r₄_congr {u₁ u₂ v₁ v₂} :
      StuquandleRel rels u₁ u₂ → StuquandleRel rels v₁ v₂ →
      StuquandleRel rels (.r₄ u₁ v₁) (.r₄ u₂ v₂)
  /-- Quandle self-distributivity: `z ◃ (y ◃ x) = (z ◃ y) ◃ (z ◃ x)`. -/
  | self_distrib (z y x) :
      StuquandleRel rels (.act z (.act y x)) (.act (.act z y) (.act z x))
  /-- Quandle left inverse: `x ◃⁻¹ (x ◃ y) = y`. -/
  | left_inv (x y) : StuquandleRel rels (.invAct x (.act x y)) y
  /-- Quandle right inverse: `x ◃ (x ◃⁻¹ y) = y`. -/
  | right_inv (x y) : StuquandleRel rels (.act x (.invAct x y)) y
  /-- Quandle idempotency: `x ◃ x = x`. -/
  | fix (x) : StuquandleRel rels (.act x x) x
  /-- Singquandle axiom (1). -/
  | sing_ax₁ (x y z) :
      StuquandleRel rels (.act y (.r₁ (.invAct y x) z)) (.r₁ x (.act y z))
  /-- Singquandle axiom (2). -/
  | sing_ax₂ (x y z) :
      StuquandleRel rels (.r₂ (.invAct y x) z) (.invAct y (.r₂ x (.act y z)))
  /-- Singquandle axiom (3). -/
  | sing_ax₃ (x y z) :
      StuquandleRel rels (.act x (.invAct (.r₁ x z) y)) (.invAct z (.act (.r₂ x z) y))
  /-- Singquandle axiom (4). -/
  | sing_ax₄ (x y) : StuquandleRel rels (.r₂ x y) (.r₁ y (.act y x))
  /-- Singquandle axiom (5). -/
  | sing_ax₅ (x y) : StuquandleRel rels (.act (.r₂ x y) (.r₁ x y)) (.r₂ y (.act y x))
  /-- Stuquandle axiom (6). -/
  | stu_ax₆ (x y) : StuquandleRel rels (.act (.r₄ y x) (.r₃ y x)) (.r₄ (.act y x) y)
  /-- Stuquandle axiom (7). -/
  | stu_ax₇ (x y) : StuquandleRel rels (.r₄ y x) (.r₃ (.act y x) y)
  /-- Stuquandle axiom (8). -/
  | stu_ax₈ (x y z) :
      StuquandleRel rels (.r₃ (.act x y) z) (.act x (.r₃ y (.invAct x z)))
  /-- Stuquandle axiom (9). -/
  | stu_ax₉ (x y z) :
      StuquandleRel rels (.r₄ y (.invAct x z)) (.invAct x (.r₄ (.act x y) z))
  /-- Stuquandle axiom (10). -/
  | stu_ax₁₀ (x y z) :
      StuquandleRel rels (.invAct y (.act (.r₄ y z) x)) (.act z (.invAct (.r₃ y z) x))

/-- The stuquandle presented by generators `S` and defining relations `rels`. -/
abbrev PresentedStuquandle (S : Type*) (rels : List (StuquandleWord S × StuquandleWord S)) :
    Type _ :=
  Quot (StuquandleRel rels)

namespace PresentedStuquandle

variable {S : Type*} {rels : List (StuquandleWord S × StuquandleWord S)}

/-- Quotient projection from `StuquandleWord S` to `PresentedStuquandle S rels`. -/
def mk (w : StuquandleWord S) : PresentedStuquandle S rels :=
  Quot.mk (StuquandleRel rels) w

/-- Canonical generator image of `s : S` in `PresentedStuquandle S rels`. -/
def gen (s : S) : PresentedStuquandle S rels :=
  mk (.var s)

/-- Canonical `Stuquandle` instance on `PresentedStuquandle S rels`. -/
instance instStuquandle : Stuquandle (PresentedStuquandle S rels) where
  act := Quot.lift₂ (fun u v ↦ Quot.mk (StuquandleRel rels) (.act u v))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.act_congr (.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.act_congr h (.refl _)))
  invAct := Quot.lift₂ (fun u v ↦ Quot.mk (StuquandleRel rels) (.invAct u v))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.invAct_congr (.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.invAct_congr h (.refl _)))
  self_distrib := by
    intro x y z
    rcases Quot.exists_rep x with ⟨u, rfl⟩
    rcases Quot.exists_rep y with ⟨v, rfl⟩
    rcases Quot.exists_rep z with ⟨w, rfl⟩
    exact Quot.sound (.self_distrib u v w)
  left_inv x y := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩
    rcases Quot.exists_rep y with ⟨v, rfl⟩
    exact Quot.sound (.left_inv u v)
  right_inv x y := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩
    rcases Quot.exists_rep y with ⟨v, rfl⟩
    exact Quot.sound (.right_inv u v)
  fix := by
    intro x; rcases Quot.exists_rep x with ⟨u, rfl⟩; exact Quot.sound (.fix u)
  R₁ := Quot.lift₂ (fun u v ↦ Quot.mk (StuquandleRel rels) (.r₁ u v))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.r₁_congr (.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.r₁_congr h (.refl _)))
  R₂ := Quot.lift₂ (fun u v ↦ Quot.mk (StuquandleRel rels) (.r₂ u v))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.r₂_congr (.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.r₂_congr h (.refl _)))
  sing_ax₁ x y z := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    rcases Quot.exists_rep z with ⟨w, rfl⟩; exact Quot.sound (.sing_ax₁ u v w)
  sing_ax₂ x y z := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    rcases Quot.exists_rep z with ⟨w, rfl⟩; exact Quot.sound (.sing_ax₂ u v w)
  sing_ax₃ x y z := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    rcases Quot.exists_rep z with ⟨w, rfl⟩; exact Quot.sound (.sing_ax₃ u v w)
  sing_ax₄ x y := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    exact Quot.sound (.sing_ax₄ u v)
  sing_ax₅ x y := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    exact Quot.sound (.sing_ax₅ u v)
  R₃ := Quot.lift₂ (fun u v ↦ Quot.mk (StuquandleRel rels) (.r₃ u v))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.r₃_congr (.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.r₃_congr h (.refl _)))
  R₄ := Quot.lift₂ (fun u v ↦ Quot.mk (StuquandleRel rels) (.r₄ u v))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.r₄_congr (.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (StuquandleRel.r₄_congr h (.refl _)))
  stu_ax₆ x y := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    exact Quot.sound (.stu_ax₆ u v)
  stu_ax₇ x y := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    exact Quot.sound (.stu_ax₇ u v)
  stu_ax₈ x y z := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    rcases Quot.exists_rep z with ⟨w, rfl⟩; exact Quot.sound (.stu_ax₈ u v w)
  stu_ax₉ x y z := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    rcases Quot.exists_rep z with ⟨w, rfl⟩; exact Quot.sound (.stu_ax₉ u v w)
  stu_ax₁₀ x y z := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩
    rcases Quot.exists_rep z with ⟨w, rfl⟩; exact Quot.sound (.stu_ax₁₀ u v w)

/-- Quotient projection of a variable equals `gen`. -/
@[simp] theorem mk_var (s : S) : (mk (.var s) : PresentedStuquandle S rels) = gen s := by rfl

/-- Quotient projection commutes with `act`. -/
@[simp] theorem mk_act (u v : StuquandleWord S) :
    (mk (.act u v) : PresentedStuquandle S rels) = mk u ◃ mk v := by rfl

/-- Quotient projection commutes with `invAct`. -/
@[simp] theorem mk_invAct (u v : StuquandleWord S) :
    (mk (.invAct u v) : PresentedStuquandle S rels) = mk u ◃⁻¹ mk v := by rfl

/-- Quotient projection commutes with `r₁`. -/
@[simp] theorem mk_r₁ (u v : StuquandleWord S) :
    (mk (.r₁ u v) : PresentedStuquandle S rels) = Singquandle.R₁ (mk u) (mk v) := by rfl

/-- Quotient projection commutes with `r₂`. -/
@[simp] theorem mk_r₂ (u v : StuquandleWord S) :
    (mk (.r₂ u v) : PresentedStuquandle S rels) = Singquandle.R₂ (mk u) (mk v) := by rfl

/-- Quotient projection commutes with `r₃`. -/
@[simp] theorem mk_r₃ (u v : StuquandleWord S) :
    (mk (.r₃ u v) : PresentedStuquandle S rels) = Stuquandle.R₃ (mk u) (mk v) := by rfl

/-- Quotient projection commutes with `r₄`. -/
@[simp] theorem mk_r₄ (u v : StuquandleWord S) :
    (mk (.r₄ u v) : PresentedStuquandle S rels) = Stuquandle.R₄ (mk u) (mk v) := by rfl

/-- Any defining relation `(u, v) ∈ rels` holds in `PresentedStuquandle S rels`. -/
theorem mk_eq_of_mem {u v : StuquandleWord S} (h : (u, v) ∈ rels) :
    (mk u : PresentedStuquandle S rels) = mk v :=
  Quot.sound (StuquandleRel.of_mem h)

/-- Word evaluation respects `StuquandleRel rels` whenever all defining relations hold. -/
theorem eval_eq_of_rel {X : Type*} [Stuquandle X] {f : S → X}
    (hrels : ∀ p ∈ rels, StuquandleWord.eval f p.1 = StuquandleWord.eval f p.2)
    {u v : StuquandleWord S} (h : StuquandleRel rels u v) :
    StuquandleWord.eval f u = StuquandleWord.eval f v := by
  induction h with
  | of_mem hm => exact hrels _ hm
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | act_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | invAct_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | r₁_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | r₂_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | r₃_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | r₄_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | self_distrib _ _ _ => exact Rack.self_distrib
  | left_inv _ _ => exact Rack.invAct_act_eq _ _
  | right_inv _ _ => exact Rack.act_invAct_eq _ _
  | fix _ => exact Quandle.fix
  | sing_ax₁ _ _ _ => exact Singquandle.sing_ax₁ _ _ _
  | sing_ax₂ _ _ _ => exact Singquandle.sing_ax₂ _ _ _
  | sing_ax₃ _ _ _ => exact Singquandle.sing_ax₃ _ _ _
  | sing_ax₄ _ _ => exact Singquandle.sing_ax₄ _ _
  | sing_ax₅ _ _ => exact Singquandle.sing_ax₅ _ _
  | stu_ax₆ _ _ => exact Stuquandle.stu_ax₆ _ _
  | stu_ax₇ _ _ => exact Stuquandle.stu_ax₇ _ _
  | stu_ax₈ _ _ _ => exact Stuquandle.stu_ax₈ _ _ _
  | stu_ax₉ _ _ _ => exact Stuquandle.stu_ax₉ _ _ _
  | stu_ax₁₀ _ _ _ => exact Stuquandle.stu_ax₁₀ _ _ _

/-- Universal lift from a generator map respecting all presentation relations to a
`StuquandleHom`. -/
def lift {X : Type*} [Stuquandle X] (f : S → X)
    (hrels : ∀ p ∈ rels, StuquandleWord.eval f p.1 = StuquandleWord.eval f p.2) :
    StuquandleHom (PresentedStuquandle S rels) X where
  toFun := Quot.lift (StuquandleWord.eval f) (fun _ _ h ↦ eval_eq_of_rel hrels h)
  map_act' := by
    intro x y; rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩; rfl
  map_R₁' := by
    intro x y; rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩; rfl
  map_R₂' := by
    intro x y; rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩; rfl
  map_R₃' := by
    intro x y; rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩; rfl
  map_R₄' := by
    intro x y; rcases Quot.exists_rep x with ⟨u, rfl⟩; rcases Quot.exists_rep y with ⟨v, rfl⟩; rfl

/-- Evaluation of `PresentedStuquandle.lift` on a generator. -/
@[simp, grind =] theorem lift_gen {X : Type*} [Stuquandle X] (f : S → X)
    (hrels : ∀ p ∈ rels, StuquandleWord.eval f p.1 = StuquandleWord.eval f p.2) (s : S) :
    lift f hrels (gen s) = f s := by rfl

/-- Two stuquandle homomorphisms out of `PresentedStuquandle S rels` are equal if they agree on
all generators `gen s`. -/
theorem hom_ext {X : Type*} [Stuquandle X] {φ ψ : StuquandleHom (PresentedStuquandle S rels) X}
    (h : ∀ s : S, φ (gen s) = ψ (gen s)) : φ = ψ := by
  ext x
  rcases Quot.exists_rep x with ⟨w, rfl⟩
  change φ (mk w) = ψ (mk w)
  induction w with
  | var s => exact h s
  | act _ _ ihu ihv => rw [mk_act, φ.map_act, ψ.map_act, ihu, ihv]
  | invAct _ _ ihu ihv => rw [mk_invAct, φ.map_invAct, ψ.map_invAct, ihu, ihv]
  | r₁ _ _ ihu ihv => rw [mk_r₁, φ.map_R₁, ψ.map_R₁, ihu, ihv]
  | r₂ _ _ ihu ihv => rw [mk_r₂, φ.map_R₂, ψ.map_R₂, ihu, ihv]
  | r₃ _ _ ihu ihv => rw [mk_r₃, φ.map_R₃, ψ.map_R₃, ihu, ihv]
  | r₄ _ _ ihu ihv => rw [mk_r₄, φ.map_R₄, ψ.map_R₄, ihu, ihv]

/-- The image of a homomorphism out of `PresentedStuquandle S rels` is the substuquandle
generated by the images of the generators. -/
theorem range_eq_closure {X : Type*} [Stuquandle X]
    (φ : StuquandleHom (PresentedStuquandle S rels) X) :
    φ.range = Substuquandle.closure (Set.range (fun s : S ↦ φ (gen s))) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := StuquandleHom.mem_range.1 hy
    rcases Quot.exists_rep x with ⟨w, rfl⟩
    change φ (mk w) ∈ _
    clear hy
    induction w with
    | var s => exact Substuquandle.subset_closure ⟨s, rfl⟩
    | act _ _ ihu ihv => rw [mk_act, φ.map_act]; exact Substuquandle.act_mem _ ihu ihv
    | invAct _ _ ihu ihv =>
      rw [mk_invAct, φ.map_invAct]; exact Substuquandle.invAct_mem _ ihu ihv
    | r₁ _ _ ihu ihv => rw [mk_r₁, φ.map_R₁]; exact Substuquandle.R₁_mem _ ihu ihv
    | r₂ _ _ ihu ihv => rw [mk_r₂, φ.map_R₂]; exact Substuquandle.R₂_mem _ ihu ihv
    | r₃ _ _ ihu ihv => rw [mk_r₃, φ.map_R₃]; exact Substuquandle.R₃_mem _ ihu ihv
    | r₄ _ _ ihu ihv => rw [mk_r₄, φ.map_R₄]; exact Substuquandle.R₄_mem _ ihu ihv
  · rw [Substuquandle.closure_le]
    rintro _ ⟨s, rfl⟩
    exact StuquandleHom.mem_range.2 ⟨gen s, rfl⟩

end PresentedStuquandle

/-- The free oriented stuquandle on a set `S` (Step 2 of Definition 4.9). -/
abbrev FreeStuquandle (S : Type*) : Type _ :=
  PresentedStuquandle S []

/-- The fundamental oriented stuquandle `STQ(D)` of a stuck link diagram `D`
(Step 4 of Definition 4.9). -/
abbrev FundamentalStuquandle (D : StuckLinkDiagram) : Type :=
  PresentedStuquandle D.Arc (D.crossings.flatMap StuckCrossing.relations)

namespace FundamentalStuquandle

/-- Canonical generator in `FundamentalStuquandle D` associated to an arc label `a : D.Arc`. -/
def gen (D : StuckLinkDiagram) (a : D.Arc) : FundamentalStuquandle D :=
  PresentedStuquandle.gen a

/-- The universal generator map `gen D` is a valid coloring of `D` in `FundamentalStuquandle D`. -/
theorem gen_isColoring (D : StuckLinkDiagram) : D.IsColoring (gen D) := by
  intro c hc
  have hmem : ∀ p ∈ c.relations, p ∈ D.crossings.flatMap StuckCrossing.relations :=
    fun p hp ↦ List.mem_flatMap.2 ⟨c, hc, hp⟩
  cases c with
  | posClassical y x z =>
    simpa [gen] using
      PresentedStuquandle.mk_eq_of_mem (hmem (.var z, .act (.var y) (.var x)) (by simp))
  | negClassical y x z =>
    simpa [gen] using
      PresentedStuquandle.mk_eq_of_mem (hmem (.var z, .invAct (.var y) (.var x)) (by simp))
  | posStuck x y u v =>
    exact ⟨by simpa [gen] using
      PresentedStuquandle.mk_eq_of_mem (hmem (.var u, .r₁ (.var x) (.var y)) (by simp)),
      by simpa [gen] using
      PresentedStuquandle.mk_eq_of_mem (hmem (.var v, .r₂ (.var x) (.var y)) (by simp))⟩
  | negStuck y x u v =>
    exact ⟨by simpa [gen] using
      PresentedStuquandle.mk_eq_of_mem (hmem (.var u, .r₃ (.var y) (.var x)) (by simp)),
      by simpa [gen] using
      PresentedStuquandle.mk_eq_of_mem (hmem (.var v, .r₄ (.var y) (.var x)) (by simp))⟩

/-- Generator relation at a positive classical crossing of `D`. -/
theorem gen_posClassical {D : StuckLinkDiagram} (y x z : D.Arc)
    (hc : .posClassical y x z ∈ D.crossings) : gen D z = gen D y ◃ gen D x :=
  (StuckCrossing.satisfies_posClassical y x z (gen D)).1 (gen_isColoring D _ hc)

/-- Generator relation at a negative classical crossing of `D`. -/
theorem gen_negClassical {D : StuckLinkDiagram} (y x z : D.Arc)
    (hc : .negClassical y x z ∈ D.crossings) : gen D z = gen D y ◃⁻¹ gen D x :=
  (StuckCrossing.satisfies_negClassical y x z (gen D)).1 (gen_isColoring D _ hc)

/-- Generator relations at a positive stuck crossing of `D`. -/
theorem gen_posStuck {D : StuckLinkDiagram} (x y u v : D.Arc)
    (hc : .posStuck x y u v ∈ D.crossings) :
    gen D u = Singquandle.R₁ (gen D x) (gen D y) ∧
    gen D v = Singquandle.R₂ (gen D x) (gen D y) :=
  (StuckCrossing.satisfies_posStuck x y u v (gen D)).1 (gen_isColoring D _ hc)

/-- Generator relations at a negative stuck crossing of `D`. -/
theorem gen_negStuck {D : StuckLinkDiagram} (y x u v : D.Arc)
    (hc : .negStuck y x u v ∈ D.crossings) :
    gen D u = Stuquandle.R₃ (gen D y) (gen D x) ∧
    gen D v = Stuquandle.R₄ (gen D y) (gen D x) :=
  (StuckCrossing.satisfies_negStuck y x u v (gen D)).1 (gen_isColoring D _ hc)

/-- A generator assignment `col : D.Arc → X` satisfies all crossing relations of `D` iff it is
a valid coloring of `D`. -/
theorem satisfies_relations_iff {D : StuckLinkDiagram} {X : Type*} [Stuquandle X]
    (col : D.Arc → X) :
    (∀ p ∈ D.crossings.flatMap StuckCrossing.relations,
      StuquandleWord.eval col p.1 = StuquandleWord.eval col p.2) ↔ D.IsColoring col := by
  constructor
  · intro h c hc
    cases c with
    | posClassical y x z =>
      exact h (.var z, .act (.var y) (.var x)) (List.mem_flatMap.2 ⟨_, hc, by simp⟩)
    | negClassical y x z =>
      exact h (.var z, .invAct (.var y) (.var x)) (List.mem_flatMap.2 ⟨_, hc, by simp⟩)
    | posStuck x y u v =>
      exact ⟨h (.var u, .r₁ (.var x) (.var y)) (List.mem_flatMap.2 ⟨_, hc, by simp⟩),
        h (.var v, .r₂ (.var x) (.var y)) (List.mem_flatMap.2 ⟨_, hc, by simp⟩)⟩
    | negStuck y x u v =>
      exact ⟨h (.var u, .r₃ (.var y) (.var x)) (List.mem_flatMap.2 ⟨_, hc, by simp⟩),
        h (.var v, .r₄ (.var y) (.var x)) (List.mem_flatMap.2 ⟨_, hc, by simp⟩)⟩
  · intro h p hp
    obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 hp
    have hsat := h c hc
    cases c with
    | posClassical y x z =>
      simp only [StuckCrossing.relations_posClassical, List.mem_singleton] at hpc
      subst hpc; exact hsat
    | negClassical y x z =>
      simp only [StuckCrossing.relations_negClassical, List.mem_singleton] at hpc
      subst hpc; exact hsat
    | posStuck x y u v =>
      simp only [StuckCrossing.relations_posStuck, List.mem_cons, List.not_mem_nil,
        or_false] at hpc
      rcases hpc with rfl | rfl
      · exact hsat.1
      · exact hsat.2
    | negStuck y x u v =>
      simp only [StuckCrossing.relations_negStuck, List.mem_cons, List.not_mem_nil,
        or_false] at hpc
      rcases hpc with rfl | rfl
      · exact hsat.1
      · exact hsat.2

/-- Universal lift of a valid `X`-coloring of `D` to a stuquandle homomorphism `STQ(D) → X`. -/
def lift {D : StuckLinkDiagram} {X : Type*} [Stuquandle X] (c : D.Coloring X) :
    StuquandleHom (FundamentalStuquandle D) X :=
  PresentedStuquandle.lift c.1 ((satisfies_relations_iff c.1).2 c.2)

/-- Evaluation of `FundamentalStuquandle.lift` on a generator `gen D a`. -/
@[simp, grind =] theorem lift_gen {D : StuckLinkDiagram} {X : Type*} [Stuquandle X]
    (c : D.Coloring X) (a : D.Arc) : lift c (gen D a) = c.1 a := by rfl

/-- Extensionality for homomorphisms out of `FundamentalStuquandle D`. -/
theorem hom_ext {D : StuckLinkDiagram} {X : Type*} [Stuquandle X]
    {φ ψ : StuquandleHom (FundamentalStuquandle D) X}
    (h : ∀ a : D.Arc, φ (gen D a) = ψ (gen D a)) : φ = ψ :=
  PresentedStuquandle.hom_ext h

/-- Universal bijection between `StuquandleHom (FundamentalStuquandle D) X` and `D.Coloring X`
(Section 4, paragraph following Example 4.10). -/
def homEquivColoring (D : StuckLinkDiagram) (X : Type*) [Stuquandle X] :
    StuquandleHom (FundamentalStuquandle D) X ≃ D.Coloring X where
  toFun φ := ⟨fun a ↦ φ (gen D a), fun c hc ↦ (gen_isColoring D c hc).comp_hom φ⟩
  invFun c := lift c
  left_inv _ := hom_ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- Evaluation of `homEquivColoring` on a homomorphism. -/
@[simp, grind =] theorem homEquivColoring_apply {D : StuckLinkDiagram} {X : Type*} [Stuquandle X]
    (φ : StuquandleHom (FundamentalStuquandle D) X) (a : D.Arc) :
    (homEquivColoring D X φ).1 a = φ (gen D a) := by rfl

/-- Evaluation of `(homEquivColoring D X).symm` on a coloring. -/
@[simp, grind =] theorem homEquivColoring_symm_apply {D : StuckLinkDiagram} {X : Type*}
    [Stuquandle X] (c : D.Coloring X) :
    (homEquivColoring D X).symm c = lift c := by rfl

/-- The image of a homomorphism `f : STQ(D) → X` equals the substuquandle generated by the
arc colors `(homEquivColoring D X f).val`. -/
theorem range_eq_closure {D : StuckLinkDiagram} {X : Type*} [Stuquandle X]
    (f : StuquandleHom (FundamentalStuquandle D) X) :
    f.range = Substuquandle.closure (Set.range (homEquivColoring D X f).val) :=
  PresentedStuquandle.range_eq_closure f

/-- The stuquandle counting invariant `|Hom(STQ(D), X)|` equals `D.countingInvariant X`. -/
theorem card_hom_eq_card_coloring (D : StuckLinkDiagram) (X : Type*) [Stuquandle X]
    [Fintype (StuquandleHom (FundamentalStuquandle D) X)] [Fintype (D.Coloring X)] :
    Fintype.card (StuquandleHom (FundamentalStuquandle D) X) = D.countingInvariant X :=
  Fintype.card_congr (homEquivColoring D X)

end FundamentalStuquandle

end Papers.arxiv_2408_07695
