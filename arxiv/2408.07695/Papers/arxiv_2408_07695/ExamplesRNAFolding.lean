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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_07695.Polynomial
public import Papers.arxiv_2408_07695.StuckReidemeister

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Application of the Substuquandle Polynomial Invariant to RNA Folding

This module formalizes Section 7, Example 7.3 (Figures 15–16 and Tables 5–6) of Bondarenko,
Ceniceros, Elhamdadi, and Jones (`arXiv:2408.07695`), showing that `ϕ_{Sstqp}` distinguishes two
oriented RNA folding arc diagrams whose stuck links both have counting invariant `4` over a
four-element oriented stuquandle on `ℤ/4ℤ`.

## Main declarations

- `Papers.arxiv_2408_07695.Example73X`, `Papers.arxiv_2408_07695.Example73X.instStuquandle`:
  four-element oriented stuquandle on `ℤ/4ℤ` (`x * y = x`, `R₁ = 3x + y`, `R₂ = x + 3y`,
  `R₃ = x + 2y`, `R₄ = 2x + y`).
- `Papers.arxiv_2408_07695.example73ArcDiagram1`, `Papers.arxiv_2408_07695.example73K1Diagram`,
  `Papers.arxiv_2408_07695.example73ArcDiagram1_equiv_K1`: first RNA arc diagram (Figure 15),
  three-arc stuck link `K₁`, and stuck Reidemeister equivalence.
- `Papers.arxiv_2408_07695.example73K1_countingInvariant`,
  `Papers.arxiv_2408_07695.example73K2_countingInvariant`,
  `Papers.arxiv_2408_07695.example73ArcDiagram1_countingInvariant`,
  `Papers.arxiv_2408_07695.example3_1ArcDiagram_countingInvariant`: counting invariants (`= 4`).
- `Papers.arxiv_2408_07695.example73X_rowCount_table`,
  `Papers.arxiv_2408_07695.example73X_colCount_table`,
  `Papers.arxiv_2408_07695.stuquandlePolyTerm_example73X_zero`,
  `Papers.arxiv_2408_07695.stuquandlePolyTerm_example73X_one`,
  `Papers.arxiv_2408_07695.stuquandlePolyTerm_example73X_two`,
  `Papers.arxiv_2408_07695.stuquandlePolyTerm_example73X_three`: row/column counts and monomials.
- `Papers.arxiv_2408_07695.example73K1_substuquandlePolyForm`,
  `Papers.arxiv_2408_07695.example73K2_substuquandlePolyForm`,
  `Papers.arxiv_2408_07695.example73ArcDiagram1_substuquandlePolyForm`,
  `Papers.arxiv_2408_07695.example3_1ArcDiagram_substuquandlePolyForm`,
  `Papers.arxiv_2408_07695.example73_not_equiv_canonical`,
  `Papers.arxiv_2408_07695.example73_not_equiv_arcDiagrams`: substuquandle polynomial invariants
  (Tables 5–6) and topological distinction of the two RNA foldings.

## Source correspondence

`main.tex` (`arXiv:2408.07695`, Section 7, Example 7.3,
lines 1087–1262): operation tables (`Example73X`), Figure 15 (`example73ArcDiagram1`,
`example73K1Diagram`, `example73ArcDiagram1_equiv_K1`), Figure 16 (`example3_1ArcDiagram`,
`example3_1CanonicalDiagram`, `example3_1Diagram_equiv_canonical`), colorings, count tables,
Tables 5–6, and distinction (`example73_not_equiv_arcDiagrams`).

## Formalization Notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2408_07695

/-! ### The Four-Element Oriented Stuquandle on `ℤ/4ℤ` -/

/-- Type wrapper equipping `ℤ/4ℤ` with `x * y = x`, `R₁(x, y) = 3x + y`, `R₂(x, y) = x + 3y`,
`R₃(x, y) = x + 2y`, and `R₄(x, y) = 2x + y`. -/
@[ext]
structure Example73X where
  /-- Wraps an element of `ZMod 4` into `Example73X`. -/
  ofVal ::
  /-- Extracts the underlying element of `ZMod 4`. -/
  val : ZMod 4
  deriving DecidableEq

namespace Example73X

/-- Extracting `.val` after `ofVal`. -/
@[simp] theorem val_ofVal (v : ZMod 4) : (ofVal v).val = v := rfl

/-- Wrapping `x.val` recovers `x`. -/
@[simp] theorem ofVal_val (x : Example73X) : ofVal x.val = x := rfl

/-- Canonical bijection between `Example73X` and `ZMod 4`. -/
def equiv : Example73X ≃ ZMod 4 := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Example73X.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : Example73X) : equiv x = x.val := by rfl

/-- Evaluation of `Example73X.equiv.symm`. -/
@[simp, grind =] theorem equiv_symm_apply (v : ZMod 4) : equiv.symm v = ofVal v := by rfl

/-- `Example73X` is inhabited by `ofVal 0`. -/
instance instInhabited : Inhabited Example73X := ⟨ofVal 0⟩

/-- `Fintype` instance on `Example73X` transported from `ZMod 4`. -/
instance instFintype : Fintype Example73X := Fintype.ofEquiv (ZMod 4) equiv.symm

private theorem isStuquandleOps_zmod4 :
    IsStuquandleOps (X := ZMod 4)
      (fun x _ ↦ x) (fun x _ ↦ x) (fun x y ↦ 3 * x + y)
      (fun x y ↦ x + 3 * y) (fun x y ↦ x + 2 * y) (fun x y ↦ 2 * x + y) := by decide

/-- Verification that the six operations on `Example73X` satisfy all oriented stuquandle axioms. -/
theorem isStuquandleOps :
    IsStuquandleOps (X := Example73X)
      (fun x _ ↦ x) (fun x _ ↦ x)
      (fun x y ↦ ofVal (3 * x.val + y.val)) (fun x y ↦ ofVal (x.val + 3 * y.val))
      (fun x y ↦ ofVal (x.val + 2 * y.val)) (fun x y ↦ ofVal (2 * x.val + y.val)) :=
  isStuquandleOps_zmod4.of_equiv equiv

/-- Oriented stuquandle structure on `Example73X`. -/
instance instStuquandle : Stuquandle Example73X :=
  Stuquandle.ofOps
    (fun x _ ↦ x) (fun x _ ↦ x)
    (fun x y ↦ ofVal (3 * x.val + y.val)) (fun x y ↦ ofVal (x.val + 3 * y.val))
    (fun x y ↦ ofVal (x.val + 2 * y.val)) (fun x y ↦ ofVal (2 * x.val + y.val))
    isStuquandleOps

/-- Quandle action `y ◃ x = x * y = x` on `Example73X`. -/
@[simp, grind =] theorem act_eq (y x : Example73X) : y ◃ x = x := by rfl

/-- Inverse quandle action `y ◃⁻¹ x = x \bar{*} y = x` on `Example73X`. -/
@[simp, grind =] theorem invAct_eq (y x : Example73X) : y ◃⁻¹ x = x := by rfl

/-- Formula for `R₁(x, y) = 3x + y` on `Example73X`. -/
@[simp, grind =] theorem R₁_eq (x y : Example73X) :
    Singquandle.R₁ x y = ofVal (3 * x.val + y.val) := by rfl

/-- Formula for `R₂(x, y) = x + 3y` on `Example73X`. -/
@[simp, grind =] theorem R₂_eq (x y : Example73X) :
    Singquandle.R₂ x y = ofVal (x.val + 3 * y.val) := by rfl

/-- Formula for `R₃(x, y) = x + 2y` on `Example73X`. -/
@[simp, grind =] theorem R₃_eq (x y : Example73X) :
    Stuquandle.R₃ x y = ofVal (x.val + 2 * y.val) := by rfl

/-- Formula for `R₄(x, y) = 2x + y` on `Example73X`. -/
@[simp, grind =] theorem R₄_eq (x y : Example73X) :
    Stuquandle.R₄ x y = ofVal (2 * x.val + y.val) := by rfl

/-- `Fintype` instance on `StuquandleHom (FundamentalStuquandle D) Example73X`. -/
instance instFintypeHom (D : StuckLinkDiagram) [Fintype (D.Coloring Example73X)] :
    Fintype (StuquandleHom (FundamentalStuquandle D) Example73X) :=
  Fintype.ofEquiv (D.Coloring Example73X) (FundamentalStuquandle.homEquivColoring D Example73X).symm

end Example73X

/-! ### Two RNA Arc Diagrams and Corresponding Stuck Link Diagrams -/

/-- The first RNA folding arc diagram: one oriented strand with two attachment sites connected by
a single hairpin gray stripe. -/
@[expose] def example73ArcDiagram1 : RNAArcDiagram where
  numStrands := 1
  strandSites := fun _ ↦ 2
  stripes := [(⟨0, 1⟩, ⟨0, 0⟩)]

/-- Explicit three-arc stuck link presentation `K₁` on `Fin 3` (`0 = a`, `1 = b`, `2 = c`), with
crossings `b = c * b`, `c = R₃(a, b)`, and `a = R₄(a, b)`. -/
@[expose] def example73K1Diagram : StuckLinkDiagram where
  Arc := Fin 3
  crossings := [.posClassical 1 2 1, .negStuck 0 1 2 0]

/-- The stuck link diagram obtained from `example73ArcDiagram1` by self-closure and transformation
`T` is stuck Reidemeister equivalent to `example73K1Diagram`. -/
theorem example73ArcDiagram1_equiv_K1 :
    StuckLinkEquiv example73ArcDiagram1.toStuckLinkDiagram example73K1Diagram := by
  let Dmid1 : StuckLinkDiagram :=
    ⟨Fin 2 ⊕ Unit,
      [.posClassical (.inl 0) (.inl 0) (.inr ()),
       .negStuck (.inr ()) (.inl 1) (.inl 1) (.inl 0)]⟩
  let D2arc : StuckLinkDiagram := ⟨Fin 2, [.negStuck 0 1 1 0]⟩
  let Dmid2 : StuckLinkDiagram :=
    ⟨Fin 2 ⊕ Unit,
      [.posClassical (.inl 1) (.inr ()) (.inl 1),
       .negStuck (.inl 0) (.inl 1) (.inr ()) (.inl 0)]⟩
  let e1 : example73ArcDiagram1.toStuckLinkDiagram.Arc ≃ Fin 2 ⊕ Unit :=
    { toFun := fun | .inl ⟨_, ⟨0, _⟩⟩ => .inl 1 | .inl ⟨_, ⟨1, _⟩⟩ => .inl 0 | .inr _ => .inr ()
      invFun := fun
        | .inl ⟨0, _⟩ => .inl ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
        | .inl ⟨1, _⟩ => .inl ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
        | .inr _ => .inr ⟨0, by decide⟩
      left_inv := by
        rintro (⟨s, i⟩ | k)
        · fin_cases s; fin_cases i <;> rfl
        · fin_cases k; rfl
      right_inv := by
        rintro (i | u)
        · fin_cases i <;> rfl
        · cases u; rfl }
  rw [stuckLinkEquiv_def]
  have h1 :
      Relation.EqvGen StuckReidemeisterStep example73ArcDiagram1.toStuckLinkDiagram Dmid1 := by
    refine Relation.EqvGen.rel _ _ (.relabel e1 (List.Perm.of_eq ?_))
    let s0 : example73ArcDiagram1.toStuckLinkDiagram.Arc := .inl ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let s1 : example73ArcDiagram1.toStuckLinkDiagram.Arc := .inl ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
    let m0 : example73ArcDiagram1.toStuckLinkDiagram.Arc := .inr ⟨0, by decide⟩
    have hcross : example73ArcDiagram1.toStuckLinkDiagram.crossings =
        [.posClassical s1 s1 m0, .negStuck m0 s0 s0 s1] := by
      simp only [RNAArcDiagram.toStuckLinkDiagram_crossings, RNAArcDiagram.stripeCrossings_def,
        RNAArcDiagram.inSegment_def, RNAArcDiagram.outSegment_def, example73ArcDiagram1,
        List.length_cons, List.length_nil, List.finRange_succ, List.finRange_zero,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil,
        List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, Fin.val_one,
        Nat.one_ne_zero, ite_true, ite_false, Nat.reduceSub]
      rfl
    rw [hcross, List.map_cons, List.map_cons, List.map_nil]
    exact congrArg₂ List.cons (StuckCrossing.map_posClassical e1 s1 s1 m0).symm
      (congrArg₂ List.cons (StuckCrossing.map_negStuck e1 m0 s0 s0 s1).symm rfl)
  have h2 : Relation.EqvGen StuckReidemeisterStep Dmid1 D2arc := by
    have hstep := StuckReidemeisterStep.omega1a (B := Fin 2) (0 : Fin 2)
      [.negStuck (.inr ()) (.inl 1) (.inl 1) (.inl 0)]
    have hsrc :
        (⟨Fin 2, List.map (StuckCrossing.map (Sum.elim id fun _ : Unit ↦ (0 : Fin 2)))
          [.negStuck (.inr ()) (.inl 1) (.inl 1) (.inl 0)]⟩ : StuckLinkDiagram) = D2arc := by
      simp [D2arc, StuckCrossing.map_negStuck]
    rw [hsrc] at hstep
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep)
  have h3 : Relation.EqvGen StuckReidemeisterStep D2arc Dmid2 := by
    have hstep := StuckReidemeisterStep.omega1b (B := Fin 2) (1 : Fin 2)
      [.negStuck (.inl 0) (.inl 1) (.inr ()) (.inl 0)]
    have hsrc :
        (⟨Fin 2, List.map (StuckCrossing.map (Sum.elim id fun _ : Unit ↦ (1 : Fin 2)))
          [.negStuck (.inl 0) (.inl 1) (.inr ()) (.inl 0)]⟩ : StuckLinkDiagram) = D2arc := by
      simp [D2arc, StuckCrossing.map_negStuck]
    rw [hsrc] at hstep
    exact Relation.EqvGen.rel _ _ hstep
  let e2 : Fin 2 ⊕ Unit ≃ Fin 3 :=
    { toFun := fun | .inl ⟨0, _⟩ => 0 | .inl ⟨1, _⟩ => 1 | .inr _ => 2
      invFun := fun | ⟨0, _⟩ => .inl 0 | ⟨1, _⟩ => .inl 1 | ⟨2, _⟩ => .inr ()
      left_inv := by
        rintro (i | u)
        · fin_cases i <;> rfl
        · cases u; rfl
      right_inv := by intro x; fin_cases x <;> rfl }
  have h4 : Relation.EqvGen StuckReidemeisterStep Dmid2 example73K1Diagram := by
    refine Relation.EqvGen.rel _ _ (.relabel e2 (List.Perm.of_eq ?_))
    simp only [Dmid2, example73K1Diagram, List.map_cons, List.map_nil,
      StuckCrossing.map_posClassical, StuckCrossing.map_negStuck, e2]
    rfl
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h3 h4))

/-! ### Colorings and Stuquandle Counting Invariant -/

/-- Explicit coloring characterization for `example73K1Diagram` in any oriented stuquandle `X`. -/
theorem example73K1_isColoring_iff {X : Type*} [Stuquandle X] (col : Fin 3 → X) :
    example73K1Diagram.IsColoring col ↔
      col 1 = col 1 ◃ col 2 ∧
      col 2 = Stuquandle.R₃ (col 0) (col 1) ∧
      col 0 = Stuquandle.R₄ (col 0) (col 1) := by
  have h := StuckLinkDiagram.isColoring_iff example73K1Diagram col
  change example73K1Diagram.IsColoring col ↔
    ∀ c ∈ ([.posClassical 1 2 1, .negStuck 0 1 2 0] : List (StuckCrossing (Fin 3))),
      c.Satisfies col at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    StuckCrossing.satisfies_posClassical, StuckCrossing.satisfies_negStuck] at h
  exact h

/-- Explicit coloring characterization for `example3_1CanonicalDiagram` in any stuquandle `X`. -/
theorem example3_1Canonical_isColoring_iff {X : Type*} [Stuquandle X] (col : Fin 3 → X) :
    example3_1CanonicalDiagram.IsColoring col ↔
      col 0 = col 1 ◃ col 2 ∧
      col 2 = Stuquandle.R₃ (col 0) (col 1) ∧
      col 1 = Stuquandle.R₄ (col 0) (col 1) := by
  have h := StuckLinkDiagram.isColoring_iff example3_1CanonicalDiagram col
  change example3_1CanonicalDiagram.IsColoring col ↔
    ∀ c ∈ ([.posClassical 1 2 0, .negStuck 0 1 2 1] : List (StuckCrossing (Fin 3))),
      c.Satisfies col at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    StuckCrossing.satisfies_posClassical, StuckCrossing.satisfies_negStuck] at h
  exact h

/-- Exact `Example73X`-colorings of `example73K1Diagram`: `(0,0,0), (1,3,3), (2,2,2), (3,1,1)`. -/
theorem example73K1_isColoring_example73X_iff (col : Fin 3 → Example73X) :
    example73K1Diagram.IsColoring col ↔
      ((col 0).val = 0 ∧ (col 1).val = 0 ∧ (col 2).val = 0) ∨
      ((col 0).val = 1 ∧ (col 1).val = 3 ∧ (col 2).val = 3) ∨
      ((col 0).val = 2 ∧ (col 1).val = 2 ∧ (col 2).val = 2) ∨
      ((col 0).val = 3 ∧ (col 1).val = 1 ∧ (col 2).val = 1) := by
  rw [example73K1_isColoring_iff]
  simp only [Example73X.act_eq, Example73X.R₃_eq, Example73X.R₄_eq, Example73X.ext_iff]
  have h : ∀ a b c : ZMod 4,
      (b = c ∧ c = a + 2 * b ∧ a = 2 * a + b) ↔
        (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 3 ∧ c = 3) ∨
        (a = 2 ∧ b = 2 ∧ c = 2) ∨ (a = 3 ∧ b = 1 ∧ c = 1) := by decide
  exact h (col 0).val (col 1).val (col 2).val

/-- Exact `Example73X`-colorings of `example3_1CanonicalDiagram`:
`(0,0,0), (0,2,0), (2,0,2), (2,2,2)`. -/
theorem example73K2_isColoring_example73X_iff (col : Fin 3 → Example73X) :
    example3_1CanonicalDiagram.IsColoring col ↔
      ((col 0).val = 0 ∧ (col 1).val = 0 ∧ (col 2).val = 0) ∨
      ((col 0).val = 0 ∧ (col 1).val = 2 ∧ (col 2).val = 0) ∨
      ((col 0).val = 2 ∧ (col 1).val = 0 ∧ (col 2).val = 2) ∨
      ((col 0).val = 2 ∧ (col 1).val = 2 ∧ (col 2).val = 2) := by
  rw [example3_1Canonical_isColoring_iff]
  simp only [Example73X.act_eq, Example73X.R₃_eq, Example73X.R₄_eq, Example73X.ext_iff]
  have h : ∀ a b c : ZMod 4,
      (a = c ∧ c = a + 2 * b ∧ b = 2 * a + b) ↔
        (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨
        (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by decide
  exact h (col 0).val (col 1).val (col 2).val

private def example73K1ColorFun : Fin 4 → Fin 3 → Example73X
  | ⟨0, _⟩ => ![Example73X.ofVal 0, Example73X.ofVal 0, Example73X.ofVal 0]
  | ⟨1, _⟩ => ![Example73X.ofVal 1, Example73X.ofVal 3, Example73X.ofVal 3]
  | ⟨2, _⟩ => ![Example73X.ofVal 2, Example73X.ofVal 2, Example73X.ofVal 2]
  | ⟨3, _⟩ => ![Example73X.ofVal 3, Example73X.ofVal 1, Example73X.ofVal 1]

private def example73K2ColorFun : Fin 4 → Fin 3 → Example73X
  | ⟨0, _⟩ => ![Example73X.ofVal 0, Example73X.ofVal 0, Example73X.ofVal 0]
  | ⟨1, _⟩ => ![Example73X.ofVal 0, Example73X.ofVal 2, Example73X.ofVal 0]
  | ⟨2, _⟩ => ![Example73X.ofVal 2, Example73X.ofVal 0, Example73X.ofVal 2]
  | ⟨3, _⟩ => ![Example73X.ofVal 2, Example73X.ofVal 2, Example73X.ofVal 2]

/-- Explicit bijection `example73K1Diagram.Coloring Example73X ≃ Fin 4`. -/
def example73K1ColoringEquiv : example73K1Diagram.Coloring Example73X ≃ Fin 4 where
  toFun c :=
    match (c.1 (0 : Fin 3)).val with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
  invFun i := ⟨example73K1ColorFun i, by
    rw [example73K1_isColoring_example73X_iff]; fin_cases i <;> simp [example73K1ColorFun]⟩
  left_inv c := by
    apply Subtype.ext
    rcases (example73K1_isColoring_example73X_iff c.1).1 c.2 with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      · funext (j : Fin 3)
        fin_cases j <;> apply Example73X.ext <;> simp [h0, h1, h2, example73K1ColorFun]
  right_inv i := by fin_cases i <;> rfl

/-- Explicit bijection `example3_1CanonicalDiagram.Coloring Example73X ≃ Fin 4`. -/
def example73K2ColoringEquiv : example3_1CanonicalDiagram.Coloring Example73X ≃ Fin 4 where
  toFun c :=
    if (c.1 (0 : Fin 3)).val = 0 then if (c.1 (1 : Fin 3)).val = 0 then 0 else 1
    else if (c.1 (1 : Fin 3)).val = 0 then 2 else 3
  invFun i := ⟨example73K2ColorFun i, by
    rw [example73K2_isColoring_example73X_iff]; fin_cases i <;> simp [example73K2ColorFun]⟩
  left_inv c := by
    apply Subtype.ext
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    rcases (example73K2_isColoring_example73X_iff c.1).1 c.2 with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      · funext (j : Fin 3)
        fin_cases j <;> apply Example73X.ext <;> simp [h0, h1, h2, h20, example73K2ColorFun]
  right_inv i := by fin_cases i <;> decide

/-- `Fintype` instance on `example73K1Diagram.Coloring Example73X`. -/
instance instFintypeColoringExample73K1 : Fintype (example73K1Diagram.Coloring Example73X) :=
  Fintype.ofEquiv (Fin 4) example73K1ColoringEquiv.symm

/-- `Fintype` instance on `example3_1CanonicalDiagram.Coloring Example73X`. -/
instance instFintypeColoringExample73K2 :
    Fintype (example3_1CanonicalDiagram.Coloring Example73X) :=
  Fintype.ofEquiv (Fin 4) example73K2ColoringEquiv.symm

/-- `Fintype` instance on `example73ArcDiagram1.toStuckLinkDiagram.Coloring Example73X`. -/
instance instFintypeColoringExample73Arc1 :
    Fintype (example73ArcDiagram1.toStuckLinkDiagram.Coloring Example73X) :=
  @Subtype.fintype _ _ (fun col ↦ StuckLinkDiagram.instDecidableIsColoring _ col)
    (by change Fintype (((Σ _ : Fin 1, Fin 2) ⊕ Fin 1) → Example73X); infer_instance)

/-- `Fintype` instance on `example3_1ArcDiagram.toStuckLinkDiagram.Coloring Example73X`. -/
instance instFintypeColoringExample31Arc :
    Fintype (example3_1ArcDiagram.toStuckLinkDiagram.Coloring Example73X) :=
  @Subtype.fintype _ _ (fun col ↦ StuckLinkDiagram.instDecidableIsColoring _ col)
    (by change Fintype (((Σ _ : Fin 2, Fin 1) ⊕ Fin 1) → Example73X); infer_instance)

/-- Counting invariant of `example73K1Diagram` over `Example73X` is `4`. -/
theorem example73K1_countingInvariant : example73K1Diagram.countingInvariant Example73X = 4 := by
  rw [StuckLinkDiagram.countingInvariant_def, Fintype.card_congr example73K1ColoringEquiv,
    Fintype.card_fin]

/-- Counting invariant of `example3_1CanonicalDiagram` over `Example73X` is `4`. -/
theorem example73K2_countingInvariant :
    example3_1CanonicalDiagram.countingInvariant Example73X = 4 := by
  rw [StuckLinkDiagram.countingInvariant_def, Fintype.card_congr example73K2ColoringEquiv,
    Fintype.card_fin]

/-- Counting invariant of the first RNA folding over `Example73X` is `4`. -/
theorem example73ArcDiagram1_countingInvariant :
    example73ArcDiagram1.toStuckLinkDiagram.countingInvariant Example73X = 4 := by
  rw [example73ArcDiagram1_equiv_K1.countingInvariant_eq Example73X, example73K1_countingInvariant]

/-- Counting invariant of the second RNA folding over `Example73X` is `4`. -/
theorem example3_1ArcDiagram_countingInvariant :
    example3_1ArcDiagram.toStuckLinkDiagram.countingInvariant Example73X = 4 := by
  have heq : StuckLinkEquiv example3_1ArcDiagram.toStuckLinkDiagram example3_1CanonicalDiagram :=
    example3_1Diagram_equiv_canonical
  rw [heq.countingInvariant_eq Example73X, example73K2_countingInvariant]

/-! ### Row/Column Counts and Monomials of `Example73X` -/

/-- Monomial contribution `R₀ = s₁⁴ t₁⁴ s₂ t₂² s₃ t₃⁴ s₄² t₄⁴ s₅ t₅` of `0 ∈ Example73X`. -/
noncomputable def example73R0 : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 4 * stqpT 0 ^ 4 * stqpS 1 * stqpT 1 ^ 2 * stqpS 2 * stqpT 2 ^ 4 *
    stqpS 3 ^ 2 * stqpT 3 ^ 4 * stqpS 4 * stqpT 4

/-- Definitional unfolding of `example73R0`. -/
theorem example73R0_def :
    example73R0 = stqpS 0 ^ 4 * stqpT 0 ^ 4 * stqpS 1 * stqpT 1 ^ 2 * stqpS 2 * stqpT 2 ^ 4 *
      stqpS 3 ^ 2 * stqpT 3 ^ 4 * stqpS 4 * stqpT 4 := by rfl

/-- Monomial contribution `R₁₃ = s₁⁴ t₁⁴ s₂ s₃ s₄² s₅ t₅` of `1, 3 ∈ Example73X`. -/
noncomputable def example73R13 : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 4 * stqpT 0 ^ 4 * stqpS 1 * stqpS 2 * stqpS 3 ^ 2 * stqpS 4 * stqpT 4

/-- Definitional unfolding of `example73R13`. -/
theorem example73R13_def :
    example73R13 =
      stqpS 0 ^ 4 * stqpT 0 ^ 4 * stqpS 1 * stqpS 2 * stqpS 3 ^ 2 * stqpS 4 * stqpT 4 := by rfl

/-- Monomial contribution `R₂ = s₁⁴ t₁⁴ s₂ t₂² s₃ s₄² t₄⁴ s₅ t₅` of `2 ∈ Example73X`. -/
noncomputable def example73R2 : MvPolynomial (Fin 5 × Bool) ℤ :=
  stqpS 0 ^ 4 * stqpT 0 ^ 4 * stqpS 1 * stqpT 1 ^ 2 * stqpS 2 *
    stqpS 3 ^ 2 * stqpT 3 ^ 4 * stqpS 4 * stqpT 4

/-- Definitional unfolding of `example73R2`. -/
theorem example73R2_def :
    example73R2 = stqpS 0 ^ 4 * stqpT 0 ^ 4 * stqpS 1 * stqpT 1 ^ 2 * stqpS 2 *
      stqpS 3 ^ 2 * stqpT 3 ^ 4 * stqpS 4 * stqpT 4 := by rfl

private theorem card_filter_example73X (P : Example73X → Prop) (Q : ZMod 4 → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ v : ZMod 4, P (Example73X.ofVal v) ↔ Q v) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun x _ ↦ x.val) ?_ (fun _ _ _ _ ↦ Example73X.ext) ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact (h _).1 hx
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨Example73X.ofVal v, by simp [(h v).2 hv], rfl⟩

/-- Complete row-count table `(r¹(x), r²(x), r³(x), r⁴(x), r⁵(x)) = (4, 1, 1, 2, 1)`. -/
theorem example73X_rowCount_table (v : ZMod 4) :
    stuquandleRowCount 0 (Example73X.ofVal v) = 4 ∧
    stuquandleRowCount 1 (Example73X.ofVal v) = 1 ∧
    stuquandleRowCount 2 (Example73X.ofVal v) = 1 ∧
    stuquandleRowCount 3 (Example73X.ofVal v) = 2 ∧
    stuquandleRowCount 4 (Example73X.ofVal v) = 1 := by
  simp only [stuquandleRowCount_eq_card_filter, Stuquandle.op_zero, Stuquandle.op_one,
    Stuquandle.op_two, Stuquandle.op_three, Stuquandle.op_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_example73X _ (fun _ : ZMod 4 ↦ True) fun _ ↦ by simp]; decide
  · rw [card_filter_example73X _ (fun y : ZMod 4 ↦ 3 * v + y = v) fun _ ↦ by
      simp [Example73X.ext_iff]]; revert v; decide
  · rw [card_filter_example73X _ (fun y : ZMod 4 ↦ v + 3 * y = v) fun _ ↦ by
      simp [Example73X.ext_iff]]; revert v; decide
  · rw [card_filter_example73X _ (fun y : ZMod 4 ↦ v + 2 * y = v) fun _ ↦ by
      simp [Example73X.ext_iff]]; revert v; decide
  · rw [card_filter_example73X _ (fun y : ZMod 4 ↦ 2 * v + y = v) fun _ ↦ by
      simp [Example73X.ext_iff]]; revert v; decide

/-- Complete column-count table `(c¹(x), c²(x), c³(x), c⁴(x), c⁵(x))` on `Example73X`. -/
theorem example73X_colCount_table (v : ZMod 4) :
    stuquandleColCount 0 (Example73X.ofVal v) = 4 ∧
    stuquandleColCount 1 (Example73X.ofVal v) = (if v = 0 ∨ v = 2 then 2 else 0) ∧
    stuquandleColCount 2 (Example73X.ofVal v) = (if v = 0 then 4 else 0) ∧
    stuquandleColCount 3 (Example73X.ofVal v) = (if v = 0 ∨ v = 2 then 4 else 0) ∧
    stuquandleColCount 4 (Example73X.ofVal v) = 1 := by
  simp only [stuquandleColCount_eq_card_filter, Stuquandle.op_zero, Stuquandle.op_one,
    Stuquandle.op_two, Stuquandle.op_three, Stuquandle.op_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_example73X _ (fun _ : ZMod 4 ↦ True) fun _ ↦ by simp]; decide
  · rw [card_filter_example73X _ (fun y : ZMod 4 ↦ 3 * y + v = y) fun _ ↦ by
      simp [Example73X.ext_iff]]; revert v; decide
  · rw [card_filter_example73X _ (fun y : ZMod 4 ↦ y + 3 * v = y) fun _ ↦ by
      simp [Example73X.ext_iff]]; revert v; decide
  · rw [card_filter_example73X _ (fun y : ZMod 4 ↦ y + 2 * v = y) fun _ ↦ by
      simp [Example73X.ext_iff]]; revert v; decide
  · rw [card_filter_example73X _ (fun y : ZMod 4 ↦ 2 * y + v = y) fun _ ↦ by
      simp [Example73X.ext_iff]]; revert v; decide

/-- Monomial term of `0 ∈ Example73X`. -/
theorem stuquandlePolyTerm_example73X_zero :
    stuquandlePolyTerm (Example73X.ofVal 0) = example73R0 := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := example73X_rowCount_table 0
  obtain ⟨c0, c1, c2, c3, c4⟩ := example73X_colCount_table 0
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4, example73R0_def]
  simp only [true_or, ↓reduceIte]; ring

/-- Monomial term of `1 ∈ Example73X`. -/
theorem stuquandlePolyTerm_example73X_one :
    stuquandlePolyTerm (Example73X.ofVal 1) = example73R13 := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := example73X_rowCount_table 1
  obtain ⟨c0, c1, c2, c3, c4⟩ := example73X_colCount_table 1
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4, example73R13_def]
  simp only [show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide, or_self,
    ↓reduceIte]; ring

/-- Monomial term of `2 ∈ Example73X`. -/
theorem stuquandlePolyTerm_example73X_two :
    stuquandlePolyTerm (Example73X.ofVal 2) = example73R2 := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := example73X_rowCount_table 2
  obtain ⟨c0, c1, c2, c3, c4⟩ := example73X_colCount_table 2
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4, example73R2_def]
  simp only [show (2 : ZMod 4) ≠ 0 by decide, or_true, ↓reduceIte]; ring

/-- Monomial term of `3 ∈ Example73X`. -/
theorem stuquandlePolyTerm_example73X_three :
    stuquandlePolyTerm (Example73X.ofVal 3) = example73R13 := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := example73X_rowCount_table 3
  obtain ⟨c0, c1, c2, c3, c4⟩ := example73X_colCount_table 3
  rw [stuquandlePolyTerm_eq, r0, c0, r1, c1, r2, c2, r3, c3, r4, c4, example73R13_def]
  simp only [show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide, or_self,
    ↓reduceIte]; ring

/-! ### Image Substuquandles, Polynomial Invariants, and Distinction -/

/-- The singleton substuquandle `{0}` of `Example73X`. -/
def example73SubZero : Substuquandle Example73X where
  carrier := {Example73X.ofVal 0}
  act_mem' := by rintro _ _ rfl rfl; rfl
  invAct_mem' := by rintro _ _ rfl rfl; rfl
  R₁_mem' := by rintro _ _ rfl rfl; apply Example73X.ext; decide
  R₂_mem' := by rintro _ _ rfl rfl; apply Example73X.ext; decide
  R₃_mem' := by rintro _ _ rfl rfl; apply Example73X.ext; decide
  R₄_mem' := by rintro _ _ rfl rfl; apply Example73X.ext; decide

/-- Membership characterization for `example73SubZero`. -/
@[simp] theorem mem_example73SubZero {x : Example73X} :
    x ∈ example73SubZero ↔ x = Example73X.ofVal 0 := by rfl

/-- The two-element substuquandle `{0, 2}` of `Example73X`. -/
def example73SubEven : Substuquandle Example73X where
  carrier := {Example73X.ofVal 0, Example73X.ofVal 2}
  act_mem' := by rintro _ _ _ hy; exact hy
  invAct_mem' := by rintro _ _ _ hy; exact hy
  R₁_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;>
      simp only [Example73X.R₁_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Example73X.ofVal.injEq] <;> decide
  R₂_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;>
      simp only [Example73X.R₂_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Example73X.ofVal.injEq] <;> decide
  R₃_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;>
      simp only [Example73X.R₃_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Example73X.ofVal.injEq] <;> decide
  R₄_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;>
      simp only [Example73X.R₄_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Example73X.ofVal.injEq] <;> decide

/-- Membership characterization for `example73SubEven`. -/
@[simp] theorem mem_example73SubEven {x : Example73X} :
    x ∈ example73SubEven ↔ x = Example73X.ofVal 0 ∨ x = Example73X.ofVal 2 := by rfl

/-- Substuquandle polynomial of `{0} ⊂ Example73X`. -/
theorem substuquandlePoly_example73SubZero : substuquandlePoly example73SubZero = example73R0 := by
  rw [substuquandlePoly_eq_sum_finset example73SubZero {Example73X.ofVal 0} (fun x ↦ by simp),
    Finset.sum_singleton, stuquandlePolyTerm_example73X_zero]

/-- Substuquandle polynomial of `{0, 2} ⊂ Example73X`. -/
theorem substuquandlePoly_example73SubEven :
    substuquandlePoly example73SubEven = example73R0 + example73R2 := by
  rw [substuquandlePoly_eq_sum_finset example73SubEven
      ({Example73X.ofVal 0, Example73X.ofVal 2} : Finset Example73X) (fun x ↦ by simp),
    Finset.sum_pair (by decide), stuquandlePolyTerm_example73X_zero,
    stuquandlePolyTerm_example73X_two]

/-- Substuquandle polynomial of `⊤ = Example73X`. -/
theorem substuquandlePoly_example73Top :
    substuquandlePoly (⊤ : Substuquandle Example73X) =
      2 * example73R13 + example73R0 + example73R2 := by
  rw [substuquandlePoly_top, stuquandlePoly_def,
    ← Fintype.sum_equiv Example73X.equiv.symm
      (fun v : ZMod 4 ↦ stuquandlePolyTerm (Example73X.ofVal v))
      (fun x : Example73X ↦ stuquandlePolyTerm x) (fun _ ↦ rfl)]
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    not_or, show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide,
    show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 2 by decide,
    show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide, not_false_eq_true,
    and_self, stuquandlePolyTerm_example73X_zero, stuquandlePolyTerm_example73X_one,
    stuquandlePolyTerm_example73X_two, stuquandlePolyTerm_example73X_three]
  ring

/-- Image substuquandle associated to each of the four `Example73X`-colorings of `K₁`. -/
def example73K1ImageSub : Fin 4 → Substuquandle Example73X
  | ⟨0, _⟩ => example73SubZero | ⟨1, _⟩ => ⊤ | ⟨2, _⟩ => example73SubEven | ⟨3, _⟩ => ⊤

/-- Image substuquandle associated to each of the four `Example73X`-colorings of `K₂`. -/
def example73K2ImageSub : Fin 4 → Substuquandle Example73X
  | ⟨0, _⟩ => example73SubZero | ⟨1, _⟩ => example73SubEven
  | ⟨2, _⟩ => example73SubEven | ⟨3, _⟩ => example73SubEven

private theorem closure_singleton_two :
    Substuquandle.closure ({Example73X.ofVal 2} : Set Example73X) = example73SubEven := by
  apply le_antisymm
  · rw [Substuquandle.closure_le]; rintro _ rfl; exact Or.inr rfl
  · rintro x (rfl | rfl)
    · have h2 : Example73X.ofVal 2 ∈
          Substuquandle.closure ({Example73X.ofVal 2} : Set Example73X) :=
        Substuquandle.subset_closure rfl
      have h0 : Singquandle.R₁ (Example73X.ofVal 2) (Example73X.ofVal 2) =
          Example73X.ofVal 0 := by apply Example73X.ext; decide
      rw [← h0]; exact Substuquandle.R₁_mem _ h2 h2
    · exact Substuquandle.subset_closure rfl

private theorem closure_pair_one_three :
    Substuquandle.closure ({Example73X.ofVal 1, Example73X.ofVal 3} : Set Example73X) = ⊤ := by
  ext x; simp only [Substuquandle.mem_top, iff_true]
  have h1 : Example73X.ofVal 1 ∈
      Substuquandle.closure ({Example73X.ofVal 1, Example73X.ofVal 3} : Set Example73X) :=
    Substuquandle.subset_closure (Or.inl rfl)
  have h3 : Example73X.ofVal 3 ∈
      Substuquandle.closure ({Example73X.ofVal 1, Example73X.ofVal 3} : Set Example73X) :=
    Substuquandle.subset_closure (Or.inr rfl)
  have h0eq : Singquandle.R₁ (Example73X.ofVal 1) (Example73X.ofVal 1) = Example73X.ofVal 0 := by
    apply Example73X.ext; decide
  have h0 : Example73X.ofVal 0 ∈
      Substuquandle.closure ({Example73X.ofVal 1, Example73X.ofVal 3} : Set Example73X) := by
    rw [← h0eq]; exact Substuquandle.R₁_mem _ h1 h1
  have h2eq : Stuquandle.R₃ (Example73X.ofVal 0) (Example73X.ofVal 1) = Example73X.ofVal 2 := by
    apply Example73X.ext; decide
  have h2 : Example73X.ofVal 2 ∈
      Substuquandle.closure ({Example73X.ofVal 1, Example73X.ofVal 3} : Set Example73X) := by
    rw [← h2eq]; exact Substuquandle.R₃_mem _ h0 h1
  rcases x with ⟨v⟩; fin_cases v <;> assumption

private theorem set_range_fin3 {α : Type*} (g : Fin 3 → α) :
    Set.range g = {g 0, g 1, g 2} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Image substuquandles of the four homomorphisms `STQ(K₁) → Example73X`:
`(0,0,0) ↦ {0}`, `(1,3,3) ↦ ⊤`, `(2,2,2) ↦ {0,2}`, `(3,1,1) ↦ ⊤`. -/
theorem example73K1_hom_range
    (f : StuquandleHom (FundamentalStuquandle example73K1Diagram) Example73X) :
    f.range = example73K1ImageSub
      (example73K1ColoringEquiv (FundamentalStuquandle.homEquivColoring _ _ f)) := by
  rw [FundamentalStuquandle.range_eq_closure]
  have hcol : (FundamentalStuquandle.homEquivColoring example73K1Diagram Example73X f).val =
      example73K1ColorFun
        (example73K1ColoringEquiv (FundamentalStuquandle.homEquivColoring _ _ f)) := by
    change (FundamentalStuquandle.homEquivColoring example73K1Diagram Example73X f).val =
      (example73K1ColoringEquiv.symm
        (example73K1ColoringEquiv (FundamentalStuquandle.homEquivColoring _ _ f))).val
    simp
  rw [hcol]
  generalize example73K1ColoringEquiv (FundamentalStuquandle.homEquivColoring _ _ f) = i
  change Substuquandle.closure (Set.range (example73K1ColorFun i)) = example73K1ImageSub i
  rw [set_range_fin3]
  fin_cases i
  · have hset : ({Example73X.ofVal 0, Example73X.ofVal 0, Example73X.ofVal 0} : Set Example73X) =
        (example73SubZero : Set Example73X) := by ext x; simp
    change Substuquandle.closure {Example73X.ofVal 0, Example73X.ofVal 0, Example73X.ofVal 0} =
      example73SubZero
    rw [hset, Substuquandle.closure_eq]
  · have hset : ({Example73X.ofVal 1, Example73X.ofVal 3, Example73X.ofVal 3} : Set Example73X) =
        {Example73X.ofVal 1, Example73X.ofVal 3} := by ext x; simp
    change Substuquandle.closure {Example73X.ofVal 1, Example73X.ofVal 3, Example73X.ofVal 3} = ⊤
    rw [hset, closure_pair_one_three]
  · have hset : ({Example73X.ofVal 2, Example73X.ofVal 2, Example73X.ofVal 2} : Set Example73X) =
        {Example73X.ofVal 2} := by ext x; simp
    change Substuquandle.closure {Example73X.ofVal 2, Example73X.ofVal 2, Example73X.ofVal 2} =
      example73SubEven
    rw [hset, closure_singleton_two]
  · have hset : ({Example73X.ofVal 3, Example73X.ofVal 1, Example73X.ofVal 1} : Set Example73X) =
        {Example73X.ofVal 1, Example73X.ofVal 3} := by ext x; simp [or_comm]
    change Substuquandle.closure {Example73X.ofVal 3, Example73X.ofVal 1, Example73X.ofVal 1} = ⊤
    rw [hset, closure_pair_one_three]

/-- Image substuquandles of the four homomorphisms `STQ(K₂) → Example73X`:
`(0,0,0) ↦ {0}`, `(0,2,0) ↦ {0,2}`, `(2,0,2) ↦ {0,2}`, `(2,2,2) ↦ {0,2}`. -/
theorem example73K2_hom_range
    (f : StuquandleHom (FundamentalStuquandle example3_1CanonicalDiagram) Example73X) :
    f.range = example73K2ImageSub
      (example73K2ColoringEquiv (FundamentalStuquandle.homEquivColoring _ _ f)) := by
  rw [FundamentalStuquandle.range_eq_closure]
  have hcol : (FundamentalStuquandle.homEquivColoring example3_1CanonicalDiagram Example73X f).val =
      example73K2ColorFun
        (example73K2ColoringEquiv (FundamentalStuquandle.homEquivColoring _ _ f)) := by
    change (FundamentalStuquandle.homEquivColoring example3_1CanonicalDiagram Example73X f).val =
      (example73K2ColoringEquiv.symm
        (example73K2ColoringEquiv (FundamentalStuquandle.homEquivColoring _ _ f))).val
    simp
  rw [hcol]
  generalize example73K2ColoringEquiv (FundamentalStuquandle.homEquivColoring _ _ f) = i
  change Substuquandle.closure (Set.range (example73K2ColorFun i)) = example73K2ImageSub i
  rw [set_range_fin3]
  fin_cases i
  · have hset : ({Example73X.ofVal 0, Example73X.ofVal 0, Example73X.ofVal 0} : Set Example73X) =
        (example73SubZero : Set Example73X) := by ext x; simp
    change Substuquandle.closure {Example73X.ofVal 0, Example73X.ofVal 0, Example73X.ofVal 0} =
      example73SubZero
    rw [hset, Substuquandle.closure_eq]
  · have hset : ({Example73X.ofVal 0, Example73X.ofVal 2, Example73X.ofVal 0} : Set Example73X) =
        (example73SubEven : Set Example73X) := by ext x; simp [or_comm]
    change Substuquandle.closure {Example73X.ofVal 0, Example73X.ofVal 2, Example73X.ofVal 0} =
      example73SubEven
    rw [hset, Substuquandle.closure_eq]
  · have hset : ({Example73X.ofVal 2, Example73X.ofVal 0, Example73X.ofVal 2} : Set Example73X) =
        (example73SubEven : Set Example73X) := by ext x; simp
    change Substuquandle.closure {Example73X.ofVal 2, Example73X.ofVal 0, Example73X.ofVal 2} =
      example73SubEven
    rw [hset, Substuquandle.closure_eq]
  · have hset : ({Example73X.ofVal 2, Example73X.ofVal 2, Example73X.ofVal 2} : Set Example73X) =
        {Example73X.ofVal 2} := by ext x; simp
    change Substuquandle.closure {Example73X.ofVal 2, Example73X.ofVal 2, Example73X.ofVal 2} =
      example73SubEven
    rw [hset, closure_singleton_two]

private theorem single_add_single (P : MvPolynomial (Fin 5 × Bool) ℤ) (a b : ℤ) :
    AddMonoidAlgebra.single P a + AddMonoidAlgebra.single P b =
      AddMonoidAlgebra.single P (a + b) := by
  classical
  ext Q
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply]
  split_ifs <;> ring

/-- Exact substuquandle polynomial invariant `ϕ_{Sstqp}(K₁, Example73X)`. -/
theorem example73K1_substuquandlePolyForm :
    substuquandlePolyForm (FundamentalStuquandle example73K1Diagram) Example73X =
      AddMonoidAlgebra.single example73R0 1 +
      AddMonoidAlgebra.single (example73R0 + example73R2) 1 +
      AddMonoidAlgebra.single (2 * example73R13 + example73R0 + example73R2) 2 := by
  rw [substuquandlePolyForm_eq_of_equiv_hom
    ((FundamentalStuquandle.homEquivColoring example73K1Diagram Example73X).trans
      example73K1ColoringEquiv)
    example73K1ImageSub example73K1_hom_range, Fin.sum_univ_four]
  change AddMonoidAlgebra.single (substuquandlePoly example73SubZero) (1 : ℤ) +
      AddMonoidAlgebra.single (substuquandlePoly (⊤ : Substuquandle Example73X)) 1 +
      AddMonoidAlgebra.single (substuquandlePoly example73SubEven) 1 +
      AddMonoidAlgebra.single (substuquandlePoly (⊤ : Substuquandle Example73X)) 1 = _
  rw [substuquandlePoly_example73SubZero, substuquandlePoly_example73SubEven,
    substuquandlePoly_example73Top]
  have htwo :
      AddMonoidAlgebra.single (2 * example73R13 + example73R0 + example73R2) (1 : ℤ) +
      AddMonoidAlgebra.single (2 * example73R13 + example73R0 + example73R2) 1 =
      AddMonoidAlgebra.single (2 * example73R13 + example73R0 + example73R2) 2 := by
    rw [single_add_single]; norm_num
  rw [← htwo]; abel

/-- Exact substuquandle polynomial invariant `ϕ_{Sstqp}(K₂, Example73X)`. -/
theorem example73K2_substuquandlePolyForm :
    substuquandlePolyForm (FundamentalStuquandle example3_1CanonicalDiagram) Example73X =
      AddMonoidAlgebra.single example73R0 1 +
      AddMonoidAlgebra.single (example73R0 + example73R2) 3 := by
  rw [substuquandlePolyForm_eq_of_equiv_hom
    ((FundamentalStuquandle.homEquivColoring example3_1CanonicalDiagram Example73X).trans
      example73K2ColoringEquiv)
    example73K2ImageSub example73K2_hom_range, Fin.sum_univ_four]
  change AddMonoidAlgebra.single (substuquandlePoly example73SubZero) (1 : ℤ) +
      AddMonoidAlgebra.single (substuquandlePoly example73SubEven) 1 +
      AddMonoidAlgebra.single (substuquandlePoly example73SubEven) 1 +
      AddMonoidAlgebra.single (substuquandlePoly example73SubEven) 1 = _
  rw [substuquandlePoly_example73SubZero, substuquandlePoly_example73SubEven]
  have hthree :
      AddMonoidAlgebra.single (example73R0 + example73R2) (1 : ℤ) +
      AddMonoidAlgebra.single (example73R0 + example73R2) 1 +
      AddMonoidAlgebra.single (example73R0 + example73R2) 1 =
      AddMonoidAlgebra.single (example73R0 + example73R2) 3 := by
    rw [single_add_single, single_add_single]; norm_num
  rw [← hthree]; abel

/-- Exact substuquandle polynomial invariant of the first RNA folding arc diagram. -/
theorem example73ArcDiagram1_substuquandlePolyForm :
    substuquandlePolyForm
      (FundamentalStuquandle example73ArcDiagram1.toStuckLinkDiagram) Example73X =
      AddMonoidAlgebra.single example73R0 1 +
      AddMonoidAlgebra.single (example73R0 + example73R2) 1 +
      AddMonoidAlgebra.single (2 * example73R13 + example73R0 + example73R2) 2 := by
  rw [example73ArcDiagram1_equiv_K1.substuquandlePolyForm_eq Example73X,
    example73K1_substuquandlePolyForm]

/-- Exact substuquandle polynomial invariant of the second RNA folding arc diagram. -/
theorem example3_1ArcDiagram_substuquandlePolyForm :
    substuquandlePolyForm
      (FundamentalStuquandle example3_1ArcDiagram.toStuckLinkDiagram) Example73X =
      AddMonoidAlgebra.single example73R0 1 +
      AddMonoidAlgebra.single (example73R0 + example73R2) 3 := by
  have heq : StuckLinkEquiv example3_1ArcDiagram.toStuckLinkDiagram example3_1CanonicalDiagram :=
    example3_1Diagram_equiv_canonical
  rw [heq.substuquandlePolyForm_eq Example73X, example73K2_substuquandlePolyForm]

private theorem eval_one_monomials :
    MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ)) example73R0 = 1 ∧
    MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ)) example73R13 = 1 ∧
    MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ)) example73R2 = 1 := by
  simp [example73R0_def, example73R13_def, example73R2_def, stqpS_def, stqpT_def]

/-- The substuquandle polynomial invariants of `K₁` and `K₂` over `Example73X` are distinct. -/
theorem example73_substuquandlePolyForm_ne :
    substuquandlePolyForm (FundamentalStuquandle example73K1Diagram) Example73X ≠
      substuquandlePolyForm (FundamentalStuquandle example3_1CanonicalDiagram) Example73X := by
  classical
  intro h
  have hcoeff := congrArg (fun p ↦ p.coeff (example73R0 + example73R2)) h
  rw [example73K1_substuquandlePolyForm, example73K2_substuquandlePolyForm] at hcoeff
  obtain ⟨hR0, hR13, hR2⟩ := eval_one_monomials
  have hne1 : example73R0 ≠ example73R0 + example73R2 := by
    intro heq
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ))) heq
    rw [map_add, hR0, hR2] at hev; norm_num at hev
  have hne2 : 2 * example73R13 + example73R0 + example73R2 ≠ example73R0 + example73R2 := by
    intro heq
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 5 × Bool ↦ (1 : ℤ))) heq
    simp only [map_add, map_mul, map_ofNat, hR13, hR0, hR2] at hev; norm_num at hev
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply, hne1, hne2, ite_true, ite_false] at hcoeff
  norm_num at hcoeff

/-- The substuquandle polynomial invariants of the two RNA folding arc diagrams are distinct. -/
theorem example73_arcDiagrams_substuquandlePolyForm_ne :
    substuquandlePolyForm
      (FundamentalStuquandle example73ArcDiagram1.toStuckLinkDiagram) Example73X ≠
      substuquandlePolyForm
        (FundamentalStuquandle example3_1ArcDiagram.toStuckLinkDiagram) Example73X := by
  have heq : StuckLinkEquiv example3_1ArcDiagram.toStuckLinkDiagram example3_1CanonicalDiagram :=
    example3_1Diagram_equiv_canonical
  rw [example73ArcDiagram1_equiv_K1.substuquandlePolyForm_eq Example73X,
    heq.substuquandlePolyForm_eq Example73X]
  exact example73_substuquandlePolyForm_ne

/-- The two canonical stuck link diagrams `K₁` and `K₂` are not stuck Reidemeister equivalent. -/
theorem example73_not_equiv_canonical :
    ¬ StuckLinkEquiv example73K1Diagram example3_1CanonicalDiagram := fun h ↦
  example73_substuquandlePolyForm_ne (h.substuquandlePolyForm_eq Example73X)

/-- The two RNA folding arc diagrams yield non-equivalent stuck link diagrams. -/
theorem example73_not_equiv_arcDiagrams :
    ¬ StuckLinkEquiv example73ArcDiagram1.toStuckLinkDiagram
      example3_1ArcDiagram.toStuckLinkDiagram := fun h ↦
  example73_arcDiagrams_substuquandlePolyForm_ne (h.substuquandlePolyForm_eq Example73X)

end Papers.arxiv_2408_07695
