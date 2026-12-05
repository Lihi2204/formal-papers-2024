module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Allen Logan, Blane Worley,
   "Hyperformalism for Bunched Natural Deduction Systems", arXiv:2409.10418,
   https://arxiv.org/abs/2409.10418, DOI: https://doi.org/10.1007/s10992-025-09802-w. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic

/-!
# Syntax, Contexts, Depth-Annotated Parsing Trees, and Variable Sharing

Propositional formulas $\mathcal{L}$ (with intensional fusion $\circ$) and their fusion-free
fragment $\mathcal{L}^-$, bunches $\mathcal{B}$, consecutions $\Gamma \vdash A$, one-hole
syntactic contexts, depth-annotated parsing trees, subexpression occurrence depths, and variable
sharing / depth-sharing predicates for bunched relevant logics.

## Main declarations

* `Papers.arxiv_2409_10418.Atom`, `Papers.arxiv_2409_10418.FormulaMinus`,
  `Papers.arxiv_2409_10418.Formula`, `Papers.arxiv_2409_10418.Bunch`,
  `Papers.arxiv_2409_10418.Consecution`: atomic variables $\mathsf{At}$, formulas
  $\mathcal{L}^-$ and $\mathcal{L}$, bunches $\mathcal{B}$, and consecutions $\Gamma \vdash A$.
* `Papers.arxiv_2409_10418.FormulaMinus.toFormula`,
  `Papers.arxiv_2409_10418.Formula.IsFusionFree`,
  `Papers.arxiv_2409_10418.formulaMinusEquivFusionFree`: canonical embedding
  $\mathcal{L}^- \hookrightarrow \mathcal{L}$ and equivalence onto the fusion-free subtype.
* `Papers.arxiv_2409_10418.FormulaCtx`, `Papers.arxiv_2409_10418.BunchCtx`,
  `Papers.arxiv_2409_10418.SubexprCtx`: one-hole contexts with hole-filling, composition, and
  integer hole depth.
* `Papers.arxiv_2409_10418.DepthTree`, `Papers.arxiv_2409_10418.IsDepthParsingTree`,
  `Papers.arxiv_2409_10418.depthParsingTree`, `Papers.arxiv_2409_10418.OccursAtDepth`,
  `Papers.arxiv_2409_10418.IsSubexpr`, `Papers.arxiv_2409_10418.Formula.OccursAtDepth`,
  `Papers.arxiv_2409_10418.Formula.IsSubformula`,
  `Papers.arxiv_2409_10418.FormulaMinus.OccursAtDepth`,
  `FormulaMinus.IsSubformula`: depth-annotated parsing trees, occurrence-at-depth relations, and
  subexpression / subformula
  predicates.
* `Papers.arxiv_2409_10418.Bunch.OccursVar`, `Papers.arxiv_2409_10418.Bunch.SharesVar`,
  `Papers.arxiv_2409_10418.Bunch.DepthSharesVar`,
  `Papers.arxiv_2409_10418.FormulaMinus.SharesVar`,
  `Papers.arxiv_2409_10418.FormulaMinus.DepthSharesVar`: variable sharing and depth-sharing.

## Source correspondence

* `main4.tex`, Section 1 (`lines 60–70`): `Atom`, `FormulaMinus`,
  `Formula`, `FormulaMinus.toFormula`, `Formula.IsFusionFree`, `formulaMinusEquivFusionFree`,
  `Bunch`, `Consecution`.
* `main4.tex`, Section 2 (`lines 256–309`, `363–383`):
  `\label{def:depth_tree}` (`DepthTree`, `IsDepthParsingTree`, `depthParsingTree`),
  `\label{def:depth}` (`OccursAtDepth`, `IsSubexpr`, `Formula.OccursAtDepth`,
  `Formula.IsSubformula`, `FormulaMinus.OccursAtDepth`, `FormulaMinus.IsSubformula`,
  `occursAtDepth_iff_forall_depthParsingTree`, `memNode_depthParsingTree_iff`,
  `occursAtDepth_iff_ctx`, `occursAtDepth_semi_left_atom`, `occursAtDepth_semi_right_atom`),
  `\label{def:share}` (`FormulaCtx`, `BunchCtx`, `SubexprCtx`, `Bunch.OccursVar`,
  `Bunch.SharesVar`, `Bunch.DepthSharesVar`, `FormulaMinus.SharesVar`,
  `FormulaMinus.DepthSharesVar`).

## Formalization notes

Propositional atoms $\mathsf{At} = \{p_i\}_{i=1}^\infty$ are represented by `ℕ+` (`Atom`), matching
the 1-based indexing in Section 1 of the paper. Both the fusion-free fragment `FormulaMinus`
($\mathcal{L}^-$) and full `Formula` ($\mathcal{L}$) are defined inductively and linked via the
injective inclusion `FormulaMinus.toFormula` and equivalence `formulaMinusEquivFusionFree`.
-/

@[expose] public section

namespace Papers.arxiv_2409_10418

/-! ### Atoms, Formulas, Bunches, and Consecutions -/

/-- Propositional atoms $\mathsf{At} = \{p_i\}_{i=1}^\infty$, indexed by positive naturals. -/
abbrev Atom : Type := ℕ+

/-- Fusion-free formulas $\mathcal{L}^-$ built from atoms using $\neg, \land, \lor, \to$. -/
inductive FormulaMinus : Type
  /-- Atomic formula $p \in \mathsf{At}$. -/ | atom (p : Atom) : FormulaMinus
  /-- Negation $\neg A$. -/ | neg (A : FormulaMinus) : FormulaMinus
  /-- Extensional conjunction $A \land B$. -/ | conj (A B : FormulaMinus) : FormulaMinus
  /-- Extensional disjunction $A \lor B$. -/ | disj (A B : FormulaMinus) : FormulaMinus
  /-- Relevant implication $A \to B$. -/ | imp (A B : FormulaMinus) : FormulaMinus
  deriving DecidableEq

/-- Full propositional formulas $\mathcal{L}$ built from atoms using
$\neg, \land, \lor, \to, \circ$. -/
inductive Formula : Type
  /-- Atomic formula $p \in \mathsf{At}$. -/ | atom (p : Atom) : Formula
  /-- Negation $\neg A$. -/ | neg (A : Formula) : Formula
  /-- Extensional conjunction $A \land B$. -/ | conj (A B : Formula) : Formula
  /-- Extensional disjunction $A \lor B$. -/ | disj (A B : Formula) : Formula
  /-- Relevant implication $A \to B$. -/ | imp (A B : Formula) : Formula
  /-- Intensional fusion $A \circ B$. -/ | fusion (A B : Formula) : Formula
  deriving DecidableEq

namespace FormulaMinus

/-- Canonical inclusion of the fusion-free fragment $\mathcal{L}^-$ into $\mathcal{L}$. -/
def toFormula : FormulaMinus → Formula
  | .atom p => .atom p | .neg A => .neg A.toFormula
  | .conj A B => .conj A.toFormula B.toFormula | .disj A B => .disj A.toFormula B.toFormula
  | .imp A B => .imp A.toFormula B.toFormula

theorem toFormula_def (A : FormulaMinus) :
    A.toFormula = match A with
      | .atom p => .atom p | .neg B => .neg B.toFormula
      | .conj B C => .conj B.toFormula C.toFormula | .disj B C => .disj B.toFormula C.toFormula
      | .imp B C => .imp B.toFormula C.toFormula := by cases A <;> rfl

section
variable (p : Atom) (A B : FormulaMinus)
@[simp, grind =] theorem toFormula_atom : (atom p).toFormula = .atom p := rfl
@[simp, grind =] theorem toFormula_neg : (neg A).toFormula = .neg A.toFormula := rfl
@[simp, grind =] theorem toFormula_conj :
    (conj A B).toFormula = .conj A.toFormula B.toFormula := rfl
@[simp, grind =] theorem toFormula_disj :
    (disj A B).toFormula = .disj A.toFormula B.toFormula := rfl
@[simp, grind =] theorem toFormula_imp : (imp A B).toFormula = .imp A.toFormula B.toFormula := rfl
end

/-- The inclusion `FormulaMinus.toFormula` of $\mathcal{L}^-$ into $\mathcal{L}$ is injective. -/
theorem toFormula_injective : Function.Injective toFormula
  | .atom _, .atom _, h => congrArg atom (Formula.atom.inj h)
  | .neg _, .neg _, h => congrArg neg (toFormula_injective (Formula.neg.inj h))
  | .conj _ _, .conj _ _, h => congrArg₂ conj (toFormula_injective (Formula.conj.inj h).1)
      (toFormula_injective (Formula.conj.inj h).2)
  | .disj _ _, .disj _ _, h => congrArg₂ disj (toFormula_injective (Formula.disj.inj h).1)
      (toFormula_injective (Formula.disj.inj h).2)
  | .imp _ _, .imp _ _, h => congrArg₂ imp (toFormula_injective (Formula.imp.inj h).1)
      (toFormula_injective (Formula.imp.inj h).2)

@[simp, grind =] theorem toFormula_inj {A B : FormulaMinus} : A.toFormula = B.toFormula ↔ A = B :=
  toFormula_injective.eq_iff
end FormulaMinus

namespace Formula
/-- Predicate characterizing formulas of $\mathcal{L}$ that contain no occurrences of $\circ$. -/
def IsFusionFree : Formula → Prop
  | .atom _ => True | .neg A => A.IsFusionFree
  | .conj A B | .disj A B | .imp A B => A.IsFusionFree ∧ B.IsFusionFree | .fusion _ _ => False

theorem isFusionFree_def (A : Formula) :
    A.IsFusionFree ↔ match A with
      | .atom _ => True | .neg B => B.IsFusionFree
      | .conj B C | .disj B C | .imp B C => B.IsFusionFree ∧ C.IsFusionFree
      | .fusion _ _ => False := by cases A <;> rfl

section
variable (p : Atom) (A B : Formula)
@[simp] theorem isFusionFree_atom : (atom p).IsFusionFree := trivial
@[simp, grind =] theorem isFusionFree_neg : (neg A).IsFusionFree ↔ A.IsFusionFree := Iff.rfl
@[simp, grind =] theorem isFusionFree_conj :
    (conj A B).IsFusionFree ↔ A.IsFusionFree ∧ B.IsFusionFree := Iff.rfl
@[simp, grind =] theorem isFusionFree_disj :
    (disj A B).IsFusionFree ↔ A.IsFusionFree ∧ B.IsFusionFree := Iff.rfl
@[simp, grind =] theorem isFusionFree_imp :
    (imp A B).IsFusionFree ↔ A.IsFusionFree ∧ B.IsFusionFree := Iff.rfl
@[simp] theorem not_isFusionFree_fusion : ¬ (fusion A B).IsFusionFree := id
end

/-- Retraction of a fusion-free `Formula` back to `FormulaMinus`. -/
def ofFusionFree : (A : Formula) → A.IsFusionFree → FormulaMinus
  | .atom p, _ => .atom p | .neg A, h => .neg (A.ofFusionFree h)
  | .conj A B, h => .conj (A.ofFusionFree h.1) (B.ofFusionFree h.2)
  | .disj A B, h => .disj (A.ofFusionFree h.1) (B.ofFusionFree h.2)
  | .imp A B, h => .imp (A.ofFusionFree h.1) (B.ofFusionFree h.2)
  | .fusion _ _, h => False.elim h

@[simp, grind =] theorem toFormula_ofFusionFree :
    ∀ (A : Formula) (h : A.IsFusionFree), (A.ofFusionFree h).toFormula = A
  | .atom _, _ => rfl | .neg A, h => congrArg neg (A.toFormula_ofFusionFree h)
  | .conj A B, h => congrArg₂ conj (A.toFormula_ofFusionFree h.1) (B.toFormula_ofFusionFree h.2)
  | .disj A B, h => congrArg₂ disj (A.toFormula_ofFusionFree h.1) (B.toFormula_ofFusionFree h.2)
  | .imp A B, h => congrArg₂ imp (A.toFormula_ofFusionFree h.1) (B.toFormula_ofFusionFree h.2)
  | .fusion _ _, h => False.elim h
end Formula

@[simp] theorem FormulaMinus.isFusionFree_toFormula (A : FormulaMinus) :
    A.toFormula.IsFusionFree := by induction A <;> simp [*]

/-- Canonical equivalence between `FormulaMinus` ($\mathcal{L}^-$) and `{A // A.IsFusionFree}`. -/
def formulaMinusEquivFusionFree : FormulaMinus ≃ {A : Formula // A.IsFusionFree} where
  toFun A := ⟨A.toFormula, A.isFusionFree_toFormula⟩
  invFun A := A.1.ofFusionFree A.2
  left_inv A := FormulaMinus.toFormula_injective (Formula.toFormula_ofFusionFree A.toFormula _)
  right_inv A := Subtype.ext (Formula.toFormula_ofFusionFree A.1 A.2)

@[simp, grind =] theorem formulaMinusEquivFusionFree_apply_coe (A : FormulaMinus) :
    (formulaMinusEquivFusionFree A : Formula) = A.toFormula := rfl
@[simp, grind =] theorem toFormula_formulaMinusEquivFusionFree_symm
    (A : {A : Formula // A.IsFusionFree}) :
    (formulaMinusEquivFusionFree.symm A).toFormula = A.1 :=
  congrArg Subtype.val (formulaMinusEquivFusionFree.apply_symm_apply A)

/-- Bunches $\mathcal{B}$ built from atomic formula bunches via comma `,` and semicolon `;`. -/
inductive Bunch : Type
  /-- Atomic bunch consisting of a single formula $A \in \mathcal{L}$. -/ | atomic (A : Formula)
  /-- Extensional bunching $(X , Y)$. -/ | comma (X Y : Bunch)
  /-- Intensional bunching $(X ; Y)$. -/ | semi (X Y : Bunch)
  deriving DecidableEq

/-- A consecution $\Gamma \vdash A$ with antecedent $\Gamma \in \mathcal{B}$ and succedent
$A \in \mathcal{L}$. -/
@[ext]
structure Consecution : Type where
  /-- Antecedent bunch $\Gamma \in \mathcal{B}$. -/ antecedent : Bunch
  /-- Succedent formula $A \in \mathcal{L}$. -/ succedent : Formula
  deriving DecidableEq

/-! ### One-Hole Contexts (`FormulaCtx`, `BunchCtx`, `SubexprCtx`) -/

/-- One-hole context inside a formula $A \in \mathcal{L}$, tracking a highlighted subformula. -/
inductive FormulaCtx : Type
  /-- Empty formula context `[_]`. -/ | hole : FormulaCtx
  /-- Hole under negation `¬ C[_]`. -/ | neg (C : FormulaCtx) : FormulaCtx
  /-- Hole on the left of `∧`. -/ | conjLeft (C : FormulaCtx) (B : Formula) : FormulaCtx
  /-- Hole on the right of `∧`. -/ | conjRight (A : Formula) (C : FormulaCtx) : FormulaCtx
  /-- Hole on the left of `∨`. -/ | disjLeft (C : FormulaCtx) (B : Formula) : FormulaCtx
  /-- Hole on the right of `∨`. -/ | disjRight (A : Formula) (C : FormulaCtx) : FormulaCtx
  /-- Hole in the antecedent of `→`. -/ | impLeft (C : FormulaCtx) (B : Formula) : FormulaCtx
  /-- Hole in the consequent of `→`. -/ | impRight (A : Formula) (C : FormulaCtx) : FormulaCtx
  /-- Hole on the left of `∘`. -/ | fusionLeft (C : FormulaCtx) (B : Formula) : FormulaCtx
  /-- Hole on the right of `∘`. -/ | fusionRight (A : Formula) (C : FormulaCtx) : FormulaCtx
  deriving DecidableEq

namespace FormulaCtx

/-- Plug a formula `D` into the hole of a one-hole formula context `C`. -/
def fill : FormulaCtx → Formula → Formula
  | .hole, D => D | .neg C, D => .neg (C.fill D)
  | .conjLeft C B, D => .conj (C.fill D) B | .conjRight A C, D => .conj A (C.fill D)
  | .disjLeft C B, D => .disj (C.fill D) B | .disjRight A C, D => .disj A (C.fill D)
  | .impLeft C B, D => .imp (C.fill D) B | .impRight A C, D => .imp A (C.fill D)
  | .fusionLeft C B, D => .fusion (C.fill D) B | .fusionRight A C, D => .fusion A (C.fill D)

section
variable (C : FormulaCtx) (A B D : Formula)
@[simp, grind =] theorem fill_hole : hole.fill D = D := rfl
@[simp, grind =] theorem fill_neg : (neg C).fill D = .neg (C.fill D) := rfl
@[simp, grind =] theorem fill_conjLeft : (conjLeft C B).fill D = .conj (C.fill D) B := rfl
@[simp, grind =] theorem fill_conjRight : (conjRight A C).fill D = .conj A (C.fill D) := rfl
@[simp, grind =] theorem fill_disjLeft : (disjLeft C B).fill D = .disj (C.fill D) B := rfl
@[simp, grind =] theorem fill_disjRight : (disjRight A C).fill D = .disj A (C.fill D) := rfl
@[simp, grind =] theorem fill_impLeft : (impLeft C B).fill D = .imp (C.fill D) B := rfl
@[simp, grind =] theorem fill_impRight : (impRight A C).fill D = .imp A (C.fill D) := rfl
@[simp, grind =] theorem fill_fusionLeft : (fusionLeft C B).fill D = .fusion (C.fill D) B := rfl
@[simp, grind =] theorem fill_fusionRight : (fusionRight A C).fill D = .fusion A (C.fill D) := rfl
end

/-- Outer-to-inner composition of one-hole formula contexts. -/
def comp : FormulaCtx → FormulaCtx → FormulaCtx
  | .hole, D => D | .neg C, D => .neg (C.comp D)
  | .conjLeft C B, D => .conjLeft (C.comp D) B | .conjRight A C, D => .conjRight A (C.comp D)
  | .disjLeft C B, D => .disjLeft (C.comp D) B | .disjRight A C, D => .disjRight A (C.comp D)
  | .impLeft C B, D => .impLeft (C.comp D) B | .impRight A C, D => .impRight A (C.comp D)
  | .fusionLeft C B, D => .fusionLeft (C.comp D) B
  | .fusionRight A C, D => .fusionRight A (C.comp D)

@[simp, grind =] theorem fill_comp (C₁ C₂ : FormulaCtx) (A : Formula) :
    (C₁.comp C₂).fill A = C₁.fill (C₂.fill A) := by induction C₁ <;> simp [comp, *]

/-- Integer depth of the hole in a `FormulaCtx`. -/
def holeDepth : FormulaCtx → ℤ
  | .hole => 0
  | .neg C | .conjLeft C _ | .conjRight _ C | .disjLeft C _ | .disjRight _ C
  | .fusionRight _ C => C.holeDepth
  | .impLeft C _ | .impRight _ C => C.holeDepth + 1
  | .fusionLeft C _ => C.holeDepth - 1

section
variable (C : FormulaCtx) (A B : Formula)
@[simp, grind =] theorem holeDepth_hole : hole.holeDepth = 0 := rfl
@[simp, grind =] theorem holeDepth_neg : (neg C).holeDepth = C.holeDepth := rfl
@[simp, grind =] theorem holeDepth_conjLeft : (conjLeft C B).holeDepth = C.holeDepth := rfl
@[simp, grind =] theorem holeDepth_conjRight : (conjRight A C).holeDepth = C.holeDepth := rfl
@[simp, grind =] theorem holeDepth_disjLeft : (disjLeft C B).holeDepth = C.holeDepth := rfl
@[simp, grind =] theorem holeDepth_disjRight : (disjRight A C).holeDepth = C.holeDepth := rfl
@[simp, grind =] theorem holeDepth_impLeft : (impLeft C B).holeDepth = C.holeDepth + 1 := rfl
@[simp, grind =] theorem holeDepth_impRight : (impRight A C).holeDepth = C.holeDepth + 1 := rfl
@[simp, grind =] theorem holeDepth_fusionLeft : (fusionLeft C B).holeDepth = C.holeDepth - 1 := rfl
@[simp, grind =] theorem holeDepth_fusionRight : (fusionRight A C).holeDepth = C.holeDepth := rfl
end

@[simp, grind =] theorem holeDepth_comp (C₁ C₂ : FormulaCtx) :
    (C₁.comp C₂).holeDepth = C₁.holeDepth + C₂.holeDepth := by
  induction C₁ with
  | hole =>
      simp [comp]
  | neg _ ih | conjLeft _ _ ih | conjRight _ _ ih | disjLeft _ _ ih | disjRight _ _ ih
  | fusionRight _ _ ih =>
      simp [comp, ih]
  | impLeft _ _ ih | impRight _ _ ih | fusionLeft _ _ ih =>
      simp [comp, ih]
      omega
end FormulaCtx

/-- One-hole context inside a bunch $Y \in \mathcal{B}$, representing $Y(\underline{X})$. -/
inductive BunchCtx : Type
  /-- Empty bunch context `[_]`. -/ | hole : BunchCtx
  /-- Hole on the left of `,`. -/ | commaLeft (C : BunchCtx) (Y : Bunch) : BunchCtx
  /-- Hole on the right of `,`. -/ | commaRight (X : Bunch) (C : BunchCtx) : BunchCtx
  /-- Hole on the left of `;`. -/ | semiLeft (C : BunchCtx) (Y : Bunch) : BunchCtx
  /-- Hole on the right of `;`. -/ | semiRight (X : Bunch) (C : BunchCtx) : BunchCtx
  deriving DecidableEq

namespace BunchCtx
/-- Plug a bunch `Z` into the hole of a one-hole bunch context `C`. -/
def fill : BunchCtx → Bunch → Bunch
  | .hole, Z => Z
  | .commaLeft C Y, Z => .comma (C.fill Z) Y | .commaRight X C, Z => .comma X (C.fill Z)
  | .semiLeft C Y, Z => .semi (C.fill Z) Y | .semiRight X C, Z => .semi X (C.fill Z)

section
variable (C : BunchCtx) (X Y Z : Bunch)
@[simp, grind =] theorem fill_hole : hole.fill Z = Z := rfl
@[simp, grind =] theorem fill_commaLeft : (commaLeft C Y).fill Z = .comma (C.fill Z) Y := rfl
@[simp, grind =] theorem fill_commaRight : (commaRight X C).fill Z = .comma X (C.fill Z) := rfl
@[simp, grind =] theorem fill_semiLeft : (semiLeft C Y).fill Z = .semi (C.fill Z) Y := rfl
@[simp, grind =] theorem fill_semiRight : (semiRight X C).fill Z = .semi X (C.fill Z) := rfl
end

/-- Outer-to-inner composition of one-hole bunch contexts. -/
def comp : BunchCtx → BunchCtx → BunchCtx
  | .hole, D => D
  | .commaLeft C Y, D => .commaLeft (C.comp D) Y | .commaRight X C, D => .commaRight X (C.comp D)
  | .semiLeft C Y, D => .semiLeft (C.comp D) Y | .semiRight X C, D => .semiRight X (C.comp D)

@[simp, grind =] theorem fill_comp (C₁ C₂ : BunchCtx) (X : Bunch) :
    (C₁.comp C₂).fill X = C₁.fill (C₂.fill X) := by induction C₁ <;> simp [comp, *]

/-- Integer depth of the hole in a `BunchCtx`, decrementing on the left of `;`. -/
def holeDepth : BunchCtx → ℤ
  | .hole => 0
  | .commaLeft C _ | .commaRight _ C | .semiRight _ C => C.holeDepth
  | .semiLeft C _ => C.holeDepth - 1

section
variable (C : BunchCtx) (X Y : Bunch)
@[simp, grind =] theorem holeDepth_hole : hole.holeDepth = 0 := rfl
@[simp, grind =] theorem holeDepth_commaLeft : (commaLeft C Y).holeDepth = C.holeDepth := rfl
@[simp, grind =] theorem holeDepth_commaRight : (commaRight X C).holeDepth = C.holeDepth := rfl
@[simp, grind =] theorem holeDepth_semiLeft : (semiLeft C Y).holeDepth = C.holeDepth - 1 := rfl
@[simp, grind =] theorem holeDepth_semiRight : (semiRight X C).holeDepth = C.holeDepth := rfl
end

@[simp, grind =] theorem holeDepth_comp (C₁ C₂ : BunchCtx) :
    (C₁.comp C₂).holeDepth = C₁.holeDepth + C₂.holeDepth := by
  induction C₁ with
  | hole =>
      simp [comp]
  | commaLeft _ _ ih | commaRight _ _ ih | semiRight _ _ ih =>
      simp [comp, ih]
  | semiLeft _ _ ih =>
      simp [comp, ih]
      omega
end BunchCtx

/-- General one-hole subexpression context inside a bunch. -/
inductive SubexprCtx : Type
  /-- Highlighted subbunch position inside `B`. -/ | bunchHole (B : BunchCtx) : SubexprCtx
  /-- Highlighted subformula position inside `F` at the atomic leaf of `B`. -/
  | formulaHole (B : BunchCtx) (F : FormulaCtx) : SubexprCtx
  deriving DecidableEq

/-- Integer depth of the hole in a `SubexprCtx`. -/
def SubexprCtx.depth : SubexprCtx → ℤ
  | .bunchHole B => B.holeDepth | .formulaHole B F => B.holeDepth + F.holeDepth

theorem SubexprCtx.depth_def (S : SubexprCtx) :
    S.depth = match S with
      | .bunchHole B => B.holeDepth
      | .formulaHole B F => B.holeDepth + F.holeDepth := by cases S <;> rfl

@[simp, grind =] theorem SubexprCtx.depth_bunchHole (B : BunchCtx) :
    (SubexprCtx.bunchHole B).depth = B.holeDepth := rfl
@[simp, grind =] theorem SubexprCtx.depth_formulaHole (B : BunchCtx) (F : FormulaCtx) :
    (SubexprCtx.formulaHole B F).depth = B.holeDepth + F.holeDepth := rfl

/-- Plugging a formula `A` into a general subexpression context `S : SubexprCtx`. -/
def SubexprCtx.fillFormula : SubexprCtx → Formula → Bunch
  | .bunchHole B, A => B.fill (.atomic A) | .formulaHole B F, A => B.fill (.atomic (F.fill A))
theorem SubexprCtx.fillFormula_def (S : SubexprCtx) (A : Formula) :
    S.fillFormula A = match S with
      | .bunchHole B => B.fill (.atomic A)
      | .formulaHole B F => B.fill (.atomic (F.fill A)) := by cases S <;> rfl
@[simp, grind =] theorem SubexprCtx.fillFormula_bunchHole (B : BunchCtx) (A : Formula) :
    (SubexprCtx.bunchHole B).fillFormula A = B.fill (.atomic A) := rfl
@[simp, grind =] theorem SubexprCtx.fillFormula_formulaHole (B : BunchCtx) (F : FormulaCtx)
    (A : Formula) : (SubexprCtx.formulaHole B F).fillFormula A = B.fill (.atomic (F.fill A)) := rfl

/-! ### Depth-Annotated Parsing Trees, Subexpressions, and Occurrence Depth -/

/-- Finite rose tree whose nodes are labeled by a bunch $Y \in \mathcal{B}$ and integer depth. -/
inductive DepthTree : Type
  /-- Node carrying `expr`, integer `depth`, and child subtrees. -/
  | node (expr : Bunch) (depth : ℤ) (children : List DepthTree)

/-- Root expression of a `DepthTree`. -/
def DepthTree.rootExpr : DepthTree → Bunch | .node Y _ _ => Y
/-- Root integer depth annotation of a `DepthTree`. -/
def DepthTree.rootDepth : DepthTree → ℤ | .node _ n _ => n
@[simp, grind =] theorem DepthTree.rootExpr_node (Y : Bunch) (n : ℤ) (cs : List DepthTree) :
    (DepthTree.node Y n cs).rootExpr = Y := rfl
@[simp, grind =] theorem DepthTree.rootDepth_node (Y : Bunch) (n : ℤ) (cs : List DepthTree) :
    (DepthTree.node Y n cs).rootDepth = n := rfl

/-- Membership of a depth-annotated expression `(Y, n)` as a node in a `DepthTree`. -/
inductive DepthTree.MemNode (Y : Bunch) (n : ℤ) : DepthTree → Prop
  /-- `(Y, n)` at the root. -/ | here (cs : List DepthTree) : DepthTree.MemNode Y n (.node Y n cs)
  /-- `(Y, n)` in a child subtree `T ∈ cs`. -/
  | child {Z m cs T} (hmem : T ∈ cs) (hchild : DepthTree.MemNode Y n T) :
      DepthTree.MemNode Y n (.node Z m cs)

@[simp, grind =] theorem DepthTree.memNode_node_iff (Y Z : Bunch) (n m : ℤ) (cs : List DepthTree) :
    DepthTree.MemNode Y n (.node Z m cs) ↔
      (Y = Z ∧ n = m) ∨ ∃ T ∈ cs, DepthTree.MemNode Y n T := by
  refine ⟨fun h => ?_, fun h => h.elim (fun ⟨hY, hn⟩ => hY ▸ hn ▸ .here cs)
      (fun ⟨_, hm, hc⟩ => .child hm hc)⟩
  cases h with | here => exact Or.inl ⟨rfl, rfl⟩ | child hm hc => exact Or.inr ⟨_, hm, hc⟩

/-- Closure of a `DepthTree` under the seven depth-annotated parsing extension rules. -/
def DepthTree.ClosedUnderExtRules (T : DepthTree) : Prop :=
  (∀ X₁ X₂ n, T.MemNode (.semi X₁ X₂) n → T.MemNode X₁ (n - 1) ∧ T.MemNode X₂ n) ∧
  (∀ X₁ X₂ n, T.MemNode (.comma X₁ X₂) n → T.MemNode X₁ n ∧ T.MemNode X₂ n) ∧
  (∀ A B n, T.MemNode (.atomic (.conj A B)) n →
      T.MemNode (.atomic A) n ∧ T.MemNode (.atomic B) n) ∧
  (∀ A n, T.MemNode (.atomic (.neg A)) n → T.MemNode (.atomic A) n) ∧
  (∀ A B n, T.MemNode (.atomic (.disj A B)) n →
      T.MemNode (.atomic A) n ∧ T.MemNode (.atomic B) n) ∧
  (∀ A B n, T.MemNode (.atomic (.imp A B)) n →
      T.MemNode (.atomic A) (n + 1) ∧ T.MemNode (.atomic B) (n + 1)) ∧
  (∀ A B n, T.MemNode (.atomic (.fusion A B)) n →
      T.MemNode (.atomic A) (n - 1) ∧ T.MemNode (.atomic B) n)

/-- Predicate characterizing depth-annotated parsing trees for a bunch `X`. -/
def IsDepthParsingTree (X : Bunch) (T : DepthTree) : Prop :=
  T.rootExpr = X ∧ T.rootDepth = 0 ∧ T.ClosedUnderExtRules
theorem isDepthParsingTree_def (X : Bunch) (T : DepthTree) :
    IsDepthParsingTree X T ↔ T.rootExpr = X ∧ T.rootDepth = 0 ∧ T.ClosedUnderExtRules := Iff.rfl

/-- Canonical depth-annotated parsing subtree for a formula `A` starting at depth `n`. -/
def Formula.depthParsingTreeAt : Formula → ℤ → DepthTree
  | .atom p, n => .node (.atomic (.atom p)) n []
  | .neg A, n => .node (.atomic (.neg A)) n [A.depthParsingTreeAt n]
  | .conj A B, n => .node (.atomic (.conj A B)) n
      [A.depthParsingTreeAt n, B.depthParsingTreeAt n]
  | .disj A B, n => .node (.atomic (.disj A B)) n
      [A.depthParsingTreeAt n, B.depthParsingTreeAt n]
  | .imp A B, n => .node (.atomic (.imp A B)) n
      [A.depthParsingTreeAt (n + 1), B.depthParsingTreeAt (n + 1)]
  | .fusion A B, n => .node (.atomic (.fusion A B)) n
      [A.depthParsingTreeAt (n - 1), B.depthParsingTreeAt n]

/-- Canonical depth-annotated parsing subtree for a bunch `X` starting at depth `n`. -/
def Bunch.depthParsingTreeAt : Bunch → ℤ → DepthTree
  | .atomic A, n => A.depthParsingTreeAt n
  | .comma X Y, n => .node (.comma X Y) n [X.depthParsingTreeAt n, Y.depthParsingTreeAt n]
  | .semi X Y, n => .node (.semi X Y) n [X.depthParsingTreeAt (n - 1), Y.depthParsingTreeAt n]

/-- The canonical depth-annotated parsing tree of a bunch `X`, rooted at `(X, 0)`. -/
def depthParsingTree (X : Bunch) : DepthTree := X.depthParsingTreeAt 0
theorem depthParsingTree_def (X : Bunch) : depthParsingTree X = X.depthParsingTreeAt 0 := rfl

section
variable (A : Formula) (X : Bunch) (n : ℤ)
@[simp, grind =] theorem Formula.rootExpr_depthParsingTreeAt :
    (A.depthParsingTreeAt n).rootExpr = .atomic A := by cases A <;> rfl
@[simp, grind =] theorem Formula.rootDepth_depthParsingTreeAt :
    (A.depthParsingTreeAt n).rootDepth = n := by cases A <;> rfl
@[simp, grind =] theorem Bunch.rootExpr_depthParsingTreeAt :
    (X.depthParsingTreeAt n).rootExpr = X := by cases X <;> simp [Bunch.depthParsingTreeAt]
@[simp, grind =] theorem Bunch.rootDepth_depthParsingTreeAt :
    (X.depthParsingTreeAt n).rootDepth = n := by cases X <;> simp [Bunch.depthParsingTreeAt]
@[simp, grind =] theorem rootExpr_depthParsingTree :
    (depthParsingTree X).rootExpr = X := X.rootExpr_depthParsingTreeAt 0
@[simp, grind =] theorem rootDepth_depthParsingTree :
    (depthParsingTree X).rootDepth = 0 := X.rootDepth_depthParsingTreeAt 0
end

/-- Inductive relation `OccursAtDepth Y n X` stating that `Y` occurs as a subexpression at integer
depth `n` in the bunch `X`. -/
inductive OccursAtDepth : Bunch → ℤ → Bunch → Prop
  /-- Root `X` at depth `0`. -/ | root (X : Bunch) : OccursAtDepth X 0 X
  /-- Left of `;`. -/ | semiLeft {Y₁ Y₂ X n} :
      OccursAtDepth (.semi Y₁ Y₂) n X → OccursAtDepth Y₁ (n - 1) X
  /-- Right of `;`. -/ | semiRight {Y₁ Y₂ X n} :
      OccursAtDepth (.semi Y₁ Y₂) n X → OccursAtDepth Y₂ n X
  /-- Left of `,`. -/ | commaLeft {Y₁ Y₂ X n} :
      OccursAtDepth (.comma Y₁ Y₂) n X → OccursAtDepth Y₁ n X
  /-- Right of `,`. -/ | commaRight {Y₁ Y₂ X n} :
      OccursAtDepth (.comma Y₁ Y₂) n X → OccursAtDepth Y₂ n X
  /-- Left of `∧`. -/ | conjLeft {A B X n} :
      OccursAtDepth (.atomic (.conj A B)) n X → OccursAtDepth (.atomic A) n X
  /-- Right of `∧`. -/ | conjRight {A B X n} :
      OccursAtDepth (.atomic (.conj A B)) n X → OccursAtDepth (.atomic B) n X
  /-- Under `¬`. -/ | neg {A X n} :
      OccursAtDepth (.atomic (.neg A)) n X → OccursAtDepth (.atomic A) n X
  /-- Left of `∨`. -/ | disjLeft {A B X n} :
      OccursAtDepth (.atomic (.disj A B)) n X → OccursAtDepth (.atomic A) n X
  /-- Right of `∨`. -/ | disjRight {A B X n} :
      OccursAtDepth (.atomic (.disj A B)) n X → OccursAtDepth (.atomic B) n X
  /-- Antecedent of `→`. -/ | impLeft {A B X n} :
      OccursAtDepth (.atomic (.imp A B)) n X → OccursAtDepth (.atomic A) (n + 1) X
  /-- Consequent of `→`. -/ | impRight {A B X n} :
      OccursAtDepth (.atomic (.imp A B)) n X → OccursAtDepth (.atomic B) (n + 1) X
  /-- Left of `∘`. -/ | fusionLeft {A B X n} :
      OccursAtDepth (.atomic (.fusion A B)) n X → OccursAtDepth (.atomic A) (n - 1) X
  /-- Right of `∘`. -/ | fusionRight {A B X n} :
      OccursAtDepth (.atomic (.fusion A B)) n X → OccursAtDepth (.atomic B) n X

/-- Subexpression relation: `Y` is a subexpression of `X` if `Y` occurs at some depth `n` in `X`. -/
def IsSubexpr (Y X : Bunch) : Prop := ∃ n : ℤ, OccursAtDepth Y n X
theorem isSubexpr_def (Y X : Bunch) : IsSubexpr Y X ↔ ∃ n : ℤ, OccursAtDepth Y n X := Iff.rfl

/-- Transitivity of `OccursAtDepth` with additive integer depths. -/
theorem OccursAtDepth.trans {Y Z X : Bunch} {m n : ℤ}
    (hYZ : OccursAtDepth Y m Z) (hZX : OccursAtDepth Z n X) : OccursAtDepth Y (n + m) X := by
  induction hYZ with
  | root => simpa using hZX
  | @semiLeft _ _ _ k _ ih =>
    have h := (ih hZX).semiLeft
    rwa [show n + k - 1 = n + (k - 1) by omega] at h
  | semiRight _ ih => exact (ih hZX).semiRight
  | commaLeft _ ih => exact (ih hZX).commaLeft
  | commaRight _ ih => exact (ih hZX).commaRight
  | conjLeft _ ih => exact (ih hZX).conjLeft
  | conjRight _ ih => exact (ih hZX).conjRight
  | neg _ ih => exact (ih hZX).neg
  | disjLeft _ ih => exact (ih hZX).disjLeft
  | disjRight _ ih => exact (ih hZX).disjRight
  | @impLeft _ _ _ k _ ih =>
    have h := (ih hZX).impLeft
    rwa [show n + k + 1 = n + (k + 1) by omega] at h
  | @impRight _ _ _ k _ ih =>
    have h := (ih hZX).impRight
    rwa [show n + k + 1 = n + (k + 1) by omega] at h
  | @fusionLeft _ _ _ k _ ih =>
    have h := (ih hZX).fusionLeft
    rwa [show n + k - 1 = n + (k - 1) by omega] at h
  | fusionRight _ ih => exact (ih hZX).fusionRight

/-- Filling a bunch `Z` into `B : BunchCtx` places `Z` at depth `B.holeDepth`. -/
theorem BunchCtx.occursAtDepth_fill (B : BunchCtx) (Z : Bunch) :
    OccursAtDepth Z B.holeDepth (B.fill Z) := by
  induction B with
  | hole => exact .root Z
  | commaLeft _ _ ih => simpa using ih.trans (OccursAtDepth.commaLeft (.root _))
  | commaRight _ _ ih => simpa using ih.trans (OccursAtDepth.commaRight (.root _))
  | semiLeft C Y ih =>
    have h := ih.trans (OccursAtDepth.semiLeft (.root (.semi (C.fill Z) Y)))
    rwa [show (0 : ℤ) - 1 + C.holeDepth = C.holeDepth - 1 by omega] at h
  | semiRight _ _ ih => simpa using ih.trans (OccursAtDepth.semiRight (.root _))

/-- Filling `A` into `F : FormulaCtx` places `.atomic A` at depth `F.holeDepth` in `F.fill A`. -/
theorem FormulaCtx.occursAtDepth_fill (F : FormulaCtx) (A : Formula) :
    OccursAtDepth (.atomic A) F.holeDepth (.atomic (F.fill A)) := by
  induction F with
  | hole => exact .root (.atomic A)
  | neg _ ih => simpa using ih.trans (OccursAtDepth.neg (.root _))
  | conjLeft _ _ ih => simpa using ih.trans (OccursAtDepth.conjLeft (.root _))
  | conjRight _ _ ih => simpa using ih.trans (OccursAtDepth.conjRight (.root _))
  | disjLeft _ _ ih => simpa using ih.trans (OccursAtDepth.disjLeft (.root _))
  | disjRight _ _ ih => simpa using ih.trans (OccursAtDepth.disjRight (.root _))
  | impLeft C B ih =>
    have h := ih.trans (OccursAtDepth.impLeft (.root (.atomic (.imp (C.fill A) B))))
    rwa [show (0 : ℤ) + 1 + C.holeDepth = C.holeDepth + 1 by omega] at h
  | impRight B C ih =>
    have h := ih.trans (OccursAtDepth.impRight (.root (.atomic (.imp B (C.fill A)))))
    rwa [show (0 : ℤ) + 1 + C.holeDepth = C.holeDepth + 1 by omega] at h
  | fusionLeft C B ih =>
    have h := ih.trans (OccursAtDepth.fusionLeft (.root (.atomic (.fusion (C.fill A) B))))
    rwa [show (0 : ℤ) - 1 + C.holeDepth = C.holeDepth - 1 by omega] at h
  | fusionRight _ _ ih => simpa using ih.trans (OccursAtDepth.fusionRight (.root _))

/-- Filling `A` into `F : FormulaCtx` at the atomic leaf of `B : BunchCtx` places `.atomic A` at
depth `B.holeDepth + F.holeDepth`. -/
theorem BunchCtx.occursAtDepth_fill_formulaCtx (B : BunchCtx) (F : FormulaCtx) (A : Formula) :
    OccursAtDepth (.atomic A) (B.holeDepth + F.holeDepth) (B.fill (.atomic (F.fill A))) :=
  (F.occursAtDepth_fill A).trans (B.occursAtDepth_fill (.atomic (F.fill A)))

private lemma stepFormulaCtx {X : Bunch} {A C : Formula} {k : ℤ} (G : FormulaCtx)
    (ih : (∃ B : BunchCtx, B.fill (.atomic C) = X ∧ B.holeDepth = k) ∨
      ∃ (B : BunchCtx) (F : FormulaCtx) (D : Formula),
        Bunch.atomic C = .atomic D ∧ B.fill (.atomic (F.fill D)) = X ∧
          B.holeDepth + F.holeDepth = k) (hG : G.fill A = C) :
    (∃ B : BunchCtx, B.fill (.atomic A) = X ∧ B.holeDepth = k + G.holeDepth) ∨
      ∃ (B : BunchCtx) (F : FormulaCtx) (D : Formula),
        Bunch.atomic A = .atomic D ∧ B.fill (.atomic (F.fill D)) = X ∧
          B.holeDepth + F.holeDepth = k + G.holeDepth := by
  rcases ih with ⟨B, hX, rfl⟩ | ⟨B, F, D, hEq, hX, rfl⟩
  · exact Or.inr ⟨B, G, A, rfl, by simpa [hG] using hX, rfl⟩
  · cases hEq
    refine Or.inr ⟨B, F.comp G, A, rfl, by simpa [hG] using hX, ?_⟩
    rw [FormulaCtx.holeDepth_comp]
    omega

/-- Exact equivalence between `OccursAtDepth Y n X` and decomposition via a one-hole bunch context
or a composite bunch-and-formula context. -/
theorem occursAtDepth_iff_ctx {Y X : Bunch} {n : ℤ} :
    OccursAtDepth Y n X ↔
      (∃ B : BunchCtx, B.fill Y = X ∧ B.holeDepth = n) ∨
        (∃ (B : BunchCtx) (F : FormulaCtx) (A : Formula),
          Y = .atomic A ∧ B.fill (.atomic (F.fill A)) = X ∧ B.holeDepth + F.holeDepth = n) := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | root X => exact Or.inl ⟨.hole, rfl, rfl⟩
    | @semiLeft Y₁ Y₂ _ k _ ih =>
      refine ih.elim (fun ⟨B, hX, hn⟩ => Or.inl ⟨B.comp (.semiLeft .hole Y₂), by simp [hX], ?_⟩)
        (fun ⟨_, _, _, hEq, _, _⟩ => nomatch hEq)
      rw [BunchCtx.holeDepth_comp, hn, BunchCtx.holeDepth_semiLeft, BunchCtx.holeDepth_hole]
      omega
    | @semiRight Y₁ Y₂ _ _ _ ih =>
      exact ih.elim (fun ⟨B, hX, hn⟩ => Or.inl ⟨B.comp (.semiRight Y₁ .hole), by simp [hX],
        by simp [hn]⟩) (fun ⟨_, _, _, hEq, _, _⟩ => nomatch hEq)
    | @commaLeft Y₁ Y₂ _ _ _ ih =>
      exact ih.elim (fun ⟨B, hX, hn⟩ => Or.inl ⟨B.comp (.commaLeft .hole Y₂), by simp [hX],
        by simp [hn]⟩) (fun ⟨_, _, _, hEq, _, _⟩ => nomatch hEq)
    | @commaRight Y₁ Y₂ _ _ _ ih =>
      exact ih.elim (fun ⟨B, hX, hn⟩ => Or.inl ⟨B.comp (.commaRight Y₁ .hole), by simp [hX],
        by simp [hn]⟩) (fun ⟨_, _, _, hEq, _, _⟩ => nomatch hEq)
    | @conjLeft A₁ A₂ _ _ _ ih => simpa using stepFormulaCtx (.conjLeft .hole A₂) ih rfl
    | @conjRight A₁ A₂ _ _ _ ih => simpa using stepFormulaCtx (.conjRight A₁ .hole) ih rfl
    | @neg _ _ _ _ ih => simpa using stepFormulaCtx (.neg .hole) ih rfl
    | @disjLeft A₁ A₂ _ _ _ ih => simpa using stepFormulaCtx (.disjLeft .hole A₂) ih rfl
    | @disjRight A₁ A₂ _ _ _ ih => simpa using stepFormulaCtx (.disjRight A₁ .hole) ih rfl
    | @impLeft A₁ A₂ _ _ _ ih => exact stepFormulaCtx (.impLeft .hole A₂) ih rfl
    | @impRight A₁ A₂ _ _ _ ih => exact stepFormulaCtx (.impRight A₁ .hole) ih rfl
    | @fusionLeft A₁ A₂ _ k _ ih =>
      have h' := stepFormulaCtx (.fusionLeft .hole A₂) ih rfl
      have hEqDepth : k + (FormulaCtx.fusionLeft .hole A₂).holeDepth = k - 1 := by
        rw [FormulaCtx.holeDepth_fusionLeft, FormulaCtx.holeDepth_hole]
        omega
      rwa [hEqDepth] at h'
    | @fusionRight A₁ A₂ _ _ _ ih => simpa using stepFormulaCtx (.fusionRight A₁ .hole) ih rfl
  · rintro (⟨B, rfl, rfl⟩ | ⟨B, F, A, rfl, rfl, rfl⟩)
    · exact B.occursAtDepth_fill Y
    · exact B.occursAtDepth_fill_formulaCtx F A

private lemma occursAtDepth_atomic_iff_exists_formulaCtx {Y : Bunch} {A : Formula} {n : ℤ} :
    OccursAtDepth Y n (.atomic A) ↔
      ∃ (F : FormulaCtx) (D : Formula), Y = .atomic D ∧ F.fill D = A ∧ F.holeDepth = n := by
  rw [occursAtDepth_iff_ctx]
  refine ⟨?_, fun ⟨F, D, hY, hF, hn⟩ => Or.inr ⟨.hole, F, D, hY, by simp [hF], by simp [hn]⟩⟩
  rintro (⟨B, hfill, rfl⟩ | ⟨B, F, D, rfl, hfill, rfl⟩)
  · cases B with
    | hole => exact ⟨.hole, A, hfill, rfl, rfl⟩
    | commaLeft _ _ | commaRight _ _ | semiLeft _ _ | semiRight _ _ => nomatch hfill
  · cases B with
    | hole => exact ⟨F, D, rfl, Bunch.atomic.inj hfill, by simp⟩
    | commaLeft _ _ | commaRight _ _ | semiLeft _ _ | semiRight _ _ => nomatch hfill

theorem occursAtDepth_comma_iff {Y X₁ X₂ : Bunch} {n : ℤ} :
    OccursAtDepth Y n (.comma X₁ X₂) ↔
      (Y = .comma X₁ X₂ ∧ n = 0) ∨ OccursAtDepth Y n X₁ ∨ OccursAtDepth Y n X₂ := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases occursAtDepth_iff_ctx.1 h with ⟨B, hf, rfl⟩ | ⟨B, F, D, rfl, hf, rfl⟩
    · cases B with
      | hole => exact Or.inl ⟨hf, rfl⟩
      | commaLeft C _ =>
        exact Or.inr (Or.inl (occursAtDepth_iff_ctx.2 (Or.inl ⟨C, (Bunch.comma.inj hf).1, rfl⟩)))
      | commaRight _ C =>
        exact Or.inr (Or.inr (occursAtDepth_iff_ctx.2 (Or.inl ⟨C, (Bunch.comma.inj hf).2, rfl⟩)))
      | semiLeft _ _ | semiRight _ _ => nomatch hf
    · cases B with
      | hole | semiLeft _ _ | semiRight _ _ => nomatch hf
      | commaLeft C _ => exact Or.inr (Or.inl (occursAtDepth_iff_ctx.2
          (Or.inr ⟨C, F, D, rfl, (Bunch.comma.inj hf).1, rfl⟩)))
      | commaRight _ C => exact Or.inr (Or.inr (occursAtDepth_iff_ctx.2
          (Or.inr ⟨C, F, D, rfl, (Bunch.comma.inj hf).2, rfl⟩)))
  · rintro (⟨rfl, rfl⟩ | h₁ | h₂)
    · exact .root _
    · simpa using h₁.trans (OccursAtDepth.commaLeft (.root _))
    · simpa using h₂.trans (OccursAtDepth.commaRight (.root _))

theorem occursAtDepth_semi_iff {Y X₁ X₂ : Bunch} {n : ℤ} :
    OccursAtDepth Y n (.semi X₁ X₂) ↔
      (Y = .semi X₁ X₂ ∧ n = 0) ∨ OccursAtDepth Y (n + 1) X₁ ∨ OccursAtDepth Y n X₂ := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases occursAtDepth_iff_ctx.1 h with ⟨B, hf, rfl⟩ | ⟨B, F, D, rfl, hf, rfl⟩
    · cases B with
      | hole => exact Or.inl ⟨hf, rfl⟩
      | semiLeft C _ => exact Or.inr (Or.inl (occursAtDepth_iff_ctx.2
          (Or.inl ⟨C, (Bunch.semi.inj hf).1, by simp⟩)))
      | semiRight _ C =>
        exact Or.inr (Or.inr (occursAtDepth_iff_ctx.2 (Or.inl ⟨C, (Bunch.semi.inj hf).2, rfl⟩)))
      | commaLeft _ _ | commaRight _ _ => nomatch hf
    · cases B with
      | hole | commaLeft _ _ | commaRight _ _ => nomatch hf
      | semiLeft C _ =>
        refine Or.inr (Or.inl (occursAtDepth_iff_ctx.2
          (Or.inr ⟨C, F, D, rfl, (Bunch.semi.inj hf).1, ?_⟩)))
        rw [BunchCtx.holeDepth_semiLeft]
        omega
      | semiRight _ C => exact Or.inr (Or.inr (occursAtDepth_iff_ctx.2
          (Or.inr ⟨C, F, D, rfl, (Bunch.semi.inj hf).2, rfl⟩)))
  · rintro (⟨rfl, rfl⟩ | h₁ | h₂)
    · exact .root _
    · have h := h₁.trans (OccursAtDepth.semiLeft (.root (.semi X₁ X₂)))
      rwa [show (0 : ℤ) - 1 + (n + 1) = n by omega] at h
    · simpa using h₂.trans (OccursAtDepth.semiRight (.root _))

private lemma occursAtDepth_atomic_step_iff (Y : Bunch) (n : ℤ) (A : Formula) :
    OccursAtDepth Y n (.atomic A) ↔ (Y = .atomic A ∧ n = 0) ∨
      match A with
      | .atom _ => False | .neg A₁ => OccursAtDepth Y n (.atomic A₁)
      | .conj A₁ A₂ | .disj A₁ A₂ => OccursAtDepth Y n (.atomic A₁) ∨ OccursAtDepth Y n (.atomic A₂)
      | .imp A₁ A₂ => OccursAtDepth Y (n - 1) (.atomic A₁) ∨ OccursAtDepth Y (n - 1) (.atomic A₂)
      | .fusion A₁ A₂ =>
          OccursAtDepth Y (n + 1) (.atomic A₁) ∨ OccursAtDepth Y n (.atomic A₂) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases occursAtDepth_atomic_iff_exists_formulaCtx.1 h with ⟨F, D, rfl, rfl, rfl⟩
    cases F with
    | hole => exact Or.inl ⟨rfl, rfl⟩
    | neg C => exact Or.inr (occursAtDepth_atomic_iff_exists_formulaCtx.2 ⟨C, D, rfl, rfl, rfl⟩)
    | conjLeft C _ | disjLeft C _ =>
      exact Or.inr (Or.inl (occursAtDepth_atomic_iff_exists_formulaCtx.2 ⟨C, D, rfl, rfl, rfl⟩))
    | conjRight _ C | disjRight _ C | fusionRight _ C =>
      exact Or.inr (Or.inr (occursAtDepth_atomic_iff_exists_formulaCtx.2 ⟨C, D, rfl, rfl, rfl⟩))
    | impLeft C _ | fusionLeft C _ =>
      exact Or.inr (Or.inl (occursAtDepth_atomic_iff_exists_formulaCtx.2 ⟨C, D, rfl, rfl, by simp⟩))
    | impRight _ C =>
      exact Or.inr (Or.inr (occursAtDepth_atomic_iff_exists_formulaCtx.2 ⟨C, D, rfl, rfl, by simp⟩))
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .root (.atomic A)
    · cases A with
      | atom _ => exact False.elim h
      | neg A₁ => simpa using h.trans (OccursAtDepth.neg (.root _))
      | conj A₁ A₂ =>
        exact h.elim (fun h₁ => by simpa using h₁.trans (OccursAtDepth.conjLeft (.root _)))
          (fun h₂ => by simpa using h₂.trans (OccursAtDepth.conjRight (.root _)))
      | disj A₁ A₂ =>
        exact h.elim (fun h₁ => by simpa using h₁.trans (OccursAtDepth.disjLeft (.root _)))
          (fun h₂ => by simpa using h₂.trans (OccursAtDepth.disjRight (.root _)))
      | imp A₁ A₂ =>
        rcases h with h₁ | h₂
        · have h' := h₁.trans (OccursAtDepth.impLeft (.root (.atomic (.imp A₁ A₂))))
          rwa [show (0 : ℤ) + 1 + (n - 1) = n by omega] at h'
        · have h' := h₂.trans (OccursAtDepth.impRight (.root (.atomic (.imp A₁ A₂))))
          rwa [show (0 : ℤ) + 1 + (n - 1) = n by omega] at h'
      | fusion A₁ A₂ =>
        rcases h with h₁ | h₂
        · have h' := h₁.trans (OccursAtDepth.fusionLeft (.root (.atomic (.fusion A₁ A₂))))
          rwa [show (0 : ℤ) - 1 + (n + 1) = n by omega] at h'
        · simpa using h₂.trans (OccursAtDepth.fusionRight (.root _))

private lemma memNode_formulaDepthParsingTreeAt_iff (Y : Bunch) (m : ℤ) :
    ∀ (A : Formula) (k : ℤ),
      (A.depthParsingTreeAt k).MemNode Y m ↔ OccursAtDepth Y (m - k) (.atomic A)
  | .atom p, k => by
    rw [Formula.depthParsingTreeAt, DepthTree.memNode_node_iff,
      occursAtDepth_atomic_step_iff Y (m - k) (.atom p)]
    simp [sub_eq_zero]
  | .neg A, k => by
    rw [Formula.depthParsingTreeAt, DepthTree.memNode_node_iff,
      occursAtDepth_atomic_step_iff Y (m - k) (.neg A)]
    simp [memNode_formulaDepthParsingTreeAt_iff Y m A k, sub_eq_zero]
  | .conj A B, k => by
    rw [Formula.depthParsingTreeAt, DepthTree.memNode_node_iff,
      occursAtDepth_atomic_step_iff Y (m - k) (.conj A B)]
    simp [memNode_formulaDepthParsingTreeAt_iff Y m A k,
      memNode_formulaDepthParsingTreeAt_iff Y m B k, sub_eq_zero]
  | .disj A B, k => by
    rw [Formula.depthParsingTreeAt, DepthTree.memNode_node_iff,
      occursAtDepth_atomic_step_iff Y (m - k) (.disj A B)]
    simp [memNode_formulaDepthParsingTreeAt_iff Y m A k,
      memNode_formulaDepthParsingTreeAt_iff Y m B k, sub_eq_zero]
  | .imp A B, k => by
    rw [Formula.depthParsingTreeAt, DepthTree.memNode_node_iff,
      occursAtDepth_atomic_step_iff Y (m - k) (.imp A B)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      memNode_formulaDepthParsingTreeAt_iff Y m A (k + 1),
      memNode_formulaDepthParsingTreeAt_iff Y m B (k + 1),
      show m - (k + 1) = m - k - 1 by omega, sub_eq_zero]
  | .fusion A B, k => by
    rw [Formula.depthParsingTreeAt, DepthTree.memNode_node_iff,
      occursAtDepth_atomic_step_iff Y (m - k) (.fusion A B)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      memNode_formulaDepthParsingTreeAt_iff Y m A (k - 1),
      memNode_formulaDepthParsingTreeAt_iff Y m B k,
      show m - (k - 1) = m - k + 1 by omega, sub_eq_zero]

private lemma memNode_bunchDepthParsingTreeAt_iff (Y : Bunch) (m : ℤ) :
    ∀ (X : Bunch) (k : ℤ), (X.depthParsingTreeAt k).MemNode Y m ↔ OccursAtDepth Y (m - k) X
  | .atomic A, k => memNode_formulaDepthParsingTreeAt_iff Y m A k
  | .comma X₁ X₂, k => by
    simp [Bunch.depthParsingTreeAt, occursAtDepth_comma_iff,
      memNode_bunchDepthParsingTreeAt_iff Y m X₁ k,
      memNode_bunchDepthParsingTreeAt_iff Y m X₂ k, sub_eq_zero]
  | .semi X₁ X₂, k => by
    rw [Bunch.depthParsingTreeAt, DepthTree.memNode_node_iff, occursAtDepth_semi_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      memNode_bunchDepthParsingTreeAt_iff Y m X₁ (k - 1),
      memNode_bunchDepthParsingTreeAt_iff Y m X₂ k,
      show m - (k - 1) = m - k + 1 by omega, sub_eq_zero]

/-- Node membership in `depthParsingTree X` coincides with `OccursAtDepth`. -/
@[simp, grind =] theorem memNode_depthParsingTree_iff (Y X : Bunch) (n : ℤ) :
    (depthParsingTree X).MemNode Y n ↔ OccursAtDepth Y n X := by
  simpa [depthParsingTree] using memNode_bunchDepthParsingTreeAt_iff Y n X 0

/-- The canonical `depthParsingTree X` is a valid depth-annotated parsing tree for `X`. -/
theorem isDepthParsingTree_depthParsingTree (X : Bunch) :
    IsDepthParsingTree X (depthParsingTree X) := by
  refine ⟨rootExpr_depthParsingTree X, rootDepth_depthParsingTree X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X₁ X₂ n h
    simp only [memNode_depthParsingTree_iff] at h ⊢
    exact ⟨h.semiLeft, h.semiRight⟩
  · intro X₁ X₂ n h
    simp only [memNode_depthParsingTree_iff] at h ⊢
    exact ⟨h.commaLeft, h.commaRight⟩
  · intro A B n h
    simp only [memNode_depthParsingTree_iff] at h ⊢
    exact ⟨h.conjLeft, h.conjRight⟩
  · intro A n h
    simp only [memNode_depthParsingTree_iff] at h ⊢
    exact h.neg
  · intro A B n h
    simp only [memNode_depthParsingTree_iff] at h ⊢
    exact ⟨h.disjLeft, h.disjRight⟩
  · intro A B n h
    simp only [memNode_depthParsingTree_iff] at h ⊢
    exact ⟨h.impLeft, h.impRight⟩
  · intro A B n h
    simp only [memNode_depthParsingTree_iff] at h ⊢
    exact ⟨h.fusionLeft, h.fusionRight⟩

/-- `OccursAtDepth Y n X` holds if and only if `(Y, n)` occurs in every depth-annotated parsing
tree for `X`. -/
theorem occursAtDepth_iff_forall_depthParsingTree {Y X : Bunch} {n : ℤ} :
    OccursAtDepth Y n X ↔ ∀ T : DepthTree, IsDepthParsingTree X T → T.MemNode Y n := by
  refine ⟨fun h T hTree => ?_, fun h => (memNode_depthParsingTree_iff Y X n).1
      (h (depthParsingTree X) (isDepthParsingTree_depthParsingTree X))⟩
  rcases hTree with ⟨hE, hD, hSemi, hComma, hConj, hNeg, hDisj, hImp, hFus⟩
  induction h with
  | root =>
      cases T with
      | node _ _ cs =>
          cases hE
          cases hD
          exact .here cs
  | semiLeft _ ih => exact (hSemi _ _ _ (ih hE)).1
  | semiRight _ ih => exact (hSemi _ _ _ (ih hE)).2
  | commaLeft _ ih => exact (hComma _ _ _ (ih hE)).1
  | commaRight _ ih => exact (hComma _ _ _ (ih hE)).2
  | conjLeft _ ih => exact (hConj _ _ _ (ih hE)).1
  | conjRight _ ih => exact (hConj _ _ _ (ih hE)).2
  | neg _ ih => exact hNeg _ _ (ih hE)
  | disjLeft _ ih => exact (hDisj _ _ _ (ih hE)).1
  | disjRight _ ih => exact (hDisj _ _ _ (ih hE)).2
  | impLeft _ ih => exact (hImp _ _ _ (ih hE)).1
  | impRight _ ih => exact (hImp _ _ _ (ih hE)).2
  | fusionLeft _ ih => exact (hFus _ _ _ (ih hE)).1
  | fusionRight _ ih => exact (hFus _ _ _ (ih hE)).2

/-! ### Formula-Level `OccursAtDepth`, Subformulas, and Benchmark Checks -/

/-- Formula-level occurrence-at-depth wrapper on `Formula` ($\mathcal{L}$). -/
def Formula.OccursAtDepth (B : Formula) (n : ℤ) (A : Formula) : Prop :=
  Papers.arxiv_2409_10418.OccursAtDepth (.atomic B) n (.atomic A)
theorem Formula.occursAtDepth_def (B : Formula) (n : ℤ) (A : Formula) :
    B.OccursAtDepth n A ↔
      Papers.arxiv_2409_10418.OccursAtDepth (.atomic B) n (.atomic A) := Iff.rfl
@[simp, grind =] theorem Formula.occursAtDepth_iff (B : Formula) (n : ℤ) (A : Formula) :
    B.OccursAtDepth n A ↔
      Papers.arxiv_2409_10418.OccursAtDepth (.atomic B) n (.atomic A) := Iff.rfl

/-- Equivalence of `Formula.OccursAtDepth` with one-hole `FormulaCtx` decomposition. -/
theorem Formula.occursAtDepth_iff_ctx {B A : Formula} {n : ℤ} :
    B.OccursAtDepth n A ↔ ∃ F : FormulaCtx, F.fill B = A ∧ F.holeDepth = n := by
  rw [Formula.occursAtDepth_iff, occursAtDepth_atomic_iff_exists_formulaCtx]
  refine ⟨fun ⟨F, D, hEq, hF, hn⟩ => ?_, fun ⟨F, hF, hn⟩ => ⟨F, B, rfl, hF, hn⟩⟩
  cases hEq
  exact ⟨F, hF, hn⟩

/-- Subformula relation on `Formula` ($\mathcal{L}$): `B` is a subformula of `A` if `B` occurs at
some integer depth `n` in `A`. -/
def Formula.IsSubformula (B A : Formula) : Prop := ∃ n : ℤ, B.OccursAtDepth n A

theorem Formula.isSubformula_def (B A : Formula) :
    B.IsSubformula A ↔ ∃ n : ℤ, B.OccursAtDepth n A := Iff.rfl

@[simp, grind =] theorem Formula.isSubformula_iff_isSubexpr (B A : Formula) :
    B.IsSubformula A ↔ IsSubexpr (.atomic B) (.atomic A) := Iff.rfl

/-- Formula-level occurrence-at-depth wrapper on `FormulaMinus` ($\mathcal{L}^-$). -/
def FormulaMinus.OccursAtDepth (B : FormulaMinus) (n : ℤ) (A : FormulaMinus) : Prop :=
  B.toFormula.OccursAtDepth n A.toFormula
theorem FormulaMinus.occursAtDepth_def (B : FormulaMinus) (n : ℤ) (A : FormulaMinus) :
    B.OccursAtDepth n A ↔ B.toFormula.OccursAtDepth n A.toFormula := Iff.rfl
@[simp, grind =] theorem FormulaMinus.occursAtDepth_iff (B : FormulaMinus) (n : ℤ)
    (A : FormulaMinus) :
    B.OccursAtDepth n A ↔
      Papers.arxiv_2409_10418.OccursAtDepth
        (Bunch.atomic B.toFormula) n (Bunch.atomic A.toFormula) := Iff.rfl

/-- Equivalence of `FormulaMinus.OccursAtDepth` with `Formula.OccursAtDepth` along `toFormula`. -/
theorem FormulaMinus.occursAtDepth_iff_formula (B : FormulaMinus) (n : ℤ) (A : FormulaMinus) :
    B.OccursAtDepth n A ↔ B.toFormula.OccursAtDepth n A.toFormula := Iff.rfl

/-- Subformula relation on `FormulaMinus` ($\mathcal{L}^-$). -/
def FormulaMinus.IsSubformula (B A : FormulaMinus) : Prop := ∃ n : ℤ, B.OccursAtDepth n A

theorem FormulaMinus.isSubformula_def (B A : FormulaMinus) :
    B.IsSubformula A ↔ ∃ n : ℤ, B.OccursAtDepth n A := Iff.rfl

@[simp, grind =] theorem FormulaMinus.isSubformula_iff_toFormula (B A : FormulaMinus) :
    B.IsSubformula A ↔ B.toFormula.IsSubformula A.toFormula := Iff.rfl

/-- In the bunch `p ; q`, the left atom `p` occurs at depth `-1`. -/
theorem occursAtDepth_semi_left_atom (p q : Atom) :
    OccursAtDepth (.atomic (.atom p)) (-1) (.semi (.atomic (.atom p)) (.atomic (.atom q))) :=
  OccursAtDepth.semiLeft (.root _)
/-- In the bunch `p ; q`, the right atom `q` occurs at depth `0`. -/
theorem occursAtDepth_semi_right_atom (p q : Atom) :
    OccursAtDepth (.atomic (.atom q)) 0 (.semi (.atomic (.atom p)) (.atomic (.atom q))) :=
  OccursAtDepth.semiRight (.root _)

/-! ### Variable Occurrence, Variable Sharing, and Depth-Sharing -/

/-- Variable occurrence in a bunch: `p` occurs in `X` if `p` is a subexpression of `X`. -/
def Bunch.OccursVar (p : Atom) (X : Bunch) : Prop := IsSubexpr (.atomic (.atom p)) X
theorem Bunch.occursVar_def (p : Atom) (X : Bunch) :
    X.OccursVar p ↔ IsSubexpr (.atomic (.atom p)) X := Iff.rfl

/-- Variable occurrence in a formula $A \in \mathcal{L}$. -/
def Formula.OccursVar (p : Atom) : Formula → Prop
  | .atom q => p = q | .neg A => A.OccursVar p
  | .conj A B | .disj A B | .imp A B | .fusion A B => A.OccursVar p ∨ B.OccursVar p

namespace Formula
section
variable (p q : Atom) (A B : Formula)
@[simp, grind =] theorem occursVar_atom : (atom q).OccursVar p ↔ p = q := Iff.rfl
@[simp, grind =] theorem occursVar_neg : (neg A).OccursVar p ↔ A.OccursVar p := Iff.rfl
@[simp, grind =] theorem occursVar_conj :
    (conj A B).OccursVar p ↔ A.OccursVar p ∨ B.OccursVar p := Iff.rfl
@[simp, grind =] theorem occursVar_disj :
    (disj A B).OccursVar p ↔ A.OccursVar p ∨ B.OccursVar p := Iff.rfl
@[simp, grind =] theorem occursVar_imp :
    (imp A B).OccursVar p ↔ A.OccursVar p ∨ B.OccursVar p := Iff.rfl
@[simp, grind =] theorem occursVar_fusion :
    (fusion A B).OccursVar p ↔ A.OccursVar p ∨ B.OccursVar p := Iff.rfl
end
end Formula

/-- Variable occurrence in a fusion-free formula $A \in \mathcal{L}^-$. -/
def FormulaMinus.OccursVar (p : Atom) : FormulaMinus → Prop
  | .atom q => p = q | .neg A => A.OccursVar p
  | .conj A B | .disj A B | .imp A B => A.OccursVar p ∨ B.OccursVar p

namespace FormulaMinus
section
variable (p q : Atom) (A B : FormulaMinus)
@[simp, grind =] theorem occursVar_atom : (atom q).OccursVar p ↔ p = q := Iff.rfl
@[simp, grind =] theorem occursVar_neg : (neg A).OccursVar p ↔ A.OccursVar p := Iff.rfl
@[simp, grind =] theorem occursVar_conj :
    (conj A B).OccursVar p ↔ A.OccursVar p ∨ B.OccursVar p := Iff.rfl
@[simp, grind =] theorem occursVar_disj :
    (disj A B).OccursVar p ↔ A.OccursVar p ∨ B.OccursVar p := Iff.rfl
@[simp, grind =] theorem occursVar_imp :
    (imp A B).OccursVar p ↔ A.OccursVar p ∨ B.OccursVar p := Iff.rfl
end

@[simp, grind =] theorem occursVar_toFormula (p : Atom) (A : FormulaMinus) :
    A.toFormula.OccursVar p ↔ A.OccursVar p := by induction A <;> simp [*]
end FormulaMinus

@[simp, grind =] theorem Bunch.occursVar_atomic (p : Atom) (A : Formula) :
    (Bunch.atomic A).OccursVar p ↔ A.OccursVar p := by
  simp only [Bunch.OccursVar, IsSubexpr]
  induction A with
  | atom q =>
    simp_rw [occursAtDepth_atomic_step_iff (.atomic (.atom p)) _ (.atom q)]
    simp only [or_false, Bunch.atomic.injEq, Formula.atom.injEq, Formula.occursVar_atom]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, rfl⟩⟩
  | neg A ih =>
    simp_rw [occursAtDepth_atomic_step_iff (.atomic (.atom p)) _ (.neg A)]
    simp [← ih]
  | conj A B ihA ihB =>
    simp_rw [occursAtDepth_atomic_step_iff (.atomic (.atom p)) _ (.conj A B)]
    simp [exists_or, ← ihA, ← ihB]
  | disj A B ihA ihB =>
    simp_rw [occursAtDepth_atomic_step_iff (.atomic (.atom p)) _ (.disj A B)]
    simp [exists_or, ← ihA, ← ihB]
  | imp A B ihA ihB =>
    rw [Formula.occursVar_imp, ← ihA, ← ihB]
    simp_rw [occursAtDepth_atomic_step_iff (.atomic (.atom p)) _ (.imp A B)]
    simp only [Bunch.atomic.injEq, reduceCtorEq, false_and, false_or, exists_or]
    exact ⟨fun h => h.imp (fun ⟨n, hn⟩ => ⟨n - 1, hn⟩) (fun ⟨n, hn⟩ => ⟨n - 1, hn⟩),
      fun h => h.imp (fun ⟨n, hn⟩ => ⟨n + 1, by simpa using hn⟩)
        (fun ⟨n, hn⟩ => ⟨n + 1, by simpa using hn⟩)⟩
  | fusion A B ihA ihB =>
    rw [Formula.occursVar_fusion, ← ihA, ← ihB]
    simp_rw [occursAtDepth_atomic_step_iff (.atomic (.atom p)) _ (.fusion A B)]
    simp only [Bunch.atomic.injEq, reduceCtorEq, false_and, false_or, exists_or]
    exact ⟨fun h => h.imp (fun ⟨n, hn⟩ => ⟨n + 1, hn⟩) id,
      fun h => h.imp (fun ⟨n, hn⟩ => ⟨n - 1, by simpa using hn⟩) id⟩

@[simp, grind =] theorem Bunch.occursVar_comma (p : Atom) (X Y : Bunch) :
    (Bunch.comma X Y).OccursVar p ↔ X.OccursVar p ∨ Y.OccursVar p := by
  simp [Bunch.OccursVar, IsSubexpr, occursAtDepth_comma_iff, exists_or]

@[simp, grind =] theorem Bunch.occursVar_semi (p : Atom) (X Y : Bunch) :
    (Bunch.semi X Y).OccursVar p ↔ X.OccursVar p ∨ Y.OccursVar p := by
  simp only [Bunch.OccursVar, IsSubexpr, occursAtDepth_semi_iff, reduceCtorEq, false_and,
    false_or, exists_or]
  exact ⟨fun h => h.imp (fun ⟨n, hn⟩ => ⟨n + 1, hn⟩) id,
    fun h => h.imp (fun ⟨n, hn⟩ => ⟨n - 1, by simpa using hn⟩) id⟩

/-- Two bunches share a propositional variable if some atom `p` occurs in both. -/
def Bunch.SharesVar (X Y : Bunch) : Prop := ∃ p : Atom, X.OccursVar p ∧ Y.OccursVar p
theorem Bunch.sharesVar_def (X Y : Bunch) :
    X.SharesVar Y ↔ ∃ p : Atom, X.OccursVar p ∧ Y.OccursVar p := Iff.rfl

/-- Two bunches depth-share a variable if some atom `p` occurs at the same depth `n` in both. -/
def Bunch.DepthSharesVar (X Y : Bunch) : Prop :=
  ∃ (p : Atom) (n : ℤ),
    OccursAtDepth (.atomic (.atom p)) n X ∧ OccursAtDepth (.atomic (.atom p)) n Y
theorem Bunch.depthSharesVar_def (X Y : Bunch) :
    X.DepthSharesVar Y ↔ ∃ (p : Atom) (n : ℤ),
      OccursAtDepth (.atomic (.atom p)) n X ∧ OccursAtDepth (.atomic (.atom p)) n Y := Iff.rfl

/-- Every depth-shared variable between two bunches is in particular a shared variable. -/
theorem Bunch.DepthSharesVar.sharesVar {X Y : Bunch} (h : X.DepthSharesVar Y) :
    X.SharesVar Y := by
  rcases h with ⟨p, n, hX, hY⟩
  exact ⟨p, ⟨n, hX⟩, ⟨n, hY⟩⟩

/-- Two fusion-free formulas in $\mathcal{L}^-$ share a variable if some atom `p` occurs in both. -/
def FormulaMinus.SharesVar (A B : FormulaMinus) : Prop := ∃ p : Atom, A.OccursVar p ∧ B.OccursVar p
theorem FormulaMinus.sharesVar_def (A B : FormulaMinus) :
    A.SharesVar B ↔ ∃ p : Atom, A.OccursVar p ∧ B.OccursVar p := Iff.rfl

/-- Two fusion-free formulas depth-share a variable if some atom `p` occurs at the same depth. -/
def FormulaMinus.DepthSharesVar (A B : FormulaMinus) : Prop :=
  ∃ (p : Atom) (n : ℤ),
    FormulaMinus.OccursAtDepth (.atom p) n A ∧ FormulaMinus.OccursAtDepth (.atom p) n B
theorem FormulaMinus.depthSharesVar_def (A B : FormulaMinus) :
    A.DepthSharesVar B ↔ ∃ (p : Atom) (n : ℤ),
      FormulaMinus.OccursAtDepth (.atom p) n A ∧ FormulaMinus.OccursAtDepth (.atom p) n B :=
  Iff.rfl

@[simp, grind =] theorem Bunch.sharesVar_atomic_toFormula_iff (A B : FormulaMinus) :
    Bunch.SharesVar (.atomic A.toFormula) (.atomic B.toFormula) ↔ A.SharesVar B := by
  simp [Bunch.SharesVar, FormulaMinus.SharesVar]
@[simp, grind =] theorem Bunch.depthSharesVar_atomic_toFormula_iff (A B : FormulaMinus) :
    Bunch.DepthSharesVar (.atomic A.toFormula) (.atomic B.toFormula) ↔ A.DepthSharesVar B := by
  simp [Bunch.DepthSharesVar, FormulaMinus.DepthSharesVar]

/-- Every depth-shared variable between two fusion-free formulas is a shared variable. -/
theorem FormulaMinus.DepthSharesVar.sharesVar {A B : FormulaMinus}
    (h : A.DepthSharesVar B) : A.SharesVar B :=
  (Bunch.sharesVar_atomic_toFormula_iff A B).1
    (((Bunch.depthSharesVar_atomic_toFormula_iff A B).2 h).sharesVar)

/-! ### Concrete Non-Vacuity Witnesses for Occurrence, Subexpression, and Sharing Predicates -/

/-- Concrete witness that `p` is a subexpression of `p ; q`. -/
theorem isSubexpr_semi_left_atom (p q : Atom) :
    IsSubexpr (.atomic (.atom p)) (.semi (.atomic (.atom p)) (.atomic (.atom q))) :=
  ⟨-1, occursAtDepth_semi_left_atom p q⟩

/-- Concrete witness that `p` occurs at depth `1` in `p → q` on `Formula` and `FormulaMinus`. -/
theorem occursAtDepth_formula_imp_left_atom (p q : Atom) :
    Formula.OccursAtDepth (.atom p) 1 (.imp (.atom p) (.atom q)) :=
  OccursAtDepth.impLeft (.root _)

/-- Concrete witness that `p` is a subformula of `p → q` on `Formula`. -/
theorem isSubformula_imp_left_atom (p q : Atom) :
    Formula.IsSubformula (.atom p) (.imp (.atom p) (.atom q)) :=
  ⟨1, occursAtDepth_formula_imp_left_atom p q⟩

/-- Concrete witness that `p` occurs at depth `1` in `p → q` on `FormulaMinus`. -/
theorem occursAtDepth_formulaMinus_imp_left_atom (p q : Atom) :
    FormulaMinus.OccursAtDepth (.atom p) 1 (.imp (.atom p) (.atom q)) :=
  occursAtDepth_formula_imp_left_atom p q

/-- Concrete witness that `p` is a subformula of `p → q` on `FormulaMinus`. -/
theorem isSubformula_formulaMinus_imp_left_atom (p q : Atom) :
    FormulaMinus.IsSubformula (.atom p) (.imp (.atom p) (.atom q)) :=
  ⟨1, occursAtDepth_formulaMinus_imp_left_atom p q⟩

/-- Concrete witness that `p ; q` and `p , r` share `p` while failing to depth-share when `p, q, r`
are distinct (`p` has depth `-1` in `p ; q` and depth `0` in `p , r`). -/
theorem sharesVar_and_not_depthSharesVar_semi_comma :
    let X : Bunch := .semi (.atomic (.atom 1)) (.atomic (.atom 2))
    let Y : Bunch := .comma (.atomic (.atom 1)) (.atomic (.atom 3))
    X.SharesVar Y ∧ ¬ X.DepthSharesVar Y ∧ X.DepthSharesVar X := by
  refine ⟨⟨1, by simp, by simp⟩, ?_, ⟨1, -1, occursAtDepth_semi_left_atom 1 2,
    occursAtDepth_semi_left_atom 1 2⟩⟩
  rintro ⟨p, n, hX, hY⟩
  rw [occursAtDepth_semi_iff] at hX
  rw [occursAtDepth_comma_iff] at hY
  rcases hX with ⟨hEq, _⟩ | hX1 | hX2
  · nomatch hEq
  · rw [occursAtDepth_atomic_step_iff] at hX1
    rcases hX1 with ⟨hP1, hn1⟩ | hFalse
    · have hp : p = 1 := Formula.atom.inj (Bunch.atomic.inj hP1)
      subst hp
      rcases hY with ⟨hEq, _⟩ | hY1 | hY2
      · nomatch hEq
      · rw [occursAtDepth_atomic_step_iff] at hY1
        rcases hY1 with ⟨_, hn0⟩ | hF
        · omega
        · exact hF
      · rw [occursAtDepth_atomic_step_iff] at hY2
        rcases hY2 with ⟨h13, _⟩ | hF
        · exact absurd (congrArg PNat.val (Formula.atom.inj (Bunch.atomic.inj h13))) (by decide)
        · exact hF
    · exact hFalse
  · rw [occursAtDepth_atomic_step_iff] at hX2
    rcases hX2 with ⟨hP2, _⟩ | hFalse
    · have hp : p = 2 := Formula.atom.inj (Bunch.atomic.inj hP2)
      subst hp
      rcases hY with ⟨hEq, _⟩ | hY1 | hY2
      · nomatch hEq
      · rw [occursAtDepth_atomic_step_iff] at hY1
        rcases hY1 with ⟨h21, _⟩ | hF
        · exact absurd (congrArg PNat.val (Formula.atom.inj (Bunch.atomic.inj h21))) (by decide)
        · exact hF
      · rw [occursAtDepth_atomic_step_iff] at hY2
        rcases hY2 with ⟨h23, _⟩ | hF
        · exact absurd (congrArg PNat.val (Formula.atom.inj (Bunch.atomic.inj h23))) (by decide)
        · exact hF
    · exact hFalse

/-- Concrete witness for `FormulaMinus.DepthSharesVar` and `FormulaMinus.SharesVar`, plus
separation showing `p₁` and `p₁ → p₂` share `p₁` without depth-sharing. -/
theorem sharesVar_and_depthSharesVar_formulaMinus_witness :
    FormulaMinus.DepthSharesVar (.imp (.atom 1) (.atom 2)) (.imp (.atom 1) (.atom 3)) ∧
      FormulaMinus.SharesVar (.atom 1) (.imp (.atom 1) (.atom 2)) ∧
      ¬ FormulaMinus.DepthSharesVar (.atom 1) (.imp (.atom 1) (.atom 2)) := by
  refine ⟨⟨1, 1, occursAtDepth_formulaMinus_imp_left_atom 1 2,
    occursAtDepth_formulaMinus_imp_left_atom 1 3⟩, ⟨1, rfl, Or.inl rfl⟩, ?_⟩
  rintro ⟨p, n, h1, h2⟩
  rw [FormulaMinus.occursAtDepth_iff, occursAtDepth_atomic_step_iff] at h1 h2
  rcases h1 with ⟨hp1, rfl⟩ | hF
  · have hp : p = 1 := Formula.atom.inj (Bunch.atomic.inj hp1)
    subst hp
    rcases h2 with ⟨hEq, _⟩ | hImp
    · nomatch hEq
    · rcases hImp with hL | hR
      · rw [occursAtDepth_atomic_step_iff] at hL
        rcases hL with ⟨_, hn⟩ | hF2
        · omega
        · exact hF2
      · rw [occursAtDepth_atomic_step_iff] at hR
        rcases hR with ⟨h12, _⟩ | hF2
        · exact absurd (congrArg PNat.val (Formula.atom.inj (Bunch.atomic.inj h12))) (by decide)
        · exact hF2
  · exact hF

end Papers.arxiv_2409_10418
