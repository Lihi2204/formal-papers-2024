module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Standefer, Shay Allen Logan, Thomas
   Macaulay Ferguson, "Topics, Non-Uniform Substitutions, and Variable Sharing",
   arXiv:2409.08942v1, https://arxiv.org/abs/2409.08942v1, DOI:
   https://doi.org/10.1017/s1755020325100725. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08942.Defs

/-!
# Partial and Maximal Lericone Parsing Trees and Subformula Labels

Partial and maximal lericone parsing trees (`LericoneParseTree`, `LericoneTreeStep`,
`IsPartialLericoneTree`, `lpt`), maximality and termination of `lpt` (`isGreatest_lpt`,
`not_lericoneTreeStep_lpt`), subformula-occurrence lericone labels (`lrcnFrom`, `lrcn`, `lrn`),
their agreement with node lookup on `lpt` (`labelAt?_lpt`), $c$-transform identities relating
`lrcn` and `lrn` (`lrcn_eq_cTransform_lrn`, `lrcn_eq_cTransform_of_impLeft`,
`lrcn_eq_cTransform_of_impRight`), and worked parsing-tree computations under standard Lean axioms.

## Main declarations

- `LericoneParseTree`, `LericoneTreeStep`, `LericoneParseTree.Refines`, `IsPartialLericoneTree`,
  `lpt`, `isPartialLericoneTree_lpt`, `refines_lpt_of_isPartialLericoneTree`, `isGreatest_lpt`,
  `not_lericoneTreeStep_lpt`.
- `lrcnFrom`, `lrcn`, `lrn`, `lrcn_eq_cTransform_lrn`, `lrcn_eq_cTransform_of_impLeft`,
  `lrcn_eq_cTransform_of_impRight`.
- `LericoneParseTree.labelAt?`, `labelAt?_lpt`.

## Source correspondence

Formalizes Section 3 parsing trees, subformula labels, and worked
examples of Shawn Standefer, Shay Allen Logan, and Thomas Macaulay Ferguson, *Topics, Non-Uniform
Substitutions, and Variable Sharing* (`arXiv:2409.08942v1`,
`main.tex`):

- Definitions 2–3 & Examples 1–2 (`main.tex` lines 152–239): `LericoneParseTree`,
  `LericoneTreeStep`, `IsPartialLericoneTree`, `lpt`, `isPartialLericoneTree_lpt`,
  `refines_lpt_of_isPartialLericoneTree`, `isGreatest_lpt`, `lrcnFrom`, `lrcn`, `labelAt?_lpt`,
  `example1_tree1_isPartial`, `example1_tree2_isPartial`, `example1_tree3_eq_lpt`,
  `example2_lrcn_first`, `example2_lrcn_second`, `example2_lrcn_third`, `example2_lrcn_neg_imp`.
- Definition 4 & Example 3 (, `main.tex` lines 241–263): `lrn`,
  `lrcn_eq_cTransform_lrn`, `lrcn_eq_cTransform_of_impLeft`, `lrcn_eq_cTransform_of_impRight`,
  `example3a_lrcn`, `example3b_lrcn`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Partial and Maximal Lericone Parsing Trees -/

/-- Labeled parse tree over `RelevantFormula α` whose nodes carry `(fmla, seq)` pairs. -/
inductive LericoneParseTree (α : Type u) : Type u
  /-- Unexpanded leaf node. -/ | leaf (fmla : RelevantFormula α) (seq : LericoneSeq)
  /-- Expanded unary node. -/
  | unary (fmla : RelevantFormula α) (seq : LericoneSeq) (child : LericoneParseTree α)
  /-- Expanded binary node. -/
  | binary (fmla : RelevantFormula α) (seq : LericoneSeq) (left right : LericoneParseTree α)
  deriving DecidableEq

/-- One-step leaf-expansion relation on `LericoneParseTree α` implementing partial lericone
parsing tree construction. -/
inductive LericoneTreeStep {α : Type u} : LericoneParseTree α → LericoneParseTree α → Prop
  /-- Expand conjunction leaf $\underset{\overline{x}}{B \land C}$. -/
  | expandAnd (B C : RelevantFormula α) (x : LericoneSeq) :
      LericoneTreeStep (.leaf (.and B C) x) (.binary (.and B C) x (.leaf B x) (.leaf C x))
  /-- Expand disjunction leaf $\underset{\overline{x}}{B \lor C}$. -/
  | expandOr (B C : RelevantFormula α) (x : LericoneSeq) :
      LericoneTreeStep (.leaf (.or B C) x) (.binary (.or B C) x (.leaf B x) (.leaf C x))
  /-- Expand conditional leaf $\underset{\varepsilon}{B \to C}$ at $\varepsilon$. -/
  | expandImpEps (B C : RelevantFormula α) :
      LericoneTreeStep (.leaf (.imp B C) .eps) (.binary (.imp B C) .eps (.leaf B .c) (.leaf C .c))
  /-- Expand conditional leaf $\underset{\overline{x}}{B \to C}$ at $\overline{x} \neq
  \varepsilon$. -/
  | expandImpNeEps (B C : RelevantFormula α) {x : LericoneSeq} (hx : x ≠ .eps) :
      LericoneTreeStep (.leaf (.imp B C) x)
        (.binary (.imp B C) x (.leaf B (.l x)) (.leaf C (.r x)))
  /-- Expand negation leaf $\underset{\overline{x}}{\neg B}$. -/
  | expandNeg (B : RelevantFormula α) (x : LericoneSeq) :
      LericoneTreeStep (.leaf (.neg B) x) (.unary (.neg B) x (.leaf B (.n x)))
  /-- Expand a leaf inside a unary child. -/
  | congrUnary (φ : RelevantFormula α) (x : LericoneSeq) {t t' : LericoneParseTree α}
      (h : LericoneTreeStep t t') : LericoneTreeStep (.unary φ x t) (.unary φ x t')
  /-- Expand a leaf inside a left binary child. -/
  | congrLeft (φ : RelevantFormula α) (x : LericoneSeq) {l l' : LericoneParseTree α}
      (r : LericoneParseTree α) (h : LericoneTreeStep l l') :
      LericoneTreeStep (.binary φ x l r) (.binary φ x l' r)
  /-- Expand a leaf inside a right binary child. -/
  | congrRight (φ : RelevantFormula α) (x : LericoneSeq) (l : LericoneParseTree α)
      {r r' : LericoneParseTree α} (h : LericoneTreeStep r r') :
      LericoneTreeStep (.binary φ x l r) (.binary φ x l r')

namespace LericoneParseTree
section Trees
variable {α : Type u}

/-- When `α` is inhabited, `LericoneParseTree α` is inhabited by `.leaf default .eps`. -/
instance instInhabited [Inhabited α] : Inhabited (LericoneParseTree α) := ⟨.leaf default .eps⟩

/-- Total number of nodes in a `LericoneParseTree α`. -/
def nodeCount : LericoneParseTree α → ℕ
  | .leaf _ _ => 1 | .unary _ _ t => t.nodeCount + 1
  | .binary _ _ l r => l.nodeCount + r.nodeCount + 1

@[simp, grind =] theorem nodeCount_leaf (φ : RelevantFormula α) (x : LericoneSeq) :
    (leaf φ x).nodeCount = 1 := rfl
@[simp, grind =] theorem nodeCount_unary (φ : RelevantFormula α) (x : LericoneSeq)
    (t : LericoneParseTree α) : (unary φ x t).nodeCount = t.nodeCount + 1 := rfl
@[simp, grind =] theorem nodeCount_binary (φ : RelevantFormula α) (x : LericoneSeq)
    (l r : LericoneParseTree α) :
    (binary φ x l r).nodeCount = l.nodeCount + r.nodeCount + 1 := rfl

/-- Every leaf-expansion step strictly increases `nodeCount`. -/
theorem nodeCount_lt_of_step {T T' : LericoneParseTree α} (h : LericoneTreeStep T T') :
    T.nodeCount < T'.nodeCount := by induction h <;> simp <;> omega

/-- Tree-expansion partial order (`Relation.ReflTransGen LericoneTreeStep`). -/
def Refines (T₁ T₂ : LericoneParseTree α) : Prop :=
  Relation.ReflTransGen LericoneTreeStep T₁ T₂
lemma refines_def (T₁ T₂ : LericoneParseTree α) :
    T₁.Refines T₂ = Relation.ReflTransGen LericoneTreeStep T₁ T₂ := rfl
@[simp, grind =] theorem refines_iff {T₁ T₂ : LericoneParseTree α} :
    T₁.Refines T₂ ↔ Relation.ReflTransGen LericoneTreeStep T₁ T₂ := Iff.rfl
theorem Refines.refl (T : LericoneParseTree α) : T.Refines T := Relation.ReflTransGen.refl
theorem Refines.trans {T₁ T₂ T₃ : LericoneParseTree α}
    (h₁ : T₁.Refines T₂) (h₂ : T₂.Refines T₃) : T₁.Refines T₃ :=
  Relation.ReflTransGen.trans h₁ h₂
theorem Refines.single {T₁ T₂ : LericoneParseTree α} (h : LericoneTreeStep T₁ T₂) :
    T₁.Refines T₂ := Relation.ReflTransGen.single h

theorem Refines.congrUnary (φ : RelevantFormula α) (x : LericoneSeq)
    {t t' : LericoneParseTree α} (h : t.Refines t') : (unary φ x t).Refines (unary φ x t') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (.congrUnary φ x hs)

theorem Refines.congrBinary (φ : RelevantFormula α) (x : LericoneSeq)
    {l l' r r' : LericoneParseTree α} (hl : l.Refines l') (hr : r.Refines r') :
    (binary φ x l r).Refines (binary φ x l' r') := by
  have h₁ : (binary φ x l r).Refines (binary φ x l' r) := by
    induction hl with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (.congrLeft φ x r hs)
  have h₂ : (binary φ x l' r).Refines (binary φ x l' r') := by
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (.congrRight φ x l' hs)
  exact h₁.trans h₂

theorem Refines.nodeCount_le {T₁ T₂ : LericoneParseTree α} (h : T₁.Refines T₂) :
    T₁.nodeCount ≤ T₂.nodeCount := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_of_lt (lt_of_le_of_lt ih (nodeCount_lt_of_step hs))

theorem Refines.antisymm {T₁ T₂ : LericoneParseTree α}
    (h₁ : T₁.Refines T₂) (h₂ : T₂.Refines T₁) : T₁ = T₂ := by
  cases h₁ with
  | refl => rfl
  | tail hmid hs =>
    have hlt := lt_of_le_of_lt (Refines.nodeCount_le hmid) (nodeCount_lt_of_step hs)
    have hle := Refines.nodeCount_le h₂
    omega

/-- `LericoneParseTree.Refines` forms a `PartialOrder` on `LericoneParseTree α`. -/
instance instPartialOrder : PartialOrder (LericoneParseTree α) where
  le := Refines; le_refl := Refines.refl; le_trans _ _ _ := Refines.trans
  le_antisymm _ _ := Refines.antisymm

end Trees
end LericoneParseTree

section ParsingTrees
variable {α : Type u}

/-- Partial lericone parsing trees for `A`, generated from $\underset{\varepsilon}{A}$ by repeated
leaf expansions (`LericoneTreeStep`). -/
def IsPartialLericoneTree (A : RelevantFormula α) (T : LericoneParseTree α) : Prop :=
  (LericoneParseTree.leaf A .eps).Refines T
lemma isPartialLericoneTree_def (A : RelevantFormula α) (T : LericoneParseTree α) :
    IsPartialLericoneTree A T = (LericoneParseTree.leaf A .eps).Refines T := rfl
@[simp, grind =] theorem isPartialLericoneTree_iff {A : RelevantFormula α}
    {T : LericoneParseTree α} :
    IsPartialLericoneTree A T ↔ (LericoneParseTree.leaf A .eps).Refines T := Iff.rfl

/-- The single-node root tree $\underset{\varepsilon}{A}$ is a partial lericone parsing tree. -/
theorem isPartialLericoneTree_root (A : RelevantFormula α) :
    IsPartialLericoneTree A (.leaf A .eps) := .refl _

/-- Auxiliary maximal lericone parsing subtree of `φ` starting from root sequence `x`. -/
def lptAux (x : LericoneSeq) : RelevantFormula α → LericoneParseTree α
  | .var a => .leaf (.var a) x
  | .and B C => .binary (.and B C) x (lptAux x B) (lptAux x C)
  | .or B C => .binary (.or B C) x (lptAux x B) (lptAux x C)
  | .neg B => .unary (.neg B) x (lptAux (.n x) B)
  | .imp B C =>
    if x = .eps then .binary (.imp B C) .eps (lptAux .c B) (lptAux .c C)
    else .binary (.imp B C) x (lptAux (.l x) B) (lptAux (.r x) C)

@[simp, grind =] theorem lptAux_var (x : LericoneSeq) (a : α) :
    lptAux x (.var a) = .leaf (.var a) x := rfl
@[simp, grind =] theorem lptAux_and (x : LericoneSeq) (B C : RelevantFormula α) :
    lptAux x (.and B C) = .binary (.and B C) x (lptAux x B) (lptAux x C) := rfl
@[simp, grind =] theorem lptAux_or (x : LericoneSeq) (B C : RelevantFormula α) :
    lptAux x (.or B C) = .binary (.or B C) x (lptAux x B) (lptAux x C) := rfl
@[simp, grind =] theorem lptAux_neg (x : LericoneSeq) (B : RelevantFormula α) :
    lptAux x (.neg B) = .unary (.neg B) x (lptAux (.n x) B) := rfl
@[simp, grind =] theorem lptAux_imp_eps (B C : RelevantFormula α) :
    lptAux .eps (.imp B C) = .binary (.imp B C) .eps (lptAux .c B) (lptAux .c C) := rfl

theorem lptAux_imp_of_ne_eps {x : LericoneSeq} (hx : x ≠ .eps) (B C : RelevantFormula α) :
    lptAux x (.imp B C) = .binary (.imp B C) x (lptAux (.l x) B) (lptAux (.r x) C) := by
  simp [lptAux, hx]

/-- The maximal lericone parsing tree $\mathsf{lpt}(A)$ of a formula `A`. -/
def lpt (A : RelevantFormula α) : LericoneParseTree α := lptAux .eps A

lemma lpt_def (A : RelevantFormula α) : lpt A = lptAux .eps A := rfl

private lemma leaf_refines_lptAux (x : LericoneSeq) (φ : RelevantFormula α) :
    (LericoneParseTree.leaf φ x).Refines (lptAux x φ) := by
  induction φ generalizing x with
  | var _ => exact .refl _
  | and B C ihB ihC =>
    exact (LericoneParseTree.Refines.single (.expandAnd B C x)).trans
      (.congrBinary _ x (ihB x) (ihC x))
  | or B C ihB ihC =>
    exact (LericoneParseTree.Refines.single (.expandOr B C x)).trans
      (.congrBinary _ x (ihB x) (ihC x))
  | neg B ihB =>
    exact (LericoneParseTree.Refines.single (.expandNeg B x)).trans (.congrUnary _ x (ihB (.n x)))
  | imp B C ihB ihC =>
    by_cases hx : x = .eps
    · subst hx
      exact (LericoneParseTree.Refines.single (.expandImpEps B C)).trans
        (.congrBinary _ .eps (ihB .c) (ihC .c))
    · rw [lptAux_imp_of_ne_eps hx]
      exact (LericoneParseTree.Refines.single (.expandImpNeEps B C hx)).trans
        (.congrBinary _ x (ihB (.l x)) (ihC (.r x)))

/-- `lpt A` is a partial lericone parsing tree for `A`. -/
theorem isPartialLericoneTree_lpt (A : RelevantFormula α) :
    IsPartialLericoneTree A (lpt A) := leaf_refines_lptAux .eps A

private inductive IsValidSubtree : RelevantFormula α → LericoneSeq → LericoneParseTree α → Prop
  | leaf (φ : RelevantFormula α) (x : LericoneSeq) : IsValidSubtree φ x (.leaf φ x)
  | and {B C : RelevantFormula α} {x : LericoneSeq} {l r : LericoneParseTree α} :
      IsValidSubtree B x l → IsValidSubtree C x r →
      IsValidSubtree (.and B C) x (.binary (.and B C) x l r)
  | or {B C : RelevantFormula α} {x : LericoneSeq} {l r : LericoneParseTree α} :
      IsValidSubtree B x l → IsValidSubtree C x r →
      IsValidSubtree (.or B C) x (.binary (.or B C) x l r)
  | neg {B : RelevantFormula α} {x : LericoneSeq} {t : LericoneParseTree α} :
      IsValidSubtree B (.n x) t → IsValidSubtree (.neg B) x (.unary (.neg B) x t)
  | impEps {B C : RelevantFormula α} {l r : LericoneParseTree α} :
      IsValidSubtree B .c l → IsValidSubtree C .c r →
      IsValidSubtree (.imp B C) .eps (.binary (.imp B C) .eps l r)
  | impNeEps {B C : RelevantFormula α} {x : LericoneSeq} (hx : x ≠ .eps)
      {l r : LericoneParseTree α} : IsValidSubtree B (.l x) l → IsValidSubtree C (.r x) r →
      IsValidSubtree (.imp B C) x (.binary (.imp B C) x l r)

private lemma isValidSubtree_step {φ : RelevantFormula α} {x : LericoneSeq}
    {T T' : LericoneParseTree α} (hT : IsValidSubtree φ x T) (hs : LericoneTreeStep T T') :
    IsValidSubtree φ x T' := by
  induction hs generalizing φ x with
  | expandAnd B C y => cases hT; exact .and (.leaf B y) (.leaf C y)
  | expandOr B C y => cases hT; exact .or (.leaf B y) (.leaf C y)
  | expandImpEps B C => cases hT; exact .impEps (.leaf B .c) (.leaf C .c)
  | expandImpNeEps B C hy => cases hT; exact .impNeEps hy (.leaf B (.l _)) (.leaf C (.r _))
  | expandNeg B y => cases hT; exact .neg (.leaf B (.n y))
  | congrUnary _ _ _ ih => cases hT with | neg ht => exact .neg (ih ht)
  | congrLeft _ _ _ _ ih =>
    cases hT with
    | and hl hr => exact .and (ih hl) hr
    | or hl hr => exact .or (ih hl) hr
    | impEps hl hr => exact .impEps (ih hl) hr
    | impNeEps hx hl hr => exact .impNeEps hx (ih hl) hr
  | congrRight _ _ _ _ ih =>
    cases hT with
    | and hl hr => exact .and hl (ih hr)
    | or hl hr => exact .or hl (ih hr)
    | impEps hl hr => exact .impEps hl (ih hr)
    | impNeEps hx hl hr => exact .impNeEps hx hl (ih hr)

private lemma refines_lptAux_of_isValidSubtree {φ : RelevantFormula α} {x : LericoneSeq}
    {T : LericoneParseTree α} (hT : IsValidSubtree φ x T) : T.Refines (lptAux x φ) := by
  induction hT with
  | leaf φ x => exact leaf_refines_lptAux x φ
  | and _ _ ihl ihr | or _ _ ihl ihr | impEps _ _ ihl ihr => exact .congrBinary _ _ ihl ihr
  | neg _ iht => exact .congrUnary _ _ iht
  | impNeEps hx _ _ ihl ihr => rw [lptAux_imp_of_ne_eps hx]; exact .congrBinary _ _ ihl ihr

/-- Every partial lericone parsing tree for `A` refines into `lpt A`. -/
theorem refines_lpt_of_isPartialLericoneTree {A : RelevantFormula α}
    {T : LericoneParseTree α} (hT : IsPartialLericoneTree A T) : T.Refines (lpt A) := by
  have hvalid : IsValidSubtree A .eps T := by
    induction hT with
    | refl => exact .leaf A .eps
    | tail _ hs ih => exact isValidSubtree_step ih hs
  exact refines_lptAux_of_isValidSubtree hvalid

/-- `lpt A` is the greatest element of `{T | IsPartialLericoneTree A T}` under leaf expansion. -/
theorem isGreatest_lpt (A : RelevantFormula α) :
    IsGreatest {T : LericoneParseTree α | IsPartialLericoneTree A T} (lpt A) :=
  ⟨isPartialLericoneTree_lpt A, fun _ hT ↦ refines_lpt_of_isPartialLericoneTree hT⟩

/-- No further leaf-expansion step applies to `lpt A`. -/
theorem not_lericoneTreeStep_lpt (A : RelevantFormula α) (T : LericoneParseTree α) :
    ¬ LericoneTreeStep (lpt A) T := fun hs ↦ by
  have heq := LericoneParseTree.Refines.antisymm (.single hs)
    (refines_lpt_of_isPartialLericoneTree ((isPartialLericoneTree_lpt A).trans (.single hs)))
  have hlt := LericoneParseTree.nodeCount_lt_of_step hs
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

end ParsingTrees

/-! ### Subformula-Occurrence Lericone Labels (`lrcnFrom`, `lrcn`, `lrn`) and Lookup -/

section LrcnLabels

variable {α : Type u} {β : Type v}

/-- Lericone sequence accumulated along `occ : SubformulaOcc φ ψ` starting from root label `x`. -/
def lrcnFrom {φ ψ : RelevantFormula α} (x : LericoneSeq) : SubformulaOcc φ ψ → LericoneSeq
  | .here => x | .andLeft o | .andRight o | .orLeft o | .orRight o => lrcnFrom x o
  | .negSub o => lrcnFrom (.n x) o
  | .impLeft o => lrcnFrom (if x = .eps then .c else .l x) o
  | .impRight o => lrcnFrom (if x = .eps then .c else .r x) o

@[simp, grind =] theorem lrcnFrom_here (x : LericoneSeq) (φ : RelevantFormula α) :
    lrcnFrom x (SubformulaOcc.here (φ := φ)) = x := rfl
@[simp, grind =] theorem lrcnFrom_andLeft (x : LericoneSeq) {φ₁ φ₂ ψ : RelevantFormula α}
    (o : SubformulaOcc φ₁ ψ) : lrcnFrom x (SubformulaOcc.andLeft (φ₂ := φ₂) o) = lrcnFrom x o := rfl
@[simp, grind =] theorem lrcnFrom_andRight (x : LericoneSeq) {φ₁ φ₂ ψ : RelevantFormula α}
    (o : SubformulaOcc φ₂ ψ) :
    lrcnFrom x (SubformulaOcc.andRight (φ₁ := φ₁) o) = lrcnFrom x o := rfl
@[simp, grind =] theorem lrcnFrom_orLeft (x : LericoneSeq) {φ₁ φ₂ ψ : RelevantFormula α}
    (o : SubformulaOcc φ₁ ψ) : lrcnFrom x (SubformulaOcc.orLeft (φ₂ := φ₂) o) = lrcnFrom x o := rfl
@[simp, grind =] theorem lrcnFrom_orRight (x : LericoneSeq) {φ₁ φ₂ ψ : RelevantFormula α}
    (o : SubformulaOcc φ₂ ψ) : lrcnFrom x (SubformulaOcc.orRight (φ₁ := φ₁) o) = lrcnFrom x o := rfl
@[simp, grind =] theorem lrcnFrom_negSub (x : LericoneSeq) {φ ψ : RelevantFormula α}
    (o : SubformulaOcc φ ψ) : lrcnFrom x (SubformulaOcc.negSub o) = lrcnFrom (.n x) o := rfl
@[simp, grind =] theorem lrcnFrom_impLeft (x : LericoneSeq) {φ₁ φ₂ ψ : RelevantFormula α}
    (o : SubformulaOcc φ₁ ψ) :
    lrcnFrom x (SubformulaOcc.impLeft (φ₂ := φ₂) o) =
      lrcnFrom (if x = .eps then .c else .l x) o := rfl
@[simp, grind =] theorem lrcnFrom_impRight (x : LericoneSeq) {φ₁ φ₂ ψ : RelevantFormula α}
    (o : SubformulaOcc φ₂ ψ) :
    lrcnFrom x (SubformulaOcc.impRight (φ₁ := φ₁) o) =
      lrcnFrom (if x = .eps then .c else .r x) o := rfl
theorem lrcnFrom_impLeft_of_ne_eps {x : LericoneSeq} (hx : x ≠ .eps)
    {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₁ ψ) :
    lrcnFrom x (SubformulaOcc.impLeft (φ₂ := φ₂) o) = lrcnFrom (.l x) o := by simp [hx]
theorem lrcnFrom_impRight_of_ne_eps {x : LericoneSeq} (hx : x ≠ .eps)
    {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₂ ψ) :
    lrcnFrom x (SubformulaOcc.impRight (φ₁ := φ₁) o) = lrcnFrom (.r x) o := by simp [hx]
@[simp, grind =] theorem lrcnFrom_trans {φ ψ χ : RelevantFormula α} (x : LericoneSeq)
    (occ₁ : SubformulaOcc φ ψ) (occ₂ : SubformulaOcc ψ χ) :
    lrcnFrom x (occ₁.trans occ₂) = lrcnFrom (lrcnFrom x occ₁) occ₂ := by
  induction occ₁ generalizing x <;> simp [*]

/-- Lericone sequence $\mathsf{lrcn}(A[B])$ of `occ : SubformulaOcc A B` at $\varepsilon$. -/
def lrcn {φ ψ : RelevantFormula α} (occ : SubformulaOcc φ ψ) : LericoneSeq := lrcnFrom .eps occ
lemma lrcn_def {φ ψ : RelevantFormula α} (occ : SubformulaOcc φ ψ) :
    lrcn occ = lrcnFrom .eps occ := rfl
@[simp, grind =] theorem lrcn_here (φ : RelevantFormula α) :
    lrcn (SubformulaOcc.here (φ := φ)) = .eps := rfl
@[simp, grind =] theorem lrcn_andLeft {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₁ ψ) :
    lrcn (SubformulaOcc.andLeft (φ₂ := φ₂) o) = lrcn o := rfl
@[simp, grind =] theorem lrcn_andRight {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₂ ψ) :
    lrcn (SubformulaOcc.andRight (φ₁ := φ₁) o) = lrcn o := rfl
@[simp, grind =] theorem lrcn_orLeft {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₁ ψ) :
    lrcn (SubformulaOcc.orLeft (φ₂ := φ₂) o) = lrcn o := rfl
@[simp, grind =] theorem lrcn_orRight {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₂ ψ) :
    lrcn (SubformulaOcc.orRight (φ₁ := φ₁) o) = lrcn o := rfl
@[simp, grind =] theorem lrcn_negSub {φ ψ : RelevantFormula α} (o : SubformulaOcc φ ψ) :
    lrcn (SubformulaOcc.negSub o) = lrcnFrom (.n .eps) o := rfl
@[simp, grind =] theorem lrcn_impLeft {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₁ ψ) :
    lrcn (SubformulaOcc.impLeft (φ₂ := φ₂) o) = lrcnFrom .c o := rfl
@[simp, grind =] theorem lrcn_impRight {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₂ ψ) :
    lrcn (SubformulaOcc.impRight (φ₁ := φ₁) o) = lrcnFrom .c o := rfl
@[simp, grind =] theorem lrcn_trans {φ ψ χ : RelevantFormula α}
    (occ₁ : SubformulaOcc φ ψ) (occ₂ : SubformulaOcc ψ χ) :
    lrcn (occ₁.trans occ₂) = lrcnFrom (lrcn occ₁) occ₂ := lrcnFrom_trans .eps occ₁ occ₂
@[simp, grind =] theorem lrcnFrom_map (f : α → β) :
    ∀ (x : LericoneSeq) {φ ψ : RelevantFormula α} (occ : SubformulaOcc φ ψ),
      lrcnFrom x (occ.map f) = lrcnFrom x occ
  | _, _, _, .here => rfl
  | x, _, _, .andLeft o | x, _, _, .andRight o
  | x, _, _, .orLeft o | x, _, _, .orRight o => lrcnFrom_map f x o
  | x, _, _, .negSub o => lrcnFrom_map f (.n x) o
  | x, _, _, .impLeft o => lrcnFrom_map f (if x = .eps then .c else .l x) o
  | x, _, _, .impRight o => lrcnFrom_map f (if x = .eps then .c else .r x) o
@[simp, grind =] theorem lrcn_map (f : α → β) {φ ψ : RelevantFormula α}
    (occ : SubformulaOcc φ ψ) : lrcn (occ.map f) = lrcn occ := lrcnFrom_map f .eps occ

/-- Pure $\{l, r, n\}$ nesting path $\overline{x} \in \mathsf{LRN}$ of `occ : SubformulaOcc φ ψ`. -/
def lrn {φ ψ : RelevantFormula α} : SubformulaOcc φ ψ → Lrn
  | .here => .eps | .andLeft o | .andRight o | .orLeft o | .orRight o => lrn o
  | .negSub o => lrn o ++ .n .eps | .impLeft o => lrn o ++ .l .eps | .impRight o => lrn o ++ .r .eps
@[simp, grind =] theorem lrn_here (φ : RelevantFormula α) :
    lrn (SubformulaOcc.here (φ := φ)) = .eps := rfl
@[simp, grind =] theorem lrn_andLeft {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₁ ψ) :
    lrn (SubformulaOcc.andLeft (φ₂ := φ₂) o) = lrn o := rfl
@[simp, grind =] theorem lrn_andRight {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₂ ψ) :
    lrn (SubformulaOcc.andRight (φ₁ := φ₁) o) = lrn o := rfl
@[simp, grind =] theorem lrn_orLeft {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₁ ψ) :
    lrn (SubformulaOcc.orLeft (φ₂ := φ₂) o) = lrn o := rfl
@[simp, grind =] theorem lrn_orRight {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₂ ψ) :
    lrn (SubformulaOcc.orRight (φ₁ := φ₁) o) = lrn o := rfl
@[simp, grind =] theorem lrn_negSub {φ ψ : RelevantFormula α} (o : SubformulaOcc φ ψ) :
    lrn (SubformulaOcc.negSub o) = lrn o ++ .n .eps := rfl
@[simp, grind =] theorem lrn_impLeft {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₁ ψ) :
    lrn (SubformulaOcc.impLeft (φ₂ := φ₂) o) = lrn o ++ .l .eps := rfl
@[simp, grind =] theorem lrn_impRight {φ₁ φ₂ ψ : RelevantFormula α} (o : SubformulaOcc φ₂ ψ) :
    lrn (SubformulaOcc.impRight (φ₁ := φ₁) o) = lrn o ++ .r .eps := rfl
@[simp, grind =] theorem lrn_trans {φ ψ χ : RelevantFormula α}
    (occ₁ : SubformulaOcc φ ψ) (occ₂ : SubformulaOcc ψ χ) :
    lrn (occ₁.trans occ₂) = lrn occ₂ ++ lrn occ₁ := by induction occ₁ <;> simp [*]

/-- For non-empty `y` (`y ≠ .eps`), `lrcnFrom y occ` prepends `lrn occ` onto `y`. -/
theorem lrcnFrom_eq_prepend_of_ne_eps {φ ψ : RelevantFormula α} (occ : SubformulaOcc φ ψ)
    {y : LericoneSeq} (hy : y ≠ .eps) : lrcnFrom y occ = (lrn occ).prepend y := by
  induction occ generalizing y with
  | here => simp
  | andLeft _ ih | andRight _ ih | orLeft _ ih | orRight _ ih => exact ih hy
  | negSub _ ih => rw [lrcnFrom_negSub, ih (by rintro ⟨⟩), lrn_negSub, ← Lrn.prepend_prepend]; rfl
  | impLeft _ ih =>
    rw [lrcnFrom_impLeft_of_ne_eps hy, ih (by rintro ⟨⟩), lrn_impLeft, ← Lrn.prepend_prepend]; rfl
  | impRight _ ih =>
    rw [lrcnFrom_impRight_of_ne_eps hy, ih (by rintro ⟨⟩), lrn_impRight, ← Lrn.prepend_prepend]; rfl
@[simp, grind =] theorem lrcnFrom_c {φ ψ : RelevantFormula α} (occ : SubformulaOcc φ ψ) :
    lrcnFrom .c occ = (lrn occ).snocC := by
  rw [lrcnFrom_eq_prepend_of_ne_eps occ (by rintro ⟨⟩), Lrn.prepend_c]

/-- For every occurrence `occ : SubformulaOcc A B`,
$\mathsf{lrcn}(A[B]) = t(\mathsf{lrn}(A[B]))$. -/
theorem lrcn_eq_cTransform_lrn {A B : RelevantFormula α} (occ : SubformulaOcc A B) :
    lrcn occ = (lrn occ).cTransform := by
  induction occ with
  | here => rfl
  | andLeft _ ih | andRight _ ih | orLeft _ ih | orRight _ ih => exact ih
  | negSub o =>
    rw [lrcn_negSub, lrcnFrom_eq_prepend_of_ne_eps o (by rintro ⟨⟩), lrn_negSub,
      Lrn.cTransform_append_n, ← Lrn.prepend_toLericoneSeq]
    rfl
  | impLeft _ => rw [lrcn_impLeft, lrcnFrom_c, lrn_impLeft, Lrn.cTransform_append_l]
  | impRight _ => rw [lrcn_impRight, lrcnFrom_c, lrn_impRight, Lrn.cTransform_append_r]

/-- If $\mathsf{lrcn}(A[B] \to C) = \overline{x}c$, then
$\mathsf{lrcn}(A[B]) = t(\overline{x})$. -/
theorem lrcn_eq_cTransform_of_impLeft {A B C : RelevantFormula α}
    (occ : SubformulaOcc A B) {x : Lrn}
    (h : lrcn (SubformulaOcc.impLeft (φ₂ := C) occ) = x.snocC) :
    lrcn occ = x.cTransform := by
  rw [lrcn_impLeft, lrcnFrom_c, Lrn.snocC_inj] at h; rw [← h, lrcn_eq_cTransform_lrn]

/-- If $\mathsf{lrcn}(C \to A[B]) = \overline{x}c$, then
$\mathsf{lrcn}(A[B]) = t(\overline{x})$. -/
theorem lrcn_eq_cTransform_of_impRight {A B C : RelevantFormula α}
    (occ : SubformulaOcc A B) {x : Lrn}
    (h : lrcn (SubformulaOcc.impRight (φ₁ := C) occ) = x.snocC) :
    lrcn occ = x.cTransform := by
  rw [lrcn_impRight, lrcnFrom_c, Lrn.snocC_inj] at h; rw [← h, lrcn_eq_cTransform_lrn]

end LrcnLabels

section TreeLookupAndExamples
variable {α : Type u}

/-- Looks up the lericone sequence labeling the node at `occ` inside a `LericoneParseTree α`. -/
def LericoneParseTree.labelAt? {φ ψ : RelevantFormula α} :
    LericoneParseTree α → SubformulaOcc φ ψ → Option LericoneSeq
  | .leaf _ x, .here | .unary _ x _, .here | .binary _ x _ _, .here => some x
  | .unary _ _ t, .negSub o => t.labelAt? o
  | .binary _ _ l _, .andLeft o | .binary _ _ l _, .orLeft o
  | .binary _ _ l _, .impLeft o => l.labelAt? o
  | .binary _ _ _ r, .andRight o | .binary _ _ _ r, .orRight o
  | .binary _ _ _ r, .impRight o => r.labelAt? o
  | _, _ => none

private lemma labelAt?_lptAux :
    ∀ {φ ψ : RelevantFormula α} (x : LericoneSeq) (occ : SubformulaOcc φ ψ),
      (lptAux x φ).labelAt? occ = some (lrcnFrom x occ)
  | .var _, _, _, .here | .and _ _, _, _, .here | .or _ _, _, _, .here | .neg _, _, _, .here => rfl
  | .imp _ _, _, x, .here => by
    by_cases hx : x = .eps
    · subst hx; rfl
    · rw [lptAux_imp_of_ne_eps hx]; rfl
  | .and _ _, _, x, .andLeft o | .and _ _, _, x, .andRight o
  | .or _ _, _, x, .orLeft o | .or _ _, _, x, .orRight o => labelAt?_lptAux x o
  | .neg _, _, x, .negSub o => labelAt?_lptAux (.n x) o
  | .imp _ _, _, x, .impLeft o => by
    by_cases hx : x = .eps
    · subst hx; exact labelAt?_lptAux .c o
    · rw [lptAux_imp_of_ne_eps hx, lrcnFrom_impLeft_of_ne_eps hx]
      exact labelAt?_lptAux (.l x) o
  | .imp _ _, _, x, .impRight o => by
    by_cases hx : x = .eps
    · subst hx; exact labelAt?_lptAux .c o
    · rw [lptAux_imp_of_ne_eps hx, lrcnFrom_impRight_of_ne_eps hx]
      exact labelAt?_lptAux (.r x) o

/-- Every subformula occurrence `occ : SubformulaOcc A B` appears in `lpt A` with label
`lrcn occ`. -/
@[simp, grind =] theorem labelAt?_lpt {A B : RelevantFormula α} (occ : SubformulaOcc A B) :
    (lpt A).labelAt? occ = some (lrcn occ) := labelAt?_lptAux .eps occ

/-- Single-node root tree $\underset{\varepsilon}{\neg p \to (p \to q)}$ is a partial lericone
parsing tree. -/
theorem example1_tree1_isPartial (p q : α) :
    let A : RelevantFormula α := .imp (.neg (.var p)) (.imp (.var p) (.var q))
    IsPartialLericoneTree A (.leaf A .eps) := isPartialLericoneTree_root _
/-- One-step conditional expansion of $\neg p \to (p \to q)$ yields a partial lericone parsing
tree. -/
theorem example1_tree2_isPartial (p q : α) :
    let A : RelevantFormula α := .imp (.neg (.var p)) (.imp (.var p) (.var q))
    IsPartialLericoneTree A
      (.binary A .eps (.leaf (.neg (.var p)) .c) (.leaf (.imp (.var p) (.var q)) .c)) :=
  LericoneParseTree.Refines.single (.expandImpEps _ _)
/-- Explicit maximal lericone parsing tree $\mathsf{lpt}(\neg p \to (p \to q))$. -/
theorem example1_tree3_eq_lpt (p q : α) :
    let A : RelevantFormula α := .imp (.neg (.var p)) (.imp (.var p) (.var q))
    lpt A = .binary A .eps (.unary (.neg (.var p)) .c (.leaf (.var p) (.n .c)))
      (.binary (.imp (.var p) (.var q)) .c
        (.leaf (.var p) (.l .c)) (.leaf (.var q) (.r .c))) := rfl
/-- Antecedent occurrence of $p$ in $\neg p \to (p \to q)$ has lericone sequence $nc$. -/
theorem example2_lrcn_first (p q : α) :
    lrcn (SubformulaOcc.impLeft (φ₂ := .imp (.var p) (.var q))
      (.negSub (SubformulaOcc.here (φ := .var p)))) = .n .c := rfl
/-- Second occurrence of $p$ in $\neg p \to (p \to q)$ has lericone sequence $lc$. -/
theorem example2_lrcn_second (p q : α) :
    lrcn (SubformulaOcc.impRight (φ₁ := .neg (.var p))
      (.impLeft (φ₂ := .var q) (SubformulaOcc.here (φ := .var p)))) = .l .c := rfl
/-- Occurrence of $q$ in $\neg p \to (p \to q)$ has lericone sequence $rc$. -/
theorem example2_lrcn_third (p q : α) :
    lrcn (SubformulaOcc.impRight (φ₁ := .neg (.var p))
      (.impRight (φ₁ := .var p) (SubformulaOcc.here (φ := .var q)))) = .r .c := rfl
/-- Contrast between $\mathsf{lrcn}(\underline{p} \to q) = c$ and
$\mathsf{lrcn}(\neg(\underline{p} \to q)) = ln$. -/
theorem example2_lrcn_neg_imp (p q : α) :
    lrcn (SubformulaOcc.impLeft (φ₂ := .var q) (SubformulaOcc.here (φ := .var p))) = .c ∧
    lrcn (SubformulaOcc.negSub
      (.impLeft (φ₂ := .var q) (SubformulaOcc.here (φ := .var p)))) = .l (.n .eps) :=
  ⟨rfl, rfl⟩
/-- Verification of $\mathsf{lrcn}((\underline{p} \to p) \to p) = lc$ and
$\mathsf{lrcn}(\underline{p} \to p) = c = t(l)$. -/
theorem example3a_lrcn (p : α) :
    let occ : SubformulaOcc (.imp (.var p) (.var p)) (.var p) := .impLeft .here
    lrcn (SubformulaOcc.impLeft (φ₂ := .var p) occ) = .l .c ∧
    lrcn occ = .c ∧ (Lrn.l .eps).cTransform = .c := ⟨rfl, rfl, rfl⟩
/-- Verification of $\mathsf{lrcn}(q \to \neg(p \to \underline{p})) = rnc$ and
$\mathsf{lrcn}(\neg(p \to \underline{p})) = rn = t(rn)$. -/
theorem example3b_lrcn (p q : α) :
    let occ : SubformulaOcc (.neg (.imp (.var p) (.var p))) (.var p) := .negSub (.impRight .here)
    lrcn (SubformulaOcc.impRight (φ₁ := .var q) occ) = .r (.n .c) ∧
    lrcn occ = .r (.n .eps) ∧ (Lrn.r (.n .eps)).cTransform = .r (.n .eps) := ⟨rfl, rfl, rfl⟩

end TreeLookupAndExamples
end Papers.arxiv_2409_08942
