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

public import Papers.arxiv_2409_10418.Logics
public import Papers.arxiv_2409_10418.ReducedSequences

/-!
# $\mathsf{rseq}$-Annotated Parsing Trees, `FallsUnder`, and $\mathsf{rseq}$-Substitutions

$\mathsf{rseq}$-annotated parsing trees (`RSeqTree`), the `FallsUnder` relation,
$\mathsf{rseq}$-variable sharing (`Bunch.RSeqSharesVar`), $\mathsf{rseq}$-substitutions
(`RSeqSubst`), context compatibility, shifted $\mathsf{rseq}$-substitutions, and worked
examples from Section 4 of Shay Allen Logan and Blaine Worley, *Hyperformalism for Bunched
Natural Deduction Systems* (`arXiv:2409.10418`).

## Main declarations

* `Papers.arxiv_2409_10418.RSeqTree`, `Papers.arxiv_2409_10418.IsRSeqParsingTree`,
  `Papers.arxiv_2409_10418.rseqParsingTree`, `Papers.arxiv_2409_10418.FormulaCtx.holeRSeq`,
  `Papers.arxiv_2409_10418.BunchCtx.holeRSeq`, `Papers.arxiv_2409_10418.SubexprCtx.rseq`,
  `Papers.arxiv_2409_10418.FallsUnder`, `Papers.arxiv_2409_10418.Formula.FallsUnder`,
  `Papers.arxiv_2409_10418.Bunch.RSeqSharesVar`: $\mathsf{rseq}$-annotated parsing trees,
  `FallsUnder`, and $\mathsf{rseq}$-variable sharing.
* `Papers.arxiv_2409_10418.RSeqSubst`, `Papers.arxiv_2409_10418.RSeqSubst.applyFormula`,
  `Papers.arxiv_2409_10418.RSeqSubst.applyBunch`,
  `Papers.arxiv_2409_10418.RSeqSubst.occursVar_applyBunch_iff`,
  `Papers.arxiv_2409_10418.RSeqSubst.shift`,
  `Papers.arxiv_2409_10418.RSeqSubst.shift_apply_of_reducesTo`,
  `Papers.arxiv_2409_10418.RSeqSubst.shift_applyFormula_of_reducesTo`,
  `Papers.arxiv_2409_10418.RSeqSubst.shift_applyBunch_of_reducesTo`,
  `Papers.arxiv_2409_10418.RSeqSubst.applyFormulaCtx`,
  `Papers.arxiv_2409_10418.RSeqSubst.applyBunchCtx`,
  `Papers.arxiv_2409_10418.RSeqSubst.applyFormula_fill`,
  `Papers.arxiv_2409_10418.RSeqSubst.applyBunch_fill`,
  `Papers.arxiv_2409_10418.RSeqSubst.applySubexprCtx`,
  `Papers.arxiv_2409_10418.RSeqSubst.applyBunch_fillFormula_subexprCtx`,
  `Papers.arxiv_2409_10418.UniformSubst`,
  `Papers.arxiv_2409_10418.rseqSharesVar_worked_example_formula`,
  `Papers.arxiv_2409_10418.not_exists_uniformSubst_nonuniform_example`,
  `Papers.arxiv_2409_10418.invariantLogics_antitone`:
  $\mathsf{rseq}$-substitutions, shifts, context compatibility, uniform substitutions,
  anti-monotonicity of invariant logic classes, and worked examples.

## Source correspondence

* `main4.tex`, Section 4 (`lines 553–688`): `\label{def:seq_tree}`
  (`RSeqTree`, `IsRSeqParsingTree`, `rseqParsingTree`), line 597 (`Bunch.RSeqSharesVar`),
  `\label{def:fallsunder}` (`FallsUnder`, `Formula.FallsUnder`, `fallsUnder_iff_ctx`,
  `fallsUnder_iff_forall_rseqParsingTree`), line 605 (`RSeqSubst`, `applyFormula`, `applyBunch`),
  lines 618–625 (`fallsUnder_worked_example`, `bProves_worked_example`,
  `rseqSharesVar_worked_example`, `rseqSharesVar_worked_example_formula`,
  `bProves_nonuniform_example`, `apply_nonuniform_example`, `UniformSubst`,
  `not_exists_uniformSubst_nonuniform_example`, `invariantLogics_antitone`),
  `\label{def:shifted_sequence_function}` (`RSeqSubst.shift`), lines 639–655 (well-definedness and
  bunch-shift lemmas), and `\label{lem:rseqsubbunches}` (`applyFormula_fill`, `applyBunch_fill`,
  `applyBunch_fill_formulaCtx`, `applyBunch_fillFormula_subexprCtx`).

## Formalization notes

In `main4.tex`, line 648, the prose sentence introducing the second
worked shift example writes $\sigma^{\overline{x}\lambda}_{\varepsilon \mapsto \lambda}(p)$ right
before computing $\sigma^{\overline{x}\lambda}_{\lambda \mapsto \varepsilon}(p) =
\sigma^{\overline{x}}(p)$; `shift_lam_eps_apply_append_lam` formalizes the intended
$\sigma_{\lambda \mapsto \varepsilon}$ identity.
-/

@[expose] public section

namespace Papers.arxiv_2409_10418
/-! ### 1. $\mathsf{rseq}$-Annotated Parsing Trees, `FallsUnder`, and Variable Sharing -/

/-- Finite rose tree whose nodes are labeled by a bunch $Y \in \mathcal{B}$ and a reduced sequence
$x \in \mathsf{rseq}$. -/
inductive RSeqTree : Type
  | node (expr : Bunch) (seq : RSeq) (children : List RSeqTree)

/-- Root expression of an `RSeqTree`. -/
def RSeqTree.rootExpr : RSeqTree → Bunch | .node Y _ _ => Y
/-- Root reduced-sequence annotation of an `RSeqTree`. -/
def RSeqTree.rootSeq : RSeqTree → RSeq | .node _ x _ => x
@[simp, grind =] theorem RSeqTree.rootExpr_node (Y : Bunch) (x : RSeq) (cs : List RSeqTree) :
    (RSeqTree.node Y x cs).rootExpr = Y := rfl
@[simp, grind =] theorem RSeqTree.rootSeq_node (Y : Bunch) (x : RSeq) (cs : List RSeqTree) :
    (RSeqTree.node Y x cs).rootSeq = x := rfl

/-- Membership of an $\mathsf{rseq}$-annotated expression `(Y, x)` as a node in an `RSeqTree`. -/
inductive RSeqTree.MemNode (Y : Bunch) (x : RSeq) : RSeqTree → Prop
  | here (cs : List RSeqTree) : RSeqTree.MemNode Y x (.node Y x cs)
  | child {Z y cs T} (hmem : T ∈ cs) (hchild : RSeqTree.MemNode Y x T) :
      RSeqTree.MemNode Y x (.node Z y cs)

@[simp, grind =] theorem RSeqTree.memNode_node_iff (Y Z : Bunch) (x y : RSeq)
    (cs : List RSeqTree) : RSeqTree.MemNode Y x (.node Z y cs) ↔
      (Y = Z ∧ x = y) ∨ ∃ T ∈ cs, RSeqTree.MemNode Y x T := by
  refine ⟨fun h => ?_, fun h => h.elim (fun ⟨hY, hx⟩ => hY ▸ hx ▸ .here cs)
      (fun ⟨_, hm, hc⟩ => .child hm hc)⟩
  cases h with | here => exact Or.inl ⟨rfl, rfl⟩ | child hm hc => exact Or.inr ⟨_, hm, hc⟩

/-- Closure of an `RSeqTree` under the seven $\mathsf{rseq}$-annotated parsing extension rules. -/
def RSeqTree.ClosedUnderExtRules (T : RSeqTree) : Prop :=
  (∀ X₁ X₂ x, T.MemNode (.semi X₁ X₂) x →
      T.MemNode X₁ (red ([.lam] ++ x.1)) ∧ T.MemNode X₂ (red ([.rho] ++ x.1))) ∧
  (∀ X₁ X₂ x, T.MemNode (.comma X₁ X₂) x → T.MemNode X₁ x ∧ T.MemNode X₂ x) ∧
  (∀ A B x, T.MemNode (.atomic (.conj A B)) x →
      T.MemNode (.atomic A) x ∧ T.MemNode (.atomic B) x) ∧
  (∀ A x, T.MemNode (.atomic (.neg A)) x → T.MemNode (.atomic A) (red ([.n] ++ x.1))) ∧
  (∀ A B x, T.MemNode (.atomic (.disj A B)) x →
      T.MemNode (.atomic A) x ∧ T.MemNode (.atomic B) x) ∧
  (∀ A B x, T.MemNode (.atomic (.imp A B)) x →
      T.MemNode (.atomic A) (red ([.l] ++ x.1)) ∧ T.MemNode (.atomic B) (red ([.r] ++ x.1))) ∧
  (∀ A B x, T.MemNode (.atomic (.fusion A B)) x →
      T.MemNode (.atomic A) (red ([.lam] ++ x.1)) ∧ T.MemNode (.atomic B) (red ([.rho] ++ x.1)))

/-- Predicate characterizing $\mathsf{rseq}$-annotated parsing trees for a bunch `X`. -/
def IsRSeqParsingTree (X : Bunch) (T : RSeqTree) : Prop :=
  T.rootExpr = X ∧ T.rootSeq = epsRSeq ∧ T.ClosedUnderExtRules
theorem isRSeqParsingTree_def (X : Bunch) (T : RSeqTree) :
    IsRSeqParsingTree X T ↔ T.rootExpr = X ∧ T.rootSeq = epsRSeq ∧ T.ClosedUnderExtRules := Iff.rfl

/-- Canonical $\mathsf{rseq}$-annotated parsing subtree for a formula `A` starting at `x`. -/
def Formula.rseqParsingTreeAt : Formula → RSeq → RSeqTree
  | .atom p, x => .node (.atomic (.atom p)) x []
  | .neg A, x => .node (.atomic (.neg A)) x [A.rseqParsingTreeAt (red ([.n] ++ x.1))]
  | .conj A B, x => .node (.atomic (.conj A B)) x [A.rseqParsingTreeAt x, B.rseqParsingTreeAt x]
  | .disj A B, x => .node (.atomic (.disj A B)) x [A.rseqParsingTreeAt x, B.rseqParsingTreeAt x]
  | .imp A B, x => .node (.atomic (.imp A B)) x
      [A.rseqParsingTreeAt (red ([.l] ++ x.1)), B.rseqParsingTreeAt (red ([.r] ++ x.1))]
  | .fusion A B, x => .node (.atomic (.fusion A B)) x
      [A.rseqParsingTreeAt (red ([.lam] ++ x.1)), B.rseqParsingTreeAt (red ([.rho] ++ x.1))]

/-- Canonical $\mathsf{rseq}$-annotated parsing subtree for a bunch `X` starting at `x`. -/
def Bunch.rseqParsingTreeAt : Bunch → RSeq → RSeqTree
  | .atomic A, x => A.rseqParsingTreeAt x
  | .comma X Y, x => .node (.comma X Y) x [X.rseqParsingTreeAt x, Y.rseqParsingTreeAt x]
  | .semi X Y, x => .node (.semi X Y) x
      [X.rseqParsingTreeAt (red ([.lam] ++ x.1)), Y.rseqParsingTreeAt (red ([.rho] ++ x.1))]

/-- The canonical $\mathsf{rseq}$-annotated parsing tree of a bunch `X`, rooted at `(X, ε)`. -/
def rseqParsingTree (X : Bunch) : RSeqTree := X.rseqParsingTreeAt epsRSeq
theorem rseqParsingTree_def (X : Bunch) : rseqParsingTree X = X.rseqParsingTreeAt epsRSeq := rfl

section
variable (A : Formula) (X : Bunch) (x : RSeq)
@[simp, grind =] theorem Formula.rootExpr_rseqParsingTreeAt :
    (A.rseqParsingTreeAt x).rootExpr = .atomic A := by cases A <;> rfl
@[simp, grind =] theorem Formula.rootSeq_rseqParsingTreeAt :
    (A.rseqParsingTreeAt x).rootSeq = x := by cases A <;> rfl
@[simp, grind =] theorem Bunch.rootExpr_rseqParsingTreeAt :
    (X.rseqParsingTreeAt x).rootExpr = X := by cases X <;> simp [Bunch.rseqParsingTreeAt]
@[simp, grind =] theorem Bunch.rootSeq_rseqParsingTreeAt :
    (X.rseqParsingTreeAt x).rootSeq = x := by cases X <;> simp [Bunch.rseqParsingTreeAt]
@[simp, grind =] theorem rootExpr_rseqParsingTree :
    (rseqParsingTree X).rootExpr = X := X.rootExpr_rseqParsingTreeAt epsRSeq
@[simp, grind =] theorem rootSeq_rseqParsingTree :
    (rseqParsingTree X).rootSeq = epsRSeq := X.rootSeq_rseqParsingTreeAt epsRSeq
end

private lemma red_append_assoc (x y z : Seq) :
    red ((red (x ++ y)).1 ++ z) = red (x ++ (red (y ++ z)).1) := by
  apply Subtype.ext
  simp only [coe_red]
  rw [redSeq_append_left, List.append_assoc, ← redSeq_append_right]

private lemma red_cons_redSeq (c : SeqSym) (s : Seq) : red (c :: redSeq s) = red (c :: s) :=
  red_append_right [c] s

/-- Reduced sequence under which the hole of a `FormulaCtx` falls. -/
def FormulaCtx.holeRSeq : FormulaCtx → RSeq
  | .hole => epsRSeq | .neg C => red (C.holeRSeq.1 ++ [.n])
  | .conjLeft C _ | .conjRight _ C | .disjLeft C _ | .disjRight _ C => C.holeRSeq
  | .impLeft C _ => red (C.holeRSeq.1 ++ [.l]) | .impRight _ C => red (C.holeRSeq.1 ++ [.r])
  | .fusionLeft C _ => red (C.holeRSeq.1 ++ [.lam])
  | .fusionRight _ C => red (C.holeRSeq.1 ++ [.rho])

section
variable (C : FormulaCtx) (A B : Formula)
@[simp, grind =] theorem FormulaCtx.holeRSeq_hole : FormulaCtx.hole.holeRSeq = epsRSeq := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_neg :
    C.neg.holeRSeq = red (C.holeRSeq.1 ++ [.n]) := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_conjLeft : (C.conjLeft B).holeRSeq = C.holeRSeq := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_conjRight :
    (FormulaCtx.conjRight A C).holeRSeq = C.holeRSeq := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_disjLeft : (C.disjLeft B).holeRSeq = C.holeRSeq := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_disjRight :
    (FormulaCtx.disjRight A C).holeRSeq = C.holeRSeq := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_impLeft :
    (C.impLeft B).holeRSeq = red (C.holeRSeq.1 ++ [.l]) := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_impRight :
    (FormulaCtx.impRight A C).holeRSeq = red (C.holeRSeq.1 ++ [.r]) := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_fusionLeft :
    (C.fusionLeft B).holeRSeq = red (C.holeRSeq.1 ++ [.lam]) := rfl
@[simp, grind =] theorem FormulaCtx.holeRSeq_fusionRight :
    (FormulaCtx.fusionRight A C).holeRSeq = red (C.holeRSeq.1 ++ [.rho]) := rfl
end
@[simp, grind =] theorem FormulaCtx.holeRSeq_comp (C₁ C₂ : FormulaCtx) :
    (C₁.comp C₂).holeRSeq = red (C₂.holeRSeq.1 ++ C₁.holeRSeq.1) := by
  induction C₁ with
  | hole =>
    change C₂.holeRSeq = red (C₂.holeRSeq.1 ++ epsRSeq.1)
    simp
  | conjLeft _ _ ih | conjRight _ _ ih | disjLeft _ _ ih | disjRight _ _ ih => exact ih
  | neg _ ih => exact (congrArg (fun u => red (u.1 ++ [.n])) ih).trans (red_append_assoc _ _ _)
  | impLeft _ _ ih =>
    exact (congrArg (fun u => red (u.1 ++ [.l])) ih).trans (red_append_assoc _ _ _)
  | impRight _ _ ih =>
    exact (congrArg (fun u => red (u.1 ++ [.r])) ih).trans (red_append_assoc _ _ _)
  | fusionLeft _ _ ih =>
    exact (congrArg (fun u => red (u.1 ++ [.lam])) ih).trans (red_append_assoc _ _ _)
  | fusionRight _ _ ih =>
    exact (congrArg (fun u => red (u.1 ++ [.rho])) ih).trans (red_append_assoc _ _ _)
/-- Reduced sequence under which the hole of a `BunchCtx` falls. -/
def BunchCtx.holeRSeq : BunchCtx → RSeq
  | .hole => epsRSeq | .commaLeft C _ | .commaRight _ C => C.holeRSeq
  | .semiLeft C _ => red (C.holeRSeq.1 ++ [.lam]) | .semiRight _ C => red (C.holeRSeq.1 ++ [.rho])
section
variable (C : BunchCtx) (X Y : Bunch)
@[simp, grind =] theorem BunchCtx.holeRSeq_hole : BunchCtx.hole.holeRSeq = epsRSeq := rfl
@[simp, grind =] theorem BunchCtx.holeRSeq_commaLeft : (C.commaLeft Y).holeRSeq = C.holeRSeq := rfl
@[simp, grind =] theorem BunchCtx.holeRSeq_commaRight :
    (BunchCtx.commaRight X C).holeRSeq = C.holeRSeq := rfl
@[simp, grind =] theorem BunchCtx.holeRSeq_semiLeft :
    (C.semiLeft Y).holeRSeq = red (C.holeRSeq.1 ++ [.lam]) := rfl
@[simp, grind =] theorem BunchCtx.holeRSeq_semiRight :
    (BunchCtx.semiRight X C).holeRSeq = red (C.holeRSeq.1 ++ [.rho]) := rfl
end
@[simp, grind =] theorem BunchCtx.holeRSeq_comp (C₁ C₂ : BunchCtx) :
    (C₁.comp C₂).holeRSeq = red (C₂.holeRSeq.1 ++ C₁.holeRSeq.1) := by
  induction C₁ with
  | hole =>
    change C₂.holeRSeq = red (C₂.holeRSeq.1 ++ epsRSeq.1)
    simp
  | commaLeft _ _ ih | commaRight _ _ ih => exact ih
  | semiLeft _ _ ih =>
    exact (congrArg (fun u => red (u.1 ++ [.lam])) ih).trans (red_append_assoc _ _ _)
  | semiRight _ _ ih =>
    exact (congrArg (fun u => red (u.1 ++ [.rho])) ih).trans (red_append_assoc _ _ _)
/-- Reduced sequence under which the hole of a general `SubexprCtx` falls. -/
def SubexprCtx.rseq : SubexprCtx → RSeq
  | .bunchHole B => B.holeRSeq | .formulaHole B F => red (F.holeRSeq.1 ++ B.holeRSeq.1)
theorem SubexprCtx.rseq_def (S : SubexprCtx) : S.rseq = match S with
    | .bunchHole B => B.holeRSeq | .formulaHole B F => red (F.holeRSeq.1 ++ B.holeRSeq.1) := by
  cases S <;> rfl
@[simp, grind =] theorem SubexprCtx.rseq_bunchHole (B : BunchCtx) :
    (SubexprCtx.bunchHole B).rseq = B.holeRSeq := rfl
@[simp, grind =] theorem SubexprCtx.rseq_formulaHole (B : BunchCtx) (F : FormulaCtx) :
    (SubexprCtx.formulaHole B F).rseq = red (F.holeRSeq.1 ++ B.holeRSeq.1) := rfl

/-- Inductive relation `FallsUnder Y x X` stating that `Y` occurs as a subexpression falling under
the reduced sequence `x` in the bunch `X`. -/
inductive FallsUnder : Bunch → RSeq → Bunch → Prop
  | root (X : Bunch) : FallsUnder X epsRSeq X
  | semiLeft {Y₁ Y₂ X x} : FallsUnder (.semi Y₁ Y₂) x X → FallsUnder Y₁ (red ([.lam] ++ x.1)) X
  | semiRight {Y₁ Y₂ X x} : FallsUnder (.semi Y₁ Y₂) x X → FallsUnder Y₂ (red ([.rho] ++ x.1)) X
  | commaLeft {Y₁ Y₂ X x} : FallsUnder (.comma Y₁ Y₂) x X → FallsUnder Y₁ x X
  | commaRight {Y₁ Y₂ X x} : FallsUnder (.comma Y₁ Y₂) x X → FallsUnder Y₂ x X
  | conjLeft {A B X x} : FallsUnder (.atomic (.conj A B)) x X → FallsUnder (.atomic A) x X
  | conjRight {A B X x} : FallsUnder (.atomic (.conj A B)) x X → FallsUnder (.atomic B) x X
  | neg {A X x} : FallsUnder (.atomic (.neg A)) x X → FallsUnder (.atomic A) (red ([.n] ++ x.1)) X
  | disjLeft {A B X x} : FallsUnder (.atomic (.disj A B)) x X → FallsUnder (.atomic A) x X
  | disjRight {A B X x} : FallsUnder (.atomic (.disj A B)) x X → FallsUnder (.atomic B) x X
  | impLeft {A B X x} :
      FallsUnder (.atomic (.imp A B)) x X → FallsUnder (.atomic A) (red ([.l] ++ x.1)) X
  | impRight {A B X x} :
      FallsUnder (.atomic (.imp A B)) x X → FallsUnder (.atomic B) (red ([.r] ++ x.1)) X
  | fusionLeft {A B X x} :
      FallsUnder (.atomic (.fusion A B)) x X → FallsUnder (.atomic A) (red ([.lam] ++ x.1)) X
  | fusionRight {A B X x} :
      FallsUnder (.atomic (.fusion A B)) x X → FallsUnder (.atomic B) (red ([.rho] ++ x.1)) X

/-- Transitivity of `FallsUnder`: if `Y` falls under `x` in `Z` and `Z` falls under `y` in `X`,
then `Y` falls under `red (x ++ y)` in `X`. -/
theorem FallsUnder.trans {Y Z X : Bunch} {x y : RSeq}
    (hYZ : FallsUnder Y x Z) (hZX : FallsUnder Z y X) : FallsUnder Y (red (x.1 ++ y.1)) X := by
  induction hYZ with
  | root => simpa using hZX | neg _ ih => simpa [red_cons_redSeq] using (ih hZX).neg
  | semiLeft _ ih => simpa [red_cons_redSeq] using (ih hZX).semiLeft
  | semiRight _ ih => simpa [red_cons_redSeq] using (ih hZX).semiRight
  | commaLeft _ ih => exact (ih hZX).commaLeft | commaRight _ ih => exact (ih hZX).commaRight
  | conjLeft _ ih => exact (ih hZX).conjLeft | conjRight _ ih => exact (ih hZX).conjRight
  | disjLeft _ ih => exact (ih hZX).disjLeft | disjRight _ ih => exact (ih hZX).disjRight
  | impLeft _ ih => simpa [red_cons_redSeq] using (ih hZX).impLeft
  | impRight _ ih => simpa [red_cons_redSeq] using (ih hZX).impRight
  | fusionLeft _ ih => simpa [red_cons_redSeq] using (ih hZX).fusionLeft
  | fusionRight _ ih => simpa [red_cons_redSeq] using (ih hZX).fusionRight

/-- Every occurrence recorded by `FallsUnder` is a subexpression (`IsSubexpr`). -/
theorem FallsUnder.isSubexpr {Y X : Bunch} {x : RSeq} (h : FallsUnder Y x X) : IsSubexpr Y X := by
  rw [isSubexpr_def]
  induction h with
  | root X => exact ⟨0, .root X⟩ | neg _ ih => exact ⟨_, ih.choose_spec.neg⟩
  | semiLeft _ ih => exact ⟨_, ih.choose_spec.semiLeft⟩
  | semiRight _ ih => exact ⟨_, ih.choose_spec.semiRight⟩
  | commaLeft _ ih => exact ⟨_, ih.choose_spec.commaLeft⟩
  | commaRight _ ih => exact ⟨_, ih.choose_spec.commaRight⟩
  | conjLeft _ ih => exact ⟨_, ih.choose_spec.conjLeft⟩
  | conjRight _ ih => exact ⟨_, ih.choose_spec.conjRight⟩
  | disjLeft _ ih => exact ⟨_, ih.choose_spec.disjLeft⟩
  | disjRight _ ih => exact ⟨_, ih.choose_spec.disjRight⟩
  | impLeft _ ih => exact ⟨_, ih.choose_spec.impLeft⟩
  | impRight _ ih => exact ⟨_, ih.choose_spec.impRight⟩
  | fusionLeft _ ih => exact ⟨_, ih.choose_spec.fusionLeft⟩
  | fusionRight _ ih => exact ⟨_, ih.choose_spec.fusionRight⟩

/-- Filling a bunch `Z` into `B : BunchCtx` places `Z` under `B.holeRSeq`. -/
theorem BunchCtx.fallsUnder_fill (B : BunchCtx) (Z : Bunch) :
    FallsUnder Z B.holeRSeq (B.fill Z) := by
  induction B with
  | hole => exact .root Z
  | commaLeft _ _ ih => simpa using ih.trans (FallsUnder.commaLeft (.root _))
  | commaRight _ _ ih => simpa using ih.trans (FallsUnder.commaRight (.root _))
  | semiLeft _ _ ih => simpa using ih.trans (FallsUnder.semiLeft (.root _))
  | semiRight _ _ ih => simpa using ih.trans (FallsUnder.semiRight (.root _))

/-- Filling `A` into `F : FormulaCtx` places `.atomic A` under `F.holeRSeq` in `F.fill A`. -/
theorem FormulaCtx.fallsUnder_fill (F : FormulaCtx) (A : Formula) :
    FallsUnder (.atomic A) F.holeRSeq (.atomic (F.fill A)) := by
  induction F with
  | hole => exact .root (.atomic A) | neg _ ih => simpa using ih.trans (FallsUnder.neg (.root _))
  | conjLeft _ _ ih => simpa using ih.trans (FallsUnder.conjLeft (.root _))
  | conjRight _ _ ih => simpa using ih.trans (FallsUnder.conjRight (.root _))
  | disjLeft _ _ ih => simpa using ih.trans (FallsUnder.disjLeft (.root _))
  | disjRight _ _ ih => simpa using ih.trans (FallsUnder.disjRight (.root _))
  | impLeft _ _ ih => simpa using ih.trans (FallsUnder.impLeft (.root _))
  | impRight _ _ ih => simpa using ih.trans (FallsUnder.impRight (.root _))
  | fusionLeft _ _ ih => simpa using ih.trans (FallsUnder.fusionLeft (.root _))
  | fusionRight _ _ ih => simpa using ih.trans (FallsUnder.fusionRight (.root _))

/-- Filling `A` into `F : FormulaCtx` at the atomic leaf of `B : BunchCtx` places `.atomic A` under
`red (F.holeRSeq ++ B.holeRSeq)`. -/
theorem BunchCtx.fallsUnder_fill_formulaCtx (B : BunchCtx) (F : FormulaCtx) (A : Formula) :
    FallsUnder (.atomic A) (red (F.holeRSeq.1 ++ B.holeRSeq.1)) (B.fill (.atomic (F.fill A))) :=
  (F.fallsUnder_fill A).trans (B.fallsUnder_fill (.atomic (F.fill A)))

private lemma stepFormulaCtxRSeq {X : Bunch} {A C : Formula} {k : RSeq} (G : FormulaCtx)
    (ih : (∃ B : BunchCtx, B.fill (.atomic C) = X ∧ B.holeRSeq = k) ∨
      ∃ (B : BunchCtx) (F : FormulaCtx) (D : Formula),
        Bunch.atomic C = .atomic D ∧ B.fill (.atomic (F.fill D)) = X ∧
          red (F.holeRSeq.1 ++ B.holeRSeq.1) = k) (hG : G.fill A = C) :
    (∃ B : BunchCtx, B.fill (.atomic A) = X ∧ B.holeRSeq = red (G.holeRSeq.1 ++ k.1)) ∨
      ∃ (B : BunchCtx) (F : FormulaCtx) (D : Formula),
        Bunch.atomic A = .atomic D ∧ B.fill (.atomic (F.fill D)) = X ∧
          red (F.holeRSeq.1 ++ B.holeRSeq.1) = red (G.holeRSeq.1 ++ k.1) := by
  rcases ih with ⟨B, hX, rfl⟩ | ⟨B, F, D, hEq, hX, rfl⟩
  · exact Or.inr ⟨B, G, A, rfl, by simpa [hG] using hX, rfl⟩
  · cases hEq
    refine Or.inr ⟨B, F.comp G, A, rfl, by simpa [hG] using hX, ?_⟩
    rw [FormulaCtx.holeRSeq_comp]
    exact red_append_assoc _ _ _

/-- Exact equivalence between `FallsUnder Y x X` and decomposition via a one-hole bunch context or
a composite bunch-and-formula context. -/
theorem fallsUnder_iff_ctx {Y X : Bunch} {x : RSeq} :
    FallsUnder Y x X ↔
      (∃ B : BunchCtx, B.fill Y = X ∧ B.holeRSeq = x) ∨
        (∃ (B : BunchCtx) (F : FormulaCtx) (A : Formula),
          Y = .atomic A ∧ B.fill (.atomic (F.fill A)) = X ∧
            red (F.holeRSeq.1 ++ B.holeRSeq.1) = x) := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | root X => exact Or.inl ⟨.hole, rfl, rfl⟩
    | @semiLeft _ Y₂ _ _ _ ih =>
      exact ih.elim (fun ⟨B, hX, hx⟩ => Or.inl ⟨B.comp (.semiLeft .hole Y₂), by simp [hX],
        by simp [← hx]⟩) (fun ⟨_, _, _, hEq, _, _⟩ => nomatch hEq)
    | @semiRight Y₁ _ _ _ _ ih =>
      exact ih.elim (fun ⟨B, hX, hx⟩ => Or.inl ⟨B.comp (.semiRight Y₁ .hole), by simp [hX],
        by simp [← hx]⟩) (fun ⟨_, _, _, hEq, _, _⟩ => nomatch hEq)
    | @commaLeft _ Y₂ _ _ _ ih =>
      exact ih.elim (fun ⟨B, hX, hx⟩ => Or.inl ⟨B.comp (.commaLeft .hole Y₂), by simp [hX],
        by simp [← hx]⟩) (fun ⟨_, _, _, hEq, _, _⟩ => nomatch hEq)
    | @commaRight Y₁ _ _ _ _ ih =>
      exact ih.elim (fun ⟨B, hX, hx⟩ => Or.inl ⟨B.comp (.commaRight Y₁ .hole), by simp [hX],
        by simp [← hx]⟩) (fun ⟨_, _, _, hEq, _, _⟩ => nomatch hEq)
    | @conjLeft _ A₂ _ _ _ ih => simpa using stepFormulaCtxRSeq (.conjLeft .hole A₂) ih rfl
    | @conjRight A₁ _ _ _ _ ih => simpa using stepFormulaCtxRSeq (.conjRight A₁ .hole) ih rfl
    | @neg _ _ _ _ ih => simpa using stepFormulaCtxRSeq (.neg .hole) ih rfl
    | @disjLeft _ A₂ _ _ _ ih => simpa using stepFormulaCtxRSeq (.disjLeft .hole A₂) ih rfl
    | @disjRight A₁ _ _ _ _ ih => simpa using stepFormulaCtxRSeq (.disjRight A₁ .hole) ih rfl
    | @impLeft _ A₂ _ _ _ ih => simpa using stepFormulaCtxRSeq (.impLeft .hole A₂) ih rfl
    | @impRight A₁ _ _ _ _ ih => simpa using stepFormulaCtxRSeq (.impRight A₁ .hole) ih rfl
    | @fusionLeft _ A₂ _ _ _ ih => simpa using stepFormulaCtxRSeq (.fusionLeft .hole A₂) ih rfl
    | @fusionRight A₁ _ _ _ _ ih => simpa using stepFormulaCtxRSeq (.fusionRight A₁ .hole) ih rfl
  · rintro (⟨B, rfl, rfl⟩ | ⟨B, F, A, rfl, rfl, rfl⟩)
    exacts [B.fallsUnder_fill Y, B.fallsUnder_fill_formulaCtx F A]
private lemma fallsUnder_atomic_iff_exists_formulaCtx {Y : Bunch} {A : Formula} {x : RSeq} :
    FallsUnder Y x (.atomic A) ↔
      ∃ (F : FormulaCtx) (D : Formula), Y = .atomic D ∧ F.fill D = A ∧ F.holeRSeq = x := by
  rw [fallsUnder_iff_ctx]
  refine ⟨?_, fun ⟨F, D, hY, hF, hx⟩ => Or.inr ⟨.hole, F, D, hY, by simp [hF], by simp [hx]⟩⟩
  rintro (⟨B, hfill, hx⟩ | ⟨B, F, D, rfl, hfill, hx⟩)
  · subst hx
    cases B with
    | hole => exact ⟨.hole, A, hfill, rfl, rfl⟩
    | _ => nomatch hfill
  · subst hx
    cases B with
    | hole => exact ⟨F, D, rfl, Bunch.atomic.inj hfill, by simp⟩
    | _ => nomatch hfill

private lemma memNode_root_rseqParsingTreeAt (X : Bunch) (k : RSeq) :
    (X.rseqParsingTreeAt k).MemNode X k := by
  have hE := X.rootExpr_rseqParsingTreeAt k
  have hS := X.rootSeq_rseqParsingTreeAt k
  cases h : X.rseqParsingTreeAt k with
  | node _ _ cs =>
      rw [h] at hE hS
      exact hE ▸ hS ▸ .here cs

private lemma memNode_two {Y E Z : Bunch} {k m : RSeq} {T₁ T₂ : RSeqTree}
    (hm : (RSeqTree.node E k [T₁, T₂]).MemNode Y m) (hZ : FallsUnder E k Z)
    (h₁ : T₁.MemNode Y m → FallsUnder Y m Z) (h₂ : T₂.MemNode Y m → FallsUnder Y m Z) :
    FallsUnder Y m Z := by
  rw [RSeqTree.memNode_node_iff] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨_, h, hc⟩
  · exact hZ
  · rcases List.mem_cons.1 h with rfl | h'
    exacts [h₁ hc, h₂ (List.mem_singleton.1 h' ▸ hc)]

private lemma fallsUnder_of_memNode_formula {Y Z : Bunch} {m : RSeq} :
    ∀ (A : Formula) (k : RSeq),
      FallsUnder (.atomic A) k Z → (A.rseqParsingTreeAt k).MemNode Y m → FallsUnder Y m Z
  | .atom _, _, hZ, hm => by
    rw [Formula.rseqParsingTreeAt, RSeqTree.memNode_node_iff] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨_, h, _⟩
    · exact hZ
    · nomatch h
  | .neg A, _, hZ, hm => by
    rw [Formula.rseqParsingTreeAt, RSeqTree.memNode_node_iff] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨_, h, hc⟩
    exacts [hZ, fallsUnder_of_memNode_formula A _ hZ.neg (List.mem_singleton.1 h ▸ hc)]
  | .conj A B, k, hZ, hm => memNode_two hm hZ
      (fallsUnder_of_memNode_formula A k hZ.conjLeft)
      (fallsUnder_of_memNode_formula B k hZ.conjRight)
  | .disj A B, k, hZ, hm => memNode_two hm hZ
      (fallsUnder_of_memNode_formula A k hZ.disjLeft)
      (fallsUnder_of_memNode_formula B k hZ.disjRight)
  | .imp A B, _, hZ, hm => memNode_two hm hZ
      (fallsUnder_of_memNode_formula A _ hZ.impLeft)
      (fallsUnder_of_memNode_formula B _ hZ.impRight)
  | .fusion A B, _, hZ, hm => memNode_two hm hZ
      (fallsUnder_of_memNode_formula A _ hZ.fusionLeft)
      (fallsUnder_of_memNode_formula B _ hZ.fusionRight)
private lemma fallsUnder_of_memNode_bunch {Y Z : Bunch} {m : RSeq} :
    ∀ (X : Bunch) (k : RSeq),
      FallsUnder X k Z → (X.rseqParsingTreeAt k).MemNode Y m → FallsUnder Y m Z
  | .atomic A, k, hZ, hm => fallsUnder_of_memNode_formula A k hZ hm
  | .comma X₁ X₂, k, hZ, hm => memNode_two hm hZ
      (fallsUnder_of_memNode_bunch X₁ k hZ.commaLeft)
      (fallsUnder_of_memNode_bunch X₂ k hZ.commaRight)
  | .semi X₁ X₂, _, hZ, hm => memNode_two hm hZ
      (fallsUnder_of_memNode_bunch X₁ _ hZ.semiLeft)
      (fallsUnder_of_memNode_bunch X₂ _ hZ.semiRight)
private lemma memNode_formulaCtx_fill (A : Formula) :
    ∀ (F : FormulaCtx) (k : RSeq),
      ((F.fill A).rseqParsingTreeAt k).MemNode (.atomic A) (red (F.holeRSeq.1 ++ k.1))
  | .hole, k => by
    have h := memNode_root_rseqParsingTreeAt (.atomic A) k
    simpa [Bunch.rseqParsingTreeAt] using h
  | .neg C, k => .child (.head _)
      ((red_append_assoc C.holeRSeq.1 [.n] k.1).symm ▸ memNode_formulaCtx_fill A C _)
  | .conjLeft C _, k | .disjLeft C _, k => .child (.head _) (memNode_formulaCtx_fill A C k)
  | .conjRight _ C, k | .disjRight _ C, k =>
      .child (.tail _ (.head _)) (memNode_formulaCtx_fill A C k)
  | .impLeft C _, k => .child (.head _)
      ((red_append_assoc C.holeRSeq.1 [.l] k.1).symm ▸ memNode_formulaCtx_fill A C _)
  | .impRight _ C, k => .child (.tail _ (.head _))
      ((red_append_assoc C.holeRSeq.1 [.r] k.1).symm ▸ memNode_formulaCtx_fill A C _)
  | .fusionLeft C _, k => .child (.head _)
      ((red_append_assoc C.holeRSeq.1 [.lam] k.1).symm ▸ memNode_formulaCtx_fill A C _)
  | .fusionRight _ C, k => .child (.tail _ (.head _))
      ((red_append_assoc C.holeRSeq.1 [.rho] k.1).symm ▸ memNode_formulaCtx_fill A C _)
private lemma memNode_bunchCtx_lift {Z W : Bunch} {m : RSeq} :
    ∀ (B : BunchCtx) (k : RSeq),
      (Z.rseqParsingTreeAt (red (B.holeRSeq.1 ++ k.1))).MemNode W m →
      ((B.fill Z).rseqParsingTreeAt k).MemNode W m
  | .hole, _, h => by simpa using h
  | .commaLeft C _, k, h => .child (.head _) (memNode_bunchCtx_lift C k h)
  | .commaRight _ C, k, h => .child (.tail _ (.head _)) (memNode_bunchCtx_lift C k h)
  | .semiLeft C _, _, h => .child (.head _) (memNode_bunchCtx_lift C _ (red_append_assoc _ _ _ ▸ h))
  | .semiRight _ C, _, h =>
      .child (.tail _ (.head _)) (memNode_bunchCtx_lift C _ (red_append_assoc _ _ _ ▸ h))
/-- Node membership in `rseqParsingTree X` coincides with `FallsUnder`. -/
@[simp, grind =] theorem memNode_rseqParsingTree_iff (Y X : Bunch) (x : RSeq) :
    (rseqParsingTree X).MemNode Y x ↔ FallsUnder Y x X := by
  refine ⟨fallsUnder_of_memNode_bunch X epsRSeq (.root X), fun h => ?_⟩
  rcases fallsUnder_iff_ctx.1 h with ⟨B, rfl, rfl⟩ | ⟨B, F, A, rfl, rfl, rfl⟩
  · exact memNode_bunchCtx_lift B epsRSeq (by simpa using memNode_root_rseqParsingTreeAt Y _)
  · refine memNode_bunchCtx_lift B epsRSeq ?_
    simpa [Bunch.rseqParsingTreeAt] using memNode_formulaCtx_fill A F B.holeRSeq

/-- The canonical `rseqParsingTree X` is a valid $\mathsf{rseq}$-annotated parsing tree for `X`. -/
theorem isRSeqParsingTree_rseqParsingTree (X : Bunch) :
    IsRSeqParsingTree X (rseqParsingTree X) := by
  refine ⟨rootExpr_rseqParsingTree X, rootSeq_rseqParsingTree X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X₁ X₂ x h
    simp only [memNode_rseqParsingTree_iff] at h ⊢
    exact ⟨h.semiLeft, h.semiRight⟩
  · intro X₁ X₂ x h
    simp only [memNode_rseqParsingTree_iff] at h ⊢
    exact ⟨h.commaLeft, h.commaRight⟩
  · intro A B x h
    simp only [memNode_rseqParsingTree_iff] at h ⊢
    exact ⟨h.conjLeft, h.conjRight⟩
  · intro A x h
    simp only [memNode_rseqParsingTree_iff] at h ⊢
    exact h.neg
  · intro A B x h
    simp only [memNode_rseqParsingTree_iff] at h ⊢
    exact ⟨h.disjLeft, h.disjRight⟩
  · intro A B x h
    simp only [memNode_rseqParsingTree_iff] at h ⊢
    exact ⟨h.impLeft, h.impRight⟩
  · intro A B x h
    simp only [memNode_rseqParsingTree_iff] at h ⊢
    exact ⟨h.fusionLeft, h.fusionRight⟩

/-- `FallsUnder Y x X` holds if and only if `(Y, x)` occurs in every $\mathsf{rseq}$-annotated
parsing tree for `X`. -/
theorem fallsUnder_iff_forall_rseqParsingTree {Y X : Bunch} {x : RSeq} :
    FallsUnder Y x X ↔ ∀ T : RSeqTree, IsRSeqParsingTree X T → T.MemNode Y x := by
  refine ⟨fun h T hTree => ?_, fun h => (memNode_rseqParsingTree_iff Y X x).1
      (h (rseqParsingTree X) (isRSeqParsingTree_rseqParsingTree X))⟩
  rcases hTree with ⟨hE, hS, hSemi, hComma, hConj, hNeg, hDisj, hImp, hFus⟩
  induction h with
  | root =>
    cases T with
    | node _ _ cs =>
      cases hE
      cases hS
      exact .here cs
  | semiLeft _ ih => exact (hSemi _ _ _ (ih hE)).1 | semiRight _ ih => exact (hSemi _ _ _ (ih hE)).2
  | commaLeft _ ih => exact (hComma _ _ _ (ih hE)).1
  | commaRight _ ih => exact (hComma _ _ _ (ih hE)).2
  | conjLeft _ ih => exact (hConj _ _ _ (ih hE)).1 | conjRight _ ih => exact (hConj _ _ _ (ih hE)).2
  | neg _ ih => exact hNeg _ _ (ih hE)
  | disjLeft _ ih => exact (hDisj _ _ _ (ih hE)).1 | disjRight _ ih => exact (hDisj _ _ _ (ih hE)).2
  | impLeft _ ih => exact (hImp _ _ _ (ih hE)).1 | impRight _ ih => exact (hImp _ _ _ (ih hE)).2
  | fusionLeft _ ih => exact (hFus _ _ _ (ih hE)).1
  | fusionRight _ ih => exact (hFus _ _ _ (ih hE)).2

/-- Formula-level `FallsUnder` wrapper on `Formula` ($\mathcal{L}$). -/
def Formula.FallsUnder (B : Formula) (x : RSeq) (A : Formula) : Prop :=
  Papers.arxiv_2409_10418.FallsUnder (.atomic B) x (.atomic A)
theorem Formula.fallsUnder_def (B : Formula) (x : RSeq) (A : Formula) :
    B.FallsUnder x A ↔ Papers.arxiv_2409_10418.FallsUnder (.atomic B) x (.atomic A) := Iff.rfl
@[simp, grind =] theorem Formula.fallsUnder_iff (B : Formula) (x : RSeq) (A : Formula) :
    B.FallsUnder x A ↔ Papers.arxiv_2409_10418.FallsUnder (.atomic B) x (.atomic A) := Iff.rfl

/-- Equivalence of `Formula.FallsUnder` with one-hole `FormulaCtx` decomposition. -/
theorem Formula.fallsUnder_iff_ctx {B A : Formula} {x : RSeq} :
    B.FallsUnder x A ↔ ∃ F : FormulaCtx, F.fill B = A ∧ F.holeRSeq = x := by
  rw [Formula.fallsUnder_iff, fallsUnder_atomic_iff_exists_formulaCtx]
  refine ⟨fun ⟨F, D, hEq, hF, hx⟩ => ?_, fun ⟨F, hF, hx⟩ => ⟨F, B, rfl, hF, hx⟩⟩
  cases hEq
  exact ⟨F, hF, hx⟩

/-- Two bunches $\mathsf{rseq}$-share a variable if some atom `p` falls under the same reduced
sequence `x` in both `X` and `Y`. -/
def Bunch.RSeqSharesVar (X Y : Bunch) : Prop :=
  ∃ (p : Atom) (x : RSeq),
    FallsUnder (.atomic (.atom p)) x X ∧ FallsUnder (.atomic (.atom p)) x Y
theorem Bunch.rseqSharesVar_def (X Y : Bunch) :
    X.RSeqSharesVar Y ↔ ∃ (p : Atom) (x : RSeq),
      FallsUnder (.atomic (.atom p)) x X ∧ FallsUnder (.atomic (.atom p)) x Y := Iff.rfl

/-- Every $\mathsf{rseq}$-shared variable between two bunches is a shared variable (`SharesVar`). -/
theorem Bunch.RSeqSharesVar.sharesVar {X Y : Bunch} (h : X.RSeqSharesVar Y) :
    X.SharesVar Y := by
  rcases h with ⟨p, x, hX, hY⟩
  exact (Bunch.sharesVar_def X Y).2
    ⟨p, (Bunch.occursVar_def p X).2 hX.isSubexpr, (Bunch.occursVar_def p Y).2 hY.isSubexpr⟩

/-- An atom `p` occurs in a bunch `X` if and only if `p` falls under some `x : RSeq` in `X`. -/
theorem Bunch.occursVar_iff_exists_fallsUnder (p : Atom) (X : Bunch) :
    X.OccursVar p ↔ ∃ x : RSeq, FallsUnder (.atomic (.atom p)) x X := by
  refine ⟨fun h => ?_, fun ⟨_, hx⟩ => (Bunch.occursVar_def p X).2 hx.isSubexpr⟩
  rw [Bunch.occursVar_def, isSubexpr_def] at h
  rcases h with ⟨n, hn⟩
  rcases occursAtDepth_iff_ctx.1 hn with ⟨B, rfl, _⟩ | ⟨B, F, D, hAt, rfl, _⟩
  · exact ⟨B.holeRSeq, B.fallsUnder_fill _⟩
  · cases hAt
    exact ⟨_, B.fallsUnder_fill_formulaCtx F _⟩

/-! ### 2. $\mathsf{rseq}$-Substitutions, Shifted Substitutions, and Context Compatibility -/

/-- An $\mathsf{rseq}$-substitution $\sigma : \mathsf{rseq} \times \mathsf{At} \to \mathcal{L}$. -/
abbrev RSeqSubst : Type := RSeq → Atom → Formula

namespace RSeqSubst

/-- Recursive extension of an $\mathsf{rseq}$-substitution $\sigma$ to formulas $\mathcal{L}$. -/
def applyFormula (σ : RSeqSubst) : RSeq → Formula → Formula
  | x, .atom p => σ x p | x, .neg A => .neg (σ.applyFormula (red ([.n] ++ x.1)) A)
  | x, .conj A B => .conj (σ.applyFormula x A) (σ.applyFormula x B)
  | x, .disj A B => .disj (σ.applyFormula x A) (σ.applyFormula x B)
  | x, .imp A B =>
      .imp (σ.applyFormula (red ([.l] ++ x.1)) A) (σ.applyFormula (red ([.r] ++ x.1)) B)
  | x, .fusion A B =>
      .fusion (σ.applyFormula (red ([.lam] ++ x.1)) A) (σ.applyFormula (red ([.rho] ++ x.1)) B)

/-- Recursive extension of an $\mathsf{rseq}$-substitution $\sigma$ to bunches $\mathcal{B}$. -/
def applyBunch (σ : RSeqSubst) : RSeq → Bunch → Bunch
  | x, .atomic A => .atomic (σ.applyFormula x A)
  | x, .comma X Y => .comma (σ.applyBunch x X) (σ.applyBunch x Y)
  | x, .semi X Y =>
      .semi (σ.applyBunch (red ([.lam] ++ x.1)) X) (σ.applyBunch (red ([.rho] ++ x.1)) Y)

section
variable (σ : RSeqSubst) (x : RSeq) (p : Atom) (A B : Formula) (X Y : Bunch)
@[simp, grind =] theorem applyFormula_atom : σ.applyFormula x (.atom p) = σ x p := rfl
@[simp, grind =] theorem applyFormula_conj :
    σ.applyFormula x (.conj A B) = .conj (σ.applyFormula x A) (σ.applyFormula x B) := rfl
@[simp, grind =] theorem applyFormula_disj :
    σ.applyFormula x (.disj A B) = .disj (σ.applyFormula x A) (σ.applyFormula x B) := rfl
@[simp, grind =] theorem applyFormula_neg :
    σ.applyFormula x (.neg A) = .neg (σ.applyFormula (red ([.n] ++ x.1)) A) := rfl
@[simp, grind =] theorem applyFormula_imp : σ.applyFormula x (.imp A B) =
    .imp (σ.applyFormula (red ([.l] ++ x.1)) A) (σ.applyFormula (red ([.r] ++ x.1)) B) := rfl
@[simp, grind =] theorem applyFormula_fusion : σ.applyFormula x (.fusion A B) =
    .fusion (σ.applyFormula (red ([.lam] ++ x.1)) A)
      (σ.applyFormula (red ([.rho] ++ x.1)) B) := rfl
@[simp, grind =] theorem applyBunch_atomic :
    σ.applyBunch x (.atomic A) = .atomic (σ.applyFormula x A) := rfl
@[simp, grind =] theorem applyBunch_comma :
    σ.applyBunch x (.comma X Y) = .comma (σ.applyBunch x X) (σ.applyBunch x Y) := rfl
@[simp, grind =] theorem applyBunch_semi : σ.applyBunch x (.semi X Y) =
    .semi (σ.applyBunch (red ([.lam] ++ x.1)) X) (σ.applyBunch (red ([.rho] ++ x.1)) Y) := rfl
end

/-- Action of an $\mathsf{rseq}$-substitution $\sigma$ on a one-hole formula context. -/
def applyFormulaCtx (σ : RSeqSubst) : RSeq → FormulaCtx → FormulaCtx
  | _, .hole => .hole | w, .neg C => .neg (σ.applyFormulaCtx (red ([.n] ++ w.1)) C)
  | w, .conjLeft C B => .conjLeft (σ.applyFormulaCtx w C) (σ.applyFormula w B)
  | w, .conjRight A C => .conjRight (σ.applyFormula w A) (σ.applyFormulaCtx w C)
  | w, .disjLeft C B => .disjLeft (σ.applyFormulaCtx w C) (σ.applyFormula w B)
  | w, .disjRight A C => .disjRight (σ.applyFormula w A) (σ.applyFormulaCtx w C)
  | w, .impLeft C B =>
      .impLeft (σ.applyFormulaCtx (red ([.l] ++ w.1)) C) (σ.applyFormula (red ([.r] ++ w.1)) B)
  | w, .impRight A C =>
      .impRight (σ.applyFormula (red ([.l] ++ w.1)) A) (σ.applyFormulaCtx (red ([.r] ++ w.1)) C)
  | w, .fusionLeft C B => .fusionLeft (σ.applyFormulaCtx (red ([.lam] ++ w.1)) C)
      (σ.applyFormula (red ([.rho] ++ w.1)) B)
  | w, .fusionRight A C => .fusionRight (σ.applyFormula (red ([.lam] ++ w.1)) A)
      (σ.applyFormulaCtx (red ([.rho] ++ w.1)) C)

/-- Action of an $\mathsf{rseq}$-substitution $\sigma$ on a one-hole bunch context. -/
def applyBunchCtx (σ : RSeqSubst) : RSeq → BunchCtx → BunchCtx
  | _, .hole => .hole | w, .commaLeft C Y => .commaLeft (σ.applyBunchCtx w C) (σ.applyBunch w Y)
  | w, .commaRight X C => .commaRight (σ.applyBunch w X) (σ.applyBunchCtx w C)
  | w, .semiLeft C Y =>
      .semiLeft (σ.applyBunchCtx (red ([.lam] ++ w.1)) C) (σ.applyBunch (red ([.rho] ++ w.1)) Y)
  | w, .semiRight X C =>
      .semiRight (σ.applyBunch (red ([.lam] ++ w.1)) X) (σ.applyBunchCtx (red ([.rho] ++ w.1)) C)

@[simp, grind =] theorem holeRSeq_applyFormulaCtx (σ : RSeqSubst) (w : RSeq) (C : FormulaCtx) :
    (σ.applyFormulaCtx w C).holeRSeq = C.holeRSeq := by
  induction C generalizing w <;> simp [applyFormulaCtx, *]

@[simp, grind =] theorem holeRSeq_applyBunchCtx (σ : RSeqSubst) (w : RSeq) (Y : BunchCtx) :
    (σ.applyBunchCtx w Y).holeRSeq = Y.holeRSeq := by
  induction Y generalizing w <;> simp [applyBunchCtx, *]

/-- Context-substitution compatibility on formulas: applying $\sigma^{\overline{w}}$ to
$C(\underline{A})$ replaces the highlighted occurrence falling under
$\overline{x} = C.\mathrm{holeRSeq}$ by $\sigma^{\mathsf{red}(\overline{x}\overline{w})}(A)$. -/
theorem applyFormula_fill (σ : RSeqSubst) (w : RSeq) (C : FormulaCtx) (A : Formula) :
    σ.applyFormula w (C.fill A) =
      (σ.applyFormulaCtx w C).fill (σ.applyFormula (red (C.holeRSeq.1 ++ w.1)) A) := by
  induction C generalizing w <;> simp [applyFormulaCtx, *]

/-- Context-substitution compatibility on bunches: applying $\sigma^{\overline{w}}$ to
$Y(\underline{X})$ replaces the highlighted occurrence falling under
$\overline{x} = Y.\mathrm{holeRSeq}$ by $\sigma^{\mathsf{red}(\overline{x}\overline{w})}(X)$. -/
theorem applyBunch_fill (σ : RSeqSubst) (w : RSeq) (Y : BunchCtx) (X : Bunch) :
    σ.applyBunch w (Y.fill X) =
      (σ.applyBunchCtx w Y).fill (σ.applyBunch (red (Y.holeRSeq.1 ++ w.1)) X) := by
  induction Y generalizing w <;> simp [applyBunchCtx, *]

/-- Combined bunch-and-formula context compatibility for `RSeqSubst`. -/
theorem applyBunch_fill_formulaCtx (σ : RSeqSubst) (w : RSeq) (B : BunchCtx) (F : FormulaCtx)
    (A : Formula) : σ.applyBunch w (B.fill (.atomic (F.fill A))) =
      (σ.applyBunchCtx w B).fill (.atomic ((σ.applyFormulaCtx (red (B.holeRSeq.1 ++ w.1)) F).fill
        (σ.applyFormula (red ((red (F.holeRSeq.1 ++ B.holeRSeq.1)).1 ++ w.1)) A))) := by
  rw [applyBunch_fill, applyBunch_atomic, applyFormula_fill, red_append_assoc]

/-- Action of an $\mathsf{rseq}$-substitution $\sigma$ on a `SubexprCtx`. -/
def applySubexprCtx (σ : RSeqSubst) (w : RSeq) : SubexprCtx → SubexprCtx
  | .bunchHole B => .bunchHole (σ.applyBunchCtx w B)
  | .formulaHole B F =>
      .formulaHole (σ.applyBunchCtx w B) (σ.applyFormulaCtx (red (B.holeRSeq.1 ++ w.1)) F)

/-- Context-substitution compatibility stated uniformly on `SubexprCtx`. -/
theorem applyBunch_fillFormula_subexprCtx (σ : RSeqSubst) (w : RSeq)
    (S : SubexprCtx) (A : Formula) :
    σ.applyBunch w (S.fillFormula A) =
      (σ.applySubexprCtx w S).fillFormula (σ.applyFormula (red (S.rseq.1 ++ w.1)) A) := by
  cases S with
  | bunchHole B => simp [applySubexprCtx, applyBunch_fill]
  | formulaHole B F => simp [applySubexprCtx, applyBunch_fill_formulaCtx]
private lemma step_var {X Y : Bunch} {w : RSeq} {σ : RSeqSubst} {q : Atom} {s : Seq}
    (ex : ∃ p z, FallsUnder (.atomic (.atom p)) z Y ∧ σ (red (z.1 ++ (red (s ++ w.1)).1)) p =
      .atom q)
    (hY : ∀ {p z}, FallsUnder (.atomic (.atom p)) z Y →
      FallsUnder (.atomic (.atom p)) (red (z.1 ++ s)) X) :
    ∃ p x, FallsUnder (.atomic (.atom p)) x X ∧ σ (red (x.1 ++ w.1)) p = .atom q := by
  rcases ex with ⟨p, z, hz, hσ⟩
  exact ⟨p, _, hY hz, by rwa [red_append_assoc]⟩

/-- Variable-occurrence characterization for atomic $\mathsf{rseq}$-substitutions on formulas. -/
theorem occursVar_applyFormula_iff {σ : RSeqSubst} (hAtom : ∀ x p, ∃ q, σ x p = .atom q)
    (w : RSeq) (A : Formula) (q : Atom) : (σ.applyFormula w A).OccursVar q ↔
      ∃ p x, FallsUnder (.atomic (.atom p)) x (.atomic A) ∧ σ (red (x.1 ++ w.1)) p = .atom q := by
  refine ⟨fun h => ?_, fun ⟨p, x, hF, hEq⟩ => ?_⟩
  · induction A generalizing w with
    | atom p =>
      rcases hAtom w p with ⟨q', hq'⟩
      rw [applyFormula_atom, hq', Formula.occursVar_atom] at h
      exact ⟨p, epsRSeq, .root _, by simpa [h] using hq'⟩
    | neg _ ih => exact step_var (ih _ h) fun hz => hz.trans (FallsUnder.neg (.root _))
    | conj _ _ ihA ihB =>
      exact h.elim
        (fun hA => step_var (s := []) (by simpa using ihA w hA) fun hz =>
          hz.trans (FallsUnder.conjLeft (.root _)))
        (fun hB => step_var (s := []) (by simpa using ihB w hB) fun hz =>
          hz.trans (FallsUnder.conjRight (.root _)))
    | disj _ _ ihA ihB =>
      exact h.elim
        (fun hA => step_var (s := []) (by simpa using ihA w hA) fun hz =>
          hz.trans (FallsUnder.disjLeft (.root _)))
        (fun hB => step_var (s := []) (by simpa using ihB w hB) fun hz =>
          hz.trans (FallsUnder.disjRight (.root _)))
    | imp _ _ ihA ihB =>
      exact h.elim
        (fun hA => step_var (ihA _ hA) fun hz => hz.trans (FallsUnder.impLeft (.root _)))
        (fun hB => step_var (ihB _ hB) fun hz => hz.trans (FallsUnder.impRight (.root _)))
    | fusion _ _ ihA ihB =>
      exact h.elim
        (fun hA => step_var (ihA _ hA) fun hz => hz.trans (FallsUnder.fusionLeft (.root _)))
        (fun hB => step_var (ihB _ hB) fun hz => hz.trans (FallsUnder.fusionRight (.root _)))
  · rcases Formula.fallsUnder_iff_ctx.1 hF with ⟨F, rfl, rfl⟩
    rw [← Bunch.occursVar_atomic, applyFormula_fill, applyFormula_atom, hEq,
      Bunch.occursVar_iff_exists_fallsUnder]
    exact ⟨_, FormulaCtx.fallsUnder_fill _ (.atom q)⟩

/-- Variable-occurrence characterization for atomic $\mathsf{rseq}$-substitutions on bunches. -/
theorem occursVar_applyBunch_iff {σ : RSeqSubst}
    (hAtom : ∀ x p, ∃ q, σ x p = .atom q) (w : RSeq) (X : Bunch) (q : Atom) :
    (σ.applyBunch w X).OccursVar q ↔
      ∃ (p : Atom) (x : RSeq),
        FallsUnder (.atomic (.atom p)) x X ∧ σ (red (x.1 ++ w.1)) p = .atom q := by
  refine ⟨fun h => ?_, fun ⟨p, x, hF, hEq⟩ => ?_⟩
  · induction X generalizing w with
    | atomic A =>
      rw [applyBunch_atomic, Bunch.occursVar_atomic] at h
      exact (occursVar_applyFormula_iff hAtom w A q).1 h
    | comma _ _ ih₁ ih₂ =>
      rw [applyBunch_comma, Bunch.occursVar_comma] at h
      exact h.elim
        (fun h₁ => step_var (s := []) (by simpa using ih₁ w h₁) fun hz =>
          hz.trans (FallsUnder.commaLeft (.root _)))
        (fun h₂ => step_var (s := []) (by simpa using ih₂ w h₂) fun hz =>
          hz.trans (FallsUnder.commaRight (.root _)))
    | semi _ _ ih₁ ih₂ =>
      rw [applyBunch_semi, Bunch.occursVar_semi] at h
      exact h.elim
        (fun h₁ => step_var (ih₁ _ h₁) fun hz => hz.trans (FallsUnder.semiLeft (.root _)))
        (fun h₂ => step_var (ih₂ _ h₂) fun hz => hz.trans (FallsUnder.semiRight (.root _)))
  · rcases fallsUnder_iff_ctx.1 hF with ⟨B, rfl, rfl⟩ | ⟨B, F, D, hAt, rfl, rfl⟩
    · rw [applyBunch_fill, applyBunch_atomic, applyFormula_atom, hEq,
        Bunch.occursVar_iff_exists_fallsUnder]
      exact ⟨_, BunchCtx.fallsUnder_fill _ (.atomic (.atom q))⟩
    · cases hAt
      rw [applyBunch_fill_formulaCtx, applyFormula_atom, hEq,
        Bunch.occursVar_iff_exists_fallsUnder]
      exact ⟨_, BunchCtx.fallsUnder_fill_formulaCtx _ _ (.atom q)⟩

/-- Shifted $\mathsf{rseq}$-substitution $\sigma_{\overline{w} \mapsto \overline{y}}$: sends
`(x, p)` to `σ (red (z ++ y)) p` whenever some `z : Seq` satisfies `ReducesTo (z ++ w) x`, and to
`σ x p` otherwise. -/
noncomputable def shift (σ : RSeqSubst) (w y : RSeq) : RSeqSubst := fun x p =>
  @dite Formula (∃ z : Seq, ReducesTo (z ++ w.1) x.1) (Classical.propDecidable _)
    (fun h => σ (red (Classical.choose h ++ y.1)) p) (fun _ => σ x p)

/-- Well-definedness of `RSeqSubst.shift`: for any `z : Seq` with `ReducesTo (z ++ w) x`, the value
`(σ.shift w y) x p` equals `σ (red (z ++ y)) p` independently of the choice of `z`. -/
theorem shift_apply_of_reducesTo (σ : RSeqSubst) {w y x : RSeq} {z : Seq}
    (hz : ReducesTo (z ++ w.1) x.1) (p : Atom) : (σ.shift w y) x p = σ (red (z ++ y.1)) p := by
  dsimp only [shift]
  split
  · next hex =>
    have hred : red (Classical.choose hex ++ w.1) = red (z ++ w.1) :=
      ((reducesTo_iff_red_eq _ x).1 (Classical.choose_spec hex)).trans
        ((reducesTo_iff_red_eq _ x).1 hz).symm
    rw [red_append_congr_left hred y.1]
  · next hnot => exact False.elim (hnot ⟨z, hz⟩)

/-- Fallback evaluation of `RSeqSubst.shift` when no `z` satisfies `ReducesTo (z ++ w) x`. -/
theorem shift_apply_of_not_exists (σ : RSeqSubst) {w y x : RSeq}
    (h : ¬ ∃ z : Seq, ReducesTo (z ++ w.1) x.1) (p : Atom) : (σ.shift w y) x p = σ x p := by
  dsimp only [shift]
  split
  · next hex => exact False.elim (h hex)
  · rfl

/-- Worked shift calculation: $\sigma^r_{\varepsilon \mapsto \lambda}(p) = \sigma^\varepsilon(p)$.
-/
theorem shift_eps_lam_apply_r (σ : RSeqSubst) (p : Atom) :
    (σ.shift epsRSeq SeqSym.lam.toRSeq) SeqSym.r.toRSeq p = σ epsRSeq p :=
  (σ.shift_apply_of_reducesTo (w := epsRSeq) (y := SeqSym.lam.toRSeq) (x := SeqSym.r.toRSeq)
    (z := [.r]) (reducesTo_refl [.r]) p).trans (congrFun (congrArg σ (Subtype.ext rfl)) p)

/-- Worked shift calculation:
$\sigma^{\mathsf{red}(\overline{x}\lambda)}_{\lambda \mapsto \varepsilon}(p) =
\sigma^{\overline{x}}(p)$. -/
theorem shift_lam_eps_apply_append_lam (σ : RSeqSubst) (x : RSeq) (p : Atom) :
    (σ.shift SeqSym.lam.toRSeq epsRSeq) (red (x.1 ++ [.lam])) p = σ x p := by
  simpa using σ.shift_apply_of_reducesTo (w := SeqSym.lam.toRSeq) (y := epsRSeq)
    (x := red (x.1 ++ [.lam])) (z := x.1) (reducesTo_redSeq (x.1 ++ [.lam])) p

/-- Worked shift calculation: $\sigma^\rho_{\lambda \mapsto \varepsilon}(p) = \sigma^l(p)$. -/
theorem shift_lam_eps_apply_rho (σ : RSeqSubst) (p : Atom) :
    (σ.shift SeqSym.lam.toRSeq epsRSeq) SeqSym.rho.toRSeq p = σ SeqSym.l.toRSeq p := by
  simpa using σ.shift_apply_of_reducesTo (w := SeqSym.lam.toRSeq) (y := epsRSeq)
    (x := SeqSym.rho.toRSeq) (z := [.l]) (.single (.l_lam [] [])) p

private lemma reducesTo_cons_red {z : Seq} {w x : RSeq} (c : SeqSym)
    (hz : ReducesTo (z ++ w.1) x.1) : ReducesTo (([c] ++ z) ++ w.1) (red ([c] ++ x.1)).1 := by
  rw [List.append_assoc]
  exact (hz.cons c).trans (reducesTo_redSeq ([c] ++ x.1))

private lemma red_cons_append_eq (c : SeqSym) (z y : Seq) :
    red (([c] ++ z) ++ y) = red ([c] ++ (red (z ++ y)).1) := by
  apply Subtype.ext
  simp only [coe_red]
  rw [List.append_assoc, redSeq_append_right]
/-- Formula-shift identity: if `ReducesTo (z ++ w) x`, then
`(σ.shift w y).applyFormula x A = σ.applyFormula (red (z ++ y)) A`. -/
theorem shift_applyFormula_of_reducesTo (σ : RSeqSubst) {w y x : RSeq} {z : Seq}
    (hz : ReducesTo (z ++ w.1) x.1) (A : Formula) :
    (σ.shift w y).applyFormula x A = σ.applyFormula (red (z ++ y.1)) A := by
  induction A generalizing x z with
  | atom p => exact σ.shift_apply_of_reducesTo hz p
  | conj _ _ ihA ihB | disj _ _ ihA ihB => simp [ihA hz, ihB hz]
  | neg _ ih =>
    rw [applyFormula_neg, applyFormula_neg, ih (reducesTo_cons_red .n hz), red_cons_append_eq]
  | imp _ _ ihA ihB =>
    rw [applyFormula_imp, applyFormula_imp, ihA (reducesTo_cons_red .l hz),
      ihB (reducesTo_cons_red .r hz), red_cons_append_eq, red_cons_append_eq]
  | fusion _ _ ihA ihB =>
    rw [applyFormula_fusion, applyFormula_fusion, ihA (reducesTo_cons_red .lam hz),
      ihB (reducesTo_cons_red .rho hz), red_cons_append_eq, red_cons_append_eq]
/-- Bunch-shift identity: if `ReducesTo (z ++ w) x`, then
`(σ.shift w y).applyBunch x X = σ.applyBunch (red (z ++ y)) X`. -/
theorem shift_applyBunch_of_reducesTo (σ : RSeqSubst) {w y x : RSeq} {z : Seq}
    (hz : ReducesTo (z ++ w.1) x.1) (X : Bunch) :
    (σ.shift w y).applyBunch x X = σ.applyBunch (red (z ++ y.1)) X := by
  induction X generalizing x z with
  | atomic A => simp [σ.shift_applyFormula_of_reducesTo hz A]
  | comma _ _ ih₁ ih₂ => simp [ih₁ hz, ih₂ hz]
  | semi _ _ ih₁ ih₂ =>
    rw [applyBunch_semi, applyBunch_semi, ih₁ (reducesTo_cons_red .lam hz),
      ih₂ (reducesTo_cons_red .rho hz), red_cons_append_eq, red_cons_append_eq]
private lemma shift_eps_applyBunch (σ : RSeqSubst) (y : RSeq) (X : Bunch) :
    (σ.shift epsRSeq y).applyBunch epsRSeq X = σ.applyBunch y X := by
  simpa using σ.shift_applyBunch_of_reducesTo (w := epsRSeq) (y := y) (x := epsRSeq) (z := [])
    (reducesTo_refl []) X
private lemma shift_eps_applyFormula (σ : RSeqSubst) (y : RSeq) (A : Formula) :
    (σ.shift epsRSeq y).applyFormula epsRSeq A = σ.applyFormula y A := by
  simpa using σ.shift_applyFormula_of_reducesTo (w := epsRSeq) (y := y) (x := epsRSeq) (z := [])
    (reducesTo_refl []) A
private lemma shift_eps_applyFormula_sym (σ : RSeqSubst) (c : SeqSym) (y : RSeq) (A : Formula) :
    (σ.shift epsRSeq y).applyFormula c.toRSeq A = σ.applyFormula (red ([c] ++ y.1)) A :=
  σ.shift_applyFormula_of_reducesTo (w := epsRSeq) (y := y) (x := c.toRSeq) (z := [c])
    (reducesTo_refl [c]) A
end RSeqSubst

/-! ### Worked Examples on `FallsUnder`, Provability, and Non-Uniform $\mathsf{rseq}$-Substitution
-/

/-- In $(A \to B) ; ((C \to A) ; C)$, both occurrences of $A$ fall under $\rho$, both occurrences
of $C$ fall under $\rho\rho$, and $B$ falls under $\varepsilon$. -/
theorem fallsUnder_worked_example (A B C : Formula) :
    let X : Bunch := .semi (.atomic (.imp A B)) (.semi (.atomic (.imp C A)) (.atomic C))
    FallsUnder (.atomic A) SeqSym.rho.toRSeq X ∧
    (BunchCtx.semiRight (.atomic (.imp A B))
      (.semiLeft .hole (.atomic C))).fill (.atomic (FormulaCtx.impRight C .hole |>.fill A)) = X ∧
    red ((FormulaCtx.impRight C .hole).holeRSeq.1 ++
      (BunchCtx.semiRight (.atomic (.imp A B)) (.semiLeft .hole (.atomic C))).holeRSeq.1) =
        SeqSym.rho.toRSeq ∧ FallsUnder (.atomic C) (red [.rho, .rho]) X ∧
    (BunchCtx.semiRight (.atomic (.imp A B))
      (.semiLeft .hole (.atomic C))).fill (.atomic (FormulaCtx.impLeft .hole A |>.fill C)) = X ∧
    red ((FormulaCtx.impLeft .hole A).holeRSeq.1 ++
      (BunchCtx.semiRight (.atomic (.imp A B)) (.semiLeft .hole (.atomic C))).holeRSeq.1) =
        red [.rho, .rho] ∧ FallsUnder (.atomic B) epsRSeq X := by
  refine ⟨?_, rfl, Subtype.ext rfl, ?_, rfl, Subtype.ext rfl, ?_⟩
  · exact (show red ([.l] ++ (red ([.lam] ++ epsRSeq.1)).1) = SeqSym.rho.toRSeq from
      Subtype.ext rfl) ▸ FallsUnder.impLeft (FallsUnder.semiLeft (.root _))
  · exact (show red [.rho, .rho] = red ([.rho] ++ (red ([.rho] ++ epsRSeq.1)).1) from
      Subtype.ext rfl) ▸ FallsUnder.semiRight (FallsUnder.semiRight (.root _))
  · exact (show red ([.r] ++ (red ([.lam] ++ epsRSeq.1)).1) = epsRSeq from Subtype.ext rfl) ▸
      FallsUnder.impRight (FallsUnder.semiLeft (.root _))

/-- The consecution $(A \to B) ; ((C \to A) ; C) \vdash B$ is provable in $\mathbf{B}$. -/
theorem bProves_worked_example (A B C : Formula) :
    BProves ⟨.semi (.atomic (.imp A B)) (.semi (.atomic (.imp C A)) (.atomic C)), B⟩ :=
  .impE (.id (.imp A B)) (.impE (.id (.imp C A)) (.id C))

/-- Every formula $B \in \mathcal{L}$ contains at least one propositional atom falling under some
reduced sequence in `B`. -/
theorem exists_fallsUnder_atom (B : Formula) :
    ∃ (p : Atom) (x : RSeq), FallsUnder (.atomic (.atom p)) x (.atomic B) := by
  induction B with
  | atom p => exact ⟨p, epsRSeq, .root _⟩
  | neg A ih =>
    rcases ih with ⟨p, x, hx⟩
    exact ⟨p, _, hx.trans (FallsUnder.neg (.root _))⟩
  | conj A _ ihA _ =>
    rcases ihA with ⟨p, x, hx⟩
    exact ⟨p, _, hx.trans (FallsUnder.conjLeft (.root _))⟩
  | disj A _ ihA _ =>
    rcases ihA with ⟨p, x, hx⟩
    exact ⟨p, _, hx.trans (FallsUnder.disjLeft (.root _))⟩
  | imp A _ ihA _ =>
    rcases ihA with ⟨p, x, hx⟩
    exact ⟨p, _, hx.trans (FallsUnder.impLeft (.root _))⟩
  | fusion A _ ihA _ =>
    rcases ihA with ⟨p, x, hx⟩
    exact ⟨p, _, hx.trans (FallsUnder.fusionLeft (.root _))⟩

/-- For arbitrary formulas $A, B, C \in \mathcal{L}$, the antecedent and succedent of
$(A \to B) ; ((C \to A) ; C) \vdash B$ $\mathsf{rseq}$-share a propositional variable (Section 4,
line 618). -/
theorem rseqSharesVar_worked_example_formula (A B C : Formula) :
    Bunch.RSeqSharesVar
      (.semi (.atomic (.imp A B)) (.semi (.atomic (.imp C A)) (.atomic C)))
      (.atomic B) := by
  rcases exists_fallsUnder_atom B with ⟨p, x, hxB⟩
  have hBX := (fallsUnder_worked_example A B C).2.2.2.2.2.2
  have hxX : FallsUnder (.atomic (.atom p)) x
      (.semi (.atomic (.imp A B)) (.semi (.atomic (.imp C A)) (.atomic C))) := by
    simpa using hxB.trans hBX
  exact ⟨p, x, hxX, hxB⟩

/-- For atomic $B = p$, the antecedent and succedent of $(A \to p) ; ((C \to A) ; C) \vdash p$
$\mathsf{rseq}$-share $p$ at $\varepsilon$. -/
theorem rseqSharesVar_worked_example (A C : Formula) (p : Atom) :
    Bunch.RSeqSharesVar
      (.semi (.atomic (.imp A (.atom p))) (.semi (.atomic (.imp C A)) (.atomic C)))
      (.atomic (.atom p)) :=
  ⟨p, epsRSeq, (fallsUnder_worked_example A (.atom p) C).2.2.2.2.2.2, .root _⟩

/-- The consecution $(p \to p) ; p \vdash p$ is provable in $\mathbf{B}$. -/
theorem bProves_nonuniform_example (p : Atom) :
    BProves ⟨.semi (.atomic (.imp (.atom p) (.atom p))) (.atomic (.atom p)), .atom p⟩ :=
  .impE (.id _) (.id _)

/-- Concrete non-uniform $\mathsf{rseq}$-substitution mapping $(p \to p) ; p \vdash p$ to
$(p \to q) ; p \vdash q$. -/
theorem apply_nonuniform_example (p q : Atom) :
    let σ : RSeqSubst := fun x r => if x = epsRSeq ∧ r = p then .atom q else .atom r
    σ.applyBunch epsRSeq (.semi (.atomic (.imp (.atom p) (.atom p))) (.atomic (.atom p))) =
      .semi (.atomic (.imp (.atom p) (.atom q))) (.atomic (.atom p)) ∧
    σ.applyFormula epsRSeq (.atom p) = .atom q := by
  have hne : SeqSym.rho.toRSeq ≠ epsRSeq := fun h => by
    have hv := congrArg Subtype.val h
    nomatch hv
  have hrl : red [.r, .lam] = epsRSeq := Subtype.ext rfl
  have hll : red [.l, .lam] = SeqSym.rho.toRSeq := Subtype.ext rfl
  simp [hrl, hll, hne]

/-- Uniform substitution $\tau : \mathsf{At} \to \mathcal{L}$ (independent of context/sequence). -/
abbrev UniformSubst : Type := Atom → Formula

/-- Embedding of a uniform substitution into `RSeqSubst` as a sequence-constant substitution. -/
def UniformSubst.toRSeqSubst (τ : UniformSubst) : RSeqSubst := fun _ p => τ p

@[simp, grind =] theorem UniformSubst.toRSeqSubst_apply (τ : UniformSubst) (x : RSeq) (p : Atom) :
    τ.toRSeqSubst x p = τ p := rfl

/-- When $p \neq q$, no uniform substitution maps $(p \to p) ; p \vdash p$ to
$(p \to q) ; p \vdash q$, witnessing that `RSeqSubst` strictly extends `UniformSubst`
(Section 4, lines 622–623). -/
theorem not_exists_uniformSubst_nonuniform_example {p q : Atom} (hpq : p ≠ q) :
    ¬ ∃ τ : UniformSubst,
      τ.toRSeqSubst.applyBunch epsRSeq
          (.semi (.atomic (.imp (.atom p) (.atom p))) (.atomic (.atom p))) =
        .semi (.atomic (.imp (.atom p) (.atom q))) (.atomic (.atom p)) ∧
      τ.toRSeqSubst.applyFormula epsRSeq (.atom p) = .atom q := by
  rintro ⟨τ, hBunch, hSucc⟩
  have hτq : τ p = .atom q := hSucc
  have hτp : τ p = .atom p := by
    simpa using (Bunch.atomic.inj (Bunch.semi.inj hBunch).2)
  exact hpq (Formula.atom.inj (hτp.symm.trans hτq))

/-- Anti-monotonicity of substitution-invariant logic classes (Section 4, line 624): if
$C \subseteq D$ are classes of operations on `α`, then the class $L_D$ of sets closed under $D$ is
contained in the class $L_C$ of sets closed under $C$. -/
theorem invariantLogics_antitone {α : Type*} {C D : Set (α → α)} (hCD : C ⊆ D) :
    {L : Set α | ∀ f ∈ D, ∀ x ∈ L, f x ∈ L} ⊆ {L : Set α | ∀ f ∈ C, ∀ x ∈ L, f x ∈ L} :=
  fun _ hL f hf x hx => hL f (hCD hf) x hx

end Papers.arxiv_2409_10418
