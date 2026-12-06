module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Kim, "Program Synthesis is
   $\Sigma_3^0$-Complete", arXiv:2405.16997, https://arxiv.org/abs/2405.16997. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16997.Grammar

/-!
# Complete Binary Trees, Dummy Semantics, and Value Trees

This module formalizes Sections 4.1–4.3 (`4-1syntax.tex`, `4-2semantics.tex`, `4-3loops.tex`) of
Jinwoo Kim, *"Program Synthesis is $\Sigma_3^0$-Complete"* (`arXiv:2405.16997`):
* Complete binary form (`def:complete-binary-form`) with dummy syntax (`nullOp`, `nullLeaf`) and
  dummy semantics (`def:null-sem`), together with Example `ex:complete-binary-tree`,
  Theorem `thm:bin-soundness`, and Lemma `lem:complete-binary`.
* Level-order (`2i + 1`, `2i + 2`) Gödel-$\beta$ tree encoding, value trees for loop-free terms
  and 2-nested sequence value trees for loops (`Eq:sem-def`, `4-3loops.tex`), Examples
  `ex:semantic-tree`, `ex:value-tree`, and `ex:sequential`, and the exact equivalence
  `evalStmt_iff_exists_validValTree` connecting `EvalStmt` to `ValidValTree`.

## Main definitions

* `Papers.arxiv_2405_16997.BinOp`, `BinTerm`, `BinTerm.IsCompleteBinary`,
  `BinTerm.InCompleteBinaryForm`, `EvalBinAExp`, `EvalBinStmt`.
* `Papers.arxiv_2405_16997.levelOrder`, `decodeBinTermBeta`, `checkAExpValueTree`,
  `checkSeqNode`, `NestedNodeVal`, `ValidValTree`.

## Main results

* `Papers.arxiv_2405_16997.thm_bin_soundness` (`thm:bin-soundness`).
* `Papers.arxiv_2405_16997.lem_complete_binary` (`lem:complete-binary`).
* `Papers.arxiv_2405_16997.exists_decodeBinTermBeta_of_isCompleteBinary`.
* `Papers.arxiv_2405_16997.evalStmt_iff_exists_validValTree` (`4-3loops.tex`).
* Formalized witnesses for `ex:complete-binary-tree`, `ex:semantic-tree`, `ex:value-tree`, and
  `ex:sequential`.
-/

public section

open Encodable Denumerable

namespace Papers.arxiv_2405_16997

/-! ### Complete binary form and dummy semantics (`def:complete-binary-form`, `def:null-sem`) -/

/-- Unified `IMP` terms (arithmetic expressions, Boolean expressions, or statements). -/
inductive ImpTerm : Type
  /-- Arithmetic expression term. -/
  | aexp (e : AExp)
  /-- Boolean expression term. -/
  | bexp (b : BExp)
  /-- Statement term. -/
  | stmt (s : Stmt)
  deriving DecidableEq, Repr

/-- Unified semantic values of `IMP` terms. -/
inductive ImpVal : Type
  /-- Integer value of an `AExp`. -/
  | int (z : ℤ)
  /-- Boolean value of a `BExp`. -/
  | bool (b : Bool)
  /-- Output state of a `Stmt`. -/
  | state (σ : State)
  deriving DecidableEq, Repr

/-- Node operators of the complete binary form `G_bin` (`def:complete-binary-form`), adding
dummy operator `nullOp` ($\bot_{\mathrm{op}}$) and dummy leaf `nullLeaf` ($\bot_{\mathrm{leaf}}$)
to the operators of `IMP`. -/
inductive BinOp : Type
  /-- Dummy leaf $\bot_{\mathrm{leaf}}$. -/
  | nullLeaf
  /-- Dummy binary operator $\bot_{\mathrm{op}}$. -/
  | nullOp
  /-- Arithmetic literal `0`. -/
  | aZero
  /-- Arithmetic literal `1`. -/
  | aOne
  /-- Variable `x_v`. -/
  | aVar (v : ℕ)
  /-- Addition `+`. -/
  | aAdd
  /-- Subtraction `-`. -/
  | aSub
  /-- Multiplication `*`. -/
  | aMul
  /-- Division `/`. -/
  | aDiv
  /-- Boolean literal `true`. -/
  | bTt
  /-- Boolean literal `false`. -/
  | bFf
  /-- Boolean negation `!`. -/
  | bNot
  /-- Boolean conjunction `∧`. -/
  | bAnd
  /-- Integer comparison `<`. -/
  | bLt
  /-- Integer equality `=`. -/
  | bEq
  /-- Assignment `x_v := ·`. -/
  | sAssign (v : ℕ)
  /-- Sequential composition `;`. -/
  | sSeq
  /-- Conditional `if · then ·`. -/
  | sIfThen
  /-- Loop `while · do ·`. -/
  | sWhileDo
  deriving DecidableEq, Repr

/-- Binary syntax trees in `G_bin`: either the dummy leaf $\bot_{\mathrm{leaf}}$ or an internal
node labeled by `op : BinOp` with two children (`def:complete-binary-form`). -/
inductive BinTerm : Type
  /-- Dummy leaf $\bot_{\mathrm{leaf}}$. -/
  | leaf
  /-- Binary node `op(l, r)`. -/
  | node (op : BinOp) (l r : BinTerm)
  deriving DecidableEq, Repr

/-- A `BinTerm` is a **complete binary tree** of height `h` (with $2^{h+1} - 1$ nodes,
`4-1syntax.tex`). -/
def BinTerm.IsCompleteBinary : ℕ → BinTerm → Prop
  | 0, .leaf => True
  | 0, .node _ _ _ => False
  | _ + 1, .leaf => False
  | h + 1, .node op l r => op ≠ .nullLeaf ∧ l.IsCompleteBinary h ∧ r.IsCompleteBinary h

/-- Boolean decision procedure for the dummy nonterminal `⊥_N ::= ⊥_leaf | ⊥_op(⊥_N, ⊥_N)`
(`def:complete-binary-form`). -/
def BinTerm.isDummy : BinTerm → Bool
  | .leaf => true
  | .node .nullOp l r => l.isDummy && r.isDummy
  | .node _ _ _ => false

/-- The dummy nonterminal `⊥_N ::= ⊥_leaf | ⊥_op(⊥_N, ⊥_N)` (`def:complete-binary-form`). -/
def BinTerm.IsDummy (t : BinTerm) : Prop :=
  t.isDummy = true

/-- Construct the complete binary dummy tree of height `h`. -/
def dummyTree : ℕ → BinTerm
  | 0 => .leaf
  | h + 1 => .node .nullOp (dummyTree h) (dummyTree h)

/-- `dummyTree h` is both dummy and complete binary of height `h`. -/
theorem dummyTree_spec (h : ℕ) : (dummyTree h).IsDummy ∧ (dummyTree h).IsCompleteBinary h := by
  induction h with
  | zero => exact ⟨rfl, trivial⟩
  | succ h ih =>
    have h1 : (dummyTree h).isDummy = true := ih.1
    exact ⟨by simp [dummyTree, BinTerm.IsDummy, BinTerm.isDummy, h1], ⟨by decide, ih.2, ih.2⟩⟩

/-- Tree height of `AExp`, `BExp`, `Stmt` (used to embed into complete binary trees). -/
def AExp.height : AExp → ℕ
  | .zero | .one | .var _ => 0
  | .add e₁ e₂ | .sub e₁ e₂ | .mul e₁ e₂ | .div e₁ e₂ => max e₁.height e₂.height + 1

/-- Tree height of a Boolean expression. -/
def BExp.height : BExp → ℕ
  | .tt | .ff => 0
  | .not b => b.height + 1
  | .and b₁ b₂ => max b₁.height b₂.height + 1
  | .lt e₁ e₂ | .eq e₁ e₂ => max e₁.height e₂.height + 1

/-- Tree height of a statement. -/
def Stmt.height : Stmt → ℕ
  | .assign _ e => e.height + 1
  | .seq s₁ s₂ => max s₁.height s₂.height + 1
  | .ifThen b s | .whileDo b s => max b.height s.height + 1

/-- Height formula for `Stmt.assign`. -/
theorem stmt_height_assign (v : ℕ) (e : AExp) : (Stmt.assign v e).height = e.height + 1 := by
  rfl

/-- Height formula for `Stmt.seq`. -/
theorem stmt_height_seq (s₁ s₂ : Stmt) :
    (Stmt.seq s₁ s₂).height = max s₁.height s₂.height + 1 := by rfl

/-- Height formula for `Stmt.ifThen`. -/
theorem stmt_height_ifThen (b : BExp) (s : Stmt) :
    (Stmt.ifThen b s).height = max b.height s.height + 1 := by rfl

/-- Height formula for `Stmt.whileDo`. -/
theorem stmt_height_whileDo (b : BExp) (s : Stmt) :
    (Stmt.whileDo b s).height = max b.height s.height + 1 := by rfl

/-- Embed an `AExp` of height `≤ h` into a complete binary `BinTerm` of height `h + 1`
(`thm:bin-soundness`). -/
def embedAExp (h : ℕ) : AExp → BinTerm
  | .zero => .node .aZero (dummyTree h) (dummyTree h)
  | .one => .node .aOne (dummyTree h) (dummyTree h)
  | .var v => .node (.aVar v) (dummyTree h) (dummyTree h)
  | .add e₁ e₂ => match h with
    | 0 => .node .aAdd .leaf .leaf
    | k + 1 => .node .aAdd (embedAExp k e₁) (embedAExp k e₂)
  | .sub e₁ e₂ => match h with
    | 0 => .node .aSub .leaf .leaf
    | k + 1 => .node .aSub (embedAExp k e₁) (embedAExp k e₂)
  | .mul e₁ e₂ => match h with
    | 0 => .node .aMul .leaf .leaf
    | k + 1 => .node .aMul (embedAExp k e₁) (embedAExp k e₂)
  | .div e₁ e₂ => match h with
    | 0 => .node .aDiv .leaf .leaf
    | k + 1 => .node .aDiv (embedAExp k e₁) (embedAExp k e₂)

/-- Embed a `BExp` of height `≤ h` into a complete binary `BinTerm` of height `h + 1`. -/
def embedBExp (h : ℕ) : BExp → BinTerm
  | .tt => .node .bTt (dummyTree h) (dummyTree h)
  | .ff => .node .bFf (dummyTree h) (dummyTree h)
  | .not b => match h with
    | 0 => .node .bNot .leaf .leaf
    | k + 1 => .node .bNot (embedBExp k b) (dummyTree (k + 1))
  | .and b₁ b₂ => match h with
    | 0 => .node .bAnd .leaf .leaf
    | k + 1 => .node .bAnd (embedBExp k b₁) (embedBExp k b₂)
  | .lt e₁ e₂ => match h with
    | 0 => .node .bLt .leaf .leaf
    | k + 1 => .node .bLt (embedAExp k e₁) (embedAExp k e₂)
  | .eq e₁ e₂ => match h with
    | 0 => .node .bEq .leaf .leaf
    | k + 1 => .node .bEq (embedAExp k e₁) (embedAExp k e₂)

/-- Embed a `Stmt` of height `≤ h` into a complete binary `BinTerm` of height `h + 1`. -/
def embedStmt (h : ℕ) : Stmt → BinTerm
  | .assign v e => match h with
    | 0 => .node (.sAssign v) .leaf .leaf
    | k + 1 => .node (.sAssign v) (embedAExp k e) (dummyTree (k + 1))
  | .seq s₁ s₂ => match h with
    | 0 => .node .sSeq .leaf .leaf
    | k + 1 => .node .sSeq (embedStmt k s₁) (embedStmt k s₂)
  | .ifThen b s => match h with
    | 0 => .node .sIfThen .leaf .leaf
    | k + 1 => .node .sIfThen (embedBExp k b) (embedStmt k s)
  | .whileDo b s => match h with
    | 0 => .node .sWhileDo .leaf .leaf
    | k + 1 => .node .sWhileDo (embedBExp k b) (embedStmt k s)

/-- Strip dummy nodes from a `BinTerm` to recover an `AExp` (if well-formed in `AExp_bin`). -/
def stripAExp : BinTerm → Option AExp
  | .node .aZero l r => if l.isDummy && r.isDummy then some .zero else none
  | .node .aOne l r => if l.isDummy && r.isDummy then some .one else none
  | .node (.aVar v) l r => if l.isDummy && r.isDummy then some (.var v) else none
  | .node .aAdd l r => do return .add (← stripAExp l) (← stripAExp r)
  | .node .aSub l r => do return .sub (← stripAExp l) (← stripAExp r)
  | .node .aMul l r => do return .mul (← stripAExp l) (← stripAExp r)
  | .node .aDiv l r => do return .div (← stripAExp l) (← stripAExp r)
  | _ => none

/-- Strip dummy nodes from a `BinTerm` to recover a `BExp`. -/
def stripBExp : BinTerm → Option BExp
  | .node .bTt l r => if l.isDummy && r.isDummy then some .tt else none
  | .node .bFf l r => if l.isDummy && r.isDummy then some .ff else none
  | .node .bNot l r => if r.isDummy then (stripBExp l).map .not else none
  | .node .bAnd l r => do return .and (← stripBExp l) (← stripBExp r)
  | .node .bLt l r => do return .lt (← stripAExp l) (← stripAExp r)
  | .node .bEq l r => do return .eq (← stripAExp l) (← stripAExp r)
  | _ => none

/-- Strip dummy nodes from a `BinTerm` to recover a `Stmt`. -/
def stripStmt : BinTerm → Option Stmt
  | .node (.sAssign v) l r => if r.isDummy then (stripAExp l).map (.assign v) else none
  | .node .sSeq l r => do return .seq (← stripStmt l) (← stripStmt r)
  | .node .sIfThen l r => do return .ifThen (← stripBExp l) (← stripStmt r)
  | .node .sWhileDo l r => do return .whileDo (← stripBExp l) (← stripStmt r)
  | _ => none

/-- Membership of a `BinTerm` in the complete binary form `G_bin` of a grammar `G`
(`def:complete-binary-form`): the term strips to a statement in `L(G)` with all added padding
subtrees generated by `⊥_N`. -/
def BinTerm.InCompleteBinaryForm (G : RTG) (t : BinTerm) : Prop :=
  ∃ s : Stmt, stripStmt t = some s ∧ G.mem s

/-- Characterization of `BinTerm.InCompleteBinaryForm`. -/
theorem inCompleteBinaryForm_iff {G : RTG} {t : BinTerm} :
    t.InCompleteBinaryForm G ↔ ∃ s : Stmt, stripStmt t = some s ∧ G.mem s := by
  rfl

/-- Dummy semantics (`def:null-sem`) for binary arithmetic expressions, yielding `none`
($\bot_{\mathrm{val}}$) on dummy nodes and propagating `none` across non-0-ary operators while
0-ary operators (`0`, `1`, `x_v`) ignore their dummy children. -/
def evalBinAExp (σ : Option State) : BinTerm → Option ℤ
  | .leaf => none
  | .node .nullLeaf _ _ => none
  | .node .nullOp _ _ => none
  | .node .aZero _ _ => σ.map fun _ ↦ 0
  | .node .aOne _ _ => σ.map fun _ ↦ 1
  | .node (.aVar v) _ _ => σ.map fun s ↦ s.get v
  | .node .aAdd l r => do return (← evalBinAExp σ l) + (← evalBinAExp σ r)
  | .node .aSub l r => do return (← evalBinAExp σ l) - (← evalBinAExp σ r)
  | .node .aMul l r => do return (← evalBinAExp σ l) * (← evalBinAExp σ r)
  | .node .aDiv l r => do return (← evalBinAExp σ l) / (← evalBinAExp σ r)
  | .node _ _ _ => none

/-- Dummy semantics (`def:null-sem`) for binary Boolean expressions. -/
def evalBinBExp (σ : Option State) : BinTerm → Option Bool
  | .node .bTt _ _ => σ.map fun _ ↦ true
  | .node .bFf _ _ => σ.map fun _ ↦ false
  | .node .bNot l _ => (evalBinBExp σ l).map (!·)
  | .node .bAnd l r => do return (← evalBinBExp σ l) && (← evalBinBExp σ r)
  | .node .bLt l r => do return decide ((← evalBinAExp σ l) < (← evalBinAExp σ r))
  | .node .bEq l r => do return decide ((← evalBinAExp σ l) = (← evalBinAExp σ r))
  | _ => none

/-- Dummy big-step semantics (`def:null-sem`) for binary statements. -/
inductive EvalBinStmt : BinTerm → Option State → Option State → Prop
  /-- Any dummy input state $\bot_{\mathrm{val}}$ yields $\bot_{\mathrm{val}}$. -/
  | dummyIn (t : BinTerm) : EvalBinStmt t none none
  /-- Dummy leaf or operator yields $\bot_{\mathrm{val}}$. -/
  | dummyLeaf (σ : State) : EvalBinStmt .leaf (some σ) none
  | dummyOp (l r : BinTerm) (σ : State) : EvalBinStmt (.node .nullOp l r) (some σ) none
  /-- Assignment evaluates its expression child (propagating `none` if dummy). -/
  | assignSome (v : ℕ) (l r : BinTerm) (σ : State) (z : ℤ) :
      evalBinAExp (some σ) l = some z →
      EvalBinStmt (.node (.sAssign v) l r) (some σ) (some (σ.set v z))
  | assignNone (v : ℕ) (l r : BinTerm) (σ : State) :
      evalBinAExp (some σ) l = none →
      EvalBinStmt (.node (.sAssign v) l r) (some σ) none
  /-- Sequential composition chains both children. -/
  | seq {l r : BinTerm} {σ : State} {τ π : Option State} :
      EvalBinStmt l (some σ) τ → EvalBinStmt r τ π →
      EvalBinStmt (.node .sSeq l r) (some σ) π
  /-- Conditional checks the Boolean child. -/
  | ifTrue {l r : BinTerm} {σ : State} {π : Option State} :
      evalBinBExp (some σ) l = some true → EvalBinStmt r (some σ) π →
      EvalBinStmt (.node .sIfThen l r) (some σ) π
  | ifFalse {l r : BinTerm} {σ : State} :
      evalBinBExp (some σ) l = some false →
      EvalBinStmt (.node .sIfThen l r) (some σ) (some σ)
  | ifNone {l r : BinTerm} {σ : State} :
      evalBinBExp (some σ) l = none →
      EvalBinStmt (.node .sIfThen l r) (some σ) none
  /-- While loop iterates as long as the guard evaluates to `some true`. -/
  | whileFalse {l r : BinTerm} {σ : State} :
      evalBinBExp (some σ) l = some false →
      EvalBinStmt (.node .sWhileDo l r) (some σ) (some σ)
  | whileTrue {l r : BinTerm} {σ : State} {τ π : Option State} :
      evalBinBExp (some σ) l = some true → EvalBinStmt r (some σ) τ →
      EvalBinStmt (.node .sWhileDo l r) τ π →
      EvalBinStmt (.node .sWhileDo l r) (some σ) π
  | whileNone {l r : BinTerm} {σ : State} :
      evalBinBExp (some σ) l = none →
      EvalBinStmt (.node .sWhileDo l r) (some σ) none

/-- Embedding an `AExp` of height `≤ h` yields a complete binary tree of height `h + 1` that
strips back to the original expression. -/
theorem embedAExp_spec : ∀ {h : ℕ} {e : AExp}, e.height ≤ h →
    (embedAExp h e).IsCompleteBinary (h + 1) ∧ stripAExp (embedAExp h e) = some e := by
  intro h e
  induction e generalizing h with
  | zero =>
    intro _
    have hd := dummyTree_spec h
    have hd1 : (dummyTree h).isDummy = true := hd.1
    refine ⟨?_, by simp [embedAExp, stripAExp, hd1]⟩
    simp only [embedAExp, BinTerm.IsCompleteBinary]
    exact ⟨by decide, hd.2, hd.2⟩
  | one =>
    intro _
    have hd := dummyTree_spec h
    have hd1 : (dummyTree h).isDummy = true := hd.1
    refine ⟨?_, by simp [embedAExp, stripAExp, hd1]⟩
    simp only [embedAExp, BinTerm.IsCompleteBinary]
    exact ⟨by decide, hd.2, hd.2⟩
  | var v =>
    intro _
    have hd := dummyTree_spec h
    have hd1 : (dummyTree h).isDummy = true := hd.1
    refine ⟨?_, by simp [embedAExp, stripAExp, hd1]⟩
    simp only [embedAExp, BinTerm.IsCompleteBinary]
    exact ⟨by simp, hd.2, hd.2⟩
  | add e₁ e₂ ih₁ ih₂ =>
    intro hle
    cases h with
    | zero => simp [AExp.height] at hle
    | succ k =>
      have h1 : e₁.height ≤ k := by simp [AExp.height] at hle; omega
      have h2 : e₂.height ≤ k := by simp [AExp.height] at hle; omega
      obtain ⟨c₁, s₁⟩ := ih₁ h1
      obtain ⟨c₂, s₂⟩ := ih₂ h2
      exact ⟨⟨by decide, c₁, c₂⟩, by simp [embedAExp, stripAExp, s₁, s₂]⟩
  | sub e₁ e₂ ih₁ ih₂ =>
    intro hle
    cases h with
    | zero => simp [AExp.height] at hle
    | succ k =>
      have h1 : e₁.height ≤ k := by simp [AExp.height] at hle; omega
      have h2 : e₂.height ≤ k := by simp [AExp.height] at hle; omega
      obtain ⟨c₁, s₁⟩ := ih₁ h1
      obtain ⟨c₂, s₂⟩ := ih₂ h2
      exact ⟨⟨by decide, c₁, c₂⟩, by simp [embedAExp, stripAExp, s₁, s₂]⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    intro hle
    cases h with
    | zero => simp [AExp.height] at hle
    | succ k =>
      have h1 : e₁.height ≤ k := by simp [AExp.height] at hle; omega
      have h2 : e₂.height ≤ k := by simp [AExp.height] at hle; omega
      obtain ⟨c₁, s₁⟩ := ih₁ h1
      obtain ⟨c₂, s₂⟩ := ih₂ h2
      exact ⟨⟨by decide, c₁, c₂⟩, by simp [embedAExp, stripAExp, s₁, s₂]⟩
  | div e₁ e₂ ih₁ ih₂ =>
    intro hle
    cases h with
    | zero => simp [AExp.height] at hle
    | succ k =>
      have h1 : e₁.height ≤ k := by simp [AExp.height] at hle; omega
      have h2 : e₂.height ≤ k := by simp [AExp.height] at hle; omega
      obtain ⟨c₁, s₁⟩ := ih₁ h1
      obtain ⟨c₂, s₂⟩ := ih₂ h2
      exact ⟨⟨by decide, c₁, c₂⟩, by simp [embedAExp, stripAExp, s₁, s₂]⟩

/-- Embedding a `BExp` of height `≤ h` yields a complete binary tree of height `h + 1` that
strips back to the original expression. -/
theorem embedBExp_spec : ∀ {h : ℕ} {b : BExp}, b.height ≤ h →
    (embedBExp h b).IsCompleteBinary (h + 1) ∧ stripBExp (embedBExp h b) = some b := by
  intro h b
  induction b generalizing h with
  | tt =>
    intro _
    have hd := dummyTree_spec h
    have hd1 : (dummyTree h).isDummy = true := hd.1
    refine ⟨?_, by simp [embedBExp, stripBExp, hd1]⟩
    simp only [embedBExp, BinTerm.IsCompleteBinary]
    exact ⟨by decide, hd.2, hd.2⟩
  | ff =>
    intro _
    have hd := dummyTree_spec h
    have hd1 : (dummyTree h).isDummy = true := hd.1
    refine ⟨?_, by simp [embedBExp, stripBExp, hd1]⟩
    simp only [embedBExp, BinTerm.IsCompleteBinary]
    exact ⟨by decide, hd.2, hd.2⟩
  | not b ih =>
    intro hle
    cases h with
    | zero => simp [BExp.height] at hle
    | succ k =>
      obtain ⟨cb, sb⟩ := ih (by simp [BExp.height] at hle; omega)
      have hd := dummyTree_spec (k + 1)
      have hd1 : (dummyTree (k + 1)).isDummy = true := hd.1
      exact ⟨⟨by decide, cb, hd.2⟩, by simp [embedBExp, stripBExp, sb, hd1]⟩
  | and b₁ b₂ ih₁ ih₂ =>
    intro hle
    cases h with
    | zero => simp [BExp.height] at hle
    | succ k =>
      have h1 : b₁.height ≤ k := by simp [BExp.height] at hle; omega
      have h2 : b₂.height ≤ k := by simp [BExp.height] at hle; omega
      obtain ⟨c₁, s₁⟩ := ih₁ h1
      obtain ⟨c₂, s₂⟩ := ih₂ h2
      exact ⟨⟨by decide, c₁, c₂⟩, by simp [embedBExp, stripBExp, s₁, s₂]⟩
  | lt e₁ e₂ =>
    intro hle
    cases h with
    | zero => simp [BExp.height] at hle
    | succ k =>
      have h1 : e₁.height ≤ k := by simp [BExp.height] at hle; omega
      have h2 : e₂.height ≤ k := by simp [BExp.height] at hle; omega
      obtain ⟨c₁, s₁⟩ := embedAExp_spec h1
      obtain ⟨c₂, s₂⟩ := embedAExp_spec h2
      exact ⟨⟨by decide, c₁, c₂⟩, by simp [embedBExp, stripBExp, s₁, s₂]⟩
  | eq e₁ e₂ =>
    intro hle
    cases h with
    | zero => simp [BExp.height] at hle
    | succ k =>
      have h1 : e₁.height ≤ k := by simp [BExp.height] at hle; omega
      have h2 : e₂.height ≤ k := by simp [BExp.height] at hle; omega
      obtain ⟨c₁, s₁⟩ := embedAExp_spec h1
      obtain ⟨c₂, s₂⟩ := embedAExp_spec h2
      exact ⟨⟨by decide, c₁, c₂⟩, by simp [embedBExp, stripBExp, s₁, s₂]⟩

/-- Embedding a `Stmt` of height `≤ h` yields a complete binary tree of height `h + 1` that
strips back to the original statement. -/
theorem embedStmt_spec : ∀ {h : ℕ} {s : Stmt}, s.height ≤ h →
    (embedStmt h s).IsCompleteBinary (h + 1) ∧ stripStmt (embedStmt h s) = some s := by
  intro h s
  induction s generalizing h with
  | assign v e =>
    intro hle
    cases h with
    | zero => simp [Stmt.height] at hle
    | succ k =>
      have he : e.height ≤ k := by simp [Stmt.height] at hle; omega
      obtain ⟨ce, se⟩ := embedAExp_spec he
      have hd := dummyTree_spec (k + 1)
      have hd1 : (dummyTree (k + 1)).isDummy = true := hd.1
      exact ⟨⟨by simp, ce, hd.2⟩, by simp [embedStmt, stripStmt, se, hd1]⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    intro hle
    cases h with
    | zero => simp [Stmt.height] at hle
    | succ k =>
      have h1 : s₁.height ≤ k := by simp [Stmt.height] at hle; omega
      have h2 : s₂.height ≤ k := by simp [Stmt.height] at hle; omega
      obtain ⟨c₁, st₁⟩ := ih₁ h1
      obtain ⟨c₂, st₂⟩ := ih₂ h2
      exact ⟨⟨by decide, c₁, c₂⟩, by simp [embedStmt, stripStmt, st₁, st₂]⟩
  | ifThen b s ih =>
    intro hle
    cases h with
    | zero => simp [Stmt.height] at hle
    | succ k =>
      have hb : b.height ≤ k := by simp [Stmt.height] at hle; omega
      have hs : s.height ≤ k := by simp [Stmt.height] at hle; omega
      obtain ⟨cb, sb⟩ := embedBExp_spec hb
      obtain ⟨cs, ss⟩ := ih hs
      exact ⟨⟨by decide, cb, cs⟩, by simp [embedStmt, stripStmt, sb, ss]⟩
  | whileDo b s ih =>
    intro hle
    cases h with
    | zero => simp [Stmt.height] at hle
    | succ k =>
      have hb : b.height ≤ k := by simp [Stmt.height] at hle; omega
      have hs : s.height ≤ k := by simp [Stmt.height] at hle; omega
      obtain ⟨cb, sb⟩ := embedBExp_spec hb
      obtain ⟨cs, ss⟩ := ih hs
      exact ⟨⟨by decide, cb, cs⟩, by simp [embedStmt, stripStmt, sb, ss]⟩

/-- Stripping preserves arithmetic expression semantics (`def:null-sem`). -/
theorem evalBinAExp_of_stripAExp {t : BinTerm} {e : AExp} (h : stripAExp t = some e) (σ : State) :
    evalBinAExp (some σ) t = some (evalAExp σ e) := by
  induction t generalizing e with
  | leaf => simp [stripAExp] at h
  | node op l r ihl ihr =>
    cases op with
    | aZero =>
      simp only [stripAExp] at h; split_ifs at h
      cases h; rfl
    | aOne =>
      simp only [stripAExp] at h; split_ifs at h
      cases h; rfl
    | aVar v =>
      simp only [stripAExp] at h; split_ifs at h
      cases h; rfl
    | aAdd =>
      simp only [stripAExp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := h
      cases hEq
      simp [evalBinAExp, ihl he₁, ihr he₂]
    | aSub =>
      simp only [stripAExp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := h
      cases hEq
      simp [evalBinAExp, ihl he₁, ihr he₂]
    | aMul =>
      simp only [stripAExp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := h
      cases hEq
      simp [evalBinAExp, ihl he₁, ihr he₂]
    | aDiv =>
      simp only [stripAExp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := h
      cases hEq
      simp [evalBinAExp, ihl he₁, ihr he₂]
    | _ => simp [stripAExp] at h

/-- Stripping preserves Boolean expression semantics (`def:null-sem`). -/
theorem evalBinBExp_of_stripBExp {t : BinTerm} {b : BExp} (h : stripBExp t = some b) (σ : State) :
    evalBinBExp (some σ) t = some (evalBExp σ b) := by
  induction t generalizing b with
  | leaf => simp [stripBExp] at h
  | node op l r ihl ihr =>
    cases op with
    | bTt => simp only [stripBExp] at h; split_ifs at h; cases h; rfl
    | bFf => simp only [stripBExp] at h; split_ifs at h; cases h; rfl
    | bNot =>
      simp only [stripBExp] at h; split_ifs at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨b₀, hb₀, rfl⟩ := h
      simp [evalBinBExp, ihl hb₀]
    | bAnd =>
      simp only [stripBExp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b₁, hb₁, b₂, hb₂, hEq⟩ := h
      cases hEq
      simp [evalBinBExp, ihl hb₁, ihr hb₂]
    | bLt =>
      simp only [stripBExp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := h
      cases hEq
      simp [evalBinBExp, evalBinAExp_of_stripAExp he₁, evalBinAExp_of_stripAExp he₂]
    | bEq =>
      simp only [stripBExp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := h
      cases hEq
      simp [evalBinBExp, evalBinAExp_of_stripAExp he₁, evalBinAExp_of_stripAExp he₂]
    | _ => simp [stripBExp] at h

/-- Stripping preserves big-step statement semantics (`def:null-sem`): a well-formed `t` with
`stripStmt t = some s` never produces `none` from `some σ`, and maps `some σ` to `some π` iff
`EvalStmt s σ π`. -/
theorem evalBinStmt_iff_evalStmt {t : BinTerm} {s : Stmt} (h : stripStmt t = some s)
    (σ : State) (π : Option State) :
    EvalBinStmt t (some σ) π ↔ ∃ π' : State, π = some π' ∧ EvalStmt s σ π' := by
  constructor
  · intro hev
    generalize hσ : (some σ : Option State) = σo at hev
    induction hev generalizing s σ with
    | dummyIn _ => cases hσ
    | dummyLeaf _ => simp [stripStmt] at h
    | dummyOp _ _ _ => simp [stripStmt] at h
    | assignSome v l r σ₀ z hz =>
      cases hσ
      simp only [stripStmt] at h; split_ifs at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      have hz' := evalBinAExp_of_stripAExp he σ₀
      rw [hz] at hz'
      cases hz'
      exact ⟨σ₀.set v (evalAExp σ₀ e), rfl, EvalStmt.assign v e σ₀⟩
    | assignNone v l r σ₀ hz =>
      cases hσ
      simp only [stripStmt] at h; split_ifs at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      have hz' := evalBinAExp_of_stripAExp he σ₀
      simp [hz] at hz'
    | seq h1 h2 ih1 ih2 =>
      cases hσ
      simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s₁, hs₁, s₂, hs₂, hEq⟩ := h
      cases hEq
      obtain ⟨τ, rfl, hτ⟩ := ih1 hs₁ _ rfl
      obtain ⟨π', rfl, hπ'⟩ := ih2 hs₂ τ rfl
      exact ⟨π', rfl, EvalStmt.seq hτ hπ'⟩
    | @ifTrue _ _ σ₀ _ hb h1 ih =>
      cases hσ
      simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b, hbb, s₀, hs₀, hEq⟩ := h
      cases hEq
      have hbt : evalBExp σ₀ b = true :=
        Option.some.inj ((evalBinBExp_of_stripBExp hbb σ₀).symm.trans hb)
      obtain ⟨π', rfl, hπ'⟩ := ih hs₀ σ₀ rfl
      exact ⟨π', rfl, EvalStmt.ifTrue hbt hπ'⟩
    | @ifFalse _ _ σ₀ hb =>
      cases hσ
      simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b, hbb, s₀, hs₀, hEq⟩ := h
      cases hEq
      have hbf : evalBExp σ₀ b = false :=
        Option.some.inj ((evalBinBExp_of_stripBExp hbb σ₀).symm.trans hb)
      exact ⟨σ₀, rfl, EvalStmt.ifFalse hbf⟩
    | @ifNone _ _ σ₀ hb =>
      cases hσ
      simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b, hbb, s₀, hs₀, hEq⟩ := h
      cases hEq
      have hb' := evalBinBExp_of_stripBExp hbb σ₀
      simp [hb] at hb'
    | @whileFalse _ _ σ₀ hb =>
      cases hσ
      simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b, hbb, s₀, hs₀, hEq⟩ := h
      cases hEq
      have hbf : evalBExp σ₀ b = false :=
        Option.some.inj ((evalBinBExp_of_stripBExp hbb σ₀).symm.trans hb)
      exact ⟨σ₀, rfl, EvalStmt.whileFalse hbf⟩
    | @whileTrue l r σ₀ _ _ hb h1 h2 ih1 ih2 =>
      cases hσ
      simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b, hbb, s₀, hs₀, hEq⟩ := h
      cases hEq
      have hbt : evalBExp σ₀ b = true :=
        Option.some.inj ((evalBinBExp_of_stripBExp hbb σ₀).symm.trans hb)
      obtain ⟨τ, rfl, hτ⟩ := ih1 hs₀ σ₀ rfl
      have hsame : stripStmt (.node .sWhileDo l r) = some (.whileDo b s₀) := by
        simp [stripStmt, hbb, hs₀]
      obtain ⟨π', rfl, hπ'⟩ := ih2 hsame τ rfl
      exact ⟨π', rfl, EvalStmt.whileTrue hbt hτ hπ'⟩
    | @whileNone _ _ σ₀ hb =>
      cases hσ
      simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b, hbb, s₀, hs₀, hEq⟩ := h
      cases hEq
      have hb' := evalBinBExp_of_stripBExp hbb σ₀
      simp [hb] at hb'
  · rintro ⟨π', rfl, hev⟩
    induction hev generalizing t with
    | assign v e σ₀ =>
      cases t with
      | leaf => simp [stripStmt] at h
      | node op l r =>
        cases op with
        | sAssign w =>
          simp only [stripStmt] at h; split_ifs at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨e', he', hEq⟩ := h
          cases hEq
          exact EvalBinStmt.assignSome v l r σ₀ (evalAExp σ₀ e) (evalBinAExp_of_stripAExp he' σ₀)
        | _ => simp [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    | seq _ _ ih1 ih2 =>
      cases t with
      | leaf => simp [stripStmt] at h
      | node op l r =>
        cases op with
        | sSeq =>
          simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨s₁, hs₁, s₂, hs₂, hEq⟩ := h
          cases hEq
          exact EvalBinStmt.seq (ih1 hs₁) (ih2 hs₂)
        | sAssign _ => simp only [stripStmt] at h; split_ifs at h; simp at h
        | _ => simp [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    | ifTrue hb _ ih =>
      cases t with
      | leaf => simp [stripStmt] at h
      | node op l r =>
        cases op with
        | sIfThen =>
          simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨b₀, hb₀, s₀, hs₀, hEq⟩ := h
          cases hEq
          exact EvalBinStmt.ifTrue (by rw [evalBinBExp_of_stripBExp hb₀, hb]) (ih hs₀)
        | sAssign _ => simp only [stripStmt] at h; split_ifs at h; simp at h
        | _ => simp [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    | ifFalse hb =>
      cases t with
      | leaf => simp [stripStmt] at h
      | node op l r =>
        cases op with
        | sIfThen =>
          simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨b₀, hb₀, s₀, hs₀, hEq⟩ := h
          cases hEq
          exact EvalBinStmt.ifFalse (by rw [evalBinBExp_of_stripBExp hb₀, hb])
        | sAssign _ => simp only [stripStmt] at h; split_ifs at h; simp at h
        | _ => simp [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    | whileFalse hb =>
      cases t with
      | leaf => simp [stripStmt] at h
      | node op l r =>
        cases op with
        | sWhileDo =>
          simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨b₀, hb₀, s₀, hs₀, hEq⟩ := h
          cases hEq
          exact EvalBinStmt.whileFalse (by rw [evalBinBExp_of_stripBExp hb₀, hb])
        | sAssign _ => simp only [stripStmt] at h; split_ifs at h; simp at h
        | _ => simp [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    | whileTrue hb _ _ ih1 ih2 =>
      cases t with
      | leaf => simp [stripStmt] at h
      | node op l r =>
        cases op with
        | sWhileDo =>
          simp only [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨b₀, hb₀, s₀, hs₀, hEq⟩ := h
          cases hEq
          exact EvalBinStmt.whileTrue (by rw [evalBinBExp_of_stripBExp hb₀, hb])
            (ih1 hs₀) (ih2 (by simp [stripStmt, hb₀, hs₀]))
        | sAssign _ => simp only [stripStmt] at h; split_ifs at h; simp at h
        | _ => simp [stripStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h

/-- **Lemma `lem:complete-binary`** (`4-1syntax.tex:235-240`): every term `t` in the complete
binary form `G_bin` of `G` has a semantically equivalent complete binary tree `t'` in `G_bin`. -/
theorem lem_complete_binary {G : RTG} {t : BinTerm} (ht : t.InCompleteBinaryForm G) :
    ∃ (h : ℕ) (t' : BinTerm),
      t'.InCompleteBinaryForm G ∧
      t'.IsCompleteBinary h ∧
      ∀ σ π, EvalBinStmt t' (some σ) π ↔ EvalBinStmt t (some σ) π := by
  obtain ⟨s, hs_strip, hs_mem⟩ := ht
  obtain ⟨hcb, hstrip'⟩ := embedStmt_spec (h := s.height) (s := s) le_rfl
  refine ⟨s.height + 1, embedStmt s.height s, ⟨s, hstrip', hs_mem⟩, hcb, fun σ π ↦ ?_⟩
  rw [evalBinStmt_iff_evalStmt hstrip', evalBinStmt_iff_evalStmt hs_strip]

/-- **Theorem `thm:bin-soundness`** (`4-1syntax.tex:199-206`, Soundness of the Complete Binary
Form): a synthesis specification `Φ` (over input state, stripped `IMP` term, and output state) is
realizable over `G` if and only if it is realizable by a complete binary tree `t ∈ G_bin` under
the dummy semantics `EvalBinStmt`. -/
theorem thm_bin_soundness (G : RTG) (D : Set State) (φ : State → Stmt → State → Prop) :
    (∃ f : Stmt, G.mem f ∧ ∀ σ ∈ D, ∃ π, EvalStmt f σ π ∧ φ σ f π) ↔
      (∃ (h : ℕ) (t : BinTerm),
        t.InCompleteBinaryForm G ∧ t.IsCompleteBinary h ∧
        ∀ σ ∈ D, ∃ π : State, EvalBinStmt t (some σ) (some π) ∧
          ∃ f, stripStmt t = some f ∧ φ σ f π) := by
  constructor
  · rintro ⟨f, hfG, hfspec⟩
    obtain ⟨hcb, hstrip⟩ := embedStmt_spec (h := f.height) (s := f) le_rfl
    refine ⟨f.height + 1, embedStmt f.height f, ⟨f, hstrip, hfG⟩, hcb, fun σ hσ ↦ ?_⟩
    obtain ⟨π, hev, hφ⟩ := hfspec σ hσ
    exact ⟨π, (evalBinStmt_iff_evalStmt hstrip σ (some π)).2 ⟨π, rfl, hev⟩, f, hstrip, hφ⟩
  · rintro ⟨_, t, ⟨f, hstrip, hfG⟩, _, htspec⟩
    refine ⟨f, hfG, fun σ hσ ↦ ?_⟩
    obtain ⟨π, hev, f', hstrip', hφ⟩ := htspec σ hσ
    have hfEq : f = f' := Option.some.inj (hstrip.symm.trans hstrip')
    subst hfEq
    obtain ⟨π', hπEq, hev'⟩ := (evalBinStmt_iff_evalStmt hstrip σ (some π)).1 hev
    cases hπEq
    exact ⟨π, hev', hφ⟩

/-! ### Level-order (`2i+1, 2i+2`) encoding and Examples (`4-1syntax.tex`, `4-2semantics.tex`) -/

private def heapBitsAux : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, n => if n ≤ 1 then [] else (n % 2 = 1) :: heapBitsAux fuel (n / 2)

private def heapBits (n : ℕ) : List Bool :=
  (heapBitsAux n n).reverse

private def heapSubtree : List Bool → BinTerm → Option BinTerm
  | [], t => some t
  | false :: bs, .node _ l _ => heapSubtree bs l
  | true :: bs, .node _ _ r => heapSubtree bs r
  | _ :: _, .leaf => none

private def heapFollow (bs : List Bool) (t : BinTerm) : BinOp :=
  match heapSubtree bs t with
  | some .leaf => .nullLeaf
  | some (.node op _ _) => op
  | none => .nullLeaf

/-- Level-order traversal of a complete binary tree of height `h` as a list of length
`2 ^ (h + 1) - 1`, placing the left and right children of index `i` at `2 * i + 1` and
`2 * i + 2` (`4-1syntax.tex:51-55`, `Eq:sem-def`). -/
def levelOrderNode (t : BinTerm) (i : ℕ) : BinOp :=
  heapFollow (heapBits (i + 1)) t

/-- Level-order list of operators for a binary tree of height `h` (length `2^(h+1) - 1`). -/
def levelOrder (h : ℕ) (t : BinTerm) : List BinOp :=
  (List.range (2 ^ (h + 1) - 1)).map (levelOrderNode t)

/-- Canonical encoding `BinOp → ℕ` for Gödel-$\beta$ representation of complete binary trees. -/
@[expose]
def encodeBinOp : BinOp → ℕ
  | .nullLeaf => 0
  | .nullOp => 1
  | .aZero => 2
  | .aOne => 3
  | .aAdd => 4
  | .aSub => 5
  | .aMul => 6
  | .aDiv => 7
  | .bTt => 8
  | .bFf => 9
  | .bNot => 10
  | .bAnd => 11
  | .bLt => 12
  | .bEq => 13
  | .sSeq => 14
  | .sIfThen => 15
  | .sWhileDo => 16
  | .aVar v => 17 + 2 * v
  | .sAssign v => 18 + 2 * v

/-- Total decoding `ℕ → BinOp`, left-inverse to `encodeBinOp`. -/
@[expose]
def decodeBinOp : ℕ → BinOp
  | 0 => .nullLeaf
  | 1 => .nullOp
  | 2 => .aZero
  | 3 => .aOne
  | 4 => .aAdd
  | 5 => .aSub
  | 6 => .aMul
  | 7 => .aDiv
  | 8 => .bTt
  | 9 => .bFf
  | 10 => .bNot
  | 11 => .bAnd
  | 12 => .bLt
  | 13 => .bEq
  | 14 => .sSeq
  | 15 => .sIfThen
  | 16 => .sWhileDo
  | n + 17 => if n % 2 = 0 then .aVar (n / 2) else .sAssign (n / 2)

/-- `decodeBinOp` is left-inverse to `encodeBinOp`. -/
theorem decodeBinOp_encodeBinOp (op : BinOp) : decodeBinOp (encodeBinOp op) = op := by
  cases op with
  | aVar v =>
    have h1 : 17 + 2 * v = 2 * v + 17 := by omega
    rw [encodeBinOp, h1, decodeBinOp]
    simp
  | sAssign v =>
    have h1 : 18 + 2 * v = (2 * v + 1) + 17 := by omega
    rw [encodeBinOp, h1, decodeBinOp]
    have hm : (2 * v + 1) % 2 = 1 := by omega
    have hd : (2 * v + 1) / 2 = v := by omega
    simp [hm, hd]
  | _ => rfl

/-- Decode a complete binary `BinTerm` of height `h` starting at heap index `i` from a node
operator sequence `ops : ℕ → BinOp`. -/
@[expose]
def decodeBinTermBetaFrom (ops : ℕ → BinOp) : ℕ → ℕ → Option BinTerm
  | 0, i => if ops i = .nullLeaf then some .leaf else none
  | h + 1, i =>
    let op := ops i
    if op = .nullLeaf then none
    else do
      let l ← decodeBinTermBetaFrom ops h (2 * i + 1)
      let r ← decodeBinTermBetaFrom ops h (2 * i + 2)
      return .node op l r

/-- Decode the height-`h` complete binary `BinTerm` encoded by `(ap, bp)` via Gödel-$\beta$
(`4-1syntax.tex`, `Eq:synth-output-replaced`). -/
@[expose]
def decodeBinTermBeta (h ap bp : ℕ) : Option BinTerm :=
  decodeBinTermBetaFrom (fun k ↦ decodeBinOp (godelBeta ap bp k)) h 0

/-- Any tree decoded by `decodeBinTermBetaFrom` is complete binary of height `h`. -/
theorem decodeBinTermBetaFrom_isCompleteBinary (ops : ℕ → BinOp) :
    ∀ {h i : ℕ} {t : BinTerm},
      decodeBinTermBetaFrom ops h i = some t → t.IsCompleteBinary h
  | 0, i, t, ht => by
    simp only [decodeBinTermBetaFrom] at ht
    split_ifs at ht
    cases ht
    trivial
  | h + 1, i, t, ht => by
    simp only [decodeBinTermBetaFrom] at ht
    split_ifs at ht with hop
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ht
    obtain ⟨l, hl, r, hr, rfl⟩ := ht
    exact ⟨hop, decodeBinTermBetaFrom_isCompleteBinary ops hl,
      decodeBinTermBetaFrom_isCompleteBinary ops hr⟩

/-- Any tree decoded by `decodeBinTermBeta h ap bp` is complete binary of height `h`. -/
theorem decodeBinTermBeta_isCompleteBinary {h ap bp : ℕ} {t : BinTerm}
    (ht : decodeBinTermBeta h ap bp = some t) : t.IsCompleteBinary h :=
  decodeBinTermBetaFrom_isCompleteBinary _ ht

private theorem heapBitsAux_eq_of_le :
    ∀ {f₁ f₂ n : ℕ}, n ≤ f₁ → n ≤ f₂ → heapBitsAux f₁ n = heapBitsAux f₂ n
  | 0, f₂, n, h1, h2 => by
    have hn : n = 0 := by omega
    subst hn
    cases f₂ <;> simp [heapBitsAux]
  | f₁ + 1, 0, n, h1, h2 => by
    have hn : n = 0 := by omega
    subst hn
    simp [heapBitsAux]
  | f₁ + 1, f₂ + 1, n, h1, h2 => by
    unfold heapBitsAux
    by_cases hn : n ≤ 1
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      rw [heapBitsAux_eq_of_le (by omega : n / 2 ≤ f₁) (by omega : n / 2 ≤ f₂)]

private theorem heapBits_one : heapBits 1 = [] := by
  decide

private theorem heapBits_two_mul {n : ℕ} (hn : 1 ≤ n) :
    heapBits (2 * n) = heapBits n ++ [false] := by
  have h1 : heapBitsAux (2 * n) (2 * n) = false :: heapBitsAux (2 * n - 1) n := by
    obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
    rw [hm, heapBitsAux]
    have hgt : ¬(m + 1 ≤ 1) := by omega
    have hdiv : (m + 1) / 2 = n := by omega
    have hmod : ¬((m + 1) % 2 = 1) := by omega
    simp [hgt, hdiv, hmod]
  have h2 : heapBitsAux (2 * n - 1) n = heapBitsAux n n :=
    heapBitsAux_eq_of_le (by omega) le_rfl
  simp [heapBits, h1, h2]

private theorem heapBits_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    heapBits (2 * n + 1) = heapBits n ++ [true] := by
  have h1 : heapBitsAux (2 * n + 1) (2 * n + 1) = true :: heapBitsAux (2 * n) n := by
    rw [heapBitsAux]
    have hgt : ¬(2 * n + 1 ≤ 1) := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    simp [hgt, hdiv, hmod]
  have h2 : heapBitsAux (2 * n) n = heapBitsAux n n :=
    heapBitsAux_eq_of_le (by omega) le_rfl
  simp [heapBits, h1, h2]

private theorem heapSubtree_append_false : ∀ (bs : List Bool) (t : BinTerm),
    heapSubtree (bs ++ [false]) t =
      (heapSubtree bs t).bind fun | .node _ l _ => some l | .leaf => none
  | [], .leaf => rfl
  | [], .node _ _ _ => rfl
  | false :: bs, .node _ l _ => heapSubtree_append_false bs l
  | true :: bs, .node _ _ r => heapSubtree_append_false bs r
  | b :: _, .leaf => by cases b <;> rfl

private theorem heapSubtree_append_true : ∀ (bs : List Bool) (t : BinTerm),
    heapSubtree (bs ++ [true]) t =
      (heapSubtree bs t).bind fun | .node _ _ r => some r | .leaf => none
  | [], .leaf => rfl
  | [], .node _ _ _ => rfl
  | false :: bs, .node _ l _ => heapSubtree_append_true bs l
  | true :: bs, .node _ _ r => heapSubtree_append_true bs r
  | b :: _, .leaf => by cases b <;> rfl

private theorem decodeBinTermBetaFrom_levelOrder (t₀ : BinTerm) :
    ∀ {h i : ℕ} {sub : BinTerm},
      heapSubtree (heapBits (i + 1)) t₀ = some sub →
      sub.IsCompleteBinary h →
      decodeBinTermBetaFrom (levelOrderNode t₀) h i = some sub
  | 0, i, sub, hsub, hcb => by
    cases sub with
    | leaf =>
      simp [decodeBinTermBetaFrom, levelOrderNode, heapFollow, hsub]
    | node _ _ _ => simp [BinTerm.IsCompleteBinary] at hcb
  | h + 1, i, sub, hsub, hcb => by
    cases sub with
    | leaf => simp [BinTerm.IsCompleteBinary] at hcb
    | node op l r =>
      obtain ⟨hop, hl, hr⟩ := hcb
      have hroot : levelOrderNode t₀ i = op := by
        simp [levelOrderNode, heapFollow, hsub]
      have hsubL : heapSubtree (heapBits ((2 * i + 1) + 1)) t₀ = some l := by
        rw [show (2 * i + 1) + 1 = 2 * (i + 1) by omega,
          heapBits_two_mul (Nat.succ_pos i), heapSubtree_append_false, hsub]
        rfl
      have hsubR : heapSubtree (heapBits ((2 * i + 2) + 1)) t₀ = some r := by
        rw [show (2 * i + 2) + 1 = 2 * (i + 1) + 1 by omega,
          heapBits_two_mul_add_one (Nat.succ_pos i), heapSubtree_append_true, hsub]
        rfl
      have ihL := decodeBinTermBetaFrom_levelOrder t₀ hsubL hl
      have ihR := decodeBinTermBetaFrom_levelOrder t₀ hsubR hr
      simp [decodeBinTermBetaFrom, hroot, hop, ihL, ihR]

private theorem decodeBinTermBetaFrom_congr_lt {ops₁ ops₂ : ℕ → BinOp} :
    ∀ {h i : ℕ},
      (∀ k < (i + 2) * 2 ^ h - 1, ops₁ k = ops₂ k) →
      decodeBinTermBetaFrom ops₁ h i = decodeBinTermBetaFrom ops₂ h i
  | 0, i, h => by
    have hi : i < (i + 2) * 2 ^ 0 - 1 := by simp
    simp only [decodeBinTermBetaFrom, h i hi]
  | h + 1, i, hk => by
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
    have hlt1 : (2 * i + 1 + 2) * 2 ^ h - 1 ≤ (i + 2) * 2 ^ (h + 1) - 1 := by
      have hmul : (2 * i + 1 + 2) * 2 ^ h ≤ (i + 2) * 2 ^ (h + 1) := by
        calc (2 * i + 1 + 2) * 2 ^ h
          _ ≤ (2 * (i + 2)) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
          _ = (i + 2) * (2 ^ h * 2) := by
            rw [Nat.mul_comm 2 (i + 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ h)]
          _ = (i + 2) * 2 ^ (h + 1) := by rw [← Nat.pow_succ]
      omega
    have hlt2 : (2 * i + 2 + 2) * 2 ^ h - 1 ≤ (i + 2) * 2 ^ (h + 1) - 1 := by
      have hmul : (2 * i + 2 + 2) * 2 ^ h ≤ (i + 2) * 2 ^ (h + 1) := le_of_eq <| by
        calc (2 * i + 2 + 2) * 2 ^ h
          _ = (2 * (i + 2)) * 2 ^ h := by rw [show 2 * i + 2 + 2 = 2 * (i + 2) by omega]
          _ = (i + 2) * (2 ^ h * 2) := by
            rw [Nat.mul_comm 2 (i + 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ h)]
          _ = (i + 2) * 2 ^ (h + 1) := by rw [← Nat.pow_succ]
      omega
    have hi : i < (i + 2) * 2 ^ (h + 1) - 1 := by
      have : i + 1 < (i + 2) * 2 ^ (h + 1) := by
        rw [Nat.pow_succ]
        have := Nat.mul_le_mul_left (i + 2) (show 2 ≤ 2 ^ h * 2 by omega)
        omega
      omega
    have ih1 := decodeBinTermBetaFrom_congr_lt (ops₁ := ops₁) (ops₂ := ops₂) (h := h)
      (i := 2 * i + 1) fun k hkl ↦ hk k (lt_of_lt_of_le hkl hlt1)
    have ih2 := decodeBinTermBetaFrom_congr_lt (ops₁ := ops₁) (ops₂ := ops₂) (h := h)
      (i := 2 * i + 2) fun k hkl ↦ hk k (lt_of_lt_of_le hkl hlt2)
    simp only [decodeBinTermBetaFrom, hk i hi, ih1, ih2]

/-- Any complete binary tree `t` of height `h` has a Gödel-$\beta$ code `(ap, bp)` encoding
`levelOrder h t` such that `decodeBinTermBeta h ap bp = some t`. -/
theorem exists_decodeBinTermBeta_of_isCompleteBinary {h : ℕ} {t : BinTerm}
    (ht : t.IsCompleteBinary h) :
    ∃ ap bp : ℕ, decodeBinTermBeta h ap bp = some t := by
  let encOps : List ℕ := (levelOrder h t).map encodeBinOp
  obtain ⟨ap, bp, hbeta⟩ := godel_beta_lemma encOps
  have hroot : heapSubtree (heapBits (0 + 1)) t = some t := by
    simp [heapBits_one, heapSubtree]
  have hdec : decodeBinTermBetaFrom (levelOrderNode t) h 0 = some t :=
    decodeBinTermBetaFrom_levelOrder t hroot ht
  have hagree : ∀ k < (0 + 2) * 2 ^ h - 1,
      decodeBinOp (godelBeta ap bp k) = levelOrderNode t k := by
    intro k hk
    have hk' : k < encOps.length := by
      simpa [encOps, levelOrder, Nat.pow_succ, Nat.mul_comm] using hk
    have hbk := hbeta k hk'
    simp only [encOps, levelOrder, List.getElem_map, List.getElem_range] at hbk
    rw [hbk, decodeBinOp_encodeBinOp]
  refine ⟨ap, bp, ?_⟩
  rw [decodeBinTermBeta, decodeBinTermBetaFrom_congr_lt hagree]
  exact hdec

/-- **Example `ex:complete-binary-tree`** (`4-1syntax.tex:146-194`): the term `1 + x₀ + 1` and its
height-3 complete binary embedding in `E_bin` have identical semantics on every state. -/
def exCompleteBinAExp : AExp :=
  .add (.add .one (.var 0)) .one

/-- Complete binary tree representation of `1 + x₀ + 1` (`ex:complete-binary-tree`). -/
def exCompleteBinTree : BinTerm :=
  embedAExp 2 exCompleteBinAExp

/-- Verification of Example `ex:complete-binary-tree`: `exCompleteBinTree` is complete binary of
height `3`, strips to `1 + x₀ + 1`, and matches `evalAExp` on every state. -/
theorem example_complete_binary_tree (σ : State) :
    exCompleteBinTree.IsCompleteBinary 3 ∧
    stripAExp exCompleteBinTree = some exCompleteBinAExp ∧
    evalBinAExp (some σ) exCompleteBinTree = some (evalAExp σ exCompleteBinAExp) := by
  obtain ⟨hcb, hst⟩ := embedAExp_spec (h := 2) (e := exCompleteBinAExp) (by decide)
  exact ⟨hcb, hst, evalBinAExp_of_stripAExp hst σ⟩

/-- Local per-node check `SemCheck` (`Eq:sem-def`, `4-2semantics.tex:213-225`) for arithmetic
expression value trees represented as level-order lists `p : List BinOp` and
`v : List (Option ℤ)`. -/
def checkAExpValueTree (h : ℕ) (σ : State) (p : List BinOp) (v : List (Option ℤ)) : Bool :=
  let internalOk := (List.range (2 ^ h - 1)).all fun i ↦
    let op := p.getD i .nullLeaf
    let vi := v.getD i none
    let vl := v.getD (2 * i + 1) none
    let vr := v.getD (2 * i + 2) none
    match op with
    | .nullOp => decide (vi = none)
    | .aZero => decide (vi = some 0)
    | .aOne => decide (vi = some 1)
    | .aVar x => decide (vi = some (σ.get x))
    | .aAdd => decide (vi = do return (← vl) + (← vr))
    | .aSub => decide (vi = do return (← vl) - (← vr))
    | .aMul => decide (vi = do return (← vl) * (← vr))
    | .aDiv => decide (vi = do return (← vl) / (← vr))
    | _ => false
  let leafOk := (List.range (2 ^ h)).all fun j ↦
    let i := (2 ^ h - 1) + j
    decide (p.getD i .nullLeaf = .nullLeaf ∧ v.getD i none = none)
  internalOk && leafOk

/-- **Examples `ex:semantic-tree` and `ex:value-tree`** (`4-2semantics.tex:26-110`):
on input state `{x₀ = 3}`, the valid value tree `⟨5, 4, 1, 1, 3, ⊥, ..., ⊥⟩` for `(1 + x₀) + 1`
passes `checkAExpValueTree` whereas the malformed tree `⟨6, 5, 1, 1, 3, ⊥, ..., ⊥⟩` is rejected. -/
theorem example_semantic_and_value_tree :
    let σ := State.init 3
    let p := levelOrder 3 exCompleteBinTree
    let vGood : List (Option ℤ) :=
      [some 5, some 4, some 1, some 1, some 3, none, none,
       none, none, none, none, none, none, none, none]
    let vBad : List (Option ℤ) :=
      [some 6, some 5, some 1, some 1, some 3, none, none,
       none, none, none, none, none, none, none, none]
    checkAExpValueTree 3 σ p vGood = true ∧ checkAExpValueTree 3 σ p vBad = false := by
  have hget : (State.init 3).get 0 = 3 := State.get_set_self State.empty 0 3
  have hp : levelOrder 3 exCompleteBinTree =
      [.aAdd, .aAdd, .aOne, .aOne, .aVar 0, .nullOp, .nullOp,
       .nullLeaf, .nullLeaf, .nullLeaf, .nullLeaf, .nullLeaf, .nullLeaf, .nullLeaf, .nullLeaf] := by
    decide
  dsimp only
  rw [hp]
  unfold checkAExpValueTree
  have hr7 : List.range (2 ^ 3 - 1) = [0, 1, 2, 3, 4, 5, 6] := by decide
  have hr8 : List.range (2 ^ 3) = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr7, hr8]
  simp [hget]

/-- Local sequential-composition check (`ex:sequential`, `4-2semantics.tex:123-150`):
verifies `σ_p^in = σ_c1^in`, `σ_c1^out = σ_c2^in`, and `σ_c2^out = σ_p^out`. -/
def checkSeqNode (p c₁ c₂ : State × State) : Bool :=
  decide (p.1 = c₁.1 ∧ c₁.2 = c₂.1 ∧ c₂.2 = p.2)

/-- **Example `ex:sequential`** (`4-2semantics.tex:123-150`): `(3, 5)` with children `(3, 4)` and
`(4, 5)` satisfies all three sequential-composition checks. -/
theorem example_sequential :
    checkSeqNode (State.init 3, State.init 5) (State.init 3, State.init 4)
      (State.init 4, State.init 5) = true := by
  simp [checkSeqNode]

/-! ### 2-nested sequence value trees for loops (`4-3loops.tex`) & Gödel-β encoding -/

/-- A 2-nested sequence value node (`4-3loops.tex:138-155`): an outer list of transitions, each
represented by an inner state sequence `List State` (length `2`, `[σ, π]`, for non-loops; length
`l + 1`, `[σ₀, ..., σ_l]`, for a `while` loop executing `l` iterations). -/
abbrev NestedNodeVal := List (List State)

/-- Local parent-child validity for 2-nested sequence value trees (`4-3loops.tex:138-155`,
`Eq:sem-def`) evaluated over a `Stmt` syntax tree. Each statement node carries a `NestedNodeVal`
whose outer length matches the number of transitions required by its parent, and every inner
sequence `[σ₀, ..., σ_l]` witnesses `EvalStmt s σ₀ σ_l`. -/
inductive ValidValTree : Stmt → NestedNodeVal → Prop
  /-- Assignment: every transition is `[σ, σ.set v (evalAExp σ e)]`. -/
  | assign (v : ℕ) (e : AExp) (runs : NestedNodeVal) :
      (∀ seq ∈ runs, ∃ σ : State, seq = [σ, σ.set v (evalAExp σ e)]) →
      ValidValTree (.assign v e) runs
  /-- Sequential composition: child runs supply matching `[σ, τ]` and `[τ, π]` transitions. -/
  | seq {s₁ s₂ : Stmt} {runs runs₁ runs₂ : NestedNodeVal} :
      ValidValTree s₁ runs₁ → ValidValTree s₂ runs₂ →
      (∀ seq ∈ runs, ∃ σ τ π : State,
        seq = [σ, π] ∧
        (∃ seq₁ ∈ runs₁, seq₁.head? = some σ ∧ seq₁.getLast? = some τ) ∧
        (∃ seq₂ ∈ runs₂, seq₂.head? = some τ ∧ seq₂.getLast? = some π)) →
      ValidValTree (.seq s₁ s₂) runs
  /-- Conditional: true-branch runs are witnessed by the child's outer transitions. -/
  | ifThen {b : BExp} {s : Stmt} {runs childRuns : NestedNodeVal} :
      ValidValTree s childRuns →
      (∀ seq ∈ runs, ∃ σ π : State, seq = [σ, π] ∧
        ((evalBExp σ b = false ∧ π = σ) ∨
         (evalBExp σ b = true ∧
           ∃ cseq ∈ childRuns, cseq.head? = some σ ∧ cseq.getLast? = some π))) →
      ValidValTree (.ifThen b s) runs
  /-- Loop (`4-3loops.tex:138-155`): every inner sequence `[σ₀, ..., σ_l]` satisfies `b` at each
  step `σ_j` (`j < l`), terminates with `b(σ_l) = false`, and every adjacent step `σ_j → σ_{j+1}`
  appears as an outer entry of the loop body's `childRuns`. -/
  | whileDo {b : BExp} {s : Stmt} {runs childRuns : NestedNodeVal} :
      ValidValTree s childRuns →
      (∀ seq ∈ runs,
        seq.length ≥ 1 ∧
        (∀ last, seq.getLast? = some last → evalBExp last b = false) ∧
        (∀ (j : ℕ) (hj : j + 1 < seq.length),
          evalBExp (seq[j]'(by omega)) b = true ∧
          ∃ cseq ∈ childRuns,
            cseq.head? = some (seq[j]'(by omega)) ∧
            cseq.getLast? = some (seq[j + 1]'hj))) →
      ValidValTree (.whileDo b s) runs

/-- Soundness of 2-nested sequence value trees (`4-3loops.tex`): every inner sequence in a valid
value tree witnesses big-step evaluation `EvalStmt s σ π`. -/
theorem evalStmt_of_validValTree {s : Stmt} {runs : NestedNodeVal}
    (hv : ValidValTree s runs) :
    ∀ seq ∈ runs, ∀ σ π : State, seq.head? = some σ → seq.getLast? = some π → EvalStmt s σ π := by
  induction hv with
  | assign v e runs h =>
    intro seq hseq σ π hhead hlast
    obtain ⟨σ₀, rfl⟩ := h seq hseq
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hhead hlast
    cases hhead; cases hlast
    exact EvalStmt.assign v e σ
  | seq _ _ hmatch ih1 ih2 =>
    intro seq hseq σ π hhead hlast
    obtain ⟨σ₀, τ, π₀, rfl, ⟨seq₁, hseq₁, hh1, hl1⟩, ⟨seq₂, hseq₂, hh2, hl2⟩⟩ := hmatch seq hseq
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hhead hlast
    cases hhead; cases hlast
    exact EvalStmt.seq (ih1 seq₁ hseq₁ σ τ hh1 hl1) (ih2 seq₂ hseq₂ τ π hh2 hl2)
  | ifThen _ hmatch ih =>
    intro seq hseq σ π hhead hlast
    obtain ⟨σ₀, π₀, rfl, hcases⟩ := hmatch seq hseq
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hhead hlast
    cases hhead; cases hlast
    rcases hcases with ⟨hb, rfl⟩ | ⟨hb, cseq, hcseq, hch, hcl⟩
    · exact EvalStmt.ifFalse hb
    · exact EvalStmt.ifTrue hb (ih cseq hcseq σ π hch hcl)
  | whileDo _ hmatch ih =>
    intro seq hseq σ π hhead hlast
    obtain ⟨hlen, hfalse, hsteps⟩ := hmatch seq hseq
    have hlast_b : evalBExp π _ = false := hfalse π hlast
    refine evalStmt_while_iff_exists_seq.2 ⟨seq.length - 1,
      fun i ↦ seq[i.1]'(by omega), ?_, ?_, ?_, hlast_b⟩
    · cases seq with
      | nil => simp at hlen
      | cons a as => simpa using hhead
    · rw [List.getLast?_eq_getElem?] at hlast
      rw [List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    · intro ⟨j, hj⟩
      have hj1 : j + 1 < seq.length := by omega
      obtain ⟨hb, cseq, hcseq, hch, hcl⟩ := hsteps j hj1
      exact ⟨hb, ih cseq hcseq _ _ hch hcl⟩

/-- Completeness of 2-nested sequence value trees (`4-3loops.tex`): for any finite batch of
terminating executions `(σ_i, π_i)` of `s`, there exists a valid 2-nested value tree realizing
all of them. -/
theorem exists_validValTree_of_batch (s : Stmt) :
    ∀ batch : List (State × State),
      (∀ p ∈ batch, EvalStmt s p.1 p.2) →
      ∃ runs : NestedNodeVal, ValidValTree s runs ∧
        ∀ p ∈ batch, ∃ seq ∈ runs, seq.head? = some p.1 ∧ seq.getLast? = some p.2 := by
  induction s with
  | assign v e =>
    intro batch hbatch
    refine ⟨batch.map fun p ↦ [p.1, p.2], ValidValTree.assign v e _ ?_, fun p hp ↦ ?_⟩
    · intro seq hseq
      obtain ⟨⟨σ, π⟩, hmem, rfl⟩ := List.mem_map.1 hseq
      have hev : EvalStmt (.assign v e) σ π := hbatch (σ, π) hmem
      cases hev
      exact ⟨σ, rfl⟩
    · exact ⟨[p.1, p.2], List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl⟩
  | seq s₁ s₂ ih1 ih2 =>
    intro batch hbatch
    have hex : ∀ p : State × State, p ∈ batch → ∃ τ, EvalStmt s₁ p.1 τ ∧ EvalStmt s₂ τ p.2 := by
      rintro ⟨σ, π⟩ hp
      have hev : EvalStmt (.seq s₁ s₂) σ π := hbatch (σ, π) hp
      cases hev with
      | seq h1 h2 => exact ⟨_, h1, h2⟩
    let b1 : List (State × State) :=
      batch.attach.map fun ⟨p, hp⟩ ↦ (p.1, Classical.choose (hex p hp))
    let b2 : List (State × State) :=
      batch.attach.map fun ⟨p, hp⟩ ↦ (Classical.choose (hex p hp), p.2)
    have hb1 : ∀ q ∈ b1, EvalStmt s₁ q.1 q.2 := by
      intro q hq
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hq
      exact (Classical.choose_spec (hex p hp)).1
    have hb2 : ∀ q ∈ b2, EvalStmt s₂ q.1 q.2 := by
      intro q hq
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hq
      exact (Classical.choose_spec (hex p hp)).2
    obtain ⟨r1, hv1, hr1⟩ := ih1 b1 hb1
    obtain ⟨r2, hv2, hr2⟩ := ih2 b2 hb2
    refine ⟨batch.map fun p ↦ [p.1, p.2], ValidValTree.seq hv1 hv2 ?_, fun p hp ↦
      ⟨[p.1, p.2], List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl⟩⟩
    intro seq hseq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hseq
    have h1 := hr1 (p.1, Classical.choose (hex p hp))
      (List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩)
    have h2 := hr2 (Classical.choose (hex p hp), p.2)
      (List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩)
    exact ⟨p.1, Classical.choose (hex p hp), p.2, rfl, h1, h2⟩
  | ifThen b s ih =>
    intro batch hbatch
    let trueBatch := batch.filter fun p ↦ evalBExp p.1 b
    have htb : ∀ p ∈ trueBatch, EvalStmt s p.1 p.2 := by
      rintro ⟨σ, π⟩ hp
      obtain ⟨hp', hb⟩ := List.mem_filter.1 hp
      have hev : EvalStmt (.ifThen b s) σ π := hbatch (σ, π) hp'
      cases hev with
      | ifTrue _ hs => exact hs
      | ifFalse hbf => simp [hbf] at hb
    obtain ⟨cRuns, hcv, hcspec⟩ := ih trueBatch htb
    refine ⟨batch.map fun p ↦ [p.1, p.2], ValidValTree.ifThen hcv ?_, fun p hp ↦
      ⟨[p.1, p.2], List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl⟩⟩
    intro seq hseq
    obtain ⟨⟨σ, π⟩, hmem, rfl⟩ := List.mem_map.1 hseq
    refine ⟨σ, π, rfl, ?_⟩
    cases hb : evalBExp σ b with
    | false =>
      left
      have hev : EvalStmt (.ifThen b s) σ π := hbatch (σ, π) hmem
      cases hev with
      | ifFalse _ => exact ⟨rfl, rfl⟩
      | ifTrue hbt _ => simp [hbt] at hb
    | true =>
      right
      exact ⟨rfl, hcspec (σ, π) (List.mem_filter.2 ⟨hmem, hb⟩)⟩
  | whileDo b s ih =>
    intro batch hbatch
    have hexSeq : ∀ p : State × State, p ∈ batch →
        ∃ seq : List State,
          seq.length ≥ 1 ∧ seq.head? = some p.1 ∧ seq.getLast? = some p.2 ∧
          evalBExp p.2 b = false ∧
          ∀ (j : ℕ) (hj : j + 1 < seq.length),
            evalBExp (seq[j]'(by omega)) b = true ∧
            EvalStmt s (seq[j]'(by omega)) (seq[j + 1]'hj) := by
      intro p hp
      obtain ⟨k, states, h0, hk, hstep, hfalse⟩ :=
        evalStmt_while_iff_exists_seq.1 (hbatch p hp)
      let seq := List.ofFn states
      refine ⟨seq, by simp [seq], ?_, ?_, hfalse, ?_⟩
      · have hlen : 0 < seq.length := by simp [seq]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
        have : seq[0] = states 0 := List.getElem_ofFn ..
        rw [this, h0]
      · have hlen : k < seq.length := by simp [seq]
        rw [List.getLast?_eq_getElem?, show seq.length - 1 = k by simp [seq],
          List.getElem?_eq_getElem hlen]
        have : seq[k] = states ⟨k, Nat.lt_succ_self k⟩ := List.getElem_ofFn ..
        rw [this, hk]
      · intro j hj
        have hjk : j < k := by simp [seq] at hj; omega
        have h1 : seq[j] = states ⟨j, by omega⟩ := List.getElem_ofFn ..
        have h2 : seq[j + 1] = states ⟨j + 1, by omega⟩ := List.getElem_ofFn ..
        rw [h1, h2]
        exact hstep ⟨j, hjk⟩
    let runs : NestedNodeVal := batch.attach.map fun x ↦ Classical.choose (hexSeq x.1 x.2)
    let pairsOf : List State → List (State × State) := fun seq ↦
      (List.range (seq.length - 1)).attach.map fun (x : {j // j ∈ List.range (seq.length - 1)}) ↦
        have hj' : x.1 + 1 < seq.length := by
          have := List.mem_range.1 x.2; omega
        (seq[x.1]'(by omega), seq[x.1 + 1]'hj')
    let childBatch : List (State × State) := runs.flatMap pairsOf
    have hcb : ∀ q ∈ childBatch, EvalStmt s q.1 q.2 := by
      intro q hq
      obtain ⟨seq, hseq, hqp⟩ := List.mem_flatMap.1 hq
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hseq
      obtain ⟨⟨j, hj⟩, -, rfl⟩ := List.mem_map.1 hqp
      dsimp only at hj ⊢
      have hj' : j + 1 < (Classical.choose (hexSeq p hp)).length := by
        have := List.mem_range.1 hj; omega
      exact ((Classical.choose_spec (hexSeq p hp)).2.2.2.2 j hj').2
    obtain ⟨cRuns, hcv, hcspec⟩ := ih childBatch hcb
    refine ⟨runs, ValidValTree.whileDo hcv ?_, fun p hp ↦ ?_⟩
    · intro seq hseq
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hseq
      dsimp only
      set s₀ := Classical.choose (hexSeq p hp)
      have hspec := Classical.choose_spec (hexSeq p hp)
      refine ⟨hspec.1, fun last hlast ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hspec.2.2.1] at hlast
        cases hlast; exact hspec.2.2.2.1
      · refine ⟨(hspec.2.2.2.2 j hj).1, ?_⟩
        have hmem_p : (s₀[j]'(by omega), s₀[j + 1]'hj) ∈ childBatch := by
          refine List.mem_flatMap.2 ⟨s₀,
            List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, ?_⟩
          refine List.mem_map.2 ⟨⟨j, List.mem_range.2 (by omega)⟩, List.mem_attach _ _, rfl⟩
        exact hcspec _ hmem_p
    · have hspec := Classical.choose_spec (hexSeq p hp)
      exact ⟨Classical.choose (hexSeq p hp),
        List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, hspec.2.1, hspec.2.2.1⟩

/-- Exact equivalence between big-step `EvalStmt` and existence of a valid 2-nested sequence
value tree (`4-3loops.tex:138-155`). -/
theorem evalStmt_iff_exists_validValTree (s : Stmt) (σ π : State) :
    EvalStmt s σ π ↔
      ∃ runs : NestedNodeVal, ValidValTree s runs ∧
        ∃ seq ∈ runs, seq.head? = some σ ∧ seq.getLast? = some π := by
  constructor
  · intro hev
    obtain ⟨runs, hv, hspec⟩ := exists_validValTree_of_batch s [(σ, π)] (by simpa using hev)
    exact ⟨runs, hv, hspec (σ, π) (by simp)⟩
  · rintro ⟨runs, hv, seq, hseq, hh, hl⟩
    exact evalStmt_of_validValTree hv seq hseq σ π hh hl

end Papers.arxiv_2405_16997
