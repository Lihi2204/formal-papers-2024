module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Rozplokhas, "LEGO-like Small-Model
   Constructions for Åqvist's Logics", arXiv:2404.18205, https://arxiv.org/abs/2404.18205.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18205.Applications
public import CslibFrontier.Computability.Complexity.Problems.Tautology
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Foundations.Syntax.PrefixParser
public import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Prefix-Token Encoding and Propositional Encoding for Åqvist's Logics

This module formalizes Appendix C (`sec:SAT_encoding`, `main.tex:1815-1881`) of Dmitry Rozplokhas,
*LEGO-like Small-Model Constructions for Åqvist's Logics* (`arXiv:2404.18205`), together with the
prefix-order binary encoding `encFormula : Formula ℕ ↪ List Bool` (matching
`Cslib.Complexity.encQBF`).

## Main definitions

* `Papers.arxiv_2404_18205.FormulaKind`, `Formula.tokens`, `encFormula`: prefix-order token
  representation and binary encoding of Åqvist formulas over `ℕ`.
* `Papers.arxiv_2404_18205.pVar`, `tVar`, `valVar`, `subVar`: disjoint variable families for
  `p_{i,j}`, `t_{i,j}`, propositional valuations `v_i^x`, and subformula truth values `v_i^ψ`.
* `Papers.arxiv_2404_18205.clausesEv`, `clausesTrans`, `clausesTotal`, `clausesAcyclic`,
  `encodeCountermodel`: the exact propositional encodings `F_E(φ)`, `F_F(φ)`, `F_{F+(CM)}(φ)`,
  and `F_G(φ)` in quantifier-free `Cslib.Logic.PL.QBF ℕ`.

## Main results

* `Papers.arxiv_2404_18205.parseEdges_eq_formulaEdges`: right-to-left token stack scan computes
  the exact AST child-index table of `φ`.
* `Papers.arxiv_2404_18205.encodeCountermodel_quantifierFree`: `encodeCountermodel L φ` is a
  classical (quantifier-free) propositional formula.
* `Papers.arxiv_2404_18205.encodeCountermodel_sat_iff`: `encodeCountermodel L φ` is classically
  satisfiable iff `φ` has a finite-frame `L`-countermodel on `Fin (smallModelBound φ)` falsifying
  `φ` at world `0`.
* `Papers.arxiv_2404_18205.isValidIn_iff_not_encodeCountermodel_mem_TAUTOLOGY`: `φ` is a theorem
  of Åqvist's logic `L` iff `(encodeCountermodel L φ).not ∈ TAUTOLOGY`.
* `Papers.arxiv_2404_18205.encoding_polarity_counterexample` and
  `encoding_F_multiplicity_counterexample`: witnesses documenting the polarity and `t_{i,j}`
  multiplicity notes in `README.md` (`## Formalization Notes`, `main.tex:1818,1876-1880`).
-/

public section

namespace Papers.arxiv_2404_18205

open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Prefix-Order Token Encoding of Åqvist Formulas (`encFormula`) -/

/-- The five syntax-node kinds of an Åqvist formula. -/
inductive FormulaKind : Type where
  /-- Propositional variable `x ∈ ℕ`. -/
  | var
  /-- Negation `¬ψ`. -/
  | neg
  /-- Conjunction `ψ₁ ∧ ψ₂`. -/
  | and
  /-- Necessity `□β`. -/
  | box
  /-- Conditional obligation `○(γ | α)`. -/
  | ob
  deriving DecidableEq, Inhabited

instance : Fintype FormulaKind :=
  ⟨{.var, .neg, .and, .box, .ob}, fun k => by cases k <;> simp⟩

/-- Prefix-order (Polish) token list of an Åqvist formula over `ℕ`. -/
@[expose] def Formula.tokens : Formula ℕ → List (FormulaKind × ℕ)
  | .var x => [(.var, x)]
  | .neg ψ => (.neg, 0) :: ψ.tokens
  | .and ψ₁ ψ₂ => (.and, 0) :: (ψ₁.tokens ++ ψ₂.tokens)
  | .box β => (.box, 0) :: β.tokens
  | .ob γ α => (.ob, 0) :: (γ.tokens ++ α.tokens)

@[simp]
theorem Formula.tokens_var (x : ℕ) : (Formula.var x).tokens = [(.var, x)] := rfl

@[simp]
theorem Formula.tokens_neg (ψ : Formula ℕ) :
    (Formula.neg ψ).tokens = (.neg, 0) :: ψ.tokens := rfl

@[simp]
theorem Formula.tokens_and (ψ₁ ψ₂ : Formula ℕ) :
    (Formula.and ψ₁ ψ₂).tokens = (.and, 0) :: (ψ₁.tokens ++ ψ₂.tokens) := rfl

@[simp]
theorem Formula.tokens_box (β : Formula ℕ) :
    (Formula.box β).tokens = (.box, 0) :: β.tokens := rfl

@[simp]
theorem Formula.tokens_ob (γ α : Formula ℕ) :
    (Formula.ob γ α).tokens = (.ob, 0) :: (γ.tokens ++ α.tokens) := rfl

/-- A formula has one prefix token per syntax node: `φ.tokens.length = |φ|`. -/
theorem Formula.length_tokens (φ : Formula ℕ) : φ.tokens.length = φ.size := by
  induction φ <;> simp [Formula.tokens, *, Nat.add_assoc, Nat.add_comm]

/-- Prefix parser step for `Formula.tokens`. -/
def readFormulaToken : FormulaKind × ℕ → Option (Cslib.PrefixParser.Step (Formula ℕ))
  | (.var, x) => some (.atom (.var x))
  | (.neg, 0) => some (.unary .neg)
  | (.and, 0) => some (.binary .and)
  | (.box, 0) => some (.unary .box)
  | (.ob, 0) => some (.binary .ob)
  | _ => none

/-- Parsing `φ.tokens ++ rest` recovers `φ` and `rest`. -/
theorem parseFuel_formulaTokens (φ : Formula ℕ) (rest : List (FormulaKind × ℕ)) (fuel : ℕ)
    (hf : φ.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readFormulaToken fuel (φ.tokens ++ rest) = some (φ, rest) := by
  induction φ generalizing fuel rest with
  | var _ =>
    cases fuel <;> simp_all [Formula.tokens, Cslib.PrefixParser.parseFuel, readFormulaToken]
  | neg ψ ih | box ψ ih =>
    cases fuel with
    | zero => simp [Formula.tokens] at hf
    | succ fuel =>
      simp only [Formula.tokens, List.length_cons] at hf
      simp only [Formula.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readFormulaToken]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]
      rfl
  | and ψ₁ ψ₂ ih₁ ih₂ | ob ψ₁ ψ₂ ih₁ ih₂ =>
    cases fuel with
    | zero => simp [Formula.tokens] at hf
    | succ fuel =>
      simp only [Formula.tokens, List.length_cons, List.length_append] at hf
      simp only [Formula.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readFormulaToken]
      rw [ih₁ (ψ₂.tokens ++ rest) fuel
        ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ih₂ rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]
      rfl

/-- Prefix tokens determine the formula uniquely. -/
theorem Formula.tokens_injective : Function.Injective Formula.tokens := fun φ ψ h =>
  (Cslib.PrefixParser.append_injective parseFuel_formulaTokens (rest := []) (rest' := [])
    (by simpa using h)).1

/-- Unary index of a `FormulaKind`. -/
@[expose] def formulaKindIndex : FormulaKind → ℕ
  | .var => 0
  | .neg => 1
  | .and => 2
  | .box => 3
  | .ob => 4

theorem formulaKindIndex_injective : Function.Injective formulaKindIndex := fun a b h => by
  cases a <;> cases b <;> simp_all [formulaKindIndex]

/-- Encoding of `FormulaKind` in unary. -/
@[expose] def encFormulaKind : FormulaKind ↪ List Bool :=
  ⟨fun k => encUnary (formulaKindIndex k), encUnary.injective.comp formulaKindIndex_injective⟩

/-- Encoding of a single formula token `(kind, payload)`. -/
abbrev encFormulaToken : FormulaKind × ℕ ↪ List Bool :=
  encPair encFormulaKind encNat

/-- Binary encoding of Åqvist formulas over `ℕ` by their framed prefix token list, directly
analogous to `Cslib.Complexity.encQBF`. -/
@[expose] def encFormula : Formula ℕ ↪ List Bool :=
  ⟨fun φ => encList encFormulaToken φ.tokens,
    fun _ _ h => Formula.tokens_injective ((encList encFormulaToken).injective h)⟩

theorem encFormula_apply (φ : Formula ℕ) :
    encFormula φ = encList encFormulaToken φ.tokens := rfl

/-! ### Propositional Variable Encoding and Disjunction Helper -/

/-- Propositional variable `p_{i,j}` encoding `w_i ⪰ w_j` (`main.tex:1823`). -/
@[expose] def pVar (i j : ℕ) : ℕ := 4 * Nat.pair i j

/-- Propositional variable `t_{i,j}` encoding `w_i ⪰^t w_j` for acyclicity (`main.tex:1859`). -/
@[expose] def tVar (i j : ℕ) : ℕ := 4 * Nat.pair i j + 1

/-- Propositional variable encoding `w_i ∈ V(x)` for atomic variable `x`. -/
@[expose] def valVar (i x : ℕ) : ℕ := 4 * Nat.pair i x + 2

/-- Propositional variable `v_i^{ψ_k}` encoding `M, w_i ⊨ ψ_k` for subformula at AST position `k`
(`main.tex:1824`). -/
@[expose] def subVar (i k : ℕ) : ℕ := 4 * Nat.pair i k + 3

theorem pVar_eq (i j : ℕ) : pVar i j = 4 * Nat.pair i j := rfl

theorem tVar_eq (i j : ℕ) : tVar i j = 4 * Nat.pair i j + 1 := rfl

theorem valVar_eq (i x : ℕ) : valVar i x = 4 * Nat.pair i x + 2 := rfl

theorem subVar_eq (i k : ℕ) : subVar i k = 4 * Nat.pair i k + 3 := rfl

theorem pVar_injective {i₁ j₁ i₂ j₂ : ℕ} (h : pVar i₁ j₁ = pVar i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hpair : Nat.pair i₁ j₁ = Nat.pair i₂ j₂ := by simp only [pVar] at h; omega
  exact Nat.pair_eq_pair.mp hpair

theorem tVar_injective {i₁ j₁ i₂ j₂ : ℕ} (h : tVar i₁ j₁ = tVar i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hpair : Nat.pair i₁ j₁ = Nat.pair i₂ j₂ := by simp only [tVar] at h; omega
  exact Nat.pair_eq_pair.mp hpair

theorem valVar_injective {i₁ x₁ i₂ x₂ : ℕ} (h : valVar i₁ x₁ = valVar i₂ x₂) :
    i₁ = i₂ ∧ x₁ = x₂ := by
  have hpair : Nat.pair i₁ x₁ = Nat.pair i₂ x₂ := by simp only [valVar] at h; omega
  exact Nat.pair_eq_pair.mp hpair

theorem subVar_injective {i₁ k₁ i₂ k₂ : ℕ} (h : subVar i₁ k₁ = subVar i₂ k₂) :
    i₁ = i₂ ∧ k₁ = k₂ := by
  have hpair : Nat.pair i₁ k₁ = Nat.pair i₂ k₂ := by simp only [subVar] at h; omega
  exact Nat.pair_eq_pair.mp hpair

/-- Disjunction of a list of QBF formulas, `bot` for the empty list. -/
@[expose] def qbfDisj (l : List (QBF ℕ)) : QBF ℕ :=
  l.foldr QBF.or .bot

theorem eval_qbfDisj_eq_true_iff (σ : ℕ → Bool) (l : List (QBF ℕ)) :
    (qbfDisj l).eval σ = true ↔ ∃ ψ ∈ l, ψ.eval σ = true := by
  induction l with
  | nil => simp [qbfDisj]
  | cons a l ih =>
    simp only [qbfDisj, List.foldr_cons, QBF.eval_or, Bool.or_eq_true, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

theorem quantifierFree_qbfDisj {l : List (QBF ℕ)} (h : ∀ ψ ∈ l, ψ.QuantifierFree) :
    (qbfDisj l).QuantifierFree := by
  induction l with
  | nil => simp [qbfDisj]
  | cons a l ih =>
    simp only [qbfDisj, List.foldr_cons, QBF.quantifierFree_or]
    exact ⟨h a List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem a hψ)⟩

/-- Prefix-order tokens of `qbfDisj l`. -/
theorem tokens_qbfDisj (l : List (QBF ℕ)) :
    (qbfDisj l).tokens = l.flatMap (fun φ => (QBF.Kind.or, 0) :: φ.tokens) ++ [(.bot, 0)] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [qbfDisj, List.foldr_cons, QBF.tokens, List.flatMap_cons, List.cons_append,
      List.append_assoc]
    congr 1
    rw [← qbfDisj, ih]

private theorem eval_conj_eq_true_iff (σ : ℕ → Bool) (l : List (QBF ℕ)) :
    (QBF.conj l).eval σ = true ↔ ∀ ψ ∈ l, ψ.eval σ = true := by
  induction l with
  | nil => simp [QBF.conj]
  | cons a l ih =>
    simp only [QBF.conj, List.foldr_cons, QBF.eval_and, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ => ih

private theorem quantifierFree_conj {l : List (QBF ℕ)} (h : ∀ ψ ∈ l, ψ.QuantifierFree) :
    (QBF.conj l).QuantifierFree := by
  induction l with
  | nil => simp [QBF.conj]
  | cons a l ih =>
    simp only [QBF.conj, List.foldr_cons, QBF.quantifierFree_and]
    exact ⟨h a List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem a hψ)⟩

private theorem eval_imp_eq_true_iff (σ : ℕ → Bool) (a b : QBF ℕ) :
    (QBF.imp a b).eval σ = true ↔ (a.eval σ = true → b.eval σ = true) := by
  simp only [QBF.imp, QBF.eval_or, QBF.eval_not, Bool.or_eq_true, Bool.not_eq_true']
  cases a.eval σ <;> cases b.eval σ <;> simp

private theorem eval_iff_eq_true_iff (σ : ℕ → Bool) (a b : QBF ℕ) :
    (QBF.iff a b).eval σ = true ↔ (a.eval σ = b.eval σ) := by
  simp only [QBF.iff, QBF.eval_or, QBF.eval_and, QBF.eval_not]
  cases a.eval σ <;> cases b.eval σ <;> simp

private theorem quantifierFree_imp {a b : QBF ℕ} (ha : a.QuantifierFree) (hb : b.QuantifierFree) :
    (QBF.imp a b).QuantifierFree := by
  simp [QBF.imp, ha, hb]

private theorem quantifierFree_iff {a b : QBF ℕ} (ha : a.QuantifierFree) (hb : b.QuantifierFree) :
    (QBF.iff a b).QuantifierFree := by
  simp [QBF.iff, ha, hb]

/-! ### AST Child-Index Scan on Prefix Tokens -/

/-- A parsed AST node record `((kind, payload), (idx, child1, child2))`. -/
abbrev NodeRec : Type := (FormulaKind × ℕ) × (ℕ × (ℕ × ℕ))

/-- Structural AST node-record list starting at token index `k₀`. -/
def formulaEdges (k₀ : ℕ) : Formula ℕ → List NodeRec
  | .var x => [((.var, x), (k₀, (0, 0)))]
  | .neg ψ => ((.neg, 0), (k₀, (k₀ + 1, 0))) :: formulaEdges (k₀ + 1) ψ
  | .and ψ₁ ψ₂ =>
      ((.and, 0), (k₀, (k₀ + 1, k₀ + 1 + ψ₁.size))) ::
        (formulaEdges (k₀ + 1) ψ₁ ++ formulaEdges (k₀ + 1 + ψ₁.size) ψ₂)
  | .box β => ((.box, 0), (k₀, (k₀ + 1, 0))) :: formulaEdges (k₀ + 1) β
  | .ob γ α =>
      ((.ob, 0), (k₀, (k₀ + 1, k₀ + 1 + γ.size))) ::
        (formulaEdges (k₀ + 1) γ ++ formulaEdges (k₀ + 1 + γ.size) α)

/-- One step of the right-to-left stack scan over indexed prefix tokens, for fixed kind `kind`. -/
@[expose] def parseEdgeStepAt : FormulaKind → ℕ → ℕ → (List ℕ × List NodeRec) →
    (List ℕ × List NodeRec)
  | .var, x, k, (st, es) => (k :: st, ((.var, x), (k, (0, 0))) :: es)
  | .neg, x, k, (st, es) => (k :: st.tail, ((.neg, x), (k, (st.headD 0, 0))) :: es)
  | .box, x, k, (st, es) => (k :: st.tail, ((.box, x), (k, (st.headD 0, 0))) :: es)
  | .and, x, k, (st, es) =>
      (k :: st.tail.tail, ((.and, x), (k, (st.headD 0, st.tail.headD 0))) :: es)
  | .ob, x, k, (st, es) =>
      (k :: st.tail.tail, ((.ob, x), (k, (st.headD 0, st.tail.headD 0))) :: es)

/-- One step of the right-to-left stack scan over `(token, index)`. -/
@[expose] def parseEdgeStep (acc : List ℕ × List NodeRec) (item : (FormulaKind × ℕ) × ℕ) :
    List ℕ × List NodeRec :=
  parseEdgeStepAt item.1.1 item.1.2 item.2 acc

theorem parseEdgeStep_eq (acc : List ℕ × List NodeRec) (item : (FormulaKind × ℕ) × ℕ) :
    parseEdgeStep acc item = parseEdgeStepAt item.1.1 item.1.2 item.2 acc := rfl

theorem parseEdgeStepAt_var (x k : ℕ) (st : List ℕ) (es : List NodeRec) :
    parseEdgeStepAt .var x k (st, es) = (k :: st, ((.var, x), (k, (0, 0))) :: es) := rfl

theorem parseEdgeStepAt_neg (x k : ℕ) (st : List ℕ) (es : List NodeRec) :
    parseEdgeStepAt .neg x k (st, es) =
      (k :: st.tail, ((.neg, x), (k, (st.headD 0, 0))) :: es) := rfl

theorem parseEdgeStepAt_box (x k : ℕ) (st : List ℕ) (es : List NodeRec) :
    parseEdgeStepAt .box x k (st, es) =
      (k :: st.tail, ((.box, x), (k, (st.headD 0, 0))) :: es) := rfl

theorem parseEdgeStepAt_and (x k : ℕ) (st : List ℕ) (es : List NodeRec) :
    parseEdgeStepAt .and x k (st, es) =
      (k :: st.tail.tail, ((.and, x), (k, (st.headD 0, st.tail.headD 0))) :: es) := rfl

theorem parseEdgeStepAt_ob (x k : ℕ) (st : List ℕ) (es : List NodeRec) :
    parseEdgeStepAt .ob x k (st, es) =
      (k :: st.tail.tail, ((.ob, x), (k, (st.headD 0, st.tail.headD 0))) :: es) := rfl

/-- Right-to-left token scan recovering the complete AST node-record list of `φ`. -/
@[expose] def parseEdges (φ : Formula ℕ) : List NodeRec :=
  ((φ.tokens.zipIdx 0).reverse.foldl parseEdgeStep ([], [])).2

private theorem zipIdx_append {α : Type*} (l₁ l₂ : List α) (k : ℕ) :
    (l₁ ++ l₂).zipIdx k = l₁.zipIdx k ++ l₂.zipIdx (k + l₁.length) := by
  induction l₁ generalizing k with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.zipIdx_cons, List.length_cons, ih (k + 1)]
    congr 1
    rw [Nat.add_assoc, Nat.add_comm 1 l₁.length]

private theorem foldl_parseEdgeStep (φ : Formula ℕ) (k₀ : ℕ) (st : List ℕ) (es : List NodeRec) :
    (φ.tokens.zipIdx k₀).reverse.foldl parseEdgeStep (st, es) =
      (k₀ :: st, formulaEdges k₀ φ ++ es) := by
  induction φ generalizing k₀ st es with
  | var x =>
    simp [Formula.tokens, parseEdgeStep, parseEdgeStepAt, formulaEdges]
  | neg ψ ih =>
    simp only [Formula.tokens, List.zipIdx_cons, List.reverse_cons, List.foldl_append, ih,
      List.foldl_cons, List.foldl_nil, parseEdgeStep, parseEdgeStepAt, List.tail_cons,
      List.headD_cons, formulaEdges, List.cons_append]
  | box β ih =>
    simp only [Formula.tokens, List.zipIdx_cons, List.reverse_cons, List.foldl_append, ih,
      List.foldl_cons, List.foldl_nil, parseEdgeStep, parseEdgeStepAt, List.tail_cons,
      List.headD_cons, formulaEdges, List.cons_append]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [Formula.tokens, List.zipIdx_cons, zipIdx_append, Formula.length_tokens,
      List.reverse_cons, List.reverse_append, List.foldl_append, ih₂, ih₁, List.foldl_cons,
      List.foldl_nil, parseEdgeStep, parseEdgeStepAt, List.tail_cons, List.headD_cons,
      formulaEdges, List.cons_append, List.append_assoc]
  | ob γ α ihγ ihα =>
    simp only [Formula.tokens, List.zipIdx_cons, zipIdx_append, Formula.length_tokens,
      List.reverse_cons, List.reverse_append, List.foldl_append, ihα, ihγ, List.foldl_cons,
      List.foldl_nil, parseEdgeStep, parseEdgeStepAt, List.tail_cons, List.headD_cons,
      formulaEdges, List.cons_append, List.append_assoc]

/-- The token-based scan `parseEdges φ` agrees identically with the recursive AST traversal
`formulaEdges 0 φ`. -/
theorem parseEdges_eq_formulaEdges (φ : Formula ℕ) :
    parseEdges φ = formulaEdges 0 φ := by
  rw [parseEdges, foldl_parseEdgeStep]
  simp

/-! ### Appendix C Propositional Clauses (`C^ev`, `C^trans`, `C^total`, `C^acyclic`) -/

/-- Evaluation clauses for a single AST node record across all `N` worlds (`main.tex:1829-1845`). -/
@[expose] def nodeClausesAt (N : ℕ) (kind : FormulaKind) (x k c₁ c₂ : ℕ) : List (QBF ℕ) :=
  match kind with
  | .var =>
    (List.range N).map fun i =>
      QBF.iff (QBF.var (subVar i k)) (QBF.var (valVar i x))
  | .neg =>
    (List.range N).map fun i =>
      QBF.iff (QBF.var (subVar i k)) (QBF.not (QBF.var (subVar i c₁)))
  | .and =>
    (List.range N).map fun i =>
      QBF.iff (QBF.var (subVar i k)) (QBF.and (QBF.var (subVar i c₁)) (QBF.var (subVar i c₂)))
  | .box =>
    (List.range N).map fun i =>
      QBF.iff (QBF.var (subVar i k))
        (QBF.conj ((List.range N).map fun j => QBF.var (subVar j c₁)))
  | .ob =>
    (List.range N).map fun i =>
      QBF.iff (QBF.var (subVar i k))
        (QBF.conj ((List.range N).map fun j =>
          QBF.or (QBF.var (subVar j c₁))
            (QBF.or (QBF.not (QBF.var (subVar j c₂)))
              (qbfDisj ((List.range N).map fun t =>
                QBF.and (QBF.var (pVar t j))
                  (QBF.and (QBF.not (QBF.var (pVar j t))) (QBF.var (subVar t c₂))))))))

/-- Evaluation clauses `C^ev(φ)` (`main.tex:1829-1845`). -/
@[expose] def clausesEv (N : ℕ) (φ : Formula ℕ) : List (QBF ℕ) :=
  (parseEdges φ).flatMap fun r => nodeClausesAt N r.1.1 r.1.2 r.2.1 r.2.2.1 r.2.2.2

/-- Transitivity clauses `C^trans` (`main.tex:1851-1853`). -/
@[expose] def clausesTrans (N : ℕ) : List (QBF ℕ) :=
  (List.range N).flatMap fun i =>
    (List.range N).flatMap fun j =>
      (List.range N).map fun k =>
        QBF.imp (QBF.and (QBF.var (pVar i j)) (QBF.var (pVar j k))) (QBF.var (pVar i k))

/-- Totality clauses `C^total` (`main.tex:1854-1856`). -/
@[expose] def clausesTotal (N : ℕ) : List (QBF ℕ) :=
  (List.range N).flatMap fun i =>
    (List.range N).map fun j =>
      QBF.or (QBF.var (pVar i j)) (QBF.var (pVar j i))

/-- Acyclicity clauses `C^acyclic` (`main.tex:1861-1870`). -/
@[expose] def clausesAcyclic (N : ℕ) : List (QBF ℕ) :=
  ((List.range N).flatMap fun i =>
    (List.range N).flatMap fun j =>
      (List.range N).map fun k =>
        QBF.imp (QBF.and (QBF.var (tVar i j)) (QBF.var (tVar j k))) (QBF.var (tVar i k)))
  ++ ((List.range N).map fun i => QBF.not (QBF.var (tVar i i)))
  ++ ((List.range N).flatMap fun i =>
    (List.range N).map fun j => QBF.imp (QBF.var (pVar i j)) (QBF.var (tVar i j)))

/-- **Propositional Countermodel Encoding `F_L(φ)`** (`main.tex:1874-1880`) over `N = 5 * |φ|²`
worlds: satisfiable iff `φ` has a finite-frame `L`-countermodel on `Fin N` falsifying `φ` at
world `0`. -/
@[expose] def encodeCountermodel (L : Logic) (φ : Formula ℕ) : QBF ℕ :=
  let N := smallModelBound φ
  let base := QBF.and (QBF.not (QBF.var (subVar 0 0))) (QBF.conj (clausesEv N φ))
  match L with
  | .E => base
  | .F => QBF.and base (QBF.conj (clausesAcyclic N))
  | .FCM => QBF.and base (QBF.conj (clausesTrans N))
  | .G => QBF.and base (QBF.and (QBF.conj (clausesTrans N)) (QBF.conj (clausesTotal N)))

theorem nodeClausesAt_var (N x k c₁ c₂ : ℕ) :
    nodeClausesAt N .var x k c₁ c₂ =
      (List.range N).map fun i => QBF.iff (QBF.var (subVar i k)) (QBF.var (valVar i x)) := rfl

theorem nodeClausesAt_neg (N x k c₁ c₂ : ℕ) :
    nodeClausesAt N .neg x k c₁ c₂ =
      (List.range N).map fun i =>
        QBF.iff (QBF.var (subVar i k)) (QBF.not (QBF.var (subVar i c₁))) := rfl

theorem nodeClausesAt_and (N x k c₁ c₂ : ℕ) :
    nodeClausesAt N .and x k c₁ c₂ =
      (List.range N).map fun i =>
        QBF.iff (QBF.var (subVar i k))
          (QBF.and (QBF.var (subVar i c₁)) (QBF.var (subVar i c₂))) := rfl

theorem nodeClausesAt_box (N x k c₁ c₂ : ℕ) :
    nodeClausesAt N .box x k c₁ c₂ =
      (List.range N).map fun i =>
        QBF.iff (QBF.var (subVar i k))
          (QBF.conj ((List.range N).map fun j => QBF.var (subVar j c₁))) := rfl

theorem nodeClausesAt_ob (N x k c₁ c₂ : ℕ) :
    nodeClausesAt N .ob x k c₁ c₂ =
      (List.range N).map fun i =>
        QBF.iff (QBF.var (subVar i k))
          (QBF.conj ((List.range N).map fun j =>
            QBF.or (QBF.var (subVar j c₁))
              (QBF.or (QBF.not (QBF.var (subVar j c₂)))
                (qbfDisj ((List.range N).map fun t =>
                  QBF.and (QBF.var (pVar t j))
                    (QBF.and (QBF.not (QBF.var (pVar j t)))
                      (QBF.var (subVar t c₂)))))))) := rfl

theorem clausesEv_eq (N : ℕ) (φ : Formula ℕ) :
    clausesEv N φ =
      (parseEdges φ).flatMap fun r => nodeClausesAt N r.1.1 r.1.2 r.2.1 r.2.2.1 r.2.2.2 := rfl

theorem clausesTrans_eq (N : ℕ) :
    clausesTrans N =
      (List.range N).flatMap fun i =>
        (List.range N).flatMap fun j =>
          (List.range N).map fun k =>
            QBF.imp (QBF.and (QBF.var (pVar i j)) (QBF.var (pVar j k)))
              (QBF.var (pVar i k)) := rfl

theorem clausesTotal_eq (N : ℕ) :
    clausesTotal N =
      (List.range N).flatMap fun i =>
        (List.range N).map fun j =>
          QBF.or (QBF.var (pVar i j)) (QBF.var (pVar j i)) := rfl

theorem clausesAcyclic_eq (N : ℕ) :
    clausesAcyclic N =
      ((List.range N).flatMap fun i =>
        (List.range N).flatMap fun j =>
          (List.range N).map fun k =>
            QBF.imp (QBF.and (QBF.var (tVar i j)) (QBF.var (tVar j k))) (QBF.var (tVar i k)))
      ++ ((List.range N).map fun i => QBF.not (QBF.var (tVar i i)))
      ++ ((List.range N).flatMap fun i =>
        (List.range N).map fun j => QBF.imp (QBF.var (pVar i j)) (QBF.var (tVar i j))) := rfl

theorem encodeCountermodel_E (φ : Formula ℕ) :
    encodeCountermodel .E φ =
      QBF.and (QBF.not (QBF.var (subVar 0 0)))
        (QBF.conj (clausesEv (smallModelBound φ) φ)) := rfl

theorem encodeCountermodel_F (φ : Formula ℕ) :
    encodeCountermodel .F φ =
      QBF.and
        (QBF.and (QBF.not (QBF.var (subVar 0 0)))
          (QBF.conj (clausesEv (smallModelBound φ) φ)))
        (QBF.conj (clausesAcyclic (smallModelBound φ))) := rfl

theorem encodeCountermodel_FCM (φ : Formula ℕ) :
    encodeCountermodel .FCM φ =
      QBF.and
        (QBF.and (QBF.not (QBF.var (subVar 0 0)))
          (QBF.conj (clausesEv (smallModelBound φ) φ)))
        (QBF.conj (clausesTrans (smallModelBound φ))) := rfl

theorem encodeCountermodel_G (φ : Formula ℕ) :
    encodeCountermodel .G φ =
      QBF.and
        (QBF.and (QBF.not (QBF.var (subVar 0 0)))
          (QBF.conj (clausesEv (smallModelBound φ) φ)))
        (QBF.and (QBF.conj (clausesTrans (smallModelBound φ)))
          (QBF.conj (clausesTotal (smallModelBound φ)))) := rfl

/-! ### Quantifier-Freeness of `encodeCountermodel` -/

private theorem nodeClausesAt_quantifierFree (N : ℕ) (kind : FormulaKind) (x k c₁ c₂ : ℕ) :
    ∀ ψ ∈ nodeClausesAt N kind x k c₁ c₂, ψ.QuantifierFree := by
  cases kind with
  | var | neg | and =>
    intro ψ hψ
    simp only [nodeClausesAt, List.mem_map] at hψ
    obtain ⟨i, _, rfl⟩ := hψ
    exact quantifierFree_iff (by simp) (by simp)
  | box =>
    intro ψ hψ
    simp only [nodeClausesAt, List.mem_map] at hψ
    obtain ⟨i, _, rfl⟩ := hψ
    refine quantifierFree_iff (by simp) (quantifierFree_conj fun χ hχ => ?_)
    simp only [List.mem_map] at hχ
    obtain ⟨j, _, rfl⟩ := hχ
    simp
  | ob =>
    intro ψ hψ
    simp only [nodeClausesAt, List.mem_map] at hψ
    obtain ⟨i, _, rfl⟩ := hψ
    refine quantifierFree_iff (by simp) (quantifierFree_conj fun χ hχ => ?_)
    simp only [List.mem_map] at hχ
    obtain ⟨j, _, rfl⟩ := hχ
    simp only [QBF.quantifierFree_or, QBF.quantifierFree_var, QBF.quantifierFree_not, true_and]
    refine quantifierFree_qbfDisj fun η hη => ?_
    simp only [List.mem_map] at hη
    obtain ⟨t, _, rfl⟩ := hη
    simp

/-- `encodeCountermodel L φ` is quantifier-free (a classical propositional formula). -/
theorem encodeCountermodel_quantifierFree (L : Logic) (φ : Formula ℕ) :
    (encodeCountermodel L φ).QuantifierFree := by
  have hev : (QBF.conj (clausesEv (smallModelBound φ) φ)).QuantifierFree := by
    refine quantifierFree_conj fun ψ hψ => ?_
    simp only [clausesEv, List.mem_flatMap] at hψ
    obtain ⟨r, _, hr⟩ := hψ
    exact nodeClausesAt_quantifierFree _ _ _ _ _ _ ψ hr
  have htr : (QBF.conj (clausesTrans (smallModelBound φ))).QuantifierFree := by
    refine quantifierFree_conj fun ψ hψ => ?_
    simp only [clausesTrans, List.mem_flatMap, List.mem_map] at hψ
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hψ
    exact quantifierFree_imp (by simp) (by simp)
  have hto : (QBF.conj (clausesTotal (smallModelBound φ))).QuantifierFree := by
    refine quantifierFree_conj fun ψ hψ => ?_
    simp only [clausesTotal, List.mem_flatMap, List.mem_map] at hψ
    obtain ⟨_, _, _, _, rfl⟩ := hψ
    simp
  have hacyc : (QBF.conj (clausesAcyclic (smallModelBound φ))).QuantifierFree := by
    refine quantifierFree_conj fun ψ hψ => ?_
    simp only [clausesAcyclic, List.mem_append, List.mem_flatMap, List.mem_map] at hψ
    rcases hψ with (⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩
    · exact quantifierFree_imp (by simp) (by simp)
    · simp
    · exact quantifierFree_imp (by simp) (by simp)
  cases L <;> simp [encodeCountermodel, hev, htr, hto, hacyc]

/-! ### Semantic Correspondence (Soundness, Completeness, and Bijection) -/

/-- The `Fin N` preference model extracted from a Boolean assignment `σ : ℕ → Bool`. -/
def modelOfAssignment {N : ℕ} (hN : 0 < N) (σ : ℕ → Bool) : PreferenceModel ℕ (Fin N) where
  pref i j := σ (pVar i.val j.val) = true
  val x := { i | σ (valVar i.val x) = true }
  nonempty := ⟨⟨0, hN⟩⟩

/-- Subformula evaluation helper: truth value of the subformula at AST position `k` in `φ`
under model `M`. -/
private noncomputable def evalSubAt {N : ℕ} (M : PreferenceModel ℕ (Fin N)) (k₀ : ℕ) :
    Formula ℕ → ℕ → ℕ → Bool
  | .var x, i, _ =>
      if h : i < N then @decide (M.Sat ⟨i, h⟩ (.var x)) (Classical.propDecidable _) else false
  | .neg ψ, i, k =>
      if k = k₀ then
        (if h : i < N then @decide (M.Sat ⟨i, h⟩ (.neg ψ)) (Classical.propDecidable _) else false)
      else evalSubAt M (k₀ + 1) ψ i k
  | .and ψ₁ ψ₂, i, k =>
      if k = k₀ then
        (if h : i < N then
          @decide (M.Sat ⟨i, h⟩ (.and ψ₁ ψ₂)) (Classical.propDecidable _) else false)
      else if k < k₀ + 1 + ψ₁.size then evalSubAt M (k₀ + 1) ψ₁ i k
      else evalSubAt M (k₀ + 1 + ψ₁.size) ψ₂ i k
  | .box β, i, k =>
      if k = k₀ then
        (if h : i < N then @decide (M.Sat ⟨i, h⟩ (.box β)) (Classical.propDecidable _) else false)
      else evalSubAt M (k₀ + 1) β i k
  | .ob γ α, i, k =>
      if k = k₀ then
        (if h : i < N then @decide (M.Sat ⟨i, h⟩ (.ob γ α)) (Classical.propDecidable _) else false)
      else if k < k₀ + 1 + γ.size then evalSubAt M (k₀ + 1) γ i k
      else evalSubAt M (k₀ + 1 + γ.size) α i k

private theorem evalSubAt_root {N : ℕ} (M : PreferenceModel ℕ (Fin N)) (k₀ : ℕ)
    (φ : Formula ℕ) {i : ℕ} (hi : i < N) :
    evalSubAt M k₀ φ i k₀ = true ↔ M.Sat ⟨i, hi⟩ φ := by
  classical
  cases φ <;> simp [evalSubAt, hi]

/-- Core induction: an assignment `σ` satisfies `clausesEv` on `formulaEdges k₀ φ` iff for every
subformula occurrence at index `k`, `σ (subVar i k)` equals the truth of that subformula at world
`i` in `modelOfAssignment hN σ`. -/
private theorem eval_formulaEdges_iff {N : ℕ} (hN : 0 < N) (σ : ℕ → Bool) (k₀ : ℕ)
    (φ : Formula ℕ) :
    (∀ r ∈ formulaEdges k₀ φ, ∀ ψ ∈ nodeClausesAt N r.1.1 r.1.2 r.2.1 r.2.2.1 r.2.2.2,
      ψ.eval σ = true) →
    ∀ i : Fin N, σ (subVar i.val k₀) = true ↔ (modelOfAssignment hN σ).Sat i φ := by
  induction φ generalizing k₀ with
  | var x =>
    intro hall i
    have hcl := hall ((.var, x), (k₀, (0, 0))) (by simp [formulaEdges])
      (QBF.iff (QBF.var (subVar i.val k₀)) (QBF.var (valVar i.val x)))
      (by simp only [nodeClausesAt, List.mem_map, List.mem_range]; exact ⟨i.val, i.isLt, rfl⟩)
    have heq := (eval_iff_eq_true_iff σ _ _).mp hcl
    simp only [QBF.eval_var] at heq
    rw [heq, PreferenceModel.sat_var]
    rfl
  | neg ψ ih =>
    intro hall i
    have hψ := ih (k₀ + 1) fun r hr => hall r (List.mem_cons_of_mem _ hr)
    have hcl := hall ((.neg, 0), (k₀, (k₀ + 1, 0))) (by simp [formulaEdges])
      (QBF.iff (QBF.var (subVar i.val k₀)) (QBF.not (QBF.var (subVar i.val (k₀ + 1)))))
      (by simp only [nodeClausesAt, List.mem_map, List.mem_range]; exact ⟨i.val, i.isLt, rfl⟩)
    have heq := (eval_iff_eq_true_iff σ _ _).mp hcl
    simp only [QBF.eval_var, QBF.eval_not] at heq
    rw [heq, Bool.not_eq_true', Bool.eq_false_iff, PreferenceModel.sat_neg]
    exact not_congr (hψ i)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hall i
    have h₁ := ih₁ (k₀ + 1) fun r hr => hall r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
    have h₂ := ih₂ (k₀ + 1 + ψ₁.size) fun r hr =>
      hall r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
    have hcl := hall ((.and, 0), (k₀, (k₀ + 1, k₀ + 1 + ψ₁.size))) (by simp [formulaEdges])
      (QBF.iff (QBF.var (subVar i.val k₀))
        (QBF.and (QBF.var (subVar i.val (k₀ + 1))) (QBF.var (subVar i.val (k₀ + 1 + ψ₁.size)))))
      (by simp only [nodeClausesAt, List.mem_map, List.mem_range]; exact ⟨i.val, i.isLt, rfl⟩)
    have heq := (eval_iff_eq_true_iff σ _ _).mp hcl
    simp only [QBF.eval_var, QBF.eval_and] at heq
    rw [heq, Bool.and_eq_true, PreferenceModel.sat_and, h₁ i, h₂ i]
  | box β ih =>
    intro hall i
    have hβ := ih (k₀ + 1) fun r hr => hall r (List.mem_cons_of_mem _ hr)
    have hcl := hall ((.box, 0), (k₀, (k₀ + 1, 0))) (by simp [formulaEdges])
      (QBF.iff (QBF.var (subVar i.val k₀))
        (QBF.conj ((List.range N).map fun j => QBF.var (subVar j (k₀ + 1)))))
      (by simp only [nodeClausesAt, List.mem_map, List.mem_range]; exact ⟨i.val, i.isLt, rfl⟩)
    have heq := (eval_iff_eq_true_iff σ _ _).mp hcl
    simp only [QBF.eval_var] at heq
    rw [heq, eval_conj_eq_true_iff, PreferenceModel.sat_box_iff, PreferenceModel.validates_iff]
    constructor
    · intro h j
      exact (hβ j).mp (h (QBF.var (subVar j.val (k₀ + 1)))
        (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩))
    · intro h ψ hψ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hψ
      exact (hβ ⟨j, List.mem_range.mp hj⟩).mpr (h ⟨j, List.mem_range.mp hj⟩)
  | ob γ α ihγ ihα =>
    intro hall i
    have hγ := ihγ (k₀ + 1) fun r hr => hall r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
    have hα := ihα (k₀ + 1 + γ.size) fun r hr =>
      hall r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
    have hcl := hall ((.ob, 0), (k₀, (k₀ + 1, k₀ + 1 + γ.size))) (by simp [formulaEdges])
      (QBF.iff (QBF.var (subVar i.val k₀))
        (QBF.conj ((List.range N).map fun j =>
          QBF.or (QBF.var (subVar j (k₀ + 1)))
            (QBF.or (QBF.not (QBF.var (subVar j (k₀ + 1 + γ.size))))
              (qbfDisj ((List.range N).map fun t =>
                QBF.and (QBF.var (pVar t j))
                  (QBF.and (QBF.not (QBF.var (pVar j t)))
                    (QBF.var (subVar t (k₀ + 1 + γ.size))))))))))
      (by simp only [nodeClausesAt, List.mem_map, List.mem_range]; exact ⟨i.val, i.isLt, rfl⟩)
    have heq := (eval_iff_eq_true_iff σ _ _).mp hcl
    simp only [QBF.eval_var] at heq
    rw [heq, eval_conj_eq_true_iff, PreferenceModel.sat_ob_iff]
    constructor
    · intro h j hj_max
      have hj_spec := ((modelOfAssignment hN σ).mem_maximalSet_iff).mp hj_max
      have hj_cl := h _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
      simp only [QBF.eval_or, QBF.eval_var, QBF.eval_not, Bool.or_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, eval_qbfDisj_eq_true_iff] at hj_cl
      rcases hj_cl with hgj | hnaj | ⟨η, hη, hηt⟩
      · exact ((modelOfAssignment hN σ).mem_truthSet_iff).mpr ((hγ j).mp hgj)
      · exact absurd ((hα j).mpr (((modelOfAssignment hN σ).mem_truthSet_iff).mp hj_spec.1)) hnaj
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hη
        have htlt : t < N := List.mem_range.mp ht
        simp only [QBF.eval_and, QBF.eval_var, QBF.eval_not, Bool.and_eq_true,
          Bool.not_eq_true', Bool.eq_false_iff] at hηt
        have ht_st : (modelOfAssignment hN σ).strictPref ⟨t, htlt⟩ j :=
          ((modelOfAssignment hN σ).strictPref_iff).mpr ⟨hηt.1, hηt.2.1⟩
        have ht_α : ⟨t, htlt⟩ ∈ (modelOfAssignment hN σ).truthSet α :=
          ((modelOfAssignment hN σ).mem_truthSet_iff).mpr ((hα ⟨t, htlt⟩).mp hηt.2.2)
        exact absurd ht_st (hj_spec.2 ⟨t, htlt⟩ ht_α)
    · intro hsub ψ hψ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hψ
      have hjlt : j < N := List.mem_range.mp hj
      simp only [QBF.eval_or, QBF.eval_var, QBF.eval_not, Bool.or_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, eval_qbfDisj_eq_true_iff]
      by_cases hαj : (modelOfAssignment hN σ).Sat ⟨j, hjlt⟩ α
      · by_cases hbet : ∃ t : Fin N, (modelOfAssignment hN σ).strictPref t ⟨j, hjlt⟩ ∧
            (modelOfAssignment hN σ).Sat t α
        · obtain ⟨t, ht_st, ht_α⟩ := hbet
          have ht_st' := ((modelOfAssignment hN σ).strictPref_iff).mp ht_st
          refine Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩, ?_⟩)
          simp only [QBF.eval_and, QBF.eval_var, QBF.eval_not, Bool.and_eq_true,
            Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨ht_st'.1, ht_st'.2, (hα t).mpr ht_α⟩
        · left
          push Not at hbet
          have hj_max : ⟨j, hjlt⟩ ∈ (modelOfAssignment hN σ).maximalSet
              ((modelOfAssignment hN σ).truthSet α) :=
            ((modelOfAssignment hN σ).mem_maximalSet_iff).mpr
              ⟨((modelOfAssignment hN σ).mem_truthSet_iff).mpr hαj,
                fun t ht hst => hbet t hst (((modelOfAssignment hN σ).mem_truthSet_iff).mp ht)⟩
          exact (hγ ⟨j, hjlt⟩).mpr (((modelOfAssignment hN σ).mem_truthSet_iff).mp (hsub hj_max))
      · exact Or.inr (Or.inl fun h => hαj ((hα ⟨j, hjlt⟩).mp h))

/-- Canonical assignment associated to a finite `Fin N` preference model `M` and optional
transitive witness relation `tRel : Fin N → Fin N → Bool`. -/
noncomputable def assignmentOfModel {N : ℕ} (M : PreferenceModel ℕ (Fin N)) (φ : Formula ℕ)
    (tRel : Fin N → Fin N → Bool) (v : ℕ) : Bool := by
  classical
  let q := v / 4
  let r := v % 4
  let a := q.unpair.1
  let b := q.unpair.2
  exact if r = 0 then
    if ha : a < N then if hb : b < N then decide (M.pref ⟨a, ha⟩ ⟨b, hb⟩) else false else false
  else if r = 1 then
    if ha : a < N then if hb : b < N then tRel ⟨a, ha⟩ ⟨b, hb⟩ else false else false
  else if r = 2 then
    if ha : a < N then decide (⟨a, ha⟩ ∈ M.val b) else false
  else
    evalSubAt M 0 φ a b

private theorem div_four_add (n r : ℕ) (hr : r < 4) : (4 * n + r) / 4 = n := by omega

private theorem mod_four_add (n r : ℕ) (hr : r < 4) : (4 * n + r) % 4 = r := by omega

private theorem assignmentOfModel_pVar {N : ℕ} (M : PreferenceModel ℕ (Fin N)) (φ : Formula ℕ)
    (tRel : Fin N → Fin N → Bool) {i j : ℕ} (hi : i < N) (hj : j < N) :
    assignmentOfModel M φ tRel (pVar i j) = true ↔ M.pref ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  have hd : 4 * Nat.pair i j / 4 = Nat.pair i j := by omega
  have hm : 4 * Nat.pair i j % 4 = 0 := by omega
  simp [assignmentOfModel, pVar, hd, hm, Nat.unpair_pair, hi, hj]

private theorem assignmentOfModel_tVar {N : ℕ} (M : PreferenceModel ℕ (Fin N)) (φ : Formula ℕ)
    (tRel : Fin N → Fin N → Bool) {i j : ℕ} (hi : i < N) (hj : j < N) :
    assignmentOfModel M φ tRel (tVar i j) = tRel ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  simp [assignmentOfModel, tVar, div_four_add _ 1 (by omega), mod_four_add _ 1 (by omega),
    Nat.unpair_pair, hi, hj]

private theorem assignmentOfModel_valVar {N : ℕ} (M : PreferenceModel ℕ (Fin N)) (φ : Formula ℕ)
    (tRel : Fin N → Fin N → Bool) {i : ℕ} (hi : i < N) (x : ℕ) :
    assignmentOfModel M φ tRel (valVar i x) = true ↔ ⟨i, hi⟩ ∈ M.val x := by
  classical
  simp [assignmentOfModel, valVar, div_four_add _ 2 (by omega), mod_four_add _ 2 (by omega),
    Nat.unpair_pair, hi]

private theorem assignmentOfModel_subVar {N : ℕ} (M : PreferenceModel ℕ (Fin N)) (φ : Formula ℕ)
    (tRel : Fin N → Fin N → Bool) (i k : ℕ) :
    assignmentOfModel M φ tRel (subVar i k) = evalSubAt M 0 φ i k := by
  classical
  simp [assignmentOfModel, subVar, div_four_add _ 3 (by omega), mod_four_add _ 3 (by omega),
    Nat.unpair_pair]

private theorem evalSubAt_satisfies_formulaEdges {N : ℕ}
    (M : PreferenceModel ℕ (Fin N)) (φ : Formula ℕ) (tRel : Fin N → Fin N → Bool)
    (k₀ : ℕ) (ψ : Formula ℕ)
    (hagree : ∀ (i : Fin N) (k : ℕ), k₀ ≤ k → k < k₀ + ψ.size →
      evalSubAt M 0 φ i.val k = evalSubAt M k₀ ψ i.val k) :
    ∀ r ∈ formulaEdges k₀ ψ, ∀ cl ∈ nodeClausesAt N r.1.1 r.1.2 r.2.1 r.2.2.1 r.2.2.2,
      cl.eval (assignmentOfModel M φ tRel) = true := by
  let σ := assignmentOfModel M φ tRel
  induction ψ generalizing k₀ with
  | var x =>
    intro r hr cl hcl
    simp only [formulaEdges, List.mem_singleton] at hr
    subst hr
    simp only [nodeClausesAt, List.mem_map, List.mem_range] at hcl
    obtain ⟨i, hi, rfl⟩ := hcl
    rw [eval_iff_eq_true_iff]
    simp only [QBF.eval_var]
    rw [Bool.eq_iff_iff, assignmentOfModel_subVar,
      hagree ⟨i, hi⟩ k₀ le_rfl (by simp only [Formula.size_var]; omega),
      evalSubAt_root M k₀ (.var x) hi, assignmentOfModel_valVar M φ tRel hi x,
      PreferenceModel.sat_var]
  | neg χ ih =>
    intro r hr cl hcl
    simp only [formulaEdges, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · simp only [nodeClausesAt, List.mem_map, List.mem_range] at hcl
      obtain ⟨i, hi, rfl⟩ := hcl
      rw [eval_iff_eq_true_iff]
      simp only [QBF.eval_var, QBF.eval_not]
      have hs := Formula.size_pos χ
      rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff,
        assignmentOfModel_subVar, assignmentOfModel_subVar,
        hagree ⟨i, hi⟩ k₀ le_rfl (by simp only [Formula.size_neg]; omega),
        hagree ⟨i, hi⟩ (k₀ + 1) (by omega) (by simp only [Formula.size_neg]; omega),
        evalSubAt_root M k₀ (.neg χ) hi]
      have hsub1 : evalSubAt M k₀ (.neg χ) i (k₀ + 1) = evalSubAt M (k₀ + 1) χ i (k₀ + 1) := by
        simp [evalSubAt]
      rw [hsub1, PreferenceModel.sat_neg]
      exact not_congr (evalSubAt_root M (k₀ + 1) χ hi).symm
    · refine ih (k₀ + 1) (fun i k hk1 hk2 => ?_) r hr' cl hcl
      rw [hagree i k (by omega) (by simp only [Formula.size_neg]; omega)]
      have hne : k ≠ k₀ := by omega
      simp [evalSubAt, hne]
  | and χ₁ χ₂ ih₁ ih₂ =>
    intro r hr cl hcl
    simp only [formulaEdges, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr₁ | hr₂
    · simp only [nodeClausesAt, List.mem_map, List.mem_range] at hcl
      obtain ⟨i, hi, rfl⟩ := hcl
      rw [eval_iff_eq_true_iff]
      simp only [QBF.eval_var, QBF.eval_and]
      have hs1 := Formula.size_pos χ₁
      have hs2 := Formula.size_pos χ₂
      rw [Bool.eq_iff_iff, Bool.and_eq_true,
        assignmentOfModel_subVar, assignmentOfModel_subVar, assignmentOfModel_subVar,
        hagree ⟨i, hi⟩ k₀ le_rfl (by simp only [Formula.size_and]; omega),
        hagree ⟨i, hi⟩ (k₀ + 1) (by omega) (by simp only [Formula.size_and]; omega),
        hagree ⟨i, hi⟩ (k₀ + 1 + χ₁.size) (by omega) (by simp only [Formula.size_and]; omega),
        evalSubAt_root M k₀ (.and χ₁ χ₂) hi]
      have h1 : evalSubAt M k₀ (.and χ₁ χ₂) i (k₀ + 1) = evalSubAt M (k₀ + 1) χ₁ i (k₀ + 1) := by
        simp [evalSubAt, hs1]
      have h2 : evalSubAt M k₀ (.and χ₁ χ₂) i (k₀ + 1 + χ₁.size) =
          evalSubAt M (k₀ + 1 + χ₁.size) χ₂ i (k₀ + 1 + χ₁.size) := by
        have hne : k₀ + 1 + χ₁.size ≠ k₀ := by omega
        simp [evalSubAt, hne]
      rw [h1, h2, evalSubAt_root M (k₀ + 1) χ₁ hi, evalSubAt_root M (k₀ + 1 + χ₁.size) χ₂ hi,
        PreferenceModel.sat_and]
    · refine ih₁ (k₀ + 1) (fun i k hk1 hk2 => ?_) r hr₁ cl hcl
      rw [hagree i k (by omega) (by simp only [Formula.size_and]; omega)]
      have hne : k ≠ k₀ := by omega
      simp [evalSubAt, hne, hk2]
    · refine ih₂ (k₀ + 1 + χ₁.size) (fun i k hk1 hk2 => ?_) r hr₂ cl hcl
      rw [hagree i k (by omega) (by simp only [Formula.size_and]; omega)]
      have hne : k ≠ k₀ := by omega
      have hnotlt : ¬(k < k₀ + 1 + χ₁.size) := by omega
      simp [evalSubAt, hne, hnotlt]
  | box β ih =>
    intro r hr cl hcl
    simp only [formulaEdges, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · simp only [nodeClausesAt, List.mem_map, List.mem_range] at hcl
      obtain ⟨i, hi, rfl⟩ := hcl
      rw [eval_iff_eq_true_iff]
      simp only [QBF.eval_var]
      have hs := Formula.size_pos β
      rw [Bool.eq_iff_iff, eval_conj_eq_true_iff, assignmentOfModel_subVar,
        hagree ⟨i, hi⟩ k₀ le_rfl (by simp only [Formula.size_box]; omega),
        evalSubAt_root M k₀ (.box β) hi,
        PreferenceModel.sat_box_iff, PreferenceModel.validates_iff]
      constructor
      · intro h η hη
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hη
        have hjlt := List.mem_range.mp hj
        simp only [QBF.eval_var]
        rw [assignmentOfModel_subVar, hagree ⟨j, hjlt⟩ (k₀ + 1) (by omega)
          (by simp only [Formula.size_box]; omega)]
        have h1 : evalSubAt M k₀ (.box β) j (k₀ + 1) = evalSubAt M (k₀ + 1) β j (k₀ + 1) := by
          simp [evalSubAt]
        rw [h1, evalSubAt_root M (k₀ + 1) β hjlt]
        exact h ⟨j, hjlt⟩
      · intro h j
        have hmem := h (QBF.var (subVar j.val (k₀ + 1)))
          (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
        simp only [QBF.eval_var] at hmem
        rw [assignmentOfModel_subVar, hagree j (k₀ + 1) (by omega)
          (by simp only [Formula.size_box]; omega)] at hmem
        have h1 : evalSubAt M k₀ (.box β) j.val (k₀ + 1) =
            evalSubAt M (k₀ + 1) β j.val (k₀ + 1) := by simp [evalSubAt]
        rw [h1, evalSubAt_root M (k₀ + 1) β j.isLt] at hmem
        exact hmem
    · refine ih (k₀ + 1) (fun i k hk1 hk2 => ?_) r hr' cl hcl
      rw [hagree i k (by omega) (by simp only [Formula.size_box]; omega)]
      have hne : k ≠ k₀ := by omega
      simp [evalSubAt, hne]
  | ob γ α ihγ ihα =>
    intro r hr cl hcl
    simp only [formulaEdges, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr₁ | hr₂
    · simp only [nodeClausesAt, List.mem_map, List.mem_range] at hcl
      obtain ⟨i, hi, rfl⟩ := hcl
      rw [eval_iff_eq_true_iff]
      simp only [QBF.eval_var]
      have hsγ := Formula.size_pos γ
      have hsα := Formula.size_pos α
      have hvalγ : ∀ j : Fin N, σ (subVar j.val (k₀ + 1)) = true ↔ M.Sat j γ := by
        intro j
        change assignmentOfModel M φ tRel (subVar j.val (k₀ + 1)) = true ↔ M.Sat j γ
        rw [assignmentOfModel_subVar, hagree j (k₀ + 1) (by omega)
          (by simp only [Formula.size_ob]; omega)]
        have h1 : evalSubAt M k₀ (.ob γ α) j.val (k₀ + 1) =
            evalSubAt M (k₀ + 1) γ j.val (k₀ + 1) := by simp [evalSubAt, hsγ]
        rw [h1, evalSubAt_root M (k₀ + 1) γ j.isLt]
      have hvalα : ∀ j : Fin N, σ (subVar j.val (k₀ + 1 + γ.size)) = true ↔ M.Sat j α := by
        intro j
        change assignmentOfModel M φ tRel (subVar j.val (k₀ + 1 + γ.size)) = true ↔ M.Sat j α
        rw [assignmentOfModel_subVar, hagree j (k₀ + 1 + γ.size) (by omega)
          (by simp only [Formula.size_ob]; omega)]
        have hne : k₀ + 1 + γ.size ≠ k₀ := by omega
        have h2 : evalSubAt M k₀ (.ob γ α) j.val (k₀ + 1 + γ.size) =
            evalSubAt M (k₀ + 1 + γ.size) α j.val (k₀ + 1 + γ.size) := by simp [evalSubAt, hne]
        rw [h2, evalSubAt_root M (k₀ + 1 + γ.size) α j.isLt]
      rw [Bool.eq_iff_iff, eval_conj_eq_true_iff, assignmentOfModel_subVar,
        hagree ⟨i, hi⟩ k₀ le_rfl (by simp only [Formula.size_ob]; omega),
        evalSubAt_root M k₀ (.ob γ α) hi,
        PreferenceModel.sat_ob_iff]
      constructor
      · intro hsub η hη
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hη
        have hjlt := List.mem_range.mp hj
        simp only [QBF.eval_or, QBF.eval_var, QBF.eval_not, Bool.or_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, eval_qbfDisj_eq_true_iff]
        by_cases hαj : M.Sat ⟨j, hjlt⟩ α
        · by_cases hbet : ∃ t : Fin N, M.strictPref t ⟨j, hjlt⟩ ∧ M.Sat t α
          · obtain ⟨t, ht_st, ht_α⟩ := hbet
            have ht_st' := (M.strictPref_iff).mp ht_st
            refine Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩,
              ?_⟩)
            simp only [QBF.eval_and, QBF.eval_var, QBF.eval_not, Bool.and_eq_true,
              Bool.not_eq_true', Bool.eq_false_iff]
            exact ⟨(assignmentOfModel_pVar M φ tRel t.isLt hjlt).mpr ht_st'.1,
              fun h => ht_st'.2 ((assignmentOfModel_pVar M φ tRel hjlt t.isLt).mp h),
              (hvalα t).mpr ht_α⟩
          · left
            push Not at hbet
            have hj_max : ⟨j, hjlt⟩ ∈ M.maximalSet (M.truthSet α) :=
              (M.mem_maximalSet_iff).mpr
                ⟨(M.mem_truthSet_iff).mpr hαj,
                  fun t ht hst => hbet t hst ((M.mem_truthSet_iff).mp ht)⟩
            exact (hvalγ ⟨j, hjlt⟩).mpr ((M.mem_truthSet_iff).mp (hsub hj_max))
        · exact Or.inr (Or.inl fun h => hαj ((hvalα ⟨j, hjlt⟩).mp h))
      · intro hall j hj_max
        have hj_spec := (M.mem_maximalSet_iff).mp hj_max
        have hj_cl := hall _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
        simp only [QBF.eval_or, QBF.eval_var, QBF.eval_not, Bool.or_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, eval_qbfDisj_eq_true_iff] at hj_cl
        rcases hj_cl with hgj | hnaj | ⟨η, hη, hηt⟩
        · exact (M.mem_truthSet_iff).mpr ((hvalγ j).mp hgj)
        · exact absurd ((hvalα j).mpr ((M.mem_truthSet_iff).mp hj_spec.1)) hnaj
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hη
          have htlt := List.mem_range.mp ht
          simp only [QBF.eval_and, QBF.eval_var, QBF.eval_not, Bool.and_eq_true,
            Bool.not_eq_true', Bool.eq_false_iff] at hηt
          have ht_st : M.strictPref ⟨t, htlt⟩ j :=
            (M.strictPref_iff).mpr
              ⟨(assignmentOfModel_pVar M φ tRel htlt j.isLt).mp hηt.1,
                fun h => hηt.2.1 ((assignmentOfModel_pVar M φ tRel j.isLt htlt).mpr h)⟩
          have ht_α : ⟨t, htlt⟩ ∈ M.truthSet α :=
            (M.mem_truthSet_iff).mpr ((hvalα ⟨t, htlt⟩).mp hηt.2.2)
          exact absurd ht_st (hj_spec.2 ⟨t, htlt⟩ ht_α)
    · refine ihγ (k₀ + 1) (fun i k hk1 hk2 => ?_) r hr₁ cl hcl
      rw [hagree i k (by omega) (by simp only [Formula.size_ob]; omega)]
      have hne : k ≠ k₀ := by omega
      simp [evalSubAt, hne, hk2]
    · refine ihα (k₀ + 1 + γ.size) (fun i k hk1 hk2 => ?_) r hr₂ cl hcl
      rw [hagree i k (by omega) (by simp only [Formula.size_ob]; omega)]
      have hne : k ≠ k₀ := by omega
      have hnotlt : ¬(k < k₀ + 1 + γ.size) := by omega
      simp [evalSubAt, hne, hnotlt]

/-- Semantics of `clausesTrans N`. -/
theorem eval_clausesTrans_iff {N : ℕ} (hN : 0 < N) (σ : ℕ → Bool) :
    (QBF.conj (clausesTrans N)).eval σ = true ↔ (modelOfAssignment hN σ).IsTransitive := by
  rw [eval_conj_eq_true_iff, PreferenceModel.isTransitive_iff]
  constructor
  · intro h i j k hij hjk
    have hmem : QBF.imp (QBF.and (QBF.var (pVar i.val j.val)) (QBF.var (pVar j.val k.val)))
        (QBF.var (pVar i.val k.val)) ∈ clausesTrans N := by
      simp only [clausesTrans, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i.val, i.isLt, j.val, j.isLt, k.val, k.isLt, rfl⟩
    have hev := (eval_imp_eq_true_iff σ _ _).mp (h _ hmem)
    exact hev (by simp only [QBF.eval_and, QBF.eval_var, Bool.and_eq_true]; exact ⟨hij, hjk⟩)
  · intro h ψ hψ
    simp only [clausesTrans, List.mem_flatMap, List.mem_map, List.mem_range] at hψ
    obtain ⟨i, hi, j, hj, k, hk, rfl⟩ := hψ
    rw [eval_imp_eq_true_iff]
    simp only [QBF.eval_and, QBF.eval_var, Bool.and_eq_true]
    rintro ⟨hij, hjk⟩
    exact h ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk

/-- Semantics of `clausesTotal N`. -/
theorem eval_clausesTotal_iff {N : ℕ} (hN : 0 < N) (σ : ℕ → Bool) :
    (QBF.conj (clausesTotal N)).eval σ = true ↔ (modelOfAssignment hN σ).IsTotal := by
  rw [eval_conj_eq_true_iff, PreferenceModel.isTotal_iff]
  constructor
  · intro h i j
    have hmem : QBF.or (QBF.var (pVar i.val j.val)) (QBF.var (pVar j.val i.val)) ∈
        clausesTotal N := by
      simp only [clausesTotal, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i.val, i.isLt, j.val, j.isLt, rfl⟩
    have hev := h _ hmem
    simp only [QBF.eval_or, QBF.eval_var, Bool.or_eq_true] at hev
    exact hev
  · intro h ψ hψ
    simp only [clausesTotal, List.mem_flatMap, List.mem_map, List.mem_range] at hψ
    obtain ⟨i, hi, j, hj, rfl⟩ := hψ
    simp only [QBF.eval_or, QBF.eval_var, Bool.or_eq_true]
    exact h ⟨i, hi⟩ ⟨j, hj⟩

/-- Soundness of `clausesAcyclic N`: satisfaction forces acyclicity of `modelOfAssignment`. -/
theorem isAcyclic_of_eval_clausesAcyclic {N : ℕ} (hN : 0 < N) {σ : ℕ → Bool}
    (h : (QBF.conj (clausesAcyclic N)).eval σ = true) :
    (modelOfAssignment hN σ).IsAcyclic := by
  rw [eval_conj_eq_true_iff] at h
  have htr : ∀ i j k : Fin N,
      σ (tVar i.val j.val) = true → σ (tVar j.val k.val) = true →
        σ (tVar i.val k.val) = true := by
    intro i j k hij hjk
    have hmem : QBF.imp (QBF.and (QBF.var (tVar i.val j.val)) (QBF.var (tVar j.val k.val)))
        (QBF.var (tVar i.val k.val)) ∈ clausesAcyclic N := by
      simp only [clausesAcyclic, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨i.val, i.isLt, j.val, j.isLt, k.val, k.isLt, rfl⟩)
    exact ((eval_imp_eq_true_iff σ _ _).mp (h _ hmem)) (by simp [hij, hjk])
  have hirr : ∀ i : Fin N, σ (tVar i.val i.val) ≠ true := by
    intro i
    have hmem : QBF.not (QBF.var (tVar i.val i.val)) ∈ clausesAcyclic N := by
      simp only [clausesAcyclic, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨i.val, i.isLt, rfl⟩)
    have hev := h _ hmem
    simp only [QBF.eval_not, QBF.eval_var, Bool.not_eq_true', Bool.eq_false_iff] at hev
    exact hev
  have hsub : ∀ i j : Fin N, (modelOfAssignment hN σ).pref i j → σ (tVar i.val j.val) = true := by
    intro i j hij
    have hmem : QBF.imp (QBF.var (pVar i.val j.val)) (QBF.var (tVar i.val j.val)) ∈
        clausesAcyclic N := by
      simp only [clausesAcyclic, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨i.val, i.isLt, j.val, j.isLt, rfl⟩
    exact ((eval_imp_eq_true_iff σ _ _).mp (h _ hmem)) hij
  rw [PreferenceModel.isAcyclic_iff]
  intro i hii
  have htc : ∀ a b : Fin N, Relation.TransGen (modelOfAssignment hN σ).pref a b →
      σ (tVar a.val b.val) = true := by
    intro a b hab
    induction hab with
    | single h1 => exact hsub _ _ h1
    | tail _ h2 ih => exact htr _ _ _ ih (hsub _ _ h2)
  exact hirr i (htc i i hii)

/-- **Appendix C Equisatisfiability Theorem (`main.tex:1818,1872-1880`):**
For every Åqvist logic `L` and formula `φ`, `encodeCountermodel L φ` is classically satisfiable
iff there exists a finite-frame `L`-countermodel on `Fin (smallModelBound φ)` falsifying `φ` at
world `0`. -/
theorem encodeCountermodel_sat_iff (L : Logic) (φ : Formula ℕ) :
    (∃ σ : ℕ → Bool, (encodeCountermodel L φ).eval σ = true) ↔
      ∃ M : PreferenceModel ℕ (Fin (smallModelBound φ)),
        M.SatisfiesFiniteFrame L ∧ ¬M.Sat ⟨0, smallModelBound_pos φ⟩ φ := by
  let N := smallModelBound φ
  have hN : 0 < N := smallModelBound_pos φ
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨modelOfAssignment hN σ, ?_, ?_⟩
    · cases L with
      | E => exact (PreferenceModel.satisfiesFiniteFrame_E _).mpr trivial
      | F =>
        simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true] at hσ
        exact (PreferenceModel.satisfiesFiniteFrame_F _).mpr
          (isAcyclic_of_eval_clausesAcyclic hN hσ.2)
      | FCM =>
        simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true] at hσ
        exact (PreferenceModel.satisfiesFiniteFrame_FCM _).mpr
          ((eval_clausesTrans_iff hN σ).mp hσ.2)
      | G =>
        simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true] at hσ
        exact (PreferenceModel.satisfiesFiniteFrame_G _).mpr
          ⟨(eval_clausesTrans_iff hN σ).mp hσ.2.1, (eval_clausesTotal_iff hN σ).mp hσ.2.2⟩
    · have hbase : (QBF.not (QBF.var (subVar 0 0))).eval σ = true ∧
          (QBF.conj (clausesEv N φ)).eval σ = true := by
        cases L <;> simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true] at hσ
        · exact hσ
        · exact hσ.1
        · exact hσ.1
        · exact hσ.1
      have hroot : σ (subVar 0 0) ≠ true := by
        have := hbase.1
        simp only [QBF.eval_not, QBF.eval_var, Bool.not_eq_true', Bool.eq_false_iff] at this
        exact this
      have hall : ∀ r ∈ formulaEdges 0 φ, ∀ ψ ∈ nodeClausesAt N r.1.1 r.1.2 r.2.1 r.2.2.1 r.2.2.2,
          ψ.eval σ = true := by
        intro r hr ψ hψ
        have hmem : ψ ∈ clausesEv N φ := by
          simp only [clausesEv, parseEdges_eq_formulaEdges, List.mem_flatMap]
          exact ⟨r, hr, hψ⟩
        exact (eval_conj_eq_true_iff σ _).mp hbase.2 ψ hmem
      have hiff := eval_formulaEdges_iff hN σ 0 φ hall ⟨0, hN⟩
      exact fun hsat => hroot (hiff.mpr hsat)
  · rintro ⟨M, hframe, hnsat⟩
    classical
    let tRel : Fin N → Fin N → Bool := fun i j => decide (Relation.TransGen M.pref i j)
    let σ := assignmentOfModel M φ tRel
    refine ⟨σ, ?_⟩
    have hev : (QBF.conj (clausesEv N φ)).eval σ = true := by
      rw [eval_conj_eq_true_iff]
      intro ψ hψ
      simp only [clausesEv, parseEdges_eq_formulaEdges, List.mem_flatMap] at hψ
      obtain ⟨r, hr, hcl⟩ := hψ
      exact evalSubAt_satisfies_formulaEdges M φ tRel 0 φ (fun _ _ _ _ => rfl) r hr ψ hcl
    have hnot0 : (QBF.not (QBF.var (subVar 0 0))).eval σ = true := by
      simp only [QBF.eval_not, QBF.eval_var, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, σ]
      rw [assignmentOfModel_subVar, evalSubAt_root M 0 φ hN]
      exact hnsat
    have hmodel_eq : modelOfAssignment hN σ = M := by
      ext i j
      · exact assignmentOfModel_pVar M φ tRel i.isLt j.isLt
      · exact assignmentOfModel_valVar M φ tRel j.isLt i
    cases L with
    | E =>
      simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true]
      exact ⟨hnot0, hev⟩
    | F =>
      have hacyc : M.IsAcyclic := (M.satisfiesFiniteFrame_F).mp hframe
      have hac : (QBF.conj (clausesAcyclic N)).eval σ = true := by
        rw [eval_conj_eq_true_iff]
        intro ψ hψ
        simp only [clausesAcyclic, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range] at hψ
        rcases hψ with (⟨i, hi, j, hj, k, hk, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩
        · rw [eval_imp_eq_true_iff]
          simp only [QBF.eval_and, QBF.eval_var, Bool.and_eq_true, σ,
            assignmentOfModel_tVar M φ tRel hi hj,
            assignmentOfModel_tVar M φ tRel hj hk,
            assignmentOfModel_tVar M φ tRel hi hk, tRel, decide_eq_true_eq]
          rintro ⟨h1, h2⟩
          exact Relation.TransGen.trans h1 h2
        · simp only [QBF.eval_not, QBF.eval_var, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, σ,
            assignmentOfModel_tVar M φ tRel hi hi, tRel, decide_eq_true_eq]
          exact (M.isAcyclic_iff).mp hacyc ⟨i, hi⟩
        · rw [eval_imp_eq_true_iff]
          simp only [QBF.eval_var, σ, assignmentOfModel_pVar M φ tRel hi hj,
            assignmentOfModel_tVar M φ tRel hi hj, tRel, decide_eq_true_eq]
          exact Relation.TransGen.single
      simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true]
      exact ⟨⟨hnot0, hev⟩, hac⟩
    | FCM =>
      have htr : (QBF.conj (clausesTrans N)).eval σ = true :=
        (eval_clausesTrans_iff hN σ).mpr (hmodel_eq.symm ▸ (M.satisfiesFiniteFrame_FCM).mp hframe)
      simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true]
      exact ⟨⟨hnot0, hev⟩, htr⟩
    | G =>
      have hG := (M.satisfiesFiniteFrame_G).mp hframe
      have htr : (QBF.conj (clausesTrans N)).eval σ = true :=
        (eval_clausesTrans_iff hN σ).mpr (hmodel_eq.symm ▸ hG.1)
      have hto : (QBF.conj (clausesTotal N)).eval σ = true :=
        (eval_clausesTotal_iff hN σ).mpr (hmodel_eq.symm ▸ hG.2)
      simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true]
      exact ⟨⟨hnot0, hev⟩, htr, hto⟩

/-- **Theorem (Appendix C validity characterization, polarity-corrected from `main.tex:1818`):**
Formula `φ` is a theorem of Åqvist's logic `L` iff `(encodeCountermodel L φ).not` is a classical
tautology (`∈ Cslib.Complexity.TAUTOLOGY`). -/
theorem isValidIn_iff_not_encodeCountermodel_mem_TAUTOLOGY (L : Logic) (φ : Formula ℕ) :
    IsValidIn.{0, 0} L φ ↔ (encodeCountermodel L φ).not ∈ Cslib.Complexity.TAUTOLOGY := by
  rw [isValidIn_iff_exact_size_fin, Cslib.Complexity.mem_TAUTOLOGY]
  have hqf : (encodeCountermodel L φ).not.QuantifierFree := by
    simp [encodeCountermodel_quantifierFree L φ]
  simp only [hqf, true_and, QBF.eval_not, Bool.not_eq_true', Bool.eq_false_iff]
  rw [← not_exists, encodeCountermodel_sat_iff L φ]
  push Not
  rfl

/-! ### Formalization-Note Witnesses for Appendix C (`main.tex:1818,1876-1880`) -/

/-- **Counterexample to literal polarity in `main.tex:1818`:**
The classical tautology `φ = ¬(x₀ ∧ ¬x₀)` is a theorem of every Åqvist logic `L`, yet
`encodeCountermodel L φ` (`F_L(φ)` as defined in `main.tex:1876-1880`) is unsatisfiable (hence
not classically valid); it is `(encodeCountermodel L φ).not` that is classically valid. -/
theorem encoding_polarity_counterexample (L : Logic) :
    let φ : Formula ℕ := .neg (.and (.var 0) (.neg (.var 0)))
    IsValidIn.{0, 0} L φ ∧ ¬(∀ σ : ℕ → Bool, (encodeCountermodel L φ).eval σ = true) ∧
      (encodeCountermodel L φ).not ∈ Cslib.Complexity.TAUTOLOGY := by
  let φ : Formula ℕ := .neg (.and (.var 0) (.neg (.var 0)))
  have hthm : IsValidIn.{0, 0} L φ := by
    rw [isValidIn_iff]
    intro W M _
    rw [M.validates_iff]
    intro w
    simp [φ]
  have htaut := (isValidIn_iff_not_encodeCountermodel_mem_TAUTOLOGY L φ).mp hthm
  refine ⟨hthm, fun hall => ?_, htaut⟩
  have hfalse : (encodeCountermodel L φ).not.eval (fun _ => false) = true :=
    (Cslib.Complexity.mem_TAUTOLOGY.mp htaut).2 (fun _ => false)
  have htrue : (encodeCountermodel L φ).eval (fun _ => false) = true := hall (fun _ => false)
  simp [htrue] at hfalse

/-- **Counterexample to strict 1-to-1 correspondence on `t_{i,j}` for logic F (`main.tex:1818`):**
For `φ = var 0` (`N = 5`), the empty acyclic preference countermodel on `Fin 5` admits two
distinct satisfying assignments `σ₁, σ₂` of `encodeCountermodel .F φ` differing on the auxiliary
witness variable `t_{0,1}` (`tVar 0 1`) while encoding the exact same preference model. -/
theorem encoding_F_multiplicity_counterexample :
    let φ : Formula ℕ := .var 0
    ∃ σ₁ σ₂ : ℕ → Bool,
      (encodeCountermodel .F φ).eval σ₁ = true ∧
      (encodeCountermodel .F φ).eval σ₂ = true ∧
      modelOfAssignment (smallModelBound_pos φ) σ₁ =
        modelOfAssignment (smallModelBound_pos φ) σ₂ ∧
      σ₁ (tVar 0 1) ≠ σ₂ (tVar 0 1) := by
  let φ : Formula ℕ := .var 0
  let N := smallModelBound φ
  have hN : 0 < N := smallModelBound_pos φ
  let M : PreferenceModel ℕ (Fin N) :=
    { pref := fun _ _ => False
      val := fun _ => ∅
      nonempty := ⟨⟨0, hN⟩⟩ }
  let t₁ : Fin N → Fin N → Bool := fun _ _ => false
  let t₂ : Fin N → Fin N → Bool := fun i j => decide (i.val = 0 ∧ j.val = 1)
  let σ₁ := assignmentOfModel M φ t₁
  let σ₂ := assignmentOfModel M φ t₂
  have hbase : ∀ (tRel : Fin N → Fin N → Bool),
      (QBF.not (QBF.var (subVar 0 0))).eval (assignmentOfModel M φ tRel) = true ∧
      (QBF.conj (clausesEv N φ)).eval (assignmentOfModel M φ tRel) = true := by
    intro tRel
    refine ⟨?_, ?_⟩
    · simp only [QBF.eval_not, QBF.eval_var, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      rw [assignmentOfModel_subVar, evalSubAt_root M 0 φ hN]
      simp [φ, M]
    · rw [eval_conj_eq_true_iff]
      intro ψ hψ
      simp only [clausesEv, parseEdges_eq_formulaEdges, List.mem_flatMap] at hψ
      obtain ⟨r, hr, hcl⟩ := hψ
      exact evalSubAt_satisfies_formulaEdges M φ tRel 0 φ (fun _ _ _ _ => rfl) r hr ψ hcl
  have hac : ∀ (tRel : Fin N → Fin N → Bool),
      (∀ i j k : Fin N, tRel i j = true → tRel j k = true → tRel i k = true) →
      (∀ i : Fin N, tRel i i = false) →
      (QBF.conj (clausesAcyclic N)).eval (assignmentOfModel M φ tRel) = true := by
    intro tRel htr hirr
    rw [eval_conj_eq_true_iff]
    intro ψ hψ
    simp only [clausesAcyclic, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at hψ
    rcases hψ with (⟨i, hi, j, hj, k, hk, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩
    · rw [eval_imp_eq_true_iff]
      simp only [QBF.eval_and, QBF.eval_var, Bool.and_eq_true,
        assignmentOfModel_tVar M φ tRel hi hj,
        assignmentOfModel_tVar M φ tRel hj hk,
        assignmentOfModel_tVar M φ tRel hi hk]
      rintro ⟨h1, h2⟩
      exact htr ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ h1 h2
    · simp only [QBF.eval_not, QBF.eval_var, Bool.not_eq_true',
        assignmentOfModel_tVar M φ tRel hi hi]
      exact hirr ⟨i, hi⟩
    · rw [eval_imp_eq_true_iff]
      simp only [QBF.eval_var, assignmentOfModel_pVar M φ tRel hi hj]
      intro h; cases h
  refine ⟨σ₁, σ₂, ?_, ?_, ?_, ?_⟩
  · simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true]
    exact ⟨hbase t₁, hac t₁ (fun _ _ _ h => by cases h) (fun _ => rfl)⟩
  · simp only [encodeCountermodel, QBF.eval_and, Bool.and_eq_true]
    refine ⟨hbase t₂, hac t₂ ?_ ?_⟩
    · intro i j k h1 h2
      simp only [t₂, decide_eq_true_eq] at h1 h2
      omega
    · intro i
      simp only [t₂, decide_eq_false_iff_not]
      omega
  · ext i j
    · simp [modelOfAssignment, σ₁, σ₂, assignmentOfModel_pVar M φ _ i.isLt j.isLt]
    · simp [modelOfAssignment, σ₁, σ₂, assignmentOfModel_valVar M φ _ j.isLt i]
  · have h1lt : 1 < N := by simp [N, smallModelBound_eq, φ]
    have h0lt : 0 < N := hN
    have hv1 : σ₁ (tVar 0 1) = false := by
      simpa [σ₁, t₁] using assignmentOfModel_tVar M φ t₁ h0lt h1lt
    have hv2 : σ₂ (tVar 0 1) = true := by
      simpa [σ₂, t₂] using assignmentOfModel_tVar M φ t₂ h0lt h1lt
    rw [hv1, hv2]
    decide

end Papers.arxiv_2404_18205
