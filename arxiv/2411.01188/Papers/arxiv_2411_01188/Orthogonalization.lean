module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Zhang, David M. Cerna, Cezary
   Kaliszyk, "Learning Rules Explaining Interactive Theorem Proving Tactic Prediction",
   arXiv:2411.01188, https://arxiv.org/abs/2411.01188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Papers.arxiv_2411_01188.ASTPredicates
public import Papers.arxiv_2411_01188.ILPSemantics
import Mathlib.Data.Finset.Insert

/-!
# Tactic Hierarchy & Dataset Orthogonalization

This module formalizes Section 4.1 (`sec:ortho`, `main.tex:241-252`) together with the tactic
semantics illustrated in Sections 3.2 and 6 (`main.tex:180-191, 500-510`) of Zhang–Cerna–Kaliszyk,
*Learning Rules Explaining Interactive Theorem Proving Tactic Prediction* (`arXiv:2411.01188`).

We model Coq-style equational-propositional proof states $E \vdash g$ and verify soundness of all
five automation tactics (`assumption`, `reflexivity`, `trivial`, `auto`, `intuition`) directly
into `Cslib.Logic.PL.NaturalDeduction` (`Cslib.Logic.InferenceSystem.DerivableIn`) extended with
reflexivity axioms, while simultaneously translating each sequent to `ProofState` (`ASTPredicates`)
for the Horn-clause rules in `ILPSemantics`.

## Main definitions

- `CoqAtom`, `CoqProp`, `PropSequent`: equational-propositional formulas and named-hypothesis
  sequents, with translations `toPL` / `toNDSequent` into `Cslib.Logic.PL.NaturalDeduction` and
  `toAST` / `toProofState` into `TermAST CoqNode` / `ProofState`.
- `ReflAxioms`: equality reflexivity axioms `{ t = t }` for `Cslib.Logic.PL.NaturalDeduction.ND`.
- `ClosesByAssumption`, `ClosesByReflexivity`, `ClosesByTrivial`, `ClosesByAuto`,
  `ClosesByIntuition` and their sequent sets `assumptionSet` ($AS$), `reflexivitySet` ($R$),
  `trivialSet` ($T$), `autoSet` ($AT$), and `intuitionSet` ($I$).
- `orthogonalize`: the sequential orthogonalization operator (`main.tex:246-248`).

## Main results

- `closesByIntuition_sound` (and corollaries for `AS`, `R`, `T`, `AT`): every tactic-closed
  sequent is genuinely derivable in `Cslib.Logic.PL.NaturalDeduction.ND (ReflAxioms Term)`.
- `assumptionSet_ssubset_trivialSet` ($AS \subsetneq T$),
  `reflexivitySet_ssubset_trivialSet` ($R \subsetneq T$),
  `assumption_union_reflexivity_ssubset_trivial` ($AS \cup R \subsetneq T$),
  `trivialSet_ssubset_autoSet` ($T \subsetneq AT$), and
  `autoSet_ssubset_intuitionSet` ($AT \subsetneq I$): the strict hierarchy of Section 4.1
  (`main.tex:245`) and Section 6 (`main.tex:500-510`), witnessed by the exact paper examples.
- `orthogonalize_idem`, `orthogonalize_eq_of_mem_autoSet`, `orthogonalize_sound`,
  `orthogonalize_fiber_disjoint`: idempotence, ambiguity elimination, soundness, and disjoint
  partitioning of $AT$ by `orthogonalize` (`main.tex:242-248`).
- End-to-end bridges confirming that the paper's `trivial`, `auto`, and `intuition` witness
  sequents simultaneously witness the tactic hierarchy and match the Prolog rules in `ILPSemantics`.
-/

public section

universe u

namespace Papers.arxiv_2411_01188

open Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### Equational-Propositional Formulas & Sequents -/

/-- Atomic propositions in Coq proof states: named predicate constants or equations between
terms (`main.tex:180-191, 502-509`). -/
inductive CoqAtom (Term : Type u) : Type u where
  /-- A propositional / predicate atom (e.g., `A`, `B`, `P x`, `Q x`). -/
  | pred (name : String)
  /-- A Leibniz equality atom `lhs = rhs`. -/
  | eq (lhs rhs : Term)
  deriving DecidableEq, Repr

/-- Equational-propositional formulas supporting the connectives appearing in Coq proof states
(`main.tex:180-191, 200, 502-509`). -/
inductive CoqProp (Term : Type u) : Type u where
  /-- Atomic predicate or equation. -/
  | atom (a : CoqAtom Term)
  /-- Propositional falsehood (`False`). -/
  | falsum
  /-- Propositional truth (`True`). -/
  | verum
  /-- Conjunction `p ∧ q`. -/
  | and (p q : CoqProp Term)
  /-- Disjunction `p ∨ q`. -/
  | or (p q : CoqProp Term)
  /-- Implication `p → q`. -/
  | imp (p q : CoqProp Term)
  /-- Biconditional `p ↔ q` (unfolded to `(p → q) ∧ (q → p)` in `Cslib.Logic.PL`). -/
  | iff (p q : CoqProp Term)
  /-- Negation `¬ p`. -/
  | not (p : CoqProp Term)
  deriving DecidableEq, Repr

/-- Translate `CoqProp Term` into `Cslib.Logic.PL.Proposition (CoqAtom Term)`, unfolding `iff` to
`(p → q) ∧ (q → p)`, `not p` to `p → ⊥`, and `verum` to `⊤`. -/
@[expose]
def CoqProp.toPL {Term : Type u} : CoqProp Term → Proposition (CoqAtom Term)
  | .atom a => .atom a
  | .falsum => .falsum
  | .verum => ⊤
  | .and p q => .and p.toPL q.toPL
  | .or p q => .or p.toPL q.toPL
  | .imp p q => .imp p.toPL q.toPL
  | .iff p q => .and (.imp p.toPL q.toPL) (.imp q.toPL p.toPL)
  | .not p => .imp p.toPL .falsum

/-- Reflexivity axioms `{ t = t | t : Term }` for intuitionistic natural deduction. -/
def ReflAxioms (Term : Type u) : Set (Proposition (CoqAtom Term)) :=
  { φ | ∃ t : Term, φ = .atom (.eq t t) }

/-- A named-hypothesis sequent $E \vdash g$ (`main.tex:139`). -/
@[ext]
structure PropSequent (Term : Type u) : Type u where
  /-- Named hypotheses $E$. -/
  hyps : List (String × CoqProp Term)
  /-- Goal formula $g$. -/
  goal : CoqProp Term
  deriving DecidableEq, Repr

/-- List of hypothesis formulas of a sequent. -/
@[expose]
def PropSequent.hypFormulas {Term : Type u} (s : PropSequent Term) : List (CoqProp Term) :=
  s.hyps.map Prod.snd

/-- Translate a `PropSequent` into a `Cslib.Logic.PL.NaturalDeduction.Sequent`. -/
@[expose]
def PropSequent.toNDSequent {Term : Type u} [DecidableEq Term] (s : PropSequent Term) :
    Sequent (Atom := CoqAtom Term) :=
  ⟨(s.hypFormulas.map CoqProp.toPL).toFinset, s.goal.toPL⟩

/-- Translate a `CoqProp String` into a `TermAST CoqNode` matching the Section 3 AST encoding. -/
@[expose]
def CoqProp.toAST : CoqProp String → TermAST CoqNode
  | .atom (.pred name) => .node (.ident .constant name) []
  | .atom (.eq lhs rhs) =>
    .node (.basicIdent .eq)
      [ .node (.ident .constant lhs) [], .node (.ident .constant rhs) [] ]
  | .falsum => .node (.basicIdent .logicFalse) []
  | .verum => .node (.basicIdent .logicTrue) []
  | .and p q => .node (.basicIdent .and) [p.toAST, q.toAST]
  | .or p q => .node (.basicIdent .or) [p.toAST, q.toAST]
  | .imp p q => .node (.retainedCtor .prod) [p.toAST, q.toAST]
  | .iff p q => .node (.basicIdent .iff) [p.toAST, q.toAST]
  | .not p => .node (.basicIdent .not) [p.toAST]

/-- Translate a `PropSequent String` into a `ProofState` with identifier `id`. -/
@[expose]
def PropSequent.toProofState (id : ℕ) (s : PropSequent String) : ProofState where
  id := id
  hyps := s.hyps.map (fun h ↦ (h.1, h.2.toAST))
  goal := s.goal.toAST

/-! ### Operational Semantics of the Coq Automation Tactics
(`main.tex:180-191, 241-252, 502-510`) -/

/-- `assumption` closes $Γ \vdash g$ iff $g \in Γ$ (`main.tex:183, 244`). -/
def ClosesByAssumption {Term : Type u} (Γ : List (CoqProp Term)) (g : CoqProp Term) : Prop :=
  g ∈ Γ

/-- `reflexivity` closes $Γ \vdash g$ iff $g$ is a reflexive equation `t = t`
(`main.tex:180, 244`). -/
def ClosesByReflexivity {Term : Type u} (_Γ : List (CoqProp Term)) (g : CoqProp Term) : Prop :=
  ∃ t : Term, g = .atom (.eq t t)

/-- `trivial` introduces implications and attempts `assumption`, `reflexivity`, or `True`-intro,
without decomposing disjunctions or chaining hypotheses (`main.tex:244-245, 502-507`). -/
inductive ClosesByTrivial {Term : Type u} : List (CoqProp Term) → CoqProp Term → Prop where
  /-- Close by an exact hypothesis match. -/
  | assumption {Γ g} : g ∈ Γ → ClosesByTrivial Γ g
  /-- Close a reflexive equality goal. -/
  | reflexivity {Γ t} : ClosesByTrivial Γ (.atom (.eq t t))
  /-- Close `True`. -/
  | verum {Γ} : ClosesByTrivial Γ .verum
  /-- Introduce an implication premise into the context (`main.tex:503`). -/
  | impIntro {Γ p q} : ClosesByTrivial (p :: Γ) q → ClosesByTrivial Γ (.imp p q)

/-- `auto` extends `trivial` with conjunction introduction, disjunction introduction (`left`/
`right`), and backward hypothesis application (`apply H`), without unfolding `↔`
(`main.tex:189-190, 244-245, 505-509`). -/
inductive ClosesByAuto {Term : Type u} : List (CoqProp Term) → CoqProp Term → Prop where
  /-- Close by an exact hypothesis match. -/
  | assumption {Γ g} : g ∈ Γ → ClosesByAuto Γ g
  /-- Close a reflexive equality goal. -/
  | reflexivity {Γ t} : ClosesByAuto Γ (.atom (.eq t t))
  /-- Close `True`. -/
  | verum {Γ} : ClosesByAuto Γ .verum
  /-- Introduce an implication premise. -/
  | impIntro {Γ p q} : ClosesByAuto (p :: Γ) q → ClosesByAuto Γ (.imp p q)
  /-- Split a conjunction goal. -/
  | andIntro {Γ p q} : ClosesByAuto Γ p → ClosesByAuto Γ q → ClosesByAuto Γ (.and p q)
  /-- Prove a disjunction via its left disjunct (`main.tex:506`). -/
  | orIntroL {Γ p q} : ClosesByAuto Γ p → ClosesByAuto Γ (.or p q)
  /-- Prove a disjunction via its right disjunct (`main.tex:506`). -/
  | orIntroR {Γ p q} : ClosesByAuto Γ q → ClosesByAuto Γ (.or p q)
  /-- Backward chaining on an implicational hypothesis (`main.tex:190`). -/
  | applyHyp {Γ p q} : .imp p q ∈ Γ → ClosesByAuto Γ p → ClosesByAuto Γ q

/-- `intuition` extends `auto` with biconditional unfolding (`↔`), negation introduction, and
propositional elimination rules (`main.tex:508-509`). -/
inductive ClosesByIntuition {Term : Type u} : List (CoqProp Term) → CoqProp Term → Prop where
  /-- Close by an exact hypothesis match. -/
  | assumption {Γ g} : g ∈ Γ → ClosesByIntuition Γ g
  /-- Close a reflexive equality goal. -/
  | reflexivity {Γ t} : ClosesByIntuition Γ (.atom (.eq t t))
  /-- Close `True`. -/
  | verum {Γ} : ClosesByIntuition Γ .verum
  /-- Close any goal from `False ∈ Γ`. -/
  | efq {Γ g} : .falsum ∈ Γ → ClosesByIntuition Γ g
  /-- Introduce an implication premise. -/
  | impIntro {Γ p q} : ClosesByIntuition (p :: Γ) q → ClosesByIntuition Γ (.imp p q)
  /-- Introduce a negation `¬ p` by assuming `p` and deriving `False`. -/
  | notIntro {Γ p} : ClosesByIntuition (p :: Γ) .falsum → ClosesByIntuition Γ (.not p)
  /-- Split a conjunction goal. -/
  | andIntro {Γ p q} : ClosesByIntuition Γ p → ClosesByIntuition Γ q →
      ClosesByIntuition Γ (.and p q)
  /-- Split a biconditional `p ↔ q` into `p → q` and `q → p` (`main.tex:508-509`). -/
  | iffIntro {Γ p q} : ClosesByIntuition (p :: Γ) q → ClosesByIntuition (q :: Γ) p →
      ClosesByIntuition Γ (.iff p q)
  /-- Prove a disjunction via its left disjunct. -/
  | orIntroL {Γ p q} : ClosesByIntuition Γ p → ClosesByIntuition Γ (.or p q)
  /-- Prove a disjunction via its right disjunct. -/
  | orIntroR {Γ p q} : ClosesByIntuition Γ q → ClosesByIntuition Γ (.or p q)
  /-- Backward chaining on an implicational hypothesis. -/
  | applyHyp {Γ p q} : .imp p q ∈ Γ → ClosesByIntuition Γ p → ClosesByIntuition Γ q

/-- Every `ClosesByTrivial` proof is a `ClosesByAuto` proof. -/
theorem closesByAuto_of_trivial {Term : Type u} {Γ : List (CoqProp Term)} {g : CoqProp Term}
    (h : ClosesByTrivial Γ g) : ClosesByAuto Γ g := by
  induction h with
  | assumption hm => exact .assumption hm
  | reflexivity => exact .reflexivity
  | verum => exact .verum
  | impIntro _ ih => exact .impIntro ih

/-- Every `ClosesByAuto` proof is a `ClosesByIntuition` proof. -/
theorem closesByIntuition_of_auto {Term : Type u} {Γ : List (CoqProp Term)} {g : CoqProp Term}
    (h : ClosesByAuto Γ g) : ClosesByIntuition Γ g := by
  induction h with
  | assumption hm => exact .assumption hm
  | reflexivity => exact .reflexivity
  | verum => exact .verum
  | impIntro _ ih => exact .impIntro ih
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | orIntroL _ ih => exact .orIntroL ih
  | orIntroR _ ih => exact .orIntroR ih
  | applyHyp hm _ ih => exact .applyHyp hm ih

/-- **Soundness into `Cslib.Logic.PL.NaturalDeduction`**: every sequent closed by
`ClosesByIntuition` (and hence by `assumption`, `reflexivity`, `trivial`, or `auto`) is
derivable in `Cslib.Logic.PL.NaturalDeduction.ND (ReflAxioms Term)`. -/
theorem closesByIntuition_sound {Term : Type u} [DecidableEq Term]
    {Γ : List (CoqProp Term)} {g : CoqProp Term} (h : ClosesByIntuition Γ g) :
    DerivableIn (ND (ReflAxioms Term))
      ((⟨(Γ.map CoqProp.toPL).toFinset, g.toPL⟩ : Sequent (Atom := CoqAtom Term))) := by
  induction h with
  | assumption hm =>
    refine ⟨Derivation.ass ?_⟩
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hm)
  | @reflexivity Γ t =>
    exact ⟨Derivation.ax (⟨t, rfl⟩ : Proposition.atom (CoqAtom.eq t t) ∈ ReflAxioms Term)⟩
  | verum =>
    exact ⟨Derivation.impI _ (Derivation.ass (Finset.mem_insert_self _ _))⟩
  | efq hm =>
    refine ⟨Derivation.efq _ (Derivation.ass ?_)⟩
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hm)
  | @impIntro Γ p q _ ih =>
    rcases ih with ⟨d⟩
    have d' : Derivation (ReflAxioms Term) (((p :: Γ).map CoqProp.toPL).toFinset) q.toPL := d
    refine ⟨Derivation.impI _ ?_⟩
    simpa only [List.map_cons, List.toFinset_cons] using d'
  | @notIntro Γ p _ ih =>
    rcases ih with ⟨d⟩
    have d' : Derivation (ReflAxioms Term) (((p :: Γ).map CoqProp.toPL).toFinset) .falsum := d
    refine ⟨Derivation.impI _ ?_⟩
    simpa only [List.map_cons, List.toFinset_cons] using d'
  | andIntro _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    exact ⟨Derivation.andI d₁ d₂⟩
  | @iffIntro Γ p q _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    have d₁' : Derivation (ReflAxioms Term) (((p :: Γ).map CoqProp.toPL).toFinset) q.toPL := d₁
    have d₂' : Derivation (ReflAxioms Term) (((q :: Γ).map CoqProp.toPL).toFinset) p.toPL := d₂
    refine ⟨Derivation.andI (Derivation.impI _ ?_) (Derivation.impI _ ?_)⟩
    · simpa only [List.map_cons, List.toFinset_cons] using d₁'
    · simpa only [List.map_cons, List.toFinset_cons] using d₂'
  | orIntroL _ ih =>
    rcases ih with ⟨d⟩
    exact ⟨Derivation.orI₁ d⟩
  | orIntroR _ ih =>
    rcases ih with ⟨d⟩
    exact ⟨Derivation.orI₂ d⟩
  | @applyHyp Γ p q hm _ ih =>
    rcases ih with ⟨d⟩
    refine ⟨Derivation.impE (Derivation.ass ?_) d⟩
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hm)

/-! ### Tactic Sets $AS, R, T, AT, I$ & Strict Inclusion Hierarchy (`main.tex:244-245, 502-509`) -/

/-- Set $AS$ of proof states closable by `assumption` (`main.tex:244`). -/
def assumptionSet (Term : Type u) : Set (PropSequent Term) :=
  { s | ClosesByAssumption s.hypFormulas s.goal }

/-- Set $R$ of proof states closable by `reflexivity` (`main.tex:244`). -/
def reflexivitySet (Term : Type u) : Set (PropSequent Term) :=
  { s | ClosesByReflexivity s.hypFormulas s.goal }

/-- Set $T$ of proof states closable by `trivial` (`main.tex:244`). -/
def trivialSet (Term : Type u) : Set (PropSequent Term) :=
  { s | ClosesByTrivial s.hypFormulas s.goal }

/-- Set $AT$ of proof states closable by `auto` (`main.tex:244`). -/
def autoSet (Term : Type u) : Set (PropSequent Term) :=
  { s | ClosesByAuto s.hypFormulas s.goal }

/-- Set $I$ of proof states closable by `intuition` (`main.tex:508-509`). -/
def intuitionSet (Term : Type u) : Set (PropSequent Term) :=
  { s | ClosesByIntuition s.hypFormulas s.goal }

/-- Inclusion $AS \subseteq T$. -/
theorem assumptionSet_subset_trivialSet (Term : Type u) :
    assumptionSet Term ⊆ trivialSet Term :=
  fun _ hs ↦ .assumption hs

/-- Inclusion $R \subseteq T$. -/
theorem reflexivitySet_subset_trivialSet (Term : Type u) :
    reflexivitySet Term ⊆ trivialSet Term := by
  rintro s ⟨t, ht⟩
  change ClosesByTrivial s.hypFormulas s.goal
  rw [ht]
  exact .reflexivity

/-- Inclusion $T \subseteq AT$. -/
theorem trivialSet_subset_autoSet (Term : Type u) :
    trivialSet Term ⊆ autoSet Term :=
  fun _ hs ↦ closesByAuto_of_trivial hs

/-- Inclusion $AT \subseteq I$. -/
theorem autoSet_subset_intuitionSet (Term : Type u) :
    autoSet Term ⊆ intuitionSet Term :=
  fun _ hs ↦ closesByIntuition_of_auto hs

/-- Soundness of $AT$: every proof state in $AT$ is derivable in `Cslib.Logic.PL.NaturalDeduction`
with reflexivity axioms. -/
theorem derivableIn_of_mem_autoSet {Term : Type u} [DecidableEq Term] {s : PropSequent Term}
    (hs : s ∈ autoSet Term) :
    DerivableIn (ND (ReflAxioms Term)) s.toNDSequent :=
  closesByIntuition_sound (closesByIntuition_of_auto hs)

/-! ### Exact Paper Witness Sequents (`main.tex:181, 184, 190, 502-509`) -/

/-- Sequent $H_1 : Q\,x, H_2 : P\,x \to Q\,x \vdash Q\,x$ (`main.tex:184`), closable by
`assumption` (and `trivial`/`auto`), not by `reflexivity`. -/
abbrev assumptionWitnessSequent : PropSequent String where
  hyps := [("H1", .atom (.pred "Qx")), ("H2", .imp (.atom (.pred "Px")) (.atom (.pred "Qx")))]
  goal := .atom (.pred "Qx")

/-- Sequent $\emptyset \vdash x = x$ (`main.tex:181`), closable by `reflexivity` (and `trivial`/
`auto`), not by `assumption`. -/
abbrev reflWitnessSequent : PropSequent String where
  hyps := []
  goal := .atom (.eq "x" "x")

/-- Sequent $\emptyset \vdash A \to B = B$ (`main.tex:502`), closable by `trivial` (and `auto`),
but by neither `assumption` nor `reflexivity`. -/
abbrev impEqReflSequent : PropSequent String where
  hyps := []
  goal := .imp (.atom (.pred "A")) (.atom (.eq "B" "B"))

/-- Sequent $H : B \vdash A \lor B$ (`main.tex:505`), closable by `auto`, not by `trivial`. -/
abbrev hypOrSequent : PropSequent String where
  hyps := [("H", .atom (.pred "B"))]
  goal := .or (.atom (.pred "A")) (.atom (.pred "B"))

/-- Sequent $H_1 : P\,x, H_2 : P\,x \to Q\,x \vdash Q\,x$ (`main.tex:190`), closable by `auto`,
not by `trivial`. -/
abbrev modusPonensSequent : PropSequent String where
  hyps := [("H1", .atom (.pred "Px")), ("H2", .imp (.atom (.pred "Px")) (.atom (.pred "Qx")))]
  goal := .atom (.pred "Qx")

/-- Sequent $\emptyset \vdash A \leftrightarrow A$ (`main.tex:508`), closable by `intuition`, not
by `auto`. -/
abbrev iffReflSequent : PropSequent String where
  hyps := []
  goal := .iff (.atom (.pred "A")) (.atom (.pred "A"))

/-- **Strict inclusion $AS \subsetneq T$ (`main.tex:245`)**: `assumption` is strictly weaker than
`trivial`, witnessed by $\emptyset \vdash x = x$ (`main.tex:181`). -/
theorem assumptionSet_ssubset_trivialSet :
    assumptionSet String ⊂ trivialSet String := by
  refine ⟨assumptionSet_subset_trivialSet String, fun hsub ↦ ?_⟩
  have hT : reflWitnessSequent ∈ trivialSet String := .reflexivity
  have hA : reflWitnessSequent ∈ assumptionSet String := hsub hT
  cases hA

/-- **Strict inclusion $R \subsetneq T$ (`main.tex:245`)**: `reflexivity` is strictly weaker than
`trivial`, witnessed by $H_1 : Q\,x, H_2 : P\,x \to Q\,x \vdash Q\,x$ (`main.tex:184`). -/
theorem reflexivitySet_ssubset_trivialSet :
    reflexivitySet String ⊂ trivialSet String := by
  refine ⟨reflexivitySet_subset_trivialSet String, fun hsub ↦ ?_⟩
  have hT : assumptionWitnessSequent ∈ trivialSet String :=
    .assumption (List.mem_cons_self ..)
  have hR : assumptionWitnessSequent ∈ reflexivitySet String := hsub hT
  rcases hR with ⟨_, hEq⟩
  cases hEq

/-- **Stronger strict inclusion $AS \cup R \subsetneq T$**: `trivial` strictly extends the union
of `assumption` and `reflexivity`, witnessed by $\emptyset \vdash A \to B = B$
(`main.tex:502-504`). -/
theorem assumption_union_reflexivity_ssubset_trivial :
    assumptionSet String ∪ reflexivitySet String ⊂ trivialSet String := by
  refine ⟨Set.union_subset (assumptionSet_subset_trivialSet String)
    (reflexivitySet_subset_trivialSet String), fun hsub ↦ ?_⟩
  have hT : impEqReflSequent ∈ trivialSet String := .impIntro .reflexivity
  rcases hsub hT with hA | ⟨_, hEq⟩
  · cases hA
  · cases hEq

/-- **Strict inclusion $T \subsetneq AT$ (`main.tex:245`)**: `trivial` is strictly weaker than
`auto`, witnessed by $H : B \vdash A \lor B$ (`main.tex:505-507`). -/
theorem trivialSet_ssubset_autoSet :
    trivialSet String ⊂ autoSet String := by
  refine ⟨trivialSet_subset_autoSet String, fun hsub ↦ ?_⟩
  have hAT : hypOrSequent ∈ autoSet String := .orIntroR (.assumption (List.mem_cons_self ..))
  have hT : hypOrSequent ∈ trivialSet String := hsub hAT
  cases hT with
  | assumption hm =>
    simp only [PropSequent.hypFormulas, List.map_cons, List.map_nil, List.mem_singleton,
      reduceCtorEq] at hm

/-- Second paper witness for $AT \setminus T$ (`main.tex:190`):
$H_1 : P\,x, H_2 : P\,x \to Q\,x \vdash Q\,x$ is closed by `auto` via `applyHyp` but not by
`trivial`. -/
theorem modusPonensSequent_mem_auto_not_trivial :
    modusPonensSequent ∈ autoSet String ∧ modusPonensSequent ∉ trivialSet String := by
  constructor
  · exact .applyHyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (.assumption (List.mem_cons_self ..))
  · intro hT
    cases hT with
    | assumption hm =>
      simp only [PropSequent.hypFormulas, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, reduceCtorEq] at hm
      injection hm with ha
      injection ha with hs
      exact absurd hs (by decide)

/-- **Strict inclusion $AT \subsetneq I$ (`main.tex:508-509`)**: `auto` is strictly weaker than
`intuition`, witnessed by $\emptyset \vdash A \leftrightarrow A$. -/
theorem autoSet_ssubset_intuitionSet :
    autoSet String ⊂ intuitionSet String := by
  refine ⟨autoSet_subset_intuitionSet String, fun hsub ↦ ?_⟩
  have hI : iffReflSequent ∈ intuitionSet String :=
    .iffIntro (.assumption (List.mem_cons_self ..)) (.assumption (List.mem_cons_self ..))
  have hAT : iffReflSequent ∈ autoSet String := hsub hI
  cases hAT with
  | assumption hm => cases hm
  | applyHyp hm _ => cases hm

/-! ### Orthogonalization Procedure (`main.tex:246-248`) -/

/-- **Orthogonalization operator (`main.tex:246-248`)**: sequentially tries `assumption`,
`reflexivity`, `trivial`, and `auto` on proof state `s`; replaces `t` with the first automation
tactic that closes `s`, and preserves `t` if none of the four tactics closes `s`. -/
noncomputable def orthogonalize {Term : Type u} (s : PropSequent Term) (t : String) : String :=
  @ite _ (s ∈ assumptionSet Term) (Classical.propDecidable _) "assumption"
    (@ite _ (s ∈ reflexivitySet Term) (Classical.propDecidable _) "reflexivity"
      (@ite _ (s ∈ trivialSet Term) (Classical.propDecidable _) "trivial"
        (@ite _ (s ∈ autoSet Term) (Classical.propDecidable _) "auto" t)))

/-- Orthogonalization maps every proof state in $AS$ to `"assumption"`. -/
theorem orthogonalize_of_mem_assumptionSet {Term : Type u} {s : PropSequent Term} (t : String)
    (h : s ∈ assumptionSet Term) : orthogonalize s t = "assumption" := by
  unfold orthogonalize
  simp only [h, ↓reduceIte]

/-- Orthogonalization maps every proof state in $R \setminus AS$ to `"reflexivity"`. -/
theorem orthogonalize_of_mem_reflexivitySet {Term : Type u} {s : PropSequent Term} (t : String)
    (hA : s ∉ assumptionSet Term) (hR : s ∈ reflexivitySet Term) :
    orthogonalize s t = "reflexivity" := by
  unfold orthogonalize
  simp only [hA, hR, ↓reduceIte]

/-- Orthogonalization maps every proof state in $T \setminus (AS \cup R)$ to `"trivial"`. -/
theorem orthogonalize_of_mem_trivialSet {Term : Type u} {s : PropSequent Term} (t : String)
    (hA : s ∉ assumptionSet Term) (hR : s ∉ reflexivitySet Term) (hT : s ∈ trivialSet Term) :
    orthogonalize s t = "trivial" := by
  unfold orthogonalize
  simp only [hA, hR, hT, ↓reduceIte]

/-- Orthogonalization maps every proof state in $AT \setminus T$ to `"auto"`. -/
theorem orthogonalize_of_mem_autoSet {Term : Type u} {s : PropSequent Term} (t : String)
    (hT : s ∉ trivialSet Term) (hAT : s ∈ autoSet Term) : orthogonalize s t = "auto" := by
  have hA : s ∉ assumptionSet Term := fun h ↦ hT (assumptionSet_subset_trivialSet Term h)
  have hR : s ∉ reflexivitySet Term := fun h ↦ hT (reflexivitySet_subset_trivialSet Term h)
  unfold orthogonalize
  simp only [hA, hR, hT, hAT, ↓reduceIte]

/-- Orthogonalization preserves the original tactic `t` outside $AT$ (`main.tex:248`). -/
theorem orthogonalize_of_not_mem_autoSet {Term : Type u} {s : PropSequent Term} (t : String)
    (hAT : s ∉ autoSet Term) : orthogonalize s t = t := by
  have hT : s ∉ trivialSet Term := fun h ↦ hAT (trivialSet_subset_autoSet Term h)
  have hA : s ∉ assumptionSet Term := fun h ↦ hT (assumptionSet_subset_trivialSet Term h)
  have hR : s ∉ reflexivitySet Term := fun h ↦ hT (reflexivitySet_subset_trivialSet Term h)
  unfold orthogonalize
  simp only [hA, hR, hT, hAT, ↓reduceIte]

/-- **Ambiguity elimination (`main.tex:242`)**: on every proof state closable by `auto` ($AT$),
`orthogonalize` assigns a canonical tactic independent of the originally recorded tactic `t`. -/
theorem orthogonalize_eq_of_mem_autoSet {Term : Type u} {s : PropSequent Term}
    (hs : s ∈ autoSet Term) (t₁ t₂ : String) :
    orthogonalize s t₁ = orthogonalize s t₂ := by
  classical
  by_cases hA : s ∈ assumptionSet Term
  · rw [orthogonalize_of_mem_assumptionSet t₁ hA, orthogonalize_of_mem_assumptionSet t₂ hA]
  · by_cases hR : s ∈ reflexivitySet Term
    · rw [orthogonalize_of_mem_reflexivitySet t₁ hA hR,
        orthogonalize_of_mem_reflexivitySet t₂ hA hR]
    · by_cases hT : s ∈ trivialSet Term
      · rw [orthogonalize_of_mem_trivialSet t₁ hA hR hT,
          orthogonalize_of_mem_trivialSet t₂ hA hR hT]
      · rw [orthogonalize_of_mem_autoSet t₁ hT hs, orthogonalize_of_mem_autoSet t₂ hT hs]

/-- **Idempotence of orthogonalization**: applying `orthogonalize` twice yields the same tactic
as applying it once. -/
theorem orthogonalize_idem {Term : Type u} (s : PropSequent Term) (t : String) :
    orthogonalize s (orthogonalize s t) = orthogonalize s t := by
  classical
  by_cases hAT : s ∈ autoSet Term
  · exact orthogonalize_eq_of_mem_autoSet hAT (orthogonalize s t) t
  · rw [orthogonalize_of_not_mem_autoSet t hAT, orthogonalize_of_not_mem_autoSet t hAT]

/-- **Soundness & exact partition of $AT$ under orthogonalization**: for any $s \in AT$,
`orthogonalize s t` yields the unique canonical tactic in `{"assumption", "reflexivity",
"trivial", "auto"}` whose corresponding strict region contains `s`, and that tactic genuinely
closes `s`. -/
theorem orthogonalize_mem_autoSet_cases {Term : Type u} {s : PropSequent Term} (t : String)
    (hs : s ∈ autoSet Term) :
    (orthogonalize s t = "assumption" ∧ s ∈ assumptionSet Term) ∨
    (orthogonalize s t = "reflexivity" ∧ s ∈ reflexivitySet Term \ assumptionSet Term) ∨
    (orthogonalize s t = "trivial" ∧
      s ∈ trivialSet Term \ (assumptionSet Term ∪ reflexivitySet Term)) ∨
    (orthogonalize s t = "auto" ∧ s ∈ autoSet Term \ trivialSet Term) := by
  classical
  by_cases hA : s ∈ assumptionSet Term
  · exact Or.inl ⟨orthogonalize_of_mem_assumptionSet t hA, hA⟩
  · by_cases hR : s ∈ reflexivitySet Term
    · exact Or.inr (Or.inl ⟨orthogonalize_of_mem_reflexivitySet t hA hR, hR, hA⟩)
    · by_cases hT : s ∈ trivialSet Term
      · refine Or.inr (Or.inr (Or.inl ⟨orthogonalize_of_mem_trivialSet t hA hR hT, hT, ?_⟩))
        rintro (h | h)
        · exact hA h
        · exact hR h
      · exact Or.inr (Or.inr (Or.inr ⟨orthogonalize_of_mem_autoSet t hT hs, hs, hT⟩))

/-- **Dataset disjointness after orthogonalization (`main.tex:242`)**: if two entries `(s, t₁)`
and `(s, t₂)` for the same proof state $s \in AT$ are orthogonalized, they cannot receive
different tactics. -/
theorem orthogonalize_disjoint_labels {Term : Type u} {s : PropSequent Term}
    (hs : s ∈ autoSet Term) {t₁ t₂ : String}
    (hne : orthogonalize s t₁ ≠ orthogonalize s t₂) : False :=
  hne (orthogonalize_eq_of_mem_autoSet hs t₁ t₂)

/-! ### End-to-End Bridges Between Sequents, Tactic Hierarchy & ILP Rules -/

/-- End-to-end witness for `trivial` (`main.tex:502, 513-515`): the sequent `A → B = B` lies
strictly in $T \setminus (AS \cup R)$, is canonicalized to `"trivial"` by `orthogonalize`, is
derivable in `Cslib.Logic.PL.NaturalDeduction`, and its AST encoding satisfies `trivialRule` in
the least Herbrand model. -/
theorem impEqRefl_end_to_end (t : String) :
    impEqReflSequent.toProofState 4 = impEqReflProofState ∧
    orthogonalize impEqReflSequent t = "trivial" ∧
    DerivableIn (ND (ReflAxioms String)) impEqReflSequent.toNDSequent ∧
    EntailsTactic [impEqReflSequent.toProofState 4] "trivial" [trivialRule]
      (impEqReflSequent.toProofState 4) := by
  have hps : impEqReflSequent.toProofState 4 = impEqReflProofState := rfl
  have hT : impEqReflSequent ∈ trivialSet String := .impIntro .reflexivity
  have hnotA : impEqReflSequent ∉ assumptionSet String := fun h ↦ by cases h
  have hnotR : impEqReflSequent ∉ reflexivitySet String := fun ⟨_, h⟩ ↦ by cases h
  refine ⟨hps, orthogonalize_of_mem_trivialSet t hnotA hnotR hT,
    derivableIn_of_mem_autoSet (trivialSet_subset_autoSet String hT), ?_⟩
  rw [hps]
  exact trivialRule_matches_impEqRefl

/-- End-to-end witness for `auto` (`main.tex:505, 516-518`): the sequent `H : B ⊢ A ∨ B` lies
strictly in $AT \setminus T$, is canonicalized to `"auto"` by `orthogonalize`, is derivable in
`Cslib.Logic.PL.NaturalDeduction`, and its AST encoding satisfies `autoRule` in the least
Herbrand model. -/
theorem hypOr_end_to_end (t : String) :
    hypOrSequent.toProofState 7 = hypOrProofState ∧
    orthogonalize hypOrSequent t = "auto" ∧
    DerivableIn (ND (ReflAxioms String)) hypOrSequent.toNDSequent ∧
    EntailsTactic [hypOrSequent.toProofState 7] "auto" [autoRule]
      (hypOrSequent.toProofState 7) := by
  have hps : hypOrSequent.toProofState 7 = hypOrProofState := rfl
  have hAT : hypOrSequent ∈ autoSet String := .orIntroR (.assumption (List.mem_cons_self ..))
  have hnotT : hypOrSequent ∉ trivialSet String := by
    intro hT
    cases hT with
    | assumption hm =>
      simp only [PropSequent.hypFormulas, List.map_cons, List.map_nil, List.mem_singleton,
        reduceCtorEq] at hm
  refine ⟨hps, orthogonalize_of_mem_autoSet t hnotT hAT, derivableIn_of_mem_autoSet hAT, ?_⟩
  rw [hps]
  exact autoRule_matches_hypOr

/-- End-to-end witness for `intuition` (`main.tex:508, 519-521`): the sequent `A ↔ A` lies
strictly in $I \setminus AT$, is preserved by `orthogonalize` (since $A \leftrightarrow A \notin
AT$), is derivable in `Cslib.Logic.PL.NaturalDeduction`, and its AST encoding satisfies
`intuitionRule` in the least Herbrand model. -/
theorem iffRefl_end_to_end :
    iffReflSequent.toProofState 9 = iffReflProofState ∧
    orthogonalize iffReflSequent "intuition" = "intuition" ∧
    DerivableIn (ND (ReflAxioms String)) iffReflSequent.toNDSequent ∧
    EntailsTactic [iffReflSequent.toProofState 9] "intuition" [intuitionRule]
      (iffReflSequent.toProofState 9) := by
  have hps : iffReflSequent.toProofState 9 = iffReflProofState := rfl
  have hI : iffReflSequent ∈ intuitionSet String :=
    .iffIntro (.assumption (List.mem_cons_self ..)) (.assumption (List.mem_cons_self ..))
  have hnotAT : iffReflSequent ∉ autoSet String := by
    intro hAT
    cases hAT with
    | assumption hm => cases hm
    | applyHyp hm _ => cases hm
  refine ⟨hps, orthogonalize_of_not_mem_autoSet "intuition" hnotAT,
    closesByIntuition_sound hI, ?_⟩
  rw [hps]
  exact intuitionRule_matches_iffRefl

end Papers.arxiv_2411_01188
