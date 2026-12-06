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

public import CslibFrontier.Logics.SecondOrder.Horn
public import Papers.arxiv_2411_01188.ASTPredicates
import Mathlib.ModelTheory.Semantics

/-!
# First-Order Horn-Clause ILP Semantics, Subsumption & Learned Rules

This module formalizes the Inductive Logic Programming (ILP) entailment semantics
$ps, r \vDash p_t$ (`main.tex:104`), rule merging and logical-subsumption pruning
(`main.tex:272-273`), and all five concrete Prolog rules appearing in Zhang–Cerna–Kaliszyk,
*Learning Rules Explaining Interactive Theorem Proving Tactic Prediction* (`arXiv:2411.01188`,
`main.tex:97-102, 383-385, 500-522`).

We reuse `Mathlib.ModelTheory` (`FirstOrder.Language`) for the 14 background-knowledge predicates
of Section 3 and `CslibFrontier.Logics.SecondOrder.Horn` (`Cslib.Logic.ESO.Horn.Clause`,
`Sentence`, `consequence`, `leastModel`, `realize_iff_leastModel`) for the least Herbrand model
semantics of learned definite Horn clauses.

## Main definitions

- `ILPDomain`, `ILPRel`, `ilpLanguage`, `ilpStructureOfDB`: first-order vocabulary and canonical
  structure for a proof-state database `db : List ProofState`.
- `BGTerm`, `BGAtom`, `TacticRule`: definite tactic rules `tac(A, t) :- body`.
- `TacticRule.toHornClause`, `tacticProgram`: translation into `Cslib.Logic.ESO.Horn.Clause` and
  `Cslib.Logic.ESO.Horn.Sentence`.
- `RuleMatches`, `RuleSetMatches`, `Subsumes`, `ThetaSubsumes`: rule entailment, semantic
  subsumption, and Plotkin syntactic $\theta$-subsumption (`main.tex:272-273`).
- `simplRule`, `overlyGeneralReflRule`, `trivialRule`, `autoRule`, `intuitionRule`: exact
  encodings of the five Prolog clauses in `main.tex:97-102, 383-385, 512-522`.

## Main results

- `entailsTactic_iff_ruleSetMatches`: a proof state belongs to the least model of
  `tacticProgram tac rs` (`EntailsTactic`, via `Cslib.Logic.ESO.Horn.Sentence.leastModel`) if and
  only if some rule for `tac` in `rs` has a grounding variable assignment satisfying all of its
  body literals.
- `tacticProgram_isQF`, `tacticProgram_realize`: every tactic rule program is quantifier-free and
  satisfiable (via `realize_iff_leastModel`).
- `thetaSubsumes_implies_subsumes` and `entailsTactic_iff_of_subsumption_prune`: Plotkin
  $\theta$-subsumption implies semantic subsumption, and merging, deduplicating, and pruning
  subsumed rules strictly preserves the least model (`main.tex:272-273`).
- Positive and sharp negative witness theorems for all five concrete Prolog rules from the paper.
-/

public section

namespace Papers.arxiv_2411_01188

open FirstOrder Language
open Cslib.Logic.ESO

/-! ### First-Order Background-Knowledge Language & Structure -/

/-- Typed Herbrand universe for the proof-state ILP background-knowledge structure. -/
inductive ILPDomain : Type where
  /-- Proof-state natural-number identifier (`nat`). -/
  | stateId (n : ℕ)
  /-- Original Coq AST node label (`origin_name` / `name`). -/
  | node (c : CoqNode)
  /-- Anonymized Coq AST node label (`anonym_name`). -/
  | anon (a : AnonymLabel)
  /-- Hypothesis identifier name (`hyp_name`). -/
  | hypName (h : String)
  /-- Goal AST position (`goal_idx`). -/
  | goalIdx (p : GoalIdx)
  /-- Hypothesis AST position (`hyp_idx`). -/
  | hypIdx (p : HypIdx)
  deriving DecidableEq, Repr

/-- The 14 background-knowledge relation symbols of Section 3 (`main.tex:159-203`), indexed by
their exact arities in the paper. -/
inductive ILPRel : ℕ → Type where
  /-- `goal_left(Goal_idx1, Goal_idx2)` (`main.tex:171`). -/
  | goalLeft : ILPRel 2
  /-- `hyp_left(Hyp_idx1, Hyp_idx2)` (`main.tex:173`). -/
  | hypLeft : ILPRel 2
  /-- `dif(Goal_idx1, Goal_idx2)` (`main.tex:175`). -/
  | goalDif : ILPRel 2
  /-- `is_goal_root(Nat, Goal_idx)` (`main.tex:187`). -/
  | isGoalRoot : ILPRel 2
  /-- `is_hyp_root(Nat, Hyp_idx)` (`main.tex:186`). -/
  | isHypRoot : ILPRel 2
  /-- `goal_node(name, nat, goal_idx)` (`main.tex:162`). -/
  | goalNodeOrig : ILPRel 3
  /-- `goal_above(Nat, Goal_idx1, Goal_idx2)` (`main.tex:171`). -/
  | goalAbove : ILPRel 3
  /-- `hyp_above(Nat, Hyp_idx1, Hyp_idx2)` (`main.tex:173`). -/
  | hypAbove : ILPRel 3
  /-- `eq_goal_term(Nat, Goal_idx1, Goal_idx2)` (`main.tex:179`). -/
  | eqGoalTerm : ILPRel 3
  /-- `eq_goal_hyp_term(Nat, Goal_idx, Hyp_idx)` (`main.tex:182`). -/
  | eqGoalHypTerm : ILPRel 3
  /-- `eq_hyp_term(Nat, Hyp_idx1, Hyp_idx2)` (`main.tex:188`). -/
  | eqHypTerm : ILPRel 3
  /-- `hyp_node(name, nat, hyp_name, hyp_idx)` (`main.tex:164`). -/
  | hypNodeOrig : ILPRel 4
  /-- `goal_node(anonym_name, nat, goal_idx, origin_name)` (`main.tex:199`). -/
  | goalNodeAnon : ILPRel 4
  /-- `hyp_node(anonym_name, nat, hyp_name, hyp_idx, origin_name)` (`main.tex:199`). -/
  | hypNodeAnon : ILPRel 5

/-- First-order vocabulary of the ILP background knowledge: ground constants from `ILPDomain`
(for mode-constrained constant arguments such as `const`, `construct`, `prod`, `coq_Init_Logic_or`)
and the 14 background relation symbols `ILPRel`. -/
abbrev ilpLanguage : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ILPDomain
    | _ + 1 => Empty
  Relations := ILPRel

/-- Interpretation of a background-knowledge relation symbol on a proof-state database `db`. -/
@[expose]
def ilpRelInterp (db : List ProofState) :
    {n : ℕ} → ILPRel n → (Fin n → ILPDomain) → Prop
  | _, .goalLeft, x =>
    match x 0, x 1 with
    | .goalIdx p₁, .goalIdx p₂ => GoalLeft p₁ p₂
    | _, _ => False
  | _, .hypLeft, x =>
    match x 0, x 1 with
    | .hypIdx p₁, .hypIdx p₂ => HypLeft p₁ p₂
    | _, _ => False
  | _, .goalDif, x =>
    match x 0, x 1 with
    | .goalIdx p₁, .goalIdx p₂ => GoalDif p₁ p₂
    | _, _ => False
  | _, .isGoalRoot, x =>
    match x 0, x 1 with
    | .stateId n, .goalIdx p => ∃ ps ∈ db, ps.id = n ∧ IsGoalRoot ps p
    | _, _ => False
  | _, .isHypRoot, x =>
    match x 0, x 1 with
    | .stateId n, .hypIdx p => ∃ ps ∈ db, ps.id = n ∧ IsHypRoot ps p
    | _, _ => False
  | _, .goalNodeOrig, x =>
    match x 0, x 1, x 2 with
    | .node c, .stateId n, .goalIdx p => ∃ ps ∈ db, ps.id = n ∧ GoalNodeOrig ps c p
    | _, _, _ => False
  | _, .goalAbove, x =>
    match x 0, x 1, x 2 with
    | .stateId n, .goalIdx p₁, .goalIdx p₂ => ∃ ps ∈ db, ps.id = n ∧ GoalAbove ps p₁ p₂
    | _, _, _ => False
  | _, .hypAbove, x =>
    match x 0, x 1, x 2 with
    | .stateId n, .hypIdx p₁, .hypIdx p₂ => ∃ ps ∈ db, ps.id = n ∧ HypAbove ps p₁ p₂
    | _, _, _ => False
  | _, .eqGoalTerm, x =>
    match x 0, x 1, x 2 with
    | .stateId n, .goalIdx p₁, .goalIdx p₂ => ∃ ps ∈ db, ps.id = n ∧ EqGoalTerm ps p₁ p₂
    | _, _, _ => False
  | _, .eqGoalHypTerm, x =>
    match x 0, x 1, x 2 with
    | .stateId n, .goalIdx g, .hypIdx h => ∃ ps ∈ db, ps.id = n ∧ EqGoalHypTerm ps g h
    | _, _, _ => False
  | _, .eqHypTerm, x =>
    match x 0, x 1, x 2 with
    | .stateId n, .hypIdx h₁, .hypIdx h₂ => ∃ ps ∈ db, ps.id = n ∧ EqHypTerm ps h₁ h₂
    | _, _, _ => False
  | _, .hypNodeOrig, x =>
    match x 0, x 1, x 2, x 3 with
    | .node c, .stateId n, .hypName h, .hypIdx p => ∃ ps ∈ db, ps.id = n ∧ HypNodeOrig ps c h p
    | _, _, _, _ => False
  | _, .goalNodeAnon, x =>
    match x 0, x 1, x 2, x 3 with
    | .anon a, .stateId n, .goalIdx p, .node c => ∃ ps ∈ db, ps.id = n ∧ GoalNodeAnon ps a p c
    | _, _, _, _ => False
  | _, .hypNodeAnon, x =>
    match x 0, x 1, x 2, x 3, x 4 with
    | .anon a, .stateId n, .hypName h, .hypIdx p, .node c =>
      ∃ ps ∈ db, ps.id = n ∧ HypNodeAnon ps a h p c
    | _, _, _, _, _ => False

/-- Canonical `ilpLanguage.Structure` on `ILPDomain` generated by a database of proof states
`db : List ProofState`. -/
@[instance_reducible, expose]
def ilpStructureOfDB (db : List ProofState) : ilpLanguage.Structure ILPDomain where
  funMap {n} f _ :=
    match n, f with
    | 0, c => c
    | _ + 1, f => Empty.elim f
  RelMap := ilpRelInterp db

/-! ### Definite Tactic Rules & Translation into `Cslib.Logic.ESO.Horn` -/

/-- A term occurring as an argument of a background-knowledge literal: either a clause variable
`Fin width` or a ground constant from `ILPDomain`. -/
inductive BGTerm (width : ℕ) : Type where
  /-- Clause variable. -/
  | var (v : Fin width)
  /-- Ground domain constant. -/
  | const (d : ILPDomain)
  deriving DecidableEq, Repr

/-- Evaluate a `BGTerm` under a variable assignment `v : Fin width → ILPDomain`. -/
@[expose]
def BGTerm.eval {width : ℕ} (v : Fin width → ILPDomain) : BGTerm width → ILPDomain
  | .var i => v i
  | .const d => d

/-- Translate a `BGTerm` into a first-order `ilpLanguage.Term (Fin width)`. -/
@[expose]
def BGTerm.toTerm {width : ℕ} : BGTerm width → ilpLanguage.Term (Fin width)
  | .var i => .var i
  | .const d => .func (l := 0) d Fin.elim0

/-- Realization of `BGTerm.toTerm` coincides with `BGTerm.eval`. -/
theorem BGTerm.realize_toTerm {width : ℕ} (db : List ProofState) (v : Fin width → ILPDomain)
    (t : BGTerm width) :
    let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
    t.toTerm.realize v = t.eval v := by
  let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
  cases t with
  | var i => rfl
  | const d => rfl

/-- Variable-to-term substitution on `BGTerm`. -/
@[expose]
def BGTerm.subst {w₁ w₂ : ℕ} (θ : Fin w₁ → BGTerm w₂) : BGTerm w₁ → BGTerm w₂
  | .var i => θ i
  | .const d => .const d

/-- Substitution commutes with evaluation. -/
@[simp]
theorem BGTerm.eval_subst {w₁ w₂ : ℕ} (θ : Fin w₁ → BGTerm w₂) (v : Fin w₂ → ILPDomain)
    (t : BGTerm w₁) : (t.subst θ).eval v = t.eval (fun i ↦ (θ i).eval v) := by
  cases t <;> rfl

/-- A background-knowledge atomic literal `R(t₁, …, tₖ)` in the body of a learned ILP rule. -/
structure BGAtom (width : ℕ) : Type where
  /-- Arity of the background predicate. -/
  arity : ℕ
  /-- Background relation symbol. -/
  rel : ILPRel arity
  /-- Argument terms. -/
  args : Fin arity → BGTerm width

/-- Semantics of a `BGAtom` under database `db` and variable assignment `v`. -/
def BGAtom.Holds {width : ℕ} (db : List ProofState) (a : BGAtom width)
    (v : Fin width → ILPDomain) : Prop :=
  ilpRelInterp db a.rel (fun i ↦ (a.args i).eval v)

/-- Translate a `BGAtom` into a quantifier-free `ilpLanguage.Formula (Fin width)`. -/
@[expose]
def BGAtom.toFormula {width : ℕ} (a : BGAtom width) : ilpLanguage.Formula (Fin width) :=
  Relations.formula (L := ilpLanguage) a.rel (fun i ↦ (a.args i).toTerm)

/-- Every background atom translates to a quantifier-free first-order formula. -/
theorem BGAtom.isQF_toFormula {width : ℕ} (a : BGAtom width) : a.toFormula.IsQF :=
  BoundedFormula.IsAtomic.isQF
    (BoundedFormula.IsAtomic.rel (L := ilpLanguage) a.rel
      (fun i ↦ (a.args i).toTerm.relabel Sum.inl))

/-- Realization of `BGAtom.toFormula` coincides with `BGAtom.Holds`. -/
theorem BGAtom.realize_toFormula {width : ℕ} (db : List ProofState) (a : BGAtom width)
    (v : Fin width → ILPDomain) :
    let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
    a.toFormula.Realize v ↔ a.Holds db v := by
  let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
  change (Relations.formula (L := ilpLanguage) a.rel (fun i ↦ (a.args i).toTerm)).Realize v ↔ _
  rw [Formula.realize_rel]
  have hfun : (fun i ↦ (a.args i).toTerm.realize v) = (fun i ↦ (a.args i).eval v) := by
    funext i
    exact BGTerm.realize_toTerm db v (a.args i)
  rw [hfun]
  rfl

/-- Variable-to-term substitution on a background atom. -/
@[expose]
def BGAtom.subst {w₁ w₂ : ℕ} (θ : Fin w₁ → BGTerm w₂) (a : BGAtom w₁) : BGAtom w₂ where
  arity := a.arity
  rel := a.rel
  args := fun i ↦ (a.args i).subst θ

/-- Substitution preserves atom satisfaction under composed assignments. -/
theorem BGAtom.holds_subst {w₁ w₂ : ℕ} (db : List ProofState) (θ : Fin w₁ → BGTerm w₂)
    (a : BGAtom w₁) (v : Fin w₂ → ILPDomain) :
    (a.subst θ).Holds db v ↔ a.Holds db (fun i ↦ (θ i).eval v) := by
  cases a
  simp only [BGAtom.Holds, BGAtom.subst, BGTerm.eval_subst]

/-- A learned definite ILP rule `tac(A, t) :- L₁, …, Lₘ` recommending tactic `tactic`
(`main.tex:97-104, 271-273`). -/
structure TacticRule : Type where
  /-- Name of the recommended tactic (e.g., `"simpl"`, `"trivial"`, `"auto"`, `"intuition"`). -/
  tactic : String
  /-- Number of clause variables (`Fin width`). -/
  width : ℕ
  /-- Distinguished head variable representing the proof-state identifier `A`. -/
  headVar : Fin width
  /-- Conjunction of background-knowledge body literals. -/
  body : List (BGAtom width)

/-- Direct operational satisfaction of a rule `r` on proof state `ps` in database `db`:
there exists a variable assignment grounding `r.headVar` to `ps.id` and satisfying every body
literal (`main.tex:104`). -/
def RuleMatches (db : List ProofState) (r : TacticRule) (ps : ProofState) : Prop :=
  ∃ v : Fin r.width → ILPDomain,
    v r.headVar = ILPDomain.stateId ps.id ∧ ∀ a ∈ r.body, a.Holds db v

/-- A rule set `rs` accepts tactic `tac` on proof state `ps` in database `db` if some rule for
`tac` in `rs` matches `ps`. -/
def RuleSetMatches (db : List ProofState) (tac : String) (rs : List TacticRule)
    (ps : ProofState) : Prop :=
  ∃ r ∈ rs, r.tactic = tac ∧ RuleMatches db r ps

/-- Semantic characterization of `RuleMatches`. -/
theorem ruleMatches_iff (db : List ProofState) (r : TacticRule) (ps : ProofState) :
    RuleMatches db r ps ↔
      ∃ v : Fin r.width → ILPDomain,
        v r.headVar = ILPDomain.stateId ps.id ∧ ∀ a ∈ r.body, a.Holds db v :=
  ⟨fun ⟨v, hv, hb⟩ ↦ ⟨v, hv, hb⟩, fun ⟨v, hv, hb⟩ ↦ ⟨v, hv, hb⟩⟩

/-- Semantic characterization of `RuleSetMatches`. -/
theorem ruleSetMatches_iff (db : List ProofState) (tac : String) (rs : List TacticRule)
    (ps : ProofState) :
    RuleSetMatches db tac rs ps ↔ ∃ r ∈ rs, r.tactic = tac ∧ RuleMatches db r ps :=
  ⟨fun ⟨r, hr, htac, hm⟩ ↦ ⟨r, hr, htac, hm⟩, fun ⟨r, hr, htac, hm⟩ ↦ ⟨r, hr, htac, hm⟩⟩

/-- Characterization of `BGAtom.Holds`. -/
theorem bgAtom_holds_iff {width : ℕ} (db : List ProofState) (a : BGAtom width)
    (v : Fin width → ILPDomain) :
    a.Holds db v ↔ ilpRelInterp db a.rel (fun i ↦ (a.args i).eval v) := by
  cases a
  exact Iff.rfl

/-- Translate a `TacticRule` into a guarded definite Horn clause in `Cslib.Logic.ESO.Horn`
(`CslibFrontier.Logics.SecondOrder.Horn`) over the unary head predicate `tac(A)`. -/
@[expose]
def TacticRule.toHornClause (r : TacticRule) :
    Horn.Clause ilpLanguage (fun _ : Unit ↦ 1) where
  width := r.width
  guard := (r.body.map BGAtom.toFormula).foldr (· ⊓ ·) ⊤
  body := []
  head := some ⟨(), fun _ ↦ r.headVar⟩

/-- Translate a set of learned rules for tactic `tac` into an SO∃-Horn logic program
(`Cslib.Logic.ESO.Horn.Sentence`). -/
abbrev tacticProgram (tac : String) (rs : List TacticRule) : Horn.Sentence ilpLanguage where
  Var := Unit
  arity := fun _ ↦ 1
  clauses := (rs.filter (fun r ↦ decide (r.tactic = tac))).map TacticRule.toHornClause

/-- Least-model ILP entailment $ps, rs \vDash p_{\mathrm{tac}}$ (`main.tex:104`):
holds when `(fun _ ↦ ILPDomain.stateId ps.id)` belongs to the least Herbrand model
`(tacticProgram tac rs).leastModel ILPDomain ()` (from `CslibFrontier.Logics.SecondOrder.Horn`)
in `ilpStructureOfDB db`. -/
def EntailsTactic (db : List ProofState) (tac : String) (rs : List TacticRule)
    (ps : ProofState) : Prop :=
  let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
  (fun _ : Fin 1 ↦ ILPDomain.stateId ps.id) ∈
    (tacticProgram tac rs).leastModel ILPDomain ()

/-- Realization of a rule's guard conjunction is equivalent to satisfaction of all body atoms. -/
theorem TacticRule.realize_guard_iff (db : List ProofState) (r : TacticRule)
    (v : Fin r.width → ILPDomain) :
    let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
    r.toHornClause.guard.Realize v ↔ ∀ a ∈ r.body, a.Holds db v := by
  let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
  change Formula.Realize ((r.body.map BGAtom.toFormula).foldr (· ⊓ ·) ⊤) v ↔ _
  rw [Formula.Realize, BoundedFormula.realize_foldr_inf, List.forall_mem_map]
  constructor
  · intro h a ha
    exact (BGAtom.realize_toFormula db a v).mp (h a ha)
  · intro h a ha
    exact (BGAtom.realize_toFormula db a v).mpr (h a ha)

/-- Every learned tactic program has quantifier-free guards (`Horn.Sentence.IsQF`). -/
theorem tacticProgram_isQF (tac : String) (rs : List TacticRule) :
    (tacticProgram tac rs).IsQF := by
  intro C hC
  rcases List.mem_map.mp hC with ⟨r, _, rfl⟩
  change ((r.body.map BGAtom.toFormula).foldr (· ⊓ ·) ⊤).IsQF
  induction r.body with
  | nil => exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
  | cons a rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact BoundedFormula.IsQF.inf (BGAtom.isQF_toFormula a) ih

/-- Every tactic program has no goal clauses and is therefore always consistent/satisfiable in
`Cslib.Logic.ESO.Horn.Sentence.Realize` (via `realize_iff_leastModel`). -/
theorem tacticProgram_realize (db : List ProofState) (tac : String) (rs : List TacticRule) :
    let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
    (tacticProgram tac rs).Realize ILPDomain := by
  let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
  rw [Horn.Sentence.realize_iff_leastModel]
  intro C hC hnone
  rcases List.mem_map.mp hC with ⟨r, _, rfl⟩
  simp only [TacticRule.toHornClause, reduceCtorEq] at hnone

/-- **Least-model ILP entailment characterization (`main.tex:104`)**:
for any database `db`, tactic `tac`, rule set `rs`, and proof state `ps`, the ground atom
`tac(ps.id)` belongs to the canonical least Herbrand model `(tacticProgram tac rs).leastModel`
(from `CslibFrontier.Logics.SecondOrder.Horn`) if and only if some rule for `tac` in `rs` matches
`ps`. -/
theorem entailsTactic_iff_ruleSetMatches (db : List ProofState) (tac : String)
    (rs : List TacticRule) (ps : ProofState) :
    EntailsTactic db tac rs ps ↔ RuleSetMatches db tac rs ps := by
  unfold EntailsTactic
  let _ : ilpLanguage.Structure ILPDomain := ilpStructureOfDB db
  set Φ := tacticProgram tac rs
  have hconst : ∀ R : ∀ i : Unit, Set (Fin (Φ.arity i) → ILPDomain),
      Φ.consequence ILPDomain R = Φ.consequence ILPDomain ⊥ := by
    intro R
    funext u
    ext x
    change (∃ C ∈ Φ.clauses, _) ↔ (∃ C ∈ Φ.clauses, _)
    refine exists_congr fun C ↦ and_congr_right fun hC ↦ ?_
    have hbody : C.body = [] := by
      rcases List.mem_map.mp hC with ⟨r, _, rfl⟩
      rfl
    simp only [hbody, List.not_mem_nil, false_implies, implies_true]
  have hclosed : Φ.Closed (Φ.consequence ILPDomain ⊥) := by
    rw [Horn.Sentence.closed_iff_consequence_le]
    exact (hconst (Φ.consequence ILPDomain ⊥)).le
  have hle₁ : Φ.leastModel ILPDomain ≤ Φ.consequence ILPDomain ⊥ :=
    Φ.leastModel_le hclosed
  have hle₂ : Φ.consequence ILPDomain ⊥ ≤ Φ.leastModel ILPDomain := by
    have hc := (Φ.closed_iff_consequence_le (M := ILPDomain)).mp Φ.closed_leastModel
    rw [hconst] at hc
    exact hc
  have hlm : Φ.leastModel ILPDomain = Φ.consequence ILPDomain ⊥ := le_antisymm hle₁ hle₂
  change (fun _ : Fin 1 ↦ ILPDomain.stateId ps.id) ∈ Φ.leastModel ILPDomain () ↔ _
  rw [hlm]
  change (∃ C ∈ (rs.filter (fun r ↦ decide (r.tactic = tac))).map TacticRule.toHornClause, _) ↔ _
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨C, ⟨r, ⟨hr, hrtac⟩, rfl⟩, a, ha, v, hguard, _, heq⟩
    cases ha
    have hhv : v r.headVar = ILPDomain.stateId ps.id := by
      have hfun : (v ∘ fun _ : Fin 1 ↦ r.headVar) = (fun _ : Fin 1 ↦ ILPDomain.stateId ps.id) := by
        simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using heq
      exact congrFun hfun 0
    have hbody : ∀ b ∈ r.body, b.Holds db v := (TacticRule.realize_guard_iff db r v).mp hguard
    exact ⟨r, hr, hrtac, v, hhv, hbody⟩
  · rintro ⟨r, hr, hrtac, v, hhv, hbody⟩
    refine ⟨r.toHornClause, ⟨r, ⟨hr, hrtac⟩, rfl⟩, ⟨(), fun _ ↦ r.headVar⟩, rfl, v, ?_, ?_, ?_⟩
    · exact (TacticRule.realize_guard_iff db r v).mpr hbody
    · intro b hb
      cases hb
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      funext _
      exact hhv

/-! ### Logical Subsumption & Rule-Merging Invariance (`main.tex:272-273`) -/

/-- Semantic subsumption: rule `r₁` subsumes `r₂` if both target the same tactic and every proof
state matched by `r₂` in any database is also matched by `r₁` (`main.tex:273`). -/
def Subsumes (r₁ r₂ : TacticRule) : Prop :=
  r₁.tactic = r₂.tactic ∧ ∀ (db : List ProofState) (ps : ProofState),
    RuleMatches db r₂ ps → RuleMatches db r₁ ps

/-- Plotkin syntactic $\theta$-subsumption between definite tactic rules (`main.tex:273`):
`r₁` $\theta$-subsumes `r₂` if both recommend the same tactic and there is a variable-to-term
substitution `θ : Fin r₁.width → BGTerm r₂.width` mapping `r₁.headVar` to `BGTerm.var r₂.headVar`
and mapping every body literal of `r₁` into `r₂.body`. -/
def ThetaSubsumes (r₁ r₂ : TacticRule) : Prop :=
  r₁.tactic = r₂.tactic ∧
    ∃ θ : Fin r₁.width → BGTerm r₂.width,
      θ r₁.headVar = BGTerm.var r₂.headVar ∧ ∀ a ∈ r₁.body, a.subst θ ∈ r₂.body

/-- Semantic subsumption is reflexive. -/
theorem subsumes_refl (r : TacticRule) : Subsumes r r :=
  ⟨rfl, fun _ _ h ↦ h⟩

/-- Semantic subsumption is transitive. -/
theorem subsumes_trans {r₁ r₂ r₃ : TacticRule} (h₁₂ : Subsumes r₁ r₂) (h₂₃ : Subsumes r₂ r₃) :
    Subsumes r₁ r₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun db ps h ↦ h₁₂.2 db ps (h₂₃.2 db ps h)⟩

/-- $\theta$-subsumption is reflexive. -/
theorem thetaSubsumes_refl (r : TacticRule) : ThetaSubsumes r r := by
  refine ⟨rfl, BGTerm.var, rfl, fun a ha ↦ ?_⟩
  have hsub : a.subst BGTerm.var = a := by
    cases a with
    | mk ar rel args =>
      simp only [BGAtom.subst]
      congr 1
      funext i
      cases args i <;> rfl
  rw [hsub]
  exact ha

/-- $\theta$-subsumption is transitive. -/
theorem thetaSubsumes_trans {r₁ r₂ r₃ : TacticRule} (h₁₂ : ThetaSubsumes r₁ r₂)
    (h₂₃ : ThetaSubsumes r₂ r₃) : ThetaSubsumes r₁ r₃ := by
  rcases h₁₂ with ⟨ht₁₂, θ₁, hh₁, hb₁⟩
  rcases h₂₃ with ⟨ht₂₃, θ₂, hh₂, hb₂⟩
  refine ⟨ht₁₂.trans ht₂₃, fun i ↦ (θ₁ i).subst θ₂, ?_, fun a ha ↦ ?_⟩
  · simp only [hh₁, BGTerm.subst, hh₂]
  · have hcomp : a.subst (fun i ↦ (θ₁ i).subst θ₂) = (a.subst θ₁).subst θ₂ := by
      cases a with
      | mk ar rel args =>
        simp only [BGAtom.subst]
        congr 1
        funext i
        cases args i <;> rfl
    rw [hcomp]
    exact hb₂ _ (hb₁ a ha)

/-- **Soundness of Plotkin $\theta$-subsumption**: syntactic $\theta$-subsumption implies semantic
subsumption on every proof-state database. -/
theorem thetaSubsumes_implies_subsumes {r₁ r₂ : TacticRule} (h : ThetaSubsumes r₁ r₂) :
    Subsumes r₁ r₂ := by
  rcases h with ⟨htac, θ, hhead, hbody⟩
  refine ⟨htac, fun db ps ⟨v, hv, hsat⟩ ↦ ?_⟩
  refine ⟨fun i ↦ (θ i).eval v, ?_, fun a ha ↦ ?_⟩
  · simp only [hhead, BGTerm.eval, hv]
  · exact (BGAtom.holds_subst db θ a v).mp (hsat (a.subst θ) (hbody a ha))

/-- Monotonicity of least-model tactic entailment in the rule set. -/
theorem entailsTactic_mono_rules {db : List ProofState} {tac : String} {rs₁ rs₂ : List TacticRule}
    {ps : ProofState} (hsub : ∀ r ∈ rs₁, r ∈ rs₂) (h : EntailsTactic db tac rs₁ ps) :
    EntailsTactic db tac rs₂ ps := by
  rw [entailsTactic_iff_ruleSetMatches] at h ⊢
  rcases h with ⟨r, hr, htac, hmatch⟩
  exact ⟨r, hsub r hr, htac, hmatch⟩

/-- If no rule in `rs` targets tactic `tac`, then `EntailsTactic db tac rs ps` does not hold. -/
theorem not_entailsTactic_of_forall_tactic_ne {db : List ProofState} {tac : String}
    {rs : List TacticRule} {ps : ProofState} (hne : ∀ r ∈ rs, r.tactic ≠ tac) :
    ¬ EntailsTactic db tac rs ps := by
  rw [entailsTactic_iff_ruleSetMatches]
  rintro ⟨r, hr, htac, _⟩
  exact hne r hr htac

/-- **Rule merging, deduplication & subsumption-pruning invariance (`main.tex:272-273`)**:
if `rs'` is a subset of `rs` such that every rule in `rs` is subsumed by some rule in `rs'`,
then `rs'` and `rs` define the exact same least Herbrand model for every tactic on every
proof-state database. -/
theorem entailsTactic_iff_of_subsumption_prune (db : List ProofState) (tac : String)
    {rs rs' : List TacticRule} (hsub : ∀ r ∈ rs', r ∈ rs)
    (hcov : ∀ r ∈ rs, ∃ r' ∈ rs', Subsumes r' r) (ps : ProofState) :
    EntailsTactic db tac rs' ps ↔ EntailsTactic db tac rs ps := by
  rw [entailsTactic_iff_ruleSetMatches, entailsTactic_iff_ruleSetMatches]
  constructor
  · rintro ⟨r', hr', htac, hmatch⟩
    exact ⟨r', hsub r' hr', htac, hmatch⟩
  · rintro ⟨r, hr, htac, hmatch⟩
    rcases hcov r hr with ⟨r', hr', hsubs⟩
    exact ⟨r', hr', hsubs.1.trans htac, hsubs.2 db ps hmatch⟩

/-! ### Exact Encodings of the Five Learned Prolog Rules in `main.tex` -/

/-- Convenience constructor for an anonymous `goal_node(an, A, P, O)` literal. -/
@[expose]
def mkGoalNodeAnon {w : ℕ} (an : BGTerm w) (st idx orig : BGTerm w) : BGAtom w :=
  ⟨4, .goalNodeAnon, ![an, st, idx, orig]⟩

/-- Convenience constructor for an anonymous `hyp_node(an, A, H, P, O)` literal. -/
@[expose]
def mkHypNodeAnon {w : ℕ} (an : BGTerm w) (st hName idx orig : BGTerm w) : BGAtom w :=
  ⟨5, .hypNodeAnon, ![an, st, hName, idx, orig]⟩

/-- Convenience constructor for `goal_above(A, P₁, P₂)`. -/
@[expose]
def mkGoalAbove {w : ℕ} (st idx₁ idx₂ : BGTerm w) : BGAtom w :=
  ⟨3, .goalAbove, ![st, idx₁, idx₂]⟩

/-- Convenience constructor for `dif(P₁, P₂)`. -/
@[expose]
def mkGoalDif {w : ℕ} (idx₁ idx₂ : BGTerm w) : BGAtom w :=
  ⟨2, .goalDif, ![idx₁, idx₂]⟩

/-- Convenience constructor for `eq_goal_term(A, P₁, P₂)`. -/
@[expose]
def mkEqGoalTerm {w : ℕ} (st idx₁ idx₂ : BGTerm w) : BGAtom w :=
  ⟨3, .eqGoalTerm, ![st, idx₁, idx₂]⟩

/-- Convenience constructor for `eq_goal_hyp_term(A, G, H)`. -/
@[expose]
def mkEqGoalHypTerm {w : ℕ} (st gIdx hIdx : BGTerm w) : BGAtom w :=
  ⟨3, .eqGoalHypTerm, ![st, gIdx, hIdx]⟩

/-- Learned rule for `simpl` from Section 1 (`main.tex:97-102`):
```prolog
tac(A,"simpl") :-
  goal_node(const,A,B,C), goal_node(construct,A,D,E),
  goal_above(A,B,D), goal_node(construct,A,F,E), dif(F,D),
  goal_above(A,B,F).
```
Variables: `0 = A, 1 = B, 2 = C, 3 = D, 4 = E, 5 = F`. -/
abbrev simplRule : TacticRule where
  tactic := "simpl"
  width := 6
  headVar := 0
  body :=
    [ mkGoalNodeAnon (.const (.anon (.category .constant))) (.var 0) (.var 1) (.var 2),
      mkGoalNodeAnon (.const (.anon (.category .constructor))) (.var 0) (.var 3) (.var 4),
      mkGoalAbove (.var 0) (.var 1) (.var 3),
      mkGoalNodeAnon (.const (.anon (.category .constructor))) (.var 0) (.var 5) (.var 4),
      mkGoalDif (.var 5) (.var 3),
      mkGoalAbove (.var 0) (.var 1) (.var 5) ]

/-- Overly general rule for `reflexivity` from Section 5.1 (`main.tex:383-385`):
```prolog
tac(A,"reflexivity") :- goal_node(coq_Init_Logic_eq,A,B,C).
```
Variables: `0 = A, 1 = B, 2 = C`. -/
abbrev overlyGeneralReflRule : TacticRule where
  tactic := "reflexivity"
  width := 3
  headVar := 0
  body :=
    [ mkGoalNodeAnon (.const (.anon (.basicIdent .eq))) (.var 0) (.var 1) (.var 2) ]

/-- Learned rule for `trivial` from Section 6 (`main.tex:513-515`):
```prolog
tac(A,"trivial") :-
  goal_node(prod,A,B,C), goal_node(const,A,D,E), goal_above(A,B,D),
  goal_node(const,A,F,E), goal_above(A,B,F), eq_goal_term(A,F,D).
```
Variables: `0 = A, 1 = B, 2 = C, 3 = D, 4 = E, 5 = F`. -/
abbrev trivialRule : TacticRule where
  tactic := "trivial"
  width := 6
  headVar := 0
  body :=
    [ mkGoalNodeAnon (.const (.anon (.retainedCtor .prod))) (.var 0) (.var 1) (.var 2),
      mkGoalNodeAnon (.const (.anon (.category .constant))) (.var 0) (.var 3) (.var 4),
      mkGoalAbove (.var 0) (.var 1) (.var 3),
      mkGoalNodeAnon (.const (.anon (.category .constant))) (.var 0) (.var 5) (.var 4),
      mkGoalAbove (.var 0) (.var 1) (.var 5),
      mkEqGoalTerm (.var 0) (.var 5) (.var 3) ]

/-- Learned rule for `auto` from Section 6 (`main.tex:516-518`):
```prolog
tac(A,"auto") :-
  goal_node(coq_Init_Logic_or,A,B,C), goal_node(const,A,D,E),
  goal_above(A,B,D), hyp_node(const,A,F,G,E), eq_goal_hyp_term(A,D,G).
```
Variables: `0 = A, 1 = B, 2 = C, 3 = D, 4 = E, 5 = F, 6 = G`. -/
abbrev autoRule : TacticRule where
  tactic := "auto"
  width := 7
  headVar := 0
  body :=
    [ mkGoalNodeAnon (.const (.anon (.basicIdent .or))) (.var 0) (.var 1) (.var 2),
      mkGoalNodeAnon (.const (.anon (.category .constant))) (.var 0) (.var 3) (.var 4),
      mkGoalAbove (.var 0) (.var 1) (.var 3),
      mkHypNodeAnon (.const (.anon (.category .constant))) (.var 0) (.var 5) (.var 6) (.var 4),
      mkEqGoalHypTerm (.var 0) (.var 3) (.var 6) ]

/-- Learned rule for `intuition` from Section 6 (`main.tex:519-521`):
```prolog
tac(A,"intuition") :-
  goal_node(coq_Init_Logic_iff,A,B,C), goal_node(const,A,D,E),
  goal_above(A,B,D), goal_node(const,A,F,E), eq_goal_term(A,F,D).
```
Variables: `0 = A, 1 = B, 2 = C, 3 = D, 4 = E, 5 = F`. -/
abbrev intuitionRule : TacticRule where
  tactic := "intuition"
  width := 6
  headVar := 0
  body :=
    [ mkGoalNodeAnon (.const (.anon (.basicIdent .iff))) (.var 0) (.var 1) (.var 2),
      mkGoalNodeAnon (.const (.anon (.category .constant))) (.var 0) (.var 3) (.var 4),
      mkGoalAbove (.var 0) (.var 1) (.var 3),
      mkGoalNodeAnon (.const (.anon (.category .constant))) (.var 0) (.var 5) (.var 4),
      mkEqGoalTerm (.var 0) (.var 5) (.var 3) ]

/-! ### Concrete Proof-State Witnesses for All Five Rules -/

/-- AST for Coq term `S x - S y` (`main.tex:109-111`): constant `-` above two `S` constructors. -/
@[expose]
def subSuccAST : TermAST CoqNode :=
  .node (.ident .constant "Nat.sub")
    [ .node (.ident .constructor "S") [ .node (.ident .variable "x") [] ],
      .node (.ident .constructor "S") [ .node (.ident .variable "y") [] ] ]

/-- Proof state for `S x - S y` (`main.tex:109-111`). -/
@[expose]
def subSuccProofState : ProofState := ⟨1, [], subSuccAST⟩

/-- AST for Coq term `S x - y`: constant `-` above only a single `S` constructor. -/
@[expose]
def subSingleSuccAST : TermAST CoqNode :=
  .node (.ident .constant "Nat.sub")
    [ .node (.ident .constructor "S") [ .node (.ident .variable "x") [] ],
      .node (.ident .variable "y") [] ]

/-- Proof state for `S x - y` (sharp negative witness for `simplRule`). -/
@[expose]
def subSingleSuccProofState : ProofState := ⟨2, [], subSingleSuccAST⟩

/-- Proof state for the false equation `0 = 1` (false-positive witness for
`overlyGeneralReflRule`, `main.tex:383-387`). -/
@[expose]
def zeroEqOneProofState : ProofState :=
  ⟨3, [], .node (.basicIdent .eq)
    [ .node (.ident .constructor "O") [],
      .node (.ident .constructor "S") [ .node (.ident .constructor "O") [] ] ]⟩

/-- Proof state for `A → B = B` (`main.tex:502`). -/
@[expose]
def impEqReflProofState : ProofState :=
  ⟨4, [], .node (.retainedCtor .prod)
    [ .node (.ident .constant "A") [],
      .node (.basicIdent .eq)
        [ .node (.ident .constant "B") [],
          .node (.ident .constant "B") [] ] ]⟩

/-- Proof state for `B = B` without an enclosing `prod` (negative witness for `trivialRule` and
`intuitionRule`). -/
@[expose]
def bareEqProofState : ProofState :=
  ⟨5, [], .node (.basicIdent .eq)
    [ .node (.ident .constant "B") [],
      .node (.ident .constant "B") [] ]⟩

/-- Proof state for `A → B` (no equality, single occurrence of `B`): shows that `trivialRule`
as written in `main.tex:513-515` lacks `dif(F, D)` and therefore matches via `F = D`. -/
@[expose]
def impSingleConstProofState : ProofState :=
  ⟨6, [], .node (.retainedCtor .prod)
    [ .node (.ident .constant "A") [],
      .node (.ident .constant "B") [] ]⟩

/-- Proof state for `H : B ⊢ A ∨ B` (`main.tex:505`). -/
@[expose]
def hypOrProofState : ProofState :=
  ⟨7, [("H", .node (.ident .constant "B") [])],
    .node (.basicIdent .or)
      [ .node (.ident .constant "A") [],
        .node (.ident .constant "B") [] ]⟩

/-- Proof state for `H : C ⊢ A ∨ B` (sharp negative witness for `autoRule`). -/
@[expose]
def hypOrMismatchProofState : ProofState :=
  ⟨8, [("H", .node (.ident .constant "C") [])],
    .node (.basicIdent .or)
      [ .node (.ident .constant "A") [],
        .node (.ident .constant "B") [] ]⟩

/-- Proof state for `A ↔ A` (`main.tex:508`). -/
@[expose]
def iffReflProofState : ProofState :=
  ⟨9, [], .node (.basicIdent .iff)
    [ .node (.ident .constant "A") [],
      .node (.ident .constant "A") [] ]⟩

/-- Helper: every constructor-anonymized node in `subSingleSuccAST` sits at position `[0]`. -/
private theorem subSingleSuccAST_ctor_pos_eq {p : GoalIdx} {c : CoqNode}
    (hnode : subSingleSuccAST.nodeAt p = some c)
    (han : c.anonymize = .category .constructor) : p = [0] := by
  cases p with
  | nil =>
    simp only [subSingleSuccAST, TermAST.nodeAt_nil, Option.some.injEq] at hnode
    subst hnode; cases han
  | cons i rest =>
    cases i with
    | zero =>
      cases rest with
      | nil => rfl
      | cons j rest' =>
        cases j with
        | zero =>
          cases rest' with
          | nil =>
            simp only [subSingleSuccAST, TermAST.nodeAt_cons, List.getElem?_cons_zero,
              Option.bind_some, TermAST.nodeAt_nil, Option.some.injEq] at hnode
            subst hnode; cases han
          | cons _ _ =>
            simp only [subSingleSuccAST, TermAST.nodeAt_cons, List.getElem?_cons_zero,
              Option.bind_some, List.getElem?_nil, Option.bind_none, reduceCtorEq] at hnode
        | succ _ =>
          simp only [subSingleSuccAST, TermAST.nodeAt_cons, List.getElem?_cons_zero,
            List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none,
            reduceCtorEq] at hnode
    | succ i' =>
      cases i' with
      | zero =>
        cases rest with
        | nil =>
          simp only [subSingleSuccAST, TermAST.nodeAt_cons, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.bind_some, TermAST.nodeAt_nil,
            Option.some.injEq] at hnode
          subst hnode; cases han
        | cons _ _ =>
          simp only [subSingleSuccAST, TermAST.nodeAt_cons, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.bind_some, List.getElem?_nil, Option.bind_none,
            reduceCtorEq] at hnode
      | succ _ =>
        simp only [subSingleSuccAST, TermAST.nodeAt_cons, List.getElem?_cons_succ,
          List.getElem?_nil, Option.bind_none, reduceCtorEq] at hnode

/-- Helper: every anonymized node label occurring in `bareEqProofState.goal` is either
`basicIdent .eq` or `category .constant`. -/
private theorem bareEqProofState_anon_cases {p : GoalIdx} {c : CoqNode}
    (hnode : bareEqProofState.goal.nodeAt p = some c) :
    c.anonymize = .basicIdent .eq ∨ c.anonymize = .category .constant := by
  cases p with
  | nil =>
    simp only [bareEqProofState, TermAST.nodeAt_nil, Option.some.injEq] at hnode
    subst hnode; exact Or.inl rfl
  | cons i rest =>
    cases i with
    | zero =>
      cases rest with
      | nil =>
        simp only [bareEqProofState, TermAST.nodeAt_cons, List.getElem?_cons_zero,
          Option.bind_some, TermAST.nodeAt_nil, Option.some.injEq] at hnode
        subst hnode; exact Or.inr rfl
      | cons _ _ =>
        simp only [bareEqProofState, TermAST.nodeAt_cons, List.getElem?_cons_zero,
          Option.bind_some, List.getElem?_nil, Option.bind_none, reduceCtorEq] at hnode
    | succ i' =>
      cases i' with
      | zero =>
        cases rest with
        | nil =>
          simp only [bareEqProofState, TermAST.nodeAt_cons, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.bind_some, TermAST.nodeAt_nil,
            Option.some.injEq] at hnode
          subst hnode; exact Or.inr rfl
        | cons _ _ =>
          simp only [bareEqProofState, TermAST.nodeAt_cons, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.bind_some, List.getElem?_nil, Option.bind_none,
            reduceCtorEq] at hnode
      | succ _ =>
        simp only [bareEqProofState, TermAST.nodeAt_cons, List.getElem?_cons_succ,
          List.getElem?_nil, Option.bind_none, reduceCtorEq] at hnode

/-- Positive witness (`main.tex:97-102, 109-111`): `simplRule` entails `tac(1, "simpl")` on
`S x - S y` in the least Herbrand model. -/
theorem simplRule_matches_subSucc :
    EntailsTactic [subSuccProofState] "simpl" [simplRule] subSuccProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  refine ⟨simplRule, List.mem_cons_self .., rfl, ?_⟩
  let v : Fin 6 → ILPDomain :=
    ![.stateId 1, .goalIdx [], .node (.ident .constant "Nat.sub"),
      .goalIdx [0], .node (.ident .constructor "S"), .goalIdx [1] ]
  refine ⟨v, rfl, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨subSuccProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨subSuccProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨subSuccProofState, List.mem_cons_self .., rfl,
      goalAbove_of_posAbove rfl rfl
        ((posAbove_iff_exists_ne_nil [] [0]).mpr ⟨[0], List.cons_ne_nil 0 [], rfl⟩)⟩
  · exact ⟨subSuccProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · change GoalDif [1] [0]
    rw [goalDif_iff]
    decide
  · exact ⟨subSuccProofState, List.mem_cons_self .., rfl,
      goalAbove_of_posAbove rfl rfl
        ((posAbove_iff_exists_ne_nil [] [1]).mpr ⟨[1], List.cons_ne_nil 1 [], rfl⟩)⟩

/-- Sharp negative witness: `simplRule` does NOT match `S x - y` (only one `S` constructor
exists, so `dif(F, D)` cannot be satisfied). -/
theorem simplRule_not_matches_subSingleSucc :
    ¬ EntailsTactic [subSingleSuccProofState] "simpl" [simplRule] subSingleSuccProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  rintro ⟨r, hr, _, v, hv, hsat⟩
  simp only [List.mem_singleton] at hr
  subst hr
  have hD : (mkGoalNodeAnon (.const (.anon (.category .constructor)))
      (.var 0) (.var 3) (.var 4)).Holds [subSingleSuccProofState] v :=
    hsat _ (by simp only [List.mem_cons, true_or, or_true])
  have hF : (mkGoalNodeAnon (.const (.anon (.category .constructor)))
      (.var 0) (.var 5) (.var 4)).Holds [subSingleSuccProofState] v :=
    hsat _ (by simp only [List.mem_cons, true_or, or_true])
  have hdif : (mkGoalDif (.var 5) (.var 3)).Holds [subSingleSuccProofState] v :=
    hsat _ (by simp only [List.mem_cons, true_or, or_true])
  simp only [BGAtom.Holds, mkGoalNodeAnon, mkGoalDif, ilpRelInterp, BGTerm.eval,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv] at hD hF hdif
  cases h3 : v 3 <;> rw [h3] at hD hdif
  · exact hD
  · exact hD
  · exact hD
  · exact hD
  · cases h4 : v 4 <;> rw [h4] at hD hF
    · exact hD
    · cases h5 : v 5 <;> rw [h5] at hF hdif
      · exact hF
      · exact hF
      · exact hF
      · exact hF
      · rcases hD with ⟨ps₁, hps₁, _, hgn₁⟩
        rcases hF with ⟨ps₂, hps₂, _, hgn₂⟩
        simp only [List.mem_singleton] at hps₁ hps₂
        subst hps₁; subst hps₂
        have hpD := subSingleSuccAST_ctor_pos_eq hgn₁.nodeAt hgn₁.anonymize_eq
        have hpF := subSingleSuccAST_ctor_pos_eq hgn₂.nodeAt hgn₂.anonymize_eq
        exact (goalDif_iff _ _).mp hdif (hpF.trans hpD.symm)
      · exact hF
    · exact hD
    · exact hD
    · exact hD
    · exact hD
  · exact hD

/-- False-positive witness (`main.tex:383-387`): `overlyGeneralReflRule` fires even on the
false equation `0 = 1`. -/
theorem overlyGeneralReflRule_matches_zeroEqOne :
    EntailsTactic [zeroEqOneProofState] "reflexivity" [overlyGeneralReflRule]
      zeroEqOneProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  refine ⟨overlyGeneralReflRule, List.mem_cons_self .., rfl, ?_⟩
  let v : Fin 3 → ILPDomain := ![.stateId 3, .goalIdx [], .node (.basicIdent .eq)]
  refine ⟨v, rfl, ?_⟩
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  exact ⟨zeroEqOneProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩

/-- Positive witness (`main.tex:502, 513-515`): `trivialRule` matches `A → B = B` with distinct
positions `D = [1, 0]` and `F = [1, 1]`. -/
theorem trivialRule_matches_impEqRefl :
    EntailsTactic [impEqReflProofState] "trivial" [trivialRule] impEqReflProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  refine ⟨trivialRule, List.mem_cons_self .., rfl, ?_⟩
  let v : Fin 6 → ILPDomain :=
    ![.stateId 4, .goalIdx [], .node (.retainedCtor .prod),
      .goalIdx [1, 0], .node (.ident .constant "B"), .goalIdx [1, 1] ]
  refine ⟨v, rfl, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨impEqReflProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨impEqReflProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨impEqReflProofState, List.mem_cons_self .., rfl,
      goalAbove_of_posAbove rfl rfl
        ((posAbove_iff_exists_ne_nil [] [1, 0]).mpr ⟨[1, 0], List.cons_ne_nil 1 [0], rfl⟩)⟩
  · exact ⟨impEqReflProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨impEqReflProofState, List.mem_cons_self .., rfl,
      goalAbove_of_posAbove rfl rfl
        ((posAbove_iff_exists_ne_nil [] [1, 1]).mpr ⟨[1, 1], List.cons_ne_nil 1 [1], rfl⟩)⟩
  · exact ⟨impEqReflProofState, List.mem_cons_self .., rfl,
      eqGoalTerm_of_subtreeAt (t := .node (.ident .constant "B") []) rfl rfl⟩

/-- Sharp negative witness: `trivialRule` does NOT match `B = B` because no `prod` node occurs
in the goal. -/
theorem trivialRule_not_matches_bareEq :
    ¬ EntailsTactic [bareEqProofState] "trivial" [trivialRule] bareEqProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  rintro ⟨r, hr, _, v, hv, hsat⟩
  simp only [List.mem_singleton] at hr
  subst hr
  have hB : (mkGoalNodeAnon (.const (.anon (.retainedCtor .prod)))
      (.var 0) (.var 1) (.var 2)).Holds [bareEqProofState] v :=
    hsat _ (by simp only [List.mem_cons, true_or])
  simp only [BGAtom.Holds, mkGoalNodeAnon, ilpRelInterp, BGTerm.eval,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv] at hB
  cases h1 : v 1 <;> rw [h1] at hB
  · exact hB
  · exact hB
  · exact hB
  · exact hB
  · cases h2 : v 2 <;> rw [h2] at hB
    · exact hB
    · rcases hB with ⟨ps, hps, _, hgn⟩
      simp only [List.mem_singleton] at hps
      subst hps
      have han := hgn.anonymize_eq
      rcases bareEqProofState_anon_cases hgn.nodeAt with h | h <;> (rw [h] at han; cases han)
    · exact hB
    · exact hB
    · exact hB
    · exact hB
  · exact hB

/-- Formalization-note witness: because the Prolog clause for `trivial` in `main.tex:513-515`
omits `dif(F, D)`, it also matches `A → B` (which has no equality) by unifying `F = D = [1]`. -/
theorem trivialRule_matches_impSingleConst :
    EntailsTactic [impSingleConstProofState] "trivial" [trivialRule] impSingleConstProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  refine ⟨trivialRule, List.mem_cons_self .., rfl, ?_⟩
  let v : Fin 6 → ILPDomain :=
    ![.stateId 6, .goalIdx [], .node (.retainedCtor .prod),
      .goalIdx [1], .node (.ident .constant "B"), .goalIdx [1] ]
  refine ⟨v, rfl, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨impSingleConstProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨impSingleConstProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨impSingleConstProofState, List.mem_cons_self .., rfl,
      goalAbove_of_posAbove rfl rfl
        ((posAbove_iff_exists_ne_nil [] [1]).mpr ⟨[1], List.cons_ne_nil 1 [], rfl⟩)⟩
  · exact ⟨impSingleConstProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨impSingleConstProofState, List.mem_cons_self .., rfl,
      goalAbove_of_posAbove rfl rfl
        ((posAbove_iff_exists_ne_nil [] [1]).mpr ⟨[1], List.cons_ne_nil 1 [], rfl⟩)⟩
  · exact ⟨impSingleConstProofState, List.mem_cons_self .., rfl,
      eqGoalTerm_of_subtreeAt (t := .node (.ident .constant "B") []) rfl rfl⟩

/-- Positive witness (`main.tex:505, 516-518`): `autoRule` matches `H : B ⊢ A ∨ B`. -/
theorem autoRule_matches_hypOr :
    EntailsTactic [hypOrProofState] "auto" [autoRule] hypOrProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  refine ⟨autoRule, List.mem_cons_self .., rfl, ?_⟩
  let v : Fin 7 → ILPDomain :=
    ![.stateId 7, .goalIdx [], .node (.basicIdent .or),
      .goalIdx [1], .node (.ident .constant "B"), .hypName "H", .hypIdx ⟨"H", []⟩]
  refine ⟨v, rfl, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hypOrProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨hypOrProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨hypOrProofState, List.mem_cons_self .., rfl,
      goalAbove_of_posAbove rfl rfl
        ((posAbove_iff_exists_ne_nil [] [1]).mpr ⟨[1], List.cons_ne_nil 1 [], rfl⟩)⟩
  · exact ⟨hypOrProofState, List.mem_cons_self .., rfl, hypNodeAnon_of_eq rfl rfl rfl⟩
  · exact ⟨hypOrProofState, List.mem_cons_self .., rfl,
      eqGoalHypTerm_of_subtreeAt (t := .node (.ident .constant "B") []) rfl rfl⟩

/-- Sharp negative witness: `autoRule` does NOT match `H : C ⊢ A ∨ B`. -/
theorem autoRule_not_matches_hypOrMismatch :
    ¬ EntailsTactic [hypOrMismatchProofState] "auto" [autoRule] hypOrMismatchProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  rintro ⟨r, hr, _, v, hv, hsat⟩
  simp only [List.mem_singleton] at hr
  subst hr
  have heq : (mkEqGoalHypTerm (.var 0) (.var 3) (.var 6)).Holds [hypOrMismatchProofState] v :=
    hsat _ (by simp only [List.mem_cons, true_or, or_true])
  simp only [BGAtom.Holds, mkEqGoalHypTerm, ilpRelInterp, BGTerm.eval,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv] at heq
  cases h3 : v 3 <;> rw [h3] at heq
  · exact heq
  · exact heq
  · exact heq
  · exact heq
  · cases h6 : v 6 <;> rw [h6] at heq
    · exact heq
    · exact heq
    · exact heq
    · exact heq
    · exact heq
    · rename_i gIdx hIdx
      rcases heq with ⟨ps, hps, _, heqgh⟩
      simp only [List.mem_singleton] at hps
      subst hps
      rcases heqgh.exists_subtree with ⟨t, hgoal, hhyp⟩
      rcases hIdx with ⟨hName, hPath⟩
      have hH : hName = "H" ∧ hPath = [] ∧ t = .node (.ident .constant "C") [] := by
        rw [ProofState.hypSubtreeAt_eq_lookup] at hhyp
        simp only [hypOrMismatchProofState, List.lookup] at hhyp
        split at hhyp
        · rename_i hbeq
          have hname : hName = "H" := beq_iff_eq.mp hbeq
          cases hPath with
          | nil =>
            simp only [Option.bind_some, TermAST.subtreeAt_nil, Option.some.injEq] at hhyp
            exact ⟨hname, rfl, hhyp.symm⟩
          | cons _ _ =>
            simp only [Option.bind_some, TermAST.subtreeAt_cons, List.getElem?_nil,
              Option.bind_none, reduceCtorEq] at hhyp
        · simp only [Option.bind_none, reduceCtorEq] at hhyp
      rcases hH with ⟨_, _, rfl⟩
      cases gIdx with
      | nil =>
        simp only [hypOrMismatchProofState, TermAST.subtreeAt_nil, Option.some.injEq] at hgoal
        cases hgoal
      | cons i rest =>
        cases i with
        | zero =>
          cases rest with
          | nil =>
            simp only [hypOrMismatchProofState, TermAST.subtreeAt_cons, List.getElem?_cons_zero,
              Option.bind_some, TermAST.subtreeAt_nil, Option.some.injEq] at hgoal
            injection hgoal with hlab _
            injection hlab with _ hstr
            exact absurd hstr (by decide)
          | cons _ _ =>
            simp only [hypOrMismatchProofState, TermAST.subtreeAt_cons, List.getElem?_cons_zero,
              Option.bind_some, List.getElem?_nil, Option.bind_none, reduceCtorEq] at hgoal
        | succ i' =>
          cases i' with
          | zero =>
            cases rest with
            | nil =>
              simp only [hypOrMismatchProofState, TermAST.subtreeAt_cons, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.bind_some, TermAST.subtreeAt_nil,
                Option.some.injEq] at hgoal
              injection hgoal with hlab _
              injection hlab with _ hstr
              exact absurd hstr (by decide)
            | cons _ _ =>
              simp only [hypOrMismatchProofState, TermAST.subtreeAt_cons, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.bind_some, List.getElem?_nil, Option.bind_none,
                reduceCtorEq] at hgoal
          | succ _ =>
            simp only [hypOrMismatchProofState, TermAST.subtreeAt_cons, List.getElem?_cons_succ,
              List.getElem?_nil, Option.bind_none, reduceCtorEq] at hgoal
  · exact heq

/-- Positive witness (`main.tex:508, 519-521`): `intuitionRule` matches `A ↔ A` with distinct
positions `D = [0]` and `F = [1]`. -/
theorem intuitionRule_matches_iffRefl :
    EntailsTactic [iffReflProofState] "intuition" [intuitionRule] iffReflProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  refine ⟨intuitionRule, List.mem_cons_self .., rfl, ?_⟩
  let v : Fin 6 → ILPDomain :=
    ![.stateId 9, .goalIdx [], .node (.basicIdent .iff),
      .goalIdx [0], .node (.ident .constant "A"), .goalIdx [1] ]
  refine ⟨v, rfl, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨iffReflProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨iffReflProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨iffReflProofState, List.mem_cons_self .., rfl,
      goalAbove_of_posAbove rfl rfl
        ((posAbove_iff_exists_ne_nil [] [0]).mpr ⟨[0], List.cons_ne_nil 0 [], rfl⟩)⟩
  · exact ⟨iffReflProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩
  · exact ⟨iffReflProofState, List.mem_cons_self .., rfl,
      eqGoalTerm_of_subtreeAt (t := .node (.ident .constant "A") []) rfl rfl⟩

/-- Sharp negative witness: `intuitionRule` does NOT match `B = B` because no `iff` node occurs
in the goal. -/
theorem intuitionRule_not_matches_bareEq :
    ¬ EntailsTactic [bareEqProofState] "intuition" [intuitionRule] bareEqProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  rintro ⟨r, hr, _, v, hv, hsat⟩
  simp only [List.mem_singleton] at hr
  subst hr
  have hB : (mkGoalNodeAnon (.const (.anon (.basicIdent .iff)))
      (.var 0) (.var 1) (.var 2)).Holds [bareEqProofState] v :=
    hsat _ (by simp only [List.mem_cons, true_or])
  simp only [BGAtom.Holds, mkGoalNodeAnon, ilpRelInterp, BGTerm.eval,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv] at hB
  cases h1 : v 1 <;> rw [h1] at hB
  · exact hB
  · exact hB
  · exact hB
  · exact hB
  · cases h2 : v 2 <;> rw [h2] at hB
    · exact hB
    · rcases hB with ⟨ps, hps, _, hgn⟩
      simp only [List.mem_singleton] at hps
      subst hps
      have han := hgn.anonymize_eq
      rcases bareEqProofState_anon_cases hgn.nodeAt with h | h <;> (rw [h] at han; cases han)
    · exact hB
    · exact hB
    · exact hB
    · exact hB
  · exact hB

/-- `zeroEqOneProofState` and `impEqReflProofState` have distinct proof-state identifiers. -/
theorem zeroEqOneProofState_ne_impEqReflProofState :
    zeroEqOneProofState ≠ impEqReflProofState := by
  intro h
  have hid := congrArg ProofState.id h
  simp only [zeroEqOneProofState, impEqReflProofState] at hid
  omega

/-- The overly general `reflexivity` rule (`main.tex:383-385`) also fires on `A → B = B`
(`impEqReflProofState`), because `eq` occurs at position `[1]`. -/
theorem overlyGeneralReflRule_matches_impEqRefl :
    EntailsTactic [impEqReflProofState] "reflexivity" [overlyGeneralReflRule]
      impEqReflProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  refine ⟨overlyGeneralReflRule, List.mem_cons_self .., rfl, ?_⟩
  let v : Fin 3 → ILPDomain := ![.stateId 4, .goalIdx [1], .node (.basicIdent .eq)]
  refine ⟨v, rfl, ?_⟩
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  exact ⟨impEqReflProofState, List.mem_cons_self .., rfl, goalNodeAnon_of_eq rfl rfl⟩

/-- `trivialRule` does NOT match `0 = 1` (`zeroEqOneProofState`), because no `prod` node occurs
in `0 = 1`. -/
theorem trivialRule_not_matches_zeroEqOne :
    ¬ EntailsTactic [zeroEqOneProofState] "trivial" [trivialRule] zeroEqOneProofState := by
  rw [entailsTactic_iff_ruleSetMatches]
  rintro ⟨r, hr, _, v, hv, hsat⟩
  simp only [List.mem_singleton] at hr
  subst hr
  have hB : (mkGoalNodeAnon (.const (.anon (.retainedCtor .prod)))
      (.var 0) (.var 1) (.var 2)).Holds [zeroEqOneProofState] v :=
    hsat _ (by simp only [List.mem_cons, true_or])
  simp only [BGAtom.Holds, mkGoalNodeAnon, ilpRelInterp, BGTerm.eval,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv] at hB
  cases h1 : v 1 <;> rw [h1] at hB
  · exact hB
  · exact hB
  · exact hB
  · exact hB
  · cases h2 : v 2 <;> rw [h2] at hB
    · exact hB
    · rename_i p c
      rcases hB with ⟨ps, hps, _, hgn⟩
      simp only [List.mem_singleton] at hps
      subst hps
      have hnode := hgn.nodeAt
      have han := hgn.anonymize_eq
      cases p with
      | nil =>
        simp only [zeroEqOneProofState, TermAST.nodeAt_nil, Option.some.injEq] at hnode
        subst hnode; cases han
      | cons i rest =>
        cases i with
        | zero =>
          cases rest with
          | nil =>
            simp only [zeroEqOneProofState, TermAST.nodeAt_cons, List.getElem?_cons_zero,
              Option.bind_some, TermAST.nodeAt_nil, Option.some.injEq] at hnode
            subst hnode; cases han
          | cons _ _ =>
            simp only [zeroEqOneProofState, TermAST.nodeAt_cons, List.getElem?_cons_zero,
              Option.bind_some, List.getElem?_nil, Option.bind_none, reduceCtorEq] at hnode
        | succ i' =>
          cases i' with
          | zero =>
            cases rest with
            | nil =>
              simp only [zeroEqOneProofState, TermAST.nodeAt_cons, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.bind_some, TermAST.nodeAt_nil,
                Option.some.injEq] at hnode
              subst hnode; cases han
            | cons j rest' =>
              cases j with
              | zero =>
                cases rest' with
                | nil =>
                  simp only [zeroEqOneProofState, TermAST.nodeAt_cons, List.getElem?_cons_succ,
                    List.getElem?_cons_zero, Option.bind_some, TermAST.nodeAt_nil,
                    Option.some.injEq] at hnode
                  subst hnode; cases han
                | cons _ _ =>
                  simp only [zeroEqOneProofState, TermAST.nodeAt_cons, List.getElem?_cons_succ,
                    List.getElem?_cons_zero, Option.bind_some, List.getElem?_nil,
                    Option.bind_none, reduceCtorEq] at hnode
              | succ _ =>
                simp only [zeroEqOneProofState, TermAST.nodeAt_cons, List.getElem?_cons_succ,
                  List.getElem?_cons_zero, Option.bind_some, List.getElem?_nil,
                  Option.bind_none, reduceCtorEq] at hnode
          | succ _ =>
            simp only [zeroEqOneProofState, TermAST.nodeAt_cons, List.getElem?_cons_succ,
              List.getElem?_nil, Option.bind_none, reduceCtorEq] at hnode
    · exact hB
    · exact hB
    · exact hB
    · exact hB
  · exact hB

/-- Full Plotkin $\theta$-subsumption witness: a rule with a variable node-category argument
`goal_node(X, A, B, C)` $\theta$-subsumes `overlyGeneralReflRule` via a variable-to-constant
substitution mapping `X ↦ coq_Init_Logic_eq`. -/
theorem thetaSubsumes_var_to_const_witness :
    let varReflRule : TacticRule :=
      { tactic := "reflexivity"
        width := 4
        headVar := 0
        body := [mkGoalNodeAnon (.var 1) (.var 0) (.var 2) (.var 3)] }
    ThetaSubsumes varReflRule overlyGeneralReflRule ∧
      Subsumes varReflRule overlyGeneralReflRule := by
  intro varReflRule
  have hθ : ThetaSubsumes varReflRule overlyGeneralReflRule := by
    refine ⟨rfl, ![.var 0, .const (.anon (.basicIdent .eq)), .var 1, .var 2], rfl, ?_⟩
    intro a ha
    simp only [varReflRule, List.mem_singleton] at ha
    subst ha
    refine List.mem_singleton.mpr ?_
    simp only [BGAtom.subst, mkGoalNodeAnon, overlyGeneralReflRule]
    congr 1
    funext i
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  exact ⟨hθ, thetaSubsumes_implies_subsumes hθ⟩

end Papers.arxiv_2411_01188
