module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tajana Ban Kirigin, Jesse Comer, Max
   Kanovich, Andre Scedrov, Carolyn Talcott, "Technical Report: Time-Bounded Resilience",
   arXiv:2401.05585, https://arxiv.org/abs/2401.05585. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Nodup
public import Papers.arxiv_2401_05585.Terms

/-!
# Timed MSR Formulas, Rules, Specifications, and Planning Scenarios

Atomic formulas and facts, timestamped formulas and facts, linear time constraints,
instantaneous and tick rewrite rules, critical/goal configuration specifications, and planning
scenarios from Section 2 of *Technical Report: Time-Bounded Resilience* (`arXiv:2401.05585`).

## Main definitions

* `Papers.arxiv_2401_05585.AtomicFormula`, `Papers.arxiv_2401_05585.AtomicFact`,
  `Papers.arxiv_2401_05585.TimestampedFormula`, `Papers.arxiv_2401_05585.TimestampedFact`,
  `Papers.arxiv_2401_05585.TimeConstraint`.
* `Papers.arxiv_2401_05585.InstantaneousRule`, `Papers.arxiv_2401_05585.Rule`: timed MSR
  rules (`eq:tick`, `eq:instantaneous`), balancedness (`def:balanced`), progressing rules
  (`def:progressing`), system rules, and update rules (`SUR` / `GUR`).
* `Papers.arxiv_2401_05585.ConfigSpec`, `Papers.arxiv_2401_05585.PlanningScenario`: critical
  and goal configuration specifications (`def:critical-goal-config`), progressing planning scenarios
  (`def:progressing scenario`), and $\eta$-simplicity (`def:bounded-PTS`).
-/

public section

namespace Papers.arxiv_2401_05585

/-! ### Atomic Formulas, Facts, Timestamps, and Time Constraints -/

/-- An atomic formula $R(t_1, \dots, t_k)$ (Section 2.1). -/
@[ext]
structure AtomicFormula where
  /-- Predicate symbol identifier. -/
  pred : ℕ
  /-- Argument terms. -/
  args : List Term
  deriving DecidableEq, Repr

/-- An atomic fact $R(a_1, \dots, a_k)$ (Section 2.1). -/
@[ext]
structure AtomicFact where
  /-- Predicate symbol identifier. -/
  pred : ℕ
  /-- Ground argument terms. -/
  args : List GroundTerm
  deriving DecidableEq, Repr

/-- A timestamped atomic formula $F@(T + D)$ (Section 2.1). -/
@[ext]
structure TimestampedFormula where
  /-- Underlying atomic formula $F$. -/
  atom : AtomicFormula
  /-- Time variable $T \in \mathcal{V}_{\mathrm{Time}}$. -/
  timeVar : ℕ
  /-- Nonnegative constant offset $D \in \mathbb{N}$. -/
  offset : ℕ
  deriving DecidableEq, Repr

/-- A timestamped atomic fact $F@t$ (Section 2.1). -/
@[ext]
structure TimestampedFact where
  /-- Underlying atomic fact $F$. -/
  atom : AtomicFact
  /-- Natural-number timestamp $t \in \mathbb{N}$. -/
  timestamp : ℕ
  deriving DecidableEq, Repr

/-- A ground substitution $\sigma : \mathcal{V}_{\mathrm{FO}} \cup \mathcal{V}_{\mathrm{Time}}
\to \mathcal{G}_{\mathrm{Terms}} \cup \mathbb{N}$ (Section 2.1). -/
structure GroundSubst where
  /-- Assignment of first-order variables to ground terms. -/
  fo : FoVar → GroundTerm
  /-- Assignment of time variables to natural numbers. -/
  time : ℕ → ℕ

namespace AtomicFormula

/-- First-order variables occurring in an atomic formula. -/
@[expose] def foVars (F : AtomicFormula) : List FoVar :=
  F.args.flatMap Term.foVars

/-- Apply a first-order ground substitution to an atomic formula. -/
@[expose] def subst (σ : FoVar → GroundTerm) (F : AtomicFormula) : AtomicFact :=
  ⟨F.pred, F.args.map (Term.subst σ)⟩

/-- Boolean well-typedness check for an atomic formula under planning alphabet `Σ`. -/
@[expose] def isWellTypedBool (sig : PlanningAlphabet) (F : AtomicFormula) : Bool :=
  match sig.findPred F.pred with
  | none => false
  | some d =>
    d.argTypes.length == F.args.length &&
    (F.args.zip d.argTypes).all fun p => p.1.inferType sig == some p.2

/-- Propositional well-typedness of an atomic formula under `Σ`. -/
@[expose] def WellTyped (sig : PlanningAlphabet) (F : AtomicFormula) : Prop :=
  F.isWellTypedBool sig = true

instance (sig : PlanningAlphabet) (F : AtomicFormula) : Decidable (F.WellTyped sig) :=
  inferInstanceAs (Decidable (F.isWellTypedBool sig = true))

end AtomicFormula

namespace AtomicFact

/-- Size of an atomic fact: number of symbols occurring in it, counting repetitions
(Section 2.3). -/
@[expose] def size (F : AtomicFact) : ℕ :=
  1 + (F.args.map GroundTerm.size).sum

/-- All subterms occurring in an atomic fact. -/
@[expose] def subterms (F : AtomicFact) : List GroundTerm :=
  F.args.flatMap GroundTerm.subterms

/-- All ground constants occurring in an atomic fact. -/
@[expose] def gconsts (F : AtomicFact) : List GConst :=
  F.args.flatMap GroundTerm.gconsts

/-- Rename all ground constants in an atomic fact. -/
@[expose] def mapGConst (π : GConst → GConst) (F : AtomicFact) : AtomicFact :=
  ⟨F.pred, F.args.map (GroundTerm.mapGConst π)⟩

/-- Boolean well-typedness check for an atomic fact under planning alphabet `Σ`. -/
@[expose] def isWellTypedBool (sig : PlanningAlphabet) (F : AtomicFact) : Bool :=
  match sig.findPred F.pred with
  | none => false
  | some d =>
    d.argTypes.length == F.args.length &&
    (F.args.zip d.argTypes).all fun p => p.1.inferType sig == some p.2

/-- Propositional well-typedness of an atomic fact under `Σ`. -/
@[expose] def WellTyped (sig : PlanningAlphabet) (F : AtomicFact) : Prop :=
  F.isWellTypedBool sig = true

instance (sig : PlanningAlphabet) (F : AtomicFact) : Decidable (F.WellTyped sig) :=
  inferInstanceAs (Decidable (F.isWellTypedBool sig = true))

/-- Renaming ground constants preserves atomic fact size. -/
@[simp] theorem size_mapGConst (π : GConst → GConst) (F : AtomicFact) :
    (F.mapGConst π).size = F.size := by
  simp [size, mapGConst, List.map_map, Function.comp_def]

/-- Renaming ground constants preserves atomic fact identity. -/
@[simp] theorem mapGConst_id (F : AtomicFact) : F.mapGConst id = F := by
  cases F
  simp only [mapGConst, mk.injEq, true_and]
  exact List.map_id'' GroundTerm.mapGConst_id _

/-- Renaming ground constants composes functorially on atomic facts. -/
theorem mapGConst_comp (π₁ π₂ : GConst → GConst) (F : AtomicFact) :
    (F.mapGConst π₂).mapGConst π₁ = F.mapGConst (π₁ ∘ π₂) := by
  cases F
  simp [mapGConst, List.map_map, Function.comp_def, GroundTerm.mapGConst_comp]

/-- Renaming ground constants commutes with `AtomicFormula.subst`. -/
theorem mapGConst_subst (π : GConst → GConst) (σ : FoVar → GroundTerm) (F : AtomicFormula) :
    (F.subst σ).mapGConst π = F.subst (fun v => (σ v).mapGConst π) := by
  simp [AtomicFormula.subst, mapGConst, List.map_map, Function.comp_def,
    GroundTerm.mapGConst_subst]

/-- Type-preserving renaming of ground constants preserves well-typedness of atomic facts. -/
theorem isWellTypedBool_mapGConst (sig : PlanningAlphabet) {π : GConst → GConst}
    (hπ : ∀ g, (π g).baseType = g.baseType) (F : AtomicFact) :
    (F.mapGConst π).isWellTypedBool sig = F.isWellTypedBool sig := by
  unfold isWellTypedBool mapGConst
  cases sig.findPred F.pred with
  | none => rfl
  | some d =>
    simp only [List.length_map, List.zip_map_left, List.all_map, Function.comp_def,
      Prod.map_fst, Prod.map_snd, GroundTerm.inferType_mapGConst sig hπ, id_eq]

end AtomicFact

namespace TimestampedFormula

/-- Apply a ground substitution to a timestamped atomic formula $F@(T + D)$. -/
@[expose] def subst (σ : GroundSubst) (F : TimestampedFormula) : TimestampedFact :=
  ⟨F.atom.subst σ.fo, σ.time F.timeVar + F.offset⟩

/-- Well-typedness of a timestamped atomic formula under `Σ`. -/
@[expose] def WellTyped (sig : PlanningAlphabet) (F : TimestampedFormula) : Prop :=
  F.atom.WellTyped sig

instance (sig : PlanningAlphabet) (F : TimestampedFormula) : Decidable (F.WellTyped sig) :=
  inferInstanceAs (Decidable (F.atom.WellTyped sig))

/-- Substitution on a timestamped formula depends only on its variables. -/
theorem subst_congr {σ₁ σ₂ : GroundSubst} {F : TimestampedFormula}
    (hfo : ∀ v ∈ F.atom.foVars, σ₁.fo v = σ₂.fo v)
    (ht : σ₁.time F.timeVar = σ₂.time F.timeVar) :
    F.subst σ₁ = F.subst σ₂ := by
  simp only [subst, AtomicFormula.subst, ht, TimestampedFact.mk.injEq, AtomicFact.mk.injEq,
    true_and, and_true]
  refine List.map_congr_left fun t ht_mem => Term.subst_congr t fun v hv => hfo v ?_
  exact List.mem_flatMap.mpr ⟨t, ht_mem, hv⟩

end TimestampedFormula

namespace TimestampedFact

/-- Size of a timestamped fact $F@t$ (Section 2.3). -/
@[expose] def size (F : TimestampedFact) : ℕ := F.atom.size

/-- All subterms occurring in a timestamped fact. -/
@[expose] def subterms (F : TimestampedFact) : List GroundTerm := F.atom.subterms

/-- All ground constants occurring in a timestamped fact. -/
@[expose] def gconsts (F : TimestampedFact) : List GConst := F.atom.gconsts

/-- Rename all ground constants in a timestamped fact, preserving its timestamp. -/
@[expose] def mapGConst (π : GConst → GConst) (F : TimestampedFact) : TimestampedFact :=
  ⟨F.atom.mapGConst π, F.timestamp⟩

/-- Well-typedness of a timestamped fact under `Σ`. -/
@[expose] def WellTyped (sig : PlanningAlphabet) (F : TimestampedFact) : Prop :=
  F.atom.WellTyped sig

instance (sig : PlanningAlphabet) (F : TimestampedFact) : Decidable (F.WellTyped sig) :=
  inferInstanceAs (Decidable (F.atom.WellTyped sig))

/-- A fact is a goal fact iff its predicate lies in $\Sigma_G$
(Definition `def:planning-config`). -/
@[expose] def IsGoalFact (sig : PlanningAlphabet) (F : TimestampedFact) : Prop :=
  sig.predKind F.atom.pred = some .goal

/-- A fact is a critical fact iff its predicate lies in $\Sigma_C$
(Definition `def:planning-config`). -/
@[expose] def IsCriticalFact (sig : PlanningAlphabet) (F : TimestampedFact) : Prop :=
  sig.predKind F.atom.pred = some .critical

/-- A fact is a system fact iff its predicate lies in $\Sigma_S$
(Definition `def:planning-config`). -/
@[expose] def IsSystemFact (sig : PlanningAlphabet) (F : TimestampedFact) : Prop :=
  sig.predKind F.atom.pred = some .system

/-- A fact is a planning fact iff its predicate lies in $\Sigma_C \cup \Sigma_G$
(Definition `def:planning-config`). -/
@[expose] def IsPlanningFact (sig : PlanningAlphabet) (F : TimestampedFact) : Prop :=
  F.IsCriticalFact sig ∨ F.IsGoalFact sig

/-- Renaming ground constants preserves fact size. -/
@[simp] theorem size_mapGConst (π : GConst → GConst) (F : TimestampedFact) :
    (F.mapGConst π).size = F.size :=
  AtomicFact.size_mapGConst π F.atom

/-- Renaming ground constants preserves identity. -/
@[simp] theorem mapGConst_id (F : TimestampedFact) : F.mapGConst id = F := by
  cases F; simp [mapGConst]

/-- Renaming ground constants composes functorially. -/
theorem mapGConst_comp (π₁ π₂ : GConst → GConst) (F : TimestampedFact) :
    (F.mapGConst π₂).mapGConst π₁ = F.mapGConst (π₁ ∘ π₂) := by
  cases F; simp [mapGConst, AtomicFact.mapGConst_comp]

/-- Renaming ground constants commutes with `TimestampedFormula.subst`. -/
theorem mapGConst_subst (π : GConst → GConst) (σ : GroundSubst) (F : TimestampedFormula) :
    (F.subst σ).mapGConst π = F.subst ⟨fun v => (σ.fo v).mapGConst π, σ.time⟩ := by
  simp [TimestampedFormula.subst, mapGConst, AtomicFact.mapGConst_subst]

/-- Renaming ground constants fixes a fact when it fixes all ground constants in it. -/
theorem mapGConst_eq_self {π : GConst → GConst} {F : TimestampedFact}
    (h : ∀ g ∈ F.gconsts, π g = g) : F.mapGConst π = F := by
  cases F with
  | mk atom ts =>
    cases atom with
    | mk pred args =>
      simp only [mapGConst, AtomicFact.mapGConst, TimestampedFact.mk.injEq, AtomicFact.mk.injEq,
        true_and, and_true]
      conv_rhs => rw [← List.map_id args]
      refine List.map_congr_left fun a ha => GroundTerm.mapGConst_eq_self fun g hg => ?_
      exact h g (List.mem_flatMap.mpr ⟨a, ha, hg⟩)

end TimestampedFact

/-- The four kinds of linear time constraints $T_1 > T_2 \pm N$ and $T_1 = T_2 \pm N$
(Section 2.1). Evaluated in integer arithmetic so that $T_1 > T_2 - 1$ encodes $T_1 \ge T_2$
without natural-number truncation. -/
inductive ConstraintKind where
  /-- $T_1 > T_2 + N$. -/
  | gtAdd
  /-- $T_1 > T_2 - N$, i.e. $T_1 + N > T_2$. -/
  | gtSub
  /-- $T_1 = T_2 + N$. -/
  | eqAdd
  /-- $T_1 = T_2 - N$, i.e. $T_1 + N = T_2$. -/
  | eqSub
  deriving DecidableEq, Repr

/-- A time constraint of the form $T_1 > T_2 \pm N$ or $T_1 = T_2 \pm N$ (Section 2.1). -/
@[ext]
structure TimeConstraint where
  /-- Left time variable $T_1$. -/
  lhs : ℕ
  /-- Right time variable $T_2$. -/
  rhs : ℕ
  /-- Natural-number offset $N \in \mathbb{N}$. -/
  offset : ℕ
  /-- Comparison operator and sign. -/
  kind : ConstraintKind
  deriving DecidableEq, Repr

namespace TimeConstraint

/-- Evaluate a time constraint under a time assignment $\sigma : \mathcal{V}_{\mathrm{Time}}
\to \mathbb{N}$ in exact integer semantics (avoiding truncated subtraction on $\mathbb{N}$). -/
@[expose] def eval (σ : ℕ → ℕ) (c : TimeConstraint) : Bool :=
  match c.kind with
  | .gtAdd => decide (σ c.rhs + c.offset < σ c.lhs)
  | .gtSub => decide (σ c.rhs < σ c.lhs + c.offset)
  | .eqAdd => σ c.lhs == σ c.rhs + c.offset
  | .eqSub => σ c.lhs + c.offset == σ c.rhs

/-- The canonical non-strict inequality constraint $T_1 \ge T_2$, encoded as $T_1 > T_2 - 1$
(Definition `def:progressing`). -/
@[expose] def geConstraint (t₁ t₂ : ℕ) : TimeConstraint :=
  ⟨t₁, t₂, 1, .gtSub⟩

/-- The canonical equality constraint $T_1 = T_2$, encoded as $T_1 = T_2 + 0$. -/
@[expose] def eqConstraint (t₁ t₂ : ℕ) : TimeConstraint :=
  ⟨t₁, t₂, 0, .eqAdd⟩

/-- `geConstraint t₁ t₂` holds under `σ` iff `σ t₂ ≤ σ t₁`. -/
@[simp] theorem eval_geConstraint (σ : ℕ → ℕ) (t₁ t₂ : ℕ) :
    (geConstraint t₁ t₂).eval σ = true ↔ σ t₂ ≤ σ t₁ := by
  unfold geConstraint eval
  simp only [decide_eq_true_eq]
  exact Nat.lt_succ_iff

/-- `eqConstraint t₁ t₂` holds under `σ` iff `σ t₁ = σ t₂`. -/
@[simp] theorem eval_eqConstraint (σ : ℕ → ℕ) (t₁ t₂ : ℕ) :
    (eqConstraint t₁ t₂).eval σ = true ↔ σ t₁ = σ t₂ := by
  simp [eqConstraint, eval]

/-- Evaluation of a time constraint depends only on its two endpoints. -/
theorem eval_congr {σ₁ σ₂ : ℕ → ℕ} {c : TimeConstraint}
    (hl : σ₁ c.lhs = σ₂ c.lhs) (hr : σ₁ c.rhs = σ₂ c.rhs) :
    c.eval σ₁ = c.eval σ₂ := by
  cases c with
  | mk lhs rhs off kind =>
    cases kind <;> simp [eval, hl, hr]

end TimeConstraint

/-! ### Timed MSR Rules: Balanced, Progressing, System, and Update Rules -/

/-- An instantaneous multiset rewrite rule (Eq. `eq:instantaneous`):
$\mathsf{Time}@T, \mathcal{W}, F_1@T_1, \dots, F_n@T_n \mid \mathcal{C} \longrightarrow
\mathsf{Time}@T, \mathcal{W}, Q_1@(T + D_1), \dots, Q_m@(T + D_m)$. -/
@[ext]
structure InstantaneousRule where
  /-- Global time variable $T$. -/
  globalTimeVar : ℕ
  /-- Side condition multiset $\mathcal{W}$. -/
  sideCond : List TimestampedFormula
  /-- Consumed formulas $F_1@T_1, \dots, F_n@T_n$. -/
  consumed : List TimestampedFormula
  /-- Created formulas $Q_1@(T + D_1), \dots, Q_m@(T + D_m)$. -/
  created : List TimestampedFormula
  /-- Guard set $\mathcal{C}$ of time constraints. -/
  guards : List TimeConstraint
  deriving DecidableEq, Repr

/-- A timed MSR rule is either the $\mathsf{Tick}$ rule (Eq. `eq:tick`) or an instantaneous rule
(Eq. `eq:instantaneous`). -/
inductive Rule where
  /-- The global time-advancing rule $\mathsf{Time}@T \longrightarrow \mathsf{Time}@(T+1)$. -/
  | tick
  /-- An instantaneous multiset rewrite rule. -/
  | inst (r : InstantaneousRule)
  deriving DecidableEq, Repr

namespace InstantaneousRule

/-- The $\mathsf{Time}@T$ formula of an instantaneous rule under alphabet `Σ`. -/
@[expose] def timeFormula (sig : PlanningAlphabet) (r : InstantaneousRule) : TimestampedFormula :=
  ⟨⟨sig.timePred, []⟩, r.globalTimeVar, 0⟩

/-- Precondition formula list $\{\mathsf{Time}@T\} \cup \mathcal{W} \cup \{F_i@T_i\}$. -/
@[expose] def precondition (sig : PlanningAlphabet) (r : InstantaneousRule) :
    List TimestampedFormula :=
  r.timeFormula sig :: r.sideCond ++ r.consumed

/-- Postcondition formula list $\{\mathsf{Time}@T\} \cup \mathcal{W} \cup \{Q_j@(T+D_j)\}$. -/
@[expose] def postcondition (sig : PlanningAlphabet) (r : InstantaneousRule) :
    List TimestampedFormula :=
  r.timeFormula sig :: r.sideCond ++ r.created

/-- Deduplicated list of first-order variables occurring in the precondition. -/
@[expose] def preFoVars (r : InstantaneousRule) : List FoVar :=
  ((r.sideCond ++ r.consumed).flatMap fun f => f.atom.foVars).dedup

/-- Deduplicated list of first-order variables occurring in the postcondition. -/
@[expose] def postFoVars (r : InstantaneousRule) : List FoVar :=
  ((r.sideCond ++ r.created).flatMap fun f => f.atom.foVars).dedup

/-- Fresh first-order variables $\mathrm{Fresh}(r) = \mathrm{Var}(W') \setminus \mathrm{Var}(W)$
(Section 2.1). -/
@[expose] def freshFoVars (r : InstantaneousRule) : List FoVar :=
  r.postFoVars.filter fun v => !r.preFoVars.contains v

/-- Deduplicated list of time variables occurring in the precondition. -/
@[expose] def preTimeVars (r : InstantaneousRule) : List ℕ :=
  (r.globalTimeVar :: (r.sideCond ++ r.consumed).map TimestampedFormula.timeVar).dedup

/-- Boolean well-formedness check for an instantaneous rule (Eq. `eq:instantaneous`):
well-typed formulas, `offset = 0` on consumed facts, `timeVar = globalTimeVar` on created facts,
no `Time` predicate in consumed/created/sideCond, disjoint multiplicities between consumed and
created, and all guard variables in `preTimeVars`. -/
@[expose] def isWellFormedBool (sig : PlanningAlphabet) (r : InstantaneousRule) : Bool :=
  (r.sideCond.all fun f => f.atom.isWellTypedBool sig && (f.atom.pred != sig.timePred)) &&
  (r.consumed.all fun f =>
    f.atom.isWellTypedBool sig && (f.atom.pred != sig.timePred) && (f.offset == 0)) &&
  (r.created.all fun q =>
    q.atom.isWellTypedBool sig && (q.atom.pred != sig.timePred) &&
      (q.timeVar == r.globalTimeVar)) &&
  (r.consumed.all fun f => r.consumed.count f != r.created.count f) &&
  (r.guards.all fun c => r.preTimeVars.contains c.lhs && r.preTimeVars.contains c.rhs)

/-- Propositional well-formedness of an instantaneous rule under `sig`. -/
@[expose] def WellFormed (sig : PlanningAlphabet) (r : InstantaneousRule) : Prop :=
  r.isWellFormedBool sig = true

instance (sig : PlanningAlphabet) (r : InstantaneousRule) : Decidable (r.WellFormed sig) :=
  inferInstanceAs (Decidable (r.isWellFormedBool sig = true))

/-- An instantaneous rule is **balanced** if it consumes and creates the same number of facts
(Definition `def:balanced`). -/
@[expose] def IsBalanced (r : InstantaneousRule) : Prop :=
  r.consumed.length = r.created.length

instance : DecidablePred IsBalanced := fun r =>
  inferInstanceAs (Decidable (r.consumed.length = r.created.length))

/-- Boolean check for a progressing instantaneous rule (Definition `def:progressing`). -/
@[expose] def isProgressingBool (r : InstantaneousRule) : Bool :=
  (r.consumed.length == r.created.length) &&
  (r.consumed.all fun f =>
    r.guards.contains (TimeConstraint.geConstraint r.globalTimeVar f.timeVar)) &&
  (r.created.any fun q => 1 ≤ q.offset)

/-- An instantaneous rule is **progressing** (Definition `def:progressing`) iff:
(i) it is balanced,
(ii) its guard contains $T \ge T_i$ for every consumed fact $F_i@T_i$, and
(iii) it creates at least one fact $Q_j@(T + D_j)$ with $D_j \ge 1$. -/
@[expose] def IsProgressing (r : InstantaneousRule) : Prop :=
  r.IsBalanced ∧
  (∀ f ∈ r.consumed, TimeConstraint.geConstraint r.globalTimeVar f.timeVar ∈ r.guards) ∧
  (∃ q ∈ r.created, 1 ≤ q.offset)

instance : DecidablePred IsProgressing := fun r =>
  inferInstanceAs (Decidable (r.IsBalanced ∧
    (∀ f ∈ r.consumed, TimeConstraint.geConstraint r.globalTimeVar f.timeVar ∈ r.guards) ∧
    (∃ q ∈ r.created, 1 ≤ q.offset)))

/-- `isProgressingBool` decides `IsProgressing`. -/
theorem isProgressingBool_eq_true_iff (r : InstantaneousRule) :
    r.isProgressingBool = true ↔ r.IsProgressing := by
  simp only [isProgressingBool, IsProgressing, IsBalanced, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, and_assoc]

/-- Whether an atomic formula uses a planning predicate ($\Sigma_C \cup \Sigma_G$). -/
@[expose] def isPlanningPredBool (sig : PlanningAlphabet) (p : ℕ) : Bool :=
  match sig.predKind p with
  | some .goal | some .critical => true
  | _ => false

/-- An instantaneous rule is a **system rule** (Definition, Section 2.3) iff it neither consumes
nor creates planning facts ($\Sigma_C \cup \Sigma_G$). -/
@[expose] def IsSystemInstRule (sig : PlanningAlphabet) (r : InstantaneousRule) : Prop :=
  (∀ f ∈ r.consumed, sig.predKind f.atom.pred = some .system) ∧
  (∀ q ∈ r.created, sig.predKind q.atom.pred = some .system)

/-- An instantaneous rule is a **system update rule (`SUR`)** iff planning facts only occur in the
side condition, i.e., consumed and created facts are all system facts. -/
@[expose] def IsSUR (sig : PlanningAlphabet) (r : InstantaneousRule) : Prop :=
  (∀ f ∈ r.consumed, sig.predKind f.atom.pred = some .system) ∧
  (∀ q ∈ r.created, sig.predKind q.atom.pred = some .system)

/-- An instantaneous rule is a **goal update rule (`GUR`)** iff it consumes or creates at least
one goal fact and neither consumes nor creates critical facts. -/
@[expose] def IsGUR (sig : PlanningAlphabet) (r : InstantaneousRule) : Prop :=
  ((∃ f ∈ r.consumed, sig.predKind f.atom.pred = some .goal) ∨
    (∃ q ∈ r.created, sig.predKind q.atom.pred = some .goal)) ∧
  (∀ f ∈ r.consumed, sig.predKind f.atom.pred ≠ some .critical) ∧
  (∀ q ∈ r.created, sig.predKind q.atom.pred ≠ some .critical)

/-- An instantaneous rule is an **update rule** iff it is either a `SUR` or a `GUR`
(Definition, Section 2.3). -/
@[expose] def IsUpdateRule (sig : PlanningAlphabet) (r : InstantaneousRule) : Prop :=
  r.IsSUR sig ∨ r.IsGUR sig

/-- Boolean check for `IsSystemInstRule`. -/
@[expose] def isSystemInstRuleBool (sig : PlanningAlphabet) (r : InstantaneousRule) : Bool :=
  (r.consumed.all fun f => sig.predKind f.atom.pred == some .system) &&
  (r.created.all fun q => sig.predKind q.atom.pred == some .system)

/-- Boolean check for `IsUpdateRule`. -/
@[expose] def isUpdateRuleBool (sig : PlanningAlphabet) (r : InstantaneousRule) : Bool :=
  let noCrit :=
    (r.consumed.all fun f =>
      sig.predKind f.atom.pred == some .system || sig.predKind f.atom.pred == some .goal) &&
    (r.created.all fun q =>
      sig.predKind q.atom.pred == some .system || sig.predKind q.atom.pred == some .goal)
  noCrit

/-- `isSystemInstRuleBool` decides `IsSystemInstRule`. -/
theorem isSystemInstRuleBool_eq_true_iff (sig : PlanningAlphabet) (r : InstantaneousRule) :
    r.isSystemInstRuleBool sig = true ↔ r.IsSystemInstRule sig := by
  simp [isSystemInstRuleBool, IsSystemInstRule, List.all_eq_true]

/-- For a well-formed instantaneous rule under a well-formed planning alphabet,
`isUpdateRuleBool` decides `IsUpdateRule`. -/
theorem isUpdateRuleBool_eq_true_iff {sig : PlanningAlphabet} (hsig : sig.WellFormed)
    {r : InstantaneousRule} (hr : r.WellFormed sig) :
    r.isUpdateRuleBool sig = true ↔ r.IsUpdateRule sig := by
  have hmem_kind : ∀ f ∈ r.consumed ++ r.created,
      sig.predKind f.atom.pred = some .system ∨
      sig.predKind f.atom.pred = some .goal ∨
      sig.predKind f.atom.pred = some .critical := by
    intro f hf
    have hwf := hr
    simp only [WellFormed, isWellFormedBool, Bool.and_eq_true, List.all_eq_true,
      bne_iff_ne] at hwf
    have hwt : f.atom.isWellTypedBool sig = true ∧ f.atom.pred ≠ sig.timePred := by
      rcases List.mem_append.mp hf with h | h
      · exact ⟨(hwf.1.1.1.2 f h).1.1, (hwf.1.1.1.2 f h).1.2⟩
      · exact ⟨(hwf.1.1.2 f h).1.1, (hwf.1.1.2 f h).1.2⟩
    unfold AtomicFormula.isWellTypedBool at hwt
    cases hfp : sig.findPred f.atom.pred with
    | none => simp [hfp] at hwt
    | some d =>
      have hk : sig.predKind f.atom.pred = some d.kind := by
        simp [PlanningAlphabet.predKind_eq_map_findPred, hfp]
      cases hdk : d.kind with
      | time =>
        exfalso
        exact hwt.2 ((PlanningAlphabet.predKind_eq_time_iff hsig f.atom.pred).mp (by rw [hk, hdk]))
      | goal => exact Or.inr (Or.inl (by rw [hk, hdk]))
      | critical => exact Or.inr (Or.inr (by rw [hk, hdk]))
      | system => exact Or.inl (by rw [hk, hdk])
  constructor
  · intro h
    simp only [isUpdateRuleBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    by_cases hg : (∃ f ∈ r.consumed, sig.predKind f.atom.pred = some .goal) ∨
        (∃ q ∈ r.created, sig.predKind q.atom.pred = some .goal)
    · right
      refine ⟨hg, fun f hf hcrit => ?_, fun q hq hcrit => ?_⟩
      · rcases h.1 f hf with hs | hs <;> simp [hcrit] at hs
      · rcases h.2 q hq with hs | hs <;> simp [hcrit] at hs
    · left
      push Not at hg
      refine ⟨fun f hf => ?_, fun q hq => ?_⟩
      · rcases h.1 f hf with hs | hs
        · exact hs
        · exact absurd hs (hg.1 f hf)
      · rcases h.2 q hq with hs | hs
        · exact hs
        · exact absurd hs (hg.2 q hq)
  · rintro (hsur | hgur)
    · simp only [isUpdateRuleBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq]
      exact ⟨fun f hf => Or.inl (hsur.1 f hf), fun q hq => Or.inl (hsur.2 q hq)⟩
    · simp only [isUpdateRuleBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq]
      refine ⟨fun f hf => ?_, fun q hq => ?_⟩
      · rcases hmem_kind f (List.mem_append_left _ hf) with hs | hs | hs
        · exact Or.inl hs
        · exact Or.inr hs
        · exact absurd hs (hgur.2.1 f hf)
      · rcases hmem_kind q (List.mem_append_right _ hq) with hs | hs | hs
        · exact Or.inl hs
        · exact Or.inr hs
        · exact absurd hs (hgur.2.2 q hq)

end InstantaneousRule

namespace Rule

/-- A timed MSR rule is well-formed under `Σ` (`tick` is always well-formed). -/
@[expose] def WellFormed (sig : PlanningAlphabet) : Rule → Prop
  | .tick => True
  | .inst r => r.WellFormed sig

/-- Boolean well-formedness check for a timed MSR rule. -/
@[expose] def isWellFormedBool (sig : PlanningAlphabet) : Rule → Bool
  | .tick => true
  | .inst r => r.isWellFormedBool sig

/-- A timed MSR rule is **balanced** (Definition `def:balanced`). Note that `tick` consumes one
`Time` fact and creates one `Time` fact, so it is balanced. -/
@[expose] def IsBalanced : Rule → Prop
  | .tick => True
  | .inst r => r.IsBalanced

/-- A timed MSR rule is **progressing** (Definition `def:progressing`): `tick` is permitted in
every progressing timed system, and every instantaneous rule must satisfy conditions (i)–(iii). -/
@[expose] def IsProgressing : Rule → Prop
  | .tick => True
  | .inst r => r.IsProgressing

/-- Boolean check for `Rule.IsProgressing`. -/
@[expose] def isProgressingBool : Rule → Bool
  | .tick => true
  | .inst r => r.isProgressingBool

/-- A timed MSR rule is a **system rule** (Definition, Section 2.3): either `tick` or an
instantaneous rule consuming and creating only system facts. -/
@[expose] def IsSystemRule (sig : PlanningAlphabet) : Rule → Prop
  | .tick => True
  | .inst r => r.IsSystemInstRule sig

/-- Boolean check for `Rule.IsSystemRule`. -/
@[expose] def isSystemRuleBool (sig : PlanningAlphabet) : Rule → Bool
  | .tick => true
  | .inst r => r.isSystemInstRuleBool sig

/-- `Rule.isWellFormedBool` decides `Rule.WellFormed`. -/
theorem isWellFormedBool_eq_true_iff (sig : PlanningAlphabet) (r : Rule) :
    r.isWellFormedBool sig = true ↔ r.WellFormed sig := by
  cases r <;> simp [isWellFormedBool, WellFormed, InstantaneousRule.WellFormed]

/-- `Rule.isProgressingBool` decides `Rule.IsProgressing`. -/
theorem isProgressingBool_eq_true_iff (r : Rule) :
    r.isProgressingBool = true ↔ r.IsProgressing := by
  cases r <;> simp [isProgressingBool, IsProgressing,
    InstantaneousRule.isProgressingBool_eq_true_iff]

/-- `Rule.isSystemRuleBool` decides `Rule.IsSystemRule`. -/
theorem isSystemRuleBool_eq_true_iff (sig : PlanningAlphabet) (r : Rule) :
    r.isSystemRuleBool sig = true ↔ r.IsSystemRule sig := by
  cases r <;> simp [isSystemRuleBool, IsSystemRule,
    InstantaneousRule.isSystemInstRuleBool_eq_true_iff]

end Rule

/-! ### Critical/Goal Configuration Specifications and Planning Scenarios -/

/-- One symbolic pattern pair $\langle \{F_1@T_1, \dots, F_p@T_p\}, \mathcal{C} \rangle$ in a
critical or goal configuration specification (Definition `def:critical-goal-config`). -/
@[ext]
structure ConfigSpec where
  /-- Multiset (represented as a list) of timestamped atomic formulas $F_1@T_1, \dots, F_p@T_p$. -/
  facts : List TimestampedFormula
  /-- Time constraints $\mathcal{C}$ over the time variables occurring in `facts`. -/
  guards : List TimeConstraint
  deriving DecidableEq, Repr

namespace ConfigSpec

/-- Deduplicated first-order variables appearing in a configuration specification pair. -/
@[expose] def foVars (p : ConfigSpec) : List FoVar :=
  (p.facts.flatMap fun f => f.atom.foVars).dedup

/-- Deduplicated time variables appearing in a configuration specification pair. -/
@[expose] def timeVars (p : ConfigSpec) : List ℕ :=
  (p.facts.map TimestampedFormula.timeVar).dedup

/-- Total number of distinct variables (first-order plus time) appearing in `p`
(Definition `def:bounded-PTS`). -/
@[expose] def varCount (p : ConfigSpec) : ℕ :=
  p.foVars.length + p.timeVars.length

/-- Boolean well-formedness check for a critical (`kind = .critical`) or goal (`kind = .goal`)
specification pair under `Σ` (Definition `def:critical-goal-config`). -/
@[expose] def isWellFormedBool (sig : PlanningAlphabet) (kind : PredKind) (p : ConfigSpec) : Bool :=
  (p.facts.all fun f => f.atom.isWellTypedBool sig && (f.offset == 0)) &&
  (p.facts.any fun f => sig.predKind f.atom.pred == some kind) &&
  (p.guards.all fun c => p.timeVars.contains c.lhs && p.timeVars.contains c.rhs)

/-- Propositional well-formedness of a critical or goal specification pair under `Σ`. -/
@[expose] def WellFormed (sig : PlanningAlphabet) (kind : PredKind) (p : ConfigSpec) : Prop :=
  p.isWellFormedBool sig kind = true

instance (sig : PlanningAlphabet) (kind : PredKind) (p : ConfigSpec) :
    Decidable (p.WellFormed sig kind) :=
  inferInstanceAs (Decidable (p.isWellFormedBool sig kind = true))

end ConfigSpec

/-- A **planning scenario** $A = (\mathcal{R}, \mathcal{GS}, \mathcal{CS}, \mathcal{E},
\mathcal{S}_0)$ over a planning alphabet $\Sigma_P$ (Section 2.3). -/
@[ext]
structure PlanningScenario where
  /-- Planning alphabet $\Sigma_P$. -/
  alphabet : PlanningAlphabet
  /-- Finite set of system rules $\mathcal{R}$. -/
  systemRules : List Rule
  /-- Goal configuration specification $\mathcal{GS}$. -/
  goalSpec : List ConfigSpec
  /-- Critical configuration specification $\mathcal{CS}$. -/
  critSpec : List ConfigSpec
  /-- Finite set of update rules $\mathcal{E}$. -/
  updateRules : List InstantaneousRule
  /-- Initial planning configuration $\mathcal{S}_0$ (as a list representative of its multiset). -/
  initConfig : List TimestampedFact
  deriving DecidableEq, Repr

namespace PlanningScenario

/-- Boolean check that an initial configuration list is a valid planning configuration over `Σ`:
all facts are well-typed and there is exactly one `Time` fact. -/
@[expose] def isValidInitConfigBool (sig : PlanningAlphabet) (S : List TimestampedFact) : Bool :=
  (S.all fun f => f.atom.isWellTypedBool sig) &&
  (S.countP (fun f => f.atom.pred == sig.timePred) == 1)

/-- Boolean check that `A` is a syntactically well-formed planning scenario. -/
@[expose] def isValidScenarioBool (A : PlanningScenario) : Bool :=
  A.alphabet.isWellFormedBool &&
  (A.systemRules.all fun r => r.isWellFormedBool A.alphabet && r.isSystemRuleBool A.alphabet) &&
  (A.goalSpec.all fun p => p.isWellFormedBool A.alphabet .goal) &&
  (A.critSpec.all fun p => p.isWellFormedBool A.alphabet .critical) &&
  (A.updateRules.all fun r =>
    r.isWellFormedBool A.alphabet && r.isUpdateRuleBool A.alphabet) &&
  isValidInitConfigBool A.alphabet A.initConfig

/-- Propositional well-formedness of a planning scenario. -/
@[expose] def IsValidScenario (A : PlanningScenario) : Prop :=
  A.alphabet.WellFormed ∧
  (∀ r ∈ A.systemRules, r.WellFormed A.alphabet ∧ r.IsSystemRule A.alphabet) ∧
  (∀ p ∈ A.goalSpec, p.WellFormed A.alphabet .goal) ∧
  (∀ p ∈ A.critSpec, p.WellFormed A.alphabet .critical) ∧
  (∀ r ∈ A.updateRules, r.WellFormed A.alphabet ∧ r.IsUpdateRule A.alphabet) ∧
  (∀ f ∈ A.initConfig, f.WellTyped A.alphabet) ∧
  A.initConfig.countP (fun f => f.atom.pred == A.alphabet.timePred) = 1

/-- `isValidScenarioBool` decides `IsValidScenario`. -/
theorem isValidScenarioBool_eq_true_iff (A : PlanningScenario) :
    A.isValidScenarioBool = true ↔ A.IsValidScenario := by
  constructor
  · intro h
    simp only [isValidScenarioBool, isValidInitConfigBool, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hsig, hR⟩, hGS⟩, hCS⟩, hE⟩, ⟨hSwt, hStime⟩⟩
    refine ⟨hsig, fun r hr => ?_, hGS, hCS, fun r hr => ?_, hSwt, hStime⟩
    · exact ⟨(Rule.isWellFormedBool_eq_true_iff _ _).mp (hR r hr).1,
        (Rule.isSystemRuleBool_eq_true_iff _ _).mp (hR r hr).2⟩
    · have hrwf : r.WellFormed A.alphabet := (hE r hr).1
      exact ⟨hrwf, (InstantaneousRule.isUpdateRuleBool_eq_true_iff hsig hrwf).mp (hE r hr).2⟩
  · rintro ⟨hsig, hR, hGS, hCS, hE, hSwt, hStime⟩
    simp only [isValidScenarioBool, isValidInitConfigBool, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq]
    refine ⟨⟨⟨⟨⟨hsig, fun r hr => ?_⟩, hGS⟩, hCS⟩, fun r hr => ?_⟩, ⟨hSwt, hStime⟩⟩
    · exact ⟨(Rule.isWellFormedBool_eq_true_iff _ _).mpr (hR r hr).1,
        (Rule.isSystemRuleBool_eq_true_iff _ _).mpr (hR r hr).2⟩
    · exact ⟨(hE r hr).1,
        (InstantaneousRule.isUpdateRuleBool_eq_true_iff hsig (hE r hr).1).mpr (hE r hr).2⟩

/-- A planning scenario is a **progressing planning scenario (PPS)**
(Definition `def:progressing scenario`) iff it is a valid planning scenario and all rules in
$\mathcal{R}$ and $\mathcal{E}$ are progressing. -/
@[expose] def IsPPS (A : PlanningScenario) : Prop :=
  A.IsValidScenario ∧
  (∀ r ∈ A.systemRules, r.IsProgressing) ∧
  (∀ r ∈ A.updateRules, r.IsProgressing)

/-- Boolean check for `IsPPS`. -/
@[expose] def isPPSBool (A : PlanningScenario) : Bool :=
  A.isValidScenarioBool &&
  (A.systemRules.all Rule.isProgressingBool) &&
  (A.updateRules.all InstantaneousRule.isProgressingBool)

/-- `isPPSBool` decides `IsPPS`. -/
theorem isPPSBool_eq_true_iff (A : PlanningScenario) :
    A.isPPSBool = true ↔ A.IsPPS := by
  simp only [isPPSBool, IsPPS, Bool.and_eq_true, List.all_eq_true,
    isValidScenarioBool_eq_true_iff, Rule.isProgressingBool_eq_true_iff,
    InstantaneousRule.isProgressingBool_eq_true_iff]
  tauto

/-- A planning scenario is **$\eta$-simple** (Definition `def:bounded-PTS`) iff every pair
$\langle \mathcal{S}_i, \mathcal{C}_i \rangle \in \mathcal{CS}$ contains strictly fewer than
$\eta$ variables (first-order and time combined). -/
@[expose] def IsEtaSimple (η : ℕ) (A : PlanningScenario) : Prop :=
  ∀ p ∈ A.critSpec, p.varCount < η

/-- Boolean check for `IsEtaSimple`. -/
@[expose] def isEtaSimpleBool (η : ℕ) (A : PlanningScenario) : Bool :=
  A.critSpec.all fun p => decide (p.varCount < η)

/-- `isEtaSimpleBool` decides `IsEtaSimple`. -/
theorem isEtaSimpleBool_eq_true_iff (η : ℕ) (A : PlanningScenario) :
    A.isEtaSimpleBool η = true ↔ A.IsEtaSimple η := by
  simp [isEtaSimpleBool, IsEtaSimple, List.all_eq_true]

/-- Whether every fact in `A.initConfig` has size at most `K`. -/
@[expose] def IsInitBounded (K : ℕ) (A : PlanningScenario) : Prop :=
  ∀ f ∈ A.initConfig, f.size ≤ K

/-- Boolean check for `IsInitBounded`. -/
@[expose] def isInitBoundedBool (K : ℕ) (A : PlanningScenario) : Bool :=
  A.initConfig.all fun f => decide (f.size ≤ K)

/-- `isInitBoundedBool` decides `IsInitBounded`. -/
theorem isInitBoundedBool_eq_true_iff (K : ℕ) (A : PlanningScenario) :
    A.isInitBoundedBool K = true ↔ A.IsInitBounded K := by
  simp [isInitBoundedBool, IsInitBounded, List.all_eq_true]

/-- Replace the initial configuration of a planning scenario. -/
@[expose] def withInitConfig (A : PlanningScenario) (S : List TimestampedFact) :
    PlanningScenario :=
  { A with initConfig := S }

/-- Alphabet projection of `withInitConfig`. -/
theorem withInitConfig_alphabet (A : PlanningScenario) (S : List TimestampedFact) :
    (A.withInitConfig S).alphabet = A.alphabet := rfl

/-- System-rules projection of `withInitConfig`. -/
theorem withInitConfig_systemRules (A : PlanningScenario) (S : List TimestampedFact) :
    (A.withInitConfig S).systemRules = A.systemRules := rfl

/-- Goal-spec projection of `withInitConfig`. -/
theorem withInitConfig_goalSpec (A : PlanningScenario) (S : List TimestampedFact) :
    (A.withInitConfig S).goalSpec = A.goalSpec := rfl

/-- Critical-spec projection of `withInitConfig`. -/
theorem withInitConfig_critSpec (A : PlanningScenario) (S : List TimestampedFact) :
    (A.withInitConfig S).critSpec = A.critSpec := rfl

/-- Update-rules projection of `withInitConfig`. -/
theorem withInitConfig_updateRules (A : PlanningScenario) (S : List TimestampedFact) :
    (A.withInitConfig S).updateRules = A.updateRules := rfl

/-- Initial-configuration projection of `withInitConfig`. -/
theorem withInitConfig_initConfig (A : PlanningScenario) (S : List TimestampedFact) :
    (A.withInitConfig S).initConfig = S := rfl

/-- Structure expansion of `withInitConfig`. -/
theorem withInitConfig_eq_mk (A : PlanningScenario) (S : List TimestampedFact) :
    A.withInitConfig S =
      { alphabet := A.alphabet, systemRules := A.systemRules, goalSpec := A.goalSpec,
        critSpec := A.critSpec, updateRules := A.updateRules, initConfig := S } := rfl

/-- Boolean expansion of `isValidInitConfigBool`. -/
theorem isValidInitConfigBool_eq_and (sig : PlanningAlphabet) (S : List TimestampedFact) :
    isValidInitConfigBool sig S =
      ((S.all fun f => f.atom.isWellTypedBool sig) &&
        (S.countP (fun f => f.atom.pred == sig.timePred) == 1)) := rfl

/-- Boolean expansion of `isValidScenarioBool`. -/
theorem isValidScenarioBool_eq_and (A : PlanningScenario) :
    A.isValidScenarioBool =
      (A.alphabet.isWellFormedBool &&
      (A.systemRules.all fun r => r.isWellFormedBool A.alphabet && r.isSystemRuleBool A.alphabet) &&
      (A.goalSpec.all fun p => p.isWellFormedBool A.alphabet .goal) &&
      (A.critSpec.all fun p => p.isWellFormedBool A.alphabet .critical) &&
      (A.updateRules.all fun r =>
        r.isWellFormedBool A.alphabet && r.isUpdateRuleBool A.alphabet) &&
      isValidInitConfigBool A.alphabet A.initConfig) := rfl

/-- Boolean expansion of `isPPSBool`. -/
theorem isPPSBool_eq_and (A : PlanningScenario) :
    A.isPPSBool =
      (A.isValidScenarioBool &&
      (A.systemRules.all Rule.isProgressingBool) &&
      (A.updateRules.all InstantaneousRule.isProgressingBool)) := rfl

/-- Boolean expansion of `isEtaSimpleBool`. -/
theorem isEtaSimpleBool_eq_all (η : ℕ) (A : PlanningScenario) :
    A.isEtaSimpleBool η = A.critSpec.all fun p => decide (p.varCount < η) := rfl

/-- Boolean expansion of `isInitBoundedBool`. -/
theorem isInitBoundedBool_eq_all (K : ℕ) (A : PlanningScenario) :
    A.isInitBoundedBool K = A.initConfig.all fun f => decide (f.size ≤ K) := rfl

end PlanningScenario

/-! ### Semantic Projection and Characterization API -/

namespace AtomicFormula

/-- First-order variables of an atomic formula expressed via `List.flatMap`. -/
theorem foVars_eq_flatMap (F : AtomicFormula) :
    F.foVars = F.args.flatMap Term.foVars := rfl

/-- Substitution on an atomic formula expressed via `List.map`. -/
theorem subst_eq_mk (σ : FoVar → GroundTerm) (F : AtomicFormula) :
    F.subst σ = ⟨F.pred, F.args.map (Term.subst σ)⟩ := rfl

/-- Boolean expansion of `AtomicFormula.isWellTypedBool`. -/
theorem isWellTypedBool_eq_match (sig : PlanningAlphabet) (F : AtomicFormula) :
    F.isWellTypedBool sig =
      match sig.findPred F.pred with
      | none => false
      | some d =>
        d.argTypes.length == F.args.length &&
        (F.args.zip d.argTypes).all fun p => p.1.inferType sig == some p.2 := rfl

end AtomicFormula

namespace AtomicFact

/-- Size of an atomic fact as `1` plus the sum of argument sizes. -/
theorem size_eq_succ_sum (F : AtomicFact) :
    F.size = 1 + (F.args.map GroundTerm.size).sum := rfl

/-- Subterms of an atomic fact expressed via `List.flatMap`. -/
theorem subterms_eq_flatMap (F : AtomicFact) :
    F.subterms = F.args.flatMap GroundTerm.subterms := rfl

/-- Ground constants of an atomic fact expressed via `List.flatMap`. -/
theorem gconsts_eq_flatMap (F : AtomicFact) :
    F.gconsts = F.args.flatMap GroundTerm.gconsts := rfl

/-- Ground-constant renaming on an atomic fact. -/
theorem mapGConst_eq_mk (π : GConst → GConst) (F : AtomicFact) :
    F.mapGConst π = ⟨F.pred, F.args.map (GroundTerm.mapGConst π)⟩ := rfl

/-- Boolean expansion of `AtomicFact.isWellTypedBool`. -/
theorem isWellTypedBool_eq_match (sig : PlanningAlphabet) (F : AtomicFact) :
    F.isWellTypedBool sig =
      match sig.findPred F.pred with
      | none => false
      | some d =>
        d.argTypes.length == F.args.length &&
        (F.args.zip d.argTypes).all fun p => p.1.inferType sig == some p.2 := rfl

/-- Characterization of `AtomicFact.WellTyped` via `isWellTypedBool`. -/
theorem wellTyped_iff_isWellTypedBool (sig : PlanningAlphabet) (F : AtomicFact) :
    F.WellTyped sig ↔ F.isWellTypedBool sig = true := Iff.rfl

end AtomicFact

namespace TimestampedFormula

/-- Substitution on a timestamped formula. -/
theorem subst_eq_mk (σ : GroundSubst) (F : TimestampedFormula) :
    F.subst σ = ⟨F.atom.subst σ.fo, σ.time F.timeVar + F.offset⟩ := rfl

end TimestampedFormula

namespace TimestampedFact

/-- Size of a timestamped fact equals the size of its underlying atomic fact. -/
theorem size_eq_atom_size (F : TimestampedFact) : F.size = F.atom.size := rfl

/-- Subterms of a timestamped fact equal the subterms of its underlying atomic fact. -/
theorem subterms_eq_atom_subterms (F : TimestampedFact) : F.subterms = F.atom.subterms := rfl

/-- Ground constants of a timestamped fact equal those of its underlying atomic fact. -/
theorem gconsts_eq_atom_gconsts (F : TimestampedFact) : F.gconsts = F.atom.gconsts := rfl

/-- Ground-constant renaming on a timestamped fact preserves its timestamp. -/
theorem mapGConst_eq_mk (π : GConst → GConst) (F : TimestampedFact) :
    F.mapGConst π = ⟨F.atom.mapGConst π, F.timestamp⟩ := rfl

/-- Characterization of `TimestampedFact.WellTyped` via `AtomicFact.WellTyped`. -/
theorem wellTyped_iff_atom_wellTyped (sig : PlanningAlphabet) (F : TimestampedFact) :
    F.WellTyped sig ↔ F.atom.WellTyped sig := Iff.rfl

end TimestampedFact

namespace TimeConstraint

/-- Evaluation of a `.gtAdd` constraint. -/
theorem eval_gtAdd (σ : ℕ → ℕ) (l r off : ℕ) :
    (TimeConstraint.mk l r off .gtAdd).eval σ = decide (σ r + off < σ l) := rfl

/-- Evaluation of a `.gtSub` constraint. -/
theorem eval_gtSub (σ : ℕ → ℕ) (l r off : ℕ) :
    (TimeConstraint.mk l r off .gtSub).eval σ = decide (σ r < σ l + off) := rfl

/-- Evaluation of an `.eqAdd` constraint. -/
theorem eval_eqAdd (σ : ℕ → ℕ) (l r off : ℕ) :
    (TimeConstraint.mk l r off .eqAdd).eval σ = (σ l == σ r + off) := rfl

/-- Evaluation of an `.eqSub` constraint. -/
theorem eval_eqSub (σ : ℕ → ℕ) (l r off : ℕ) :
    (TimeConstraint.mk l r off .eqSub).eval σ = (σ l + off == σ r) := rfl

/-- Expansion of `TimeConstraint.eval` by `ConstraintKind`. -/
theorem eval_eq_match (σ : ℕ → ℕ) (c : TimeConstraint) :
    c.eval σ =
      match c.kind with
      | .gtAdd => decide (σ c.rhs + c.offset < σ c.lhs)
      | .gtSub => decide (σ c.rhs < σ c.lhs + c.offset)
      | .eqAdd => σ c.lhs == σ c.rhs + c.offset
      | .eqSub => σ c.lhs + c.offset == σ c.rhs := rfl

/-- Constructor form of `TimeConstraint.geConstraint`. -/
theorem geConstraint_eq_mk (t₁ t₂ : ℕ) :
    geConstraint t₁ t₂ = ⟨t₁, t₂, 1, .gtSub⟩ := rfl

end TimeConstraint

namespace InstantaneousRule

/-- Constructor form of `InstantaneousRule.timeFormula`. -/
theorem timeFormula_eq_mk (sig : PlanningAlphabet) (r : InstantaneousRule) :
    r.timeFormula sig = ⟨⟨sig.timePred, []⟩, r.globalTimeVar, 0⟩ := rfl

/-- Formula-list expansion of `InstantaneousRule.precondition`. -/
theorem precondition_eq_cons_append (sig : PlanningAlphabet) (r : InstantaneousRule) :
    r.precondition sig = r.timeFormula sig :: r.sideCond ++ r.consumed := rfl

/-- Formula-list expansion of `InstantaneousRule.postcondition`. -/
theorem postcondition_eq_cons_append (sig : PlanningAlphabet) (r : InstantaneousRule) :
    r.postcondition sig = r.timeFormula sig :: r.sideCond ++ r.created := rfl

/-- Expansion of `InstantaneousRule.preFoVars`. -/
theorem preFoVars_eq_dedup (r : InstantaneousRule) :
    r.preFoVars = ((r.sideCond ++ r.consumed).flatMap fun f => f.atom.foVars).dedup := rfl

/-- Expansion of `InstantaneousRule.postFoVars`. -/
theorem postFoVars_eq_dedup (r : InstantaneousRule) :
    r.postFoVars = ((r.sideCond ++ r.created).flatMap fun f => f.atom.foVars).dedup := rfl

/-- Expansion of `InstantaneousRule.freshFoVars`. -/
theorem freshFoVars_eq_filter (r : InstantaneousRule) :
    r.freshFoVars = r.postFoVars.filter fun v => !r.preFoVars.contains v := rfl

/-- Expansion of `InstantaneousRule.preTimeVars`. -/
theorem preTimeVars_eq_dedup (r : InstantaneousRule) :
    r.preTimeVars =
      (r.globalTimeVar :: (r.sideCond ++ r.consumed).map TimestampedFormula.timeVar).dedup := rfl

/-- Boolean expansion of `InstantaneousRule.isWellFormedBool`. -/
theorem isWellFormedBool_eq_and (sig : PlanningAlphabet) (r : InstantaneousRule) :
    r.isWellFormedBool sig =
      ((r.sideCond.all fun f => f.atom.isWellTypedBool sig && (f.atom.pred != sig.timePred)) &&
      (r.consumed.all fun f =>
        f.atom.isWellTypedBool sig && (f.atom.pred != sig.timePred) && (f.offset == 0)) &&
      (r.created.all fun q =>
        q.atom.isWellTypedBool sig && (q.atom.pred != sig.timePred) &&
          (q.timeVar == r.globalTimeVar)) &&
      (r.consumed.all fun f => r.consumed.count f != r.created.count f) &&
      (r.guards.all fun c => r.preTimeVars.contains c.lhs && r.preTimeVars.contains c.rhs)) := rfl

/-- Characterization of `InstantaneousRule.WellFormed` via `isWellFormedBool`. -/
theorem wellFormed_iff_isWellFormedBool (sig : PlanningAlphabet) (r : InstantaneousRule) :
    r.WellFormed sig ↔ r.isWellFormedBool sig = true := Iff.rfl

/-- Characterization of `InstantaneousRule.IsBalanced`. -/
theorem isBalanced_iff_length (r : InstantaneousRule) :
    r.IsBalanced ↔ r.consumed.length = r.created.length := Iff.rfl

/-- Boolean expansion of `InstantaneousRule.isProgressingBool`. -/
theorem isProgressingBool_eq_and (r : InstantaneousRule) :
    r.isProgressingBool =
      ((r.consumed.length == r.created.length) &&
      (r.consumed.all fun f =>
        r.guards.contains (TimeConstraint.geConstraint r.globalTimeVar f.timeVar)) &&
      (r.created.any fun q => 1 ≤ q.offset)) := rfl

/-- Boolean expansion of `InstantaneousRule.isSystemInstRuleBool`. -/
theorem isSystemInstRuleBool_eq_and (sig : PlanningAlphabet) (r : InstantaneousRule) :
    r.isSystemInstRuleBool sig =
      ((r.consumed.all fun f => sig.predKind f.atom.pred == some .system) &&
      (r.created.all fun q => sig.predKind q.atom.pred == some .system)) := rfl

/-- Boolean expansion of `InstantaneousRule.isUpdateRuleBool`. -/
theorem isUpdateRuleBool_eq_and (sig : PlanningAlphabet) (r : InstantaneousRule) :
    r.isUpdateRuleBool sig =
      ((r.consumed.all fun f =>
        sig.predKind f.atom.pred == some .system || sig.predKind f.atom.pred == some .goal) &&
      (r.created.all fun q =>
        sig.predKind q.atom.pred == some .system || sig.predKind q.atom.pred == some .goal)) := rfl

end InstantaneousRule

namespace Rule

/-- Well-formedness of `Rule.tick`. -/
theorem wellFormed_tick (sig : PlanningAlphabet) : Rule.tick.WellFormed sig ↔ True := Iff.rfl

/-- Well-formedness of `Rule.inst r`. -/
theorem wellFormed_inst (sig : PlanningAlphabet) (r : InstantaneousRule) :
    (Rule.inst r).WellFormed sig ↔ r.WellFormed sig := Iff.rfl

/-- Balancedness of `Rule.tick`. -/
theorem isBalanced_tick : Rule.tick.IsBalanced ↔ True := Iff.rfl

/-- Balancedness of `Rule.inst r`. -/
theorem isBalanced_inst (r : InstantaneousRule) :
    (Rule.inst r).IsBalanced ↔ r.IsBalanced := Iff.rfl

end Rule

namespace ConfigSpec

/-- Expansion of `ConfigSpec.foVars`. -/
theorem foVars_eq_dedup (p : ConfigSpec) :
    p.foVars = (p.facts.flatMap fun f => f.atom.foVars).dedup := rfl

/-- Expansion of `ConfigSpec.timeVars`. -/
theorem timeVars_eq_dedup (p : ConfigSpec) :
    p.timeVars = (p.facts.map TimestampedFormula.timeVar).dedup := rfl

/-- Expansion of `ConfigSpec.varCount`. -/
theorem varCount_eq_add (p : ConfigSpec) :
    p.varCount = p.foVars.length + p.timeVars.length := rfl

/-- Boolean expansion of `ConfigSpec.isWellFormedBool`. -/
theorem isWellFormedBool_eq_and (sig : PlanningAlphabet) (kind : PredKind) (p : ConfigSpec) :
    p.isWellFormedBool sig kind =
      ((p.facts.all fun f => f.atom.isWellTypedBool sig && (f.offset == 0)) &&
      (p.facts.any fun f => sig.predKind f.atom.pred == some kind) &&
      (p.guards.all fun c => p.timeVars.contains c.lhs && p.timeVars.contains c.rhs)) := rfl

/-- Characterization of `ConfigSpec.WellFormed` via `isWellFormedBool`. -/
theorem wellFormed_iff_isWellFormedBool (sig : PlanningAlphabet) (kind : PredKind)
    (p : ConfigSpec) : p.WellFormed sig kind ↔ p.isWellFormedBool sig kind = true := Iff.rfl

end ConfigSpec

end Papers.arxiv_2401_05585
