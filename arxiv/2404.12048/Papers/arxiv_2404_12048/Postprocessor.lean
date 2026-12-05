module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chad E. Brown, Mikoláš Janota, Mirek Olšák,
   "Symbolic Computation for All the Fun", arXiv:2404.12048, https://arxiv.org/abs/2404.12048.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.RealArithmetic.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quantifier-Free Postprocessor to Solved Forms (`arXiv:2404.12048`, Section 3.3)

This module formalizes the solved-form postprocessor of Brown, Janota, and Olšák,
*Symbolic Computation for All the Fun* (`arXiv:2404.12048`, Section 3.3, `main.tex:503-598`):

* Real-coefficient polynomial terms (`CoeffTerm`, bridged to `Cslib.Logic.RealArithmetic.Term`),
  equality and inequality atoms (`EqAtom`, `IneqAtom`), quantifier-free formulas (`QFFormula`),
  assignment atoms (`AssignmentAtom`), assignments, and solved forms (`SolvedForm`).
* Partial evaluation of terms and atoms under an assignment (`main.tex:540-548`).
* Phase 1 formula decomposition (`decompose`, `main.tex:510-536`) and Phase 2 equation solving
  and inequality checking (`solveEquations`, Cases 1–4, `main.tex:549-592`), combined as
  `postprocess`.
* Complete semantic soundness (`postprocess_sound`): whenever `postprocess` succeeds and returns
  a solved form `D`, `D` is logically equivalent to the conjunction of the input formulas.
* Verified executions on the paper's worked examples (`U91` Z3 and Tarski outputs, `U3`, `C1`,
  `c ^ 2 = 1`, Case 4 `2 × 2` linear system, unsatisfiable inequality) and the paper's explicit
  failure cases (`c ^ 3 = 1` and `2 * c + d = 2 ∧ c + d = 1`, `main.tex:597`).
-/

public section

namespace Papers.arxiv_2404_12048

/-! ## Syntax and Semantics of Quantifier-Free Coefficient Formulas -/

section SyntaxAndSemantics

/-- Polynomial terms over template coefficient variables `ι` with real constants
(`main.tex:507-509, 540-559`). -/
inductive CoeffTerm (ι : Type*) where
  /-- A real constant. -/
  | const (r : ℝ) : CoeffTerm ι
  /-- A template coefficient variable. -/
  | var (c : ι) : CoeffTerm ι
  /-- Unary negation `-t`. -/
  | neg (t : CoeffTerm ι) : CoeffTerm ι
  /-- Addition `s + t`. -/
  | add (s t : CoeffTerm ι) : CoeffTerm ι
  /-- Subtraction `s - t`. -/
  | sub (s t : CoeffTerm ι) : CoeffTerm ι
  /-- Multiplication `s * t`. -/
  | mul (s t : CoeffTerm ι) : CoeffTerm ι
  /-- Natural-number power `t ^ n`. -/
  | pow (t : CoeffTerm ι) (n : ℕ) : CoeffTerm ι

/-- Evaluate a `CoeffTerm` at a real valuation `ρ : ι → ℝ`. -/
def CoeffTerm.eval {ι : Type*} (ρ : ι → ℝ) : CoeffTerm ι → ℝ
  | .const r => r
  | .var c => ρ c
  | .neg t => -(t.eval ρ)
  | .add s t => s.eval ρ + t.eval ρ
  | .sub s t => s.eval ρ - t.eval ρ
  | .mul s t => s.eval ρ * t.eval ρ
  | .pow t n => (t.eval ρ) ^ n

@[simp] theorem CoeffTerm.eval_const {ι : Type*} (ρ : ι → ℝ) (r : ℝ) :
    (CoeffTerm.const r).eval ρ = r := by rfl

@[simp] theorem CoeffTerm.eval_var {ι : Type*} (ρ : ι → ℝ) (c : ι) :
    (CoeffTerm.var c).eval ρ = ρ c := by rfl

@[simp] theorem CoeffTerm.eval_neg {ι : Type*} (ρ : ι → ℝ) (t : CoeffTerm ι) :
    (CoeffTerm.neg t).eval ρ = -(t.eval ρ) := by rfl

@[simp] theorem CoeffTerm.eval_add {ι : Type*} (ρ : ι → ℝ) (s t : CoeffTerm ι) :
    (CoeffTerm.add s t).eval ρ = s.eval ρ + t.eval ρ := by rfl

@[simp] theorem CoeffTerm.eval_sub {ι : Type*} (ρ : ι → ℝ) (s t : CoeffTerm ι) :
    (CoeffTerm.sub s t).eval ρ = s.eval ρ - t.eval ρ := by rfl

@[simp] theorem CoeffTerm.eval_mul {ι : Type*} (ρ : ι → ℝ) (s t : CoeffTerm ι) :
    (CoeffTerm.mul s t).eval ρ = s.eval ρ * t.eval ρ := by rfl

@[simp] theorem CoeffTerm.eval_pow {ι : Type*} (ρ : ι → ℝ) (t : CoeffTerm ι) (n : ℕ) :
    (CoeffTerm.pow t n).eval ρ = (t.eval ρ) ^ n := by rfl

/-- Embed an integer polynomial term from `Cslib.Logic.RealArithmetic.Term` into `CoeffTerm`. -/
def CoeffTerm.ofRealArithmetic {n : ℕ} : Cslib.Logic.RealArithmetic.Term n → CoeffTerm (Fin n)
  | .const z => .const (z : ℝ)
  | .var i => .var i
  | .add a b => .add (ofRealArithmetic a) (ofRealArithmetic b)
  | .mul a b => .mul (ofRealArithmetic a) (ofRealArithmetic b)

/-- Evaluation of `CoeffTerm.ofRealArithmetic` agrees with
`Cslib.Logic.RealArithmetic.Term.eval`. -/
theorem CoeffTerm.eval_ofRealArithmetic {n : ℕ} (ρ : Fin n → ℝ)
    (t : Cslib.Logic.RealArithmetic.Term n) :
    (CoeffTerm.ofRealArithmetic t).eval ρ = t.eval ρ := by
  induction t with
  | const z => rfl
  | var i => rfl
  | add a b iha ihb =>
    change (ofRealArithmetic a).eval ρ + (ofRealArithmetic b).eval ρ = a.eval ρ + b.eval ρ
    rw [iha, ihb]
  | mul a b iha ihb =>
    change (ofRealArithmetic a).eval ρ * (ofRealArithmetic b).eval ρ = a.eval ρ * b.eval ρ
    rw [iha, ihb]

/-- An equality atom `lhs = rhs` (`main.tex:512, 522`). -/
@[ext]
structure EqAtom (ι : Type*) where
  /-- Left-hand side term. -/
  lhs : CoeffTerm ι
  /-- Right-hand side term. -/
  rhs : CoeffTerm ι

/-- Semantic evaluation of an equality atom `lhs = rhs`. -/
def EqAtom.eval {ι : Type*} (ρ : ι → ℝ) (e : EqAtom ι) : Prop :=
  e.lhs.eval ρ = e.rhs.eval ρ

/-- Characterization of `EqAtom.eval`. -/
theorem EqAtom.eval_iff {ι : Type*} (ρ : ι → ℝ) (e : EqAtom ι) :
    e.eval ρ ↔ e.lhs.eval ρ = e.rhs.eval ρ :=
  Iff.rfl

/-- Strict and non-strict inequality operators (`main.tex:523, 542`). -/
inductive IneqOp where
  /-- `≤` -/
  | le : IneqOp
  /-- `≥` -/
  | ge : IneqOp
  /-- `<` -/
  | lt : IneqOp
  /-- `>` -/
  | gt : IneqOp
  deriving DecidableEq

/-- An inequality atom `s ⋈ t` (`main.tex:523`). -/
@[ext]
structure IneqAtom (ι : Type*) where
  /-- Comparison operator. -/
  op : IneqOp
  /-- Left-hand side term. -/
  lhs : CoeffTerm ι
  /-- Right-hand side term. -/
  rhs : CoeffTerm ι

/-- Semantic evaluation of an inequality atom. -/
def IneqAtom.eval {ι : Type*} (ρ : ι → ℝ) (m : IneqAtom ι) : Prop :=
  match m.op with
  | .le => m.lhs.eval ρ ≤ m.rhs.eval ρ
  | .ge => m.lhs.eval ρ ≥ m.rhs.eval ρ
  | .lt => m.lhs.eval ρ < m.rhs.eval ρ
  | .gt => m.lhs.eval ρ > m.rhs.eval ρ

/-- Quantifier-free input formulas to the postprocessor (`main.tex:510-525`). -/
inductive QFFormula (ι : Type*) where
  /-- Equality `s = t`. -/
  | eq (s t : CoeffTerm ι) : QFFormula ι
  /-- Non-strict inequality `s ≤ t`. -/
  | le (s t : CoeffTerm ι) : QFFormula ι
  /-- Non-strict inequality `s ≥ t`. -/
  | ge (s t : CoeffTerm ι) : QFFormula ι
  /-- Strict inequality `s < t`. -/
  | lt (s t : CoeffTerm ι) : QFFormula ι
  /-- Strict inequality `s > t`. -/
  | gt (s t : CoeffTerm ι) : QFFormula ι
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : QFFormula ι) : QFFormula ι
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : QFFormula ι) : QFFormula ι
  /-- Negation `¬ φ` (rejected by the postprocessor, `main.tex:525`). -/
  | not (φ : QFFormula ι) : QFFormula ι

/-- Semantic evaluation of a quantifier-free formula at a real valuation `ρ`. -/
def QFFormula.eval {ι : Type*} (ρ : ι → ℝ) : QFFormula ι → Prop
  | .eq s t => s.eval ρ = t.eval ρ
  | .le s t => s.eval ρ ≤ t.eval ρ
  | .ge s t => s.eval ρ ≥ t.eval ρ
  | .lt s t => s.eval ρ < t.eval ρ
  | .gt s t => s.eval ρ > t.eval ρ
  | .and φ ψ => φ.eval ρ ∧ ψ.eval ρ
  | .or φ ψ => φ.eval ρ ∨ ψ.eval ρ
  | .not φ => ¬ φ.eval ρ

/-- Structural size of a `QFFormula`, used to prove termination of Phase 1 decomposition. -/
def QFFormula.size {ι : Type*} : QFFormula ι → ℕ
  | .eq _ _ => 1
  | .le _ _ => 1
  | .ge _ _ => 1
  | .lt _ _ => 1
  | .gt _ _ => 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .not φ => φ.size + 1

/-- An assignment atom `c = v` associating coefficient `c` with real value `v` (`main.tex:509`). -/
@[ext]
structure AssignmentAtom (ι : Type*) where
  /-- Coefficient variable. -/
  var : ι
  /-- Assigned real value. -/
  val : ℝ

/-- Semantic evaluation of an assignment atom `c = v`. -/
def AssignmentAtom.eval {ι : Type*} (ρ : ι → ℝ) (a : AssignmentAtom ι) : Prop :=
  ρ a.var = a.val

/-- Characterization of `AssignmentAtom.eval`. -/
theorem AssignmentAtom.eval_iff {ι : Type*} (ρ : ι → ℝ) (a : AssignmentAtom ι) :
    a.eval ρ ↔ ρ a.var = a.val :=
  Iff.rfl

/-- An assignment `ᾱ`: a conjunction of assignment atoms (`main.tex:537-538`). -/
abbrev Assignment (ι : Type*) := List (AssignmentAtom ι)

/-- A solved form: a DNF whose disjuncts are assignments (`main.tex:505-509`).
The empty list `[]` represents `⊥`. -/
abbrev SolvedForm (ι : Type*) := List (Assignment ι)

/-- Semantic evaluation of an assignment (conjunction of its assignment atoms). -/
def evalAssignment {ι : Type*} (ρ : ι → ℝ) (α : Assignment ι) : Prop :=
  ∀ a ∈ α, a.eval ρ

/-- Semantic evaluation of a solved form (disjunction of its assignments). -/
def evalSolvedForm {ι : Type*} (ρ : ι → ℝ) (D : SolvedForm ι) : Prop :=
  ∃ α ∈ D, evalAssignment ρ α

@[simp] theorem evalAssignment_nil {ι : Type*} (ρ : ι → ℝ) :
    evalAssignment ρ [] ↔ True := by
  simp [evalAssignment]

theorem evalAssignment_cons {ι : Type*} (ρ : ι → ℝ) (a : AssignmentAtom ι) (α : Assignment ι) :
    evalAssignment ρ (a :: α) ↔ a.eval ρ ∧ evalAssignment ρ α := by
  simp [evalAssignment]

@[simp] theorem evalSolvedForm_nil {ι : Type*} (ρ : ι → ℝ) :
    evalSolvedForm ρ [] ↔ False := by
  simp [evalSolvedForm]

theorem evalSolvedForm_singleton {ι : Type*} (ρ : ι → ℝ) (α : Assignment ι) :
    evalSolvedForm ρ [α] ↔ evalAssignment ρ α := by
  simp [evalSolvedForm]

theorem evalSolvedForm_append {ι : Type*} (ρ : ι → ℝ) (D₁ D₂ : SolvedForm ι) :
    evalSolvedForm ρ (D₁ ++ D₂) ↔ evalSolvedForm ρ D₁ ∨ evalSolvedForm ρ D₂ := by
  simp only [evalSolvedForm, List.mem_append]
  constructor
  · rintro ⟨α, h₁ | h₂, hα⟩
    · exact Or.inl ⟨α, h₁, hα⟩
    · exact Or.inr ⟨α, h₂, hα⟩
  · rintro (⟨α, h₁, hα⟩ | ⟨α, h₂, hα⟩)
    · exact ⟨α, Or.inl h₁, hα⟩
    · exact ⟨α, Or.inr h₂, hα⟩

end SyntaxAndSemantics

/-! ## Partial Evaluation under an Assignment (`main.tex:540-548`) -/

section PartialEvaluation

/-- Classical Boolean decision for real-number comparisons inside the noncomputable
real-arithmetic postprocessor. -/
private noncomputable def decideReal (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private theorem decideReal_eq_true (p : Prop) : decideReal p = true ↔ p := by
  simp [decideReal]

private theorem decideReal_pos {p : Prop} (hp : p) : decideReal p = true :=
  (decideReal_eq_true p).mpr hp

private theorem decideReal_neg {p : Prop} (hp : ¬ p) : decideReal p = false := by
  cases h : decideReal p
  · rfl
  · exact absurd ((decideReal_eq_true p).mp h) hp

@[simp] private theorem decideReal_true : decideReal True = true :=
  decideReal_pos trivial

@[simp] private theorem decideReal_false : decideReal False = false :=
  decideReal_neg id

variable {ι : Type*} [DecidableEq ι]

/-- Look up the value assigned to coefficient `c` in `α`, if any. -/
def lookupAssignment (α : Assignment ι) (c : ι) : Option ℝ :=
  match α with
  | [] => none
  | a :: rest => if a.var = c then some a.val else lookupAssignment rest c

/-- If `ρ` satisfies `α` and `lookupAssignment α c = some v`, then `ρ c = v`. -/
theorem lookupAssignment_eq_some {α : Assignment ι} {c : ι} {v : ℝ} {ρ : ι → ℝ}
    (hα : evalAssignment ρ α) (hl : lookupAssignment α c = some v) :
    ρ c = v := by
  induction α with
  | nil =>
    simp [lookupAssignment] at hl
  | cons a rest ih =>
    rw [evalAssignment_cons] at hα
    simp only [lookupAssignment] at hl
    by_cases hvar : a.var = c
    · simp only [hvar, ↓reduceIte, Option.some.injEq] at hl
      rw [← hvar, ← hl]
      exact hα.1
    · simp only [hvar, ↓reduceIte] at hl
      exact ih hα.2 hl

/-- Partial evaluation of a term under an assignment `α` (`main.tex:540-545`):
succeeds iff every coefficient occurring in `t` is assigned in `α`. -/
def CoeffTerm.evalPartial (α : Assignment ι) : CoeffTerm ι → Option ℝ
  | .const r => some r
  | .var c => lookupAssignment α c
  | .neg t => (t.evalPartial α).map (- ·)
  | .add s t =>
    match s.evalPartial α, t.evalPartial α with
    | some vs, some vt => some (vs + vt)
    | _, _ => none
  | .sub s t =>
    match s.evalPartial α, t.evalPartial α with
    | some vs, some vt => some (vs - vt)
    | _, _ => none
  | .mul s t =>
    match s.evalPartial α, t.evalPartial α with
    | some vs, some vt => some (vs * vt)
    | _, _ => none
  | .pow t n => (t.evalPartial α).map (· ^ n)

/-- Partial evaluation agrees with full evaluation at any valuation satisfying `α`
(`main.tex:544-545`). -/
theorem CoeffTerm.evalPartial_eq_some {α : Assignment ι} {t : CoeffTerm ι} {v : ℝ} {ρ : ι → ℝ}
    (hα : evalAssignment ρ α) (he : t.evalPartial α = some v) :
    t.eval ρ = v := by
  induction t generalizing v with
  | const r =>
    simp only [evalPartial, Option.some.injEq] at he
    rw [eval_const, he]
  | var c =>
    rw [eval_var]
    exact lookupAssignment_eq_some hα he
  | neg t ih =>
    simp only [evalPartial, Option.map_eq_some_iff] at he
    rcases he with ⟨vt, hvt, rfl⟩
    rw [eval_neg, ih hvt]
  | add s t ihs iht =>
    simp only [evalPartial] at he
    cases hs : s.evalPartial α with
    | none => simp [hs] at he
    | some vs =>
      cases ht : t.evalPartial α with
      | none => simp [hs, ht] at he
      | some vt =>
        simp only [hs, ht, Option.some.injEq] at he
        rw [eval_add, ihs hs, iht ht, he]
  | sub s t ihs iht =>
    simp only [evalPartial] at he
    cases hs : s.evalPartial α with
    | none => simp [hs] at he
    | some vs =>
      cases ht : t.evalPartial α with
      | none => simp [hs, ht] at he
      | some vt =>
        simp only [hs, ht, Option.some.injEq] at he
        rw [eval_sub, ihs hs, iht ht, he]
  | mul s t ihs iht =>
    simp only [evalPartial] at he
    cases hs : s.evalPartial α with
    | none => simp [hs] at he
    | some vs =>
      cases ht : t.evalPartial α with
      | none => simp [hs, ht] at he
      | some vt =>
        simp only [hs, ht, Option.some.injEq] at he
        rw [eval_mul, ihs hs, iht ht, he]
  | pow t n ih =>
    simp only [evalPartial, Option.map_eq_some_iff] at he
    rcases he with ⟨vt, hvt, rfl⟩
    rw [eval_pow, ih hvt]

/-- Partial evaluation of an inequality atom under an assignment `α` (`main.tex:542-547`). -/
noncomputable def IneqAtom.evalPartial (α : Assignment ι) (m : IneqAtom ι) : Option Bool :=
  match m.lhs.evalPartial α, m.rhs.evalPartial α with
  | some vs, some vt =>
    some <| match m.op with
      | .le => decideReal (vs ≤ vt)
      | .ge => decideReal (vs ≥ vt)
      | .lt => decideReal (vs < vt)
      | .gt => decideReal (vs > vt)
  | _, _ => none

/-- Partial evaluation of an inequality atom agrees with its truth value at any valuation
satisfying `α` (`main.tex:546-547`). -/
theorem IneqAtom.evalPartial_eq_some {α : Assignment ι} {m : IneqAtom ι} {b : Bool} {ρ : ι → ℝ}
    (hα : evalAssignment ρ α) (he : m.evalPartial α = some b) :
    m.eval ρ ↔ b = true := by
  simp only [evalPartial] at he
  cases hs : m.lhs.evalPartial α with
  | none => simp [hs] at he
  | some vs =>
    cases ht : m.rhs.evalPartial α with
    | none => simp [hs, ht] at he
    | some vt =>
      simp only [hs, ht, Option.some.injEq] at he
      have hvs := CoeffTerm.evalPartial_eq_some hα hs
      have hvt := CoeffTerm.evalPartial_eq_some hα ht
      cases hop : m.op <;>
        (rw [hop] at he; rw [← he, decideReal_eq_true]; simp [IneqAtom.eval, hop, hvs, hvt])

/-- Evaluate a list of inequality atoms under `α` (`main.tex:585-591`):
fails (`none`) if any inequality cannot be evaluated; otherwise returns whether all hold. -/
noncomputable def evalIneqs (μs : List (IneqAtom ι)) (α : Assignment ι) : Option Bool :=
  match μs with
  | [] => some true
  | m :: ms =>
    match m.evalPartial α, evalIneqs ms α with
    | some b, some bs => some (b && bs)
    | _, _ => none

/-- Soundness of `evalIneqs`: if `evalIneqs μs α = some b`, then for every `ρ` satisfying `α`,
all inequalities in `μs` hold iff `b = true`. -/
theorem evalIneqs_eq_some {μs : List (IneqAtom ι)} {α : Assignment ι} {b : Bool} {ρ : ι → ℝ}
    (hα : evalAssignment ρ α) (he : evalIneqs μs α = some b) :
    (∀ m ∈ μs, m.eval ρ) ↔ b = true := by
  induction μs generalizing b with
  | nil =>
    simp only [evalIneqs, Option.some.injEq] at he
    simp [← he]
  | cons m ms ih =>
    simp only [evalIneqs] at he
    cases hm : m.evalPartial α with
    | none => simp [hm] at he
    | some bm =>
      cases hms : evalIneqs ms α with
      | none => simp [hm, hms] at he
      | some bms =>
        simp only [hm, hms, Option.some.injEq] at he
        rw [← he, Bool.and_eq_true, ← IneqAtom.evalPartial_eq_some hα hm, ← ih hms]
        simp

end PartialEvaluation

/-! ## Phase 2: Equation Solving and Inequality Checking (`main.tex:549-592`) -/

section EquationSolving

/-- Helper lemma for solving `x ^ 2 = vt` over `ℝ`. -/
private theorem sq_eq_iff_sqrt {x vt : ℝ} (hpos : 0 < vt) :
    x ^ 2 = vt ↔ x = Real.sqrt vt ∨ x = -Real.sqrt vt := by
  have hsq : Real.sqrt vt ^ 2 = vt := Real.sq_sqrt hpos.le
  constructor
  · intro h
    have hfac : (x - Real.sqrt vt) * (x + Real.sqrt vt) = 0 := by
      have : (x - Real.sqrt vt) * (x + Real.sqrt vt) = x ^ 2 - Real.sqrt vt ^ 2 := by ring
      rw [this, h, hsq, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl)
    · exact hsq
    · rw [neg_sq, hsq]

/-- Quadratic branch constructor shared by `c ^ 2 = vt` and `c * c = vt`. -/
private noncomputable def squareBranches {ι : Type*} (α : Assignment ι) (c : ι) (vt : ℝ) :
    List (Assignment ι) :=
  if decideReal (vt < 0) then []
  else if decideReal (vt = 0) then [⟨c, 0⟩ :: α]
  else [⟨c, Real.sqrt vt⟩ :: α, ⟨c, -Real.sqrt vt⟩ :: α]

private theorem squareBranches_sound {ι : Type*} (α : Assignment ι) (c : ι) (vt : ℝ)
    (ρ : ι → ℝ) :
    (∃ β ∈ squareBranches α c vt, evalAssignment ρ β) ↔
      evalAssignment ρ α ∧ ρ c ^ 2 = vt := by
  unfold squareBranches
  by_cases hneg : vt < 0
  · simp only [decideReal_pos hneg, ↓reduceIte, List.not_mem_nil, false_and, exists_false,
      false_iff, not_and]
    intro _ hsq
    nlinarith [sq_nonneg (ρ c)]
  · simp only [decideReal_neg hneg, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : vt = 0
    · subst hzero
      have h0 : decideReal ((0 : ℝ) = 0) = true := decideReal_pos rfl
      rw [h0]
      simp only [↓reduceIte, List.mem_singleton, exists_eq_left,
        evalAssignment_cons, AssignmentAtom.eval_iff]
      constructor
      · rintro ⟨hc, hα⟩; exact ⟨hα, by rw [hc]; ring⟩
      · rintro ⟨hα, hsq⟩; exact ⟨sq_eq_zero_iff.mp hsq, hα⟩
    · have hpos : 0 < vt := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hzero)
      simp only [decideReal_neg hzero, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, evalAssignment_cons,
        AssignmentAtom.eval_iff, sq_eq_iff_sqrt hpos]
      tauto

private theorem orElse_eq_some {α : Type*} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => exact Or.inr h
  | some y => exact Or.inl h

variable {ι : Type*} [DecidableEq ι]

private def tryAddRight (α : Assignment ι) (s : CoeffTerm ι) (vt : ℝ) :
    Option (List (Assignment ι)) :=
  match s with
  | .add s₁ (.var c) =>
    match s₁.evalPartial α, lookupAssignment α c with
    | some v₁, none => some [⟨c, vt - v₁⟩ :: α]
    | _, _ => none
  | _ => none

private def tryAddLeft (α : Assignment ι) (s : CoeffTerm ι) (vt : ℝ) :
    Option (List (Assignment ι)) :=
  match s with
  | .add (.var c) s₁ =>
    match s₁.evalPartial α, lookupAssignment α c with
    | some v₁, none => some [⟨c, vt - v₁⟩ :: α]
    | _, _ => none
  | _ => none

private def trySubLeft (α : Assignment ι) (s : CoeffTerm ι) (vt : ℝ) :
    Option (List (Assignment ι)) :=
  match s with
  | .sub (.var c) s₁ =>
    match s₁.evalPartial α, lookupAssignment α c with
    | some v₁, none => some [⟨c, vt + v₁⟩ :: α]
    | _, _ => none
  | _ => none

private def trySubRight (α : Assignment ι) (s : CoeffTerm ι) (vt : ℝ) :
    Option (List (Assignment ι)) :=
  match s with
  | .sub s₁ (.var c) =>
    match s₁.evalPartial α, lookupAssignment α c with
    | some v₁, none => some [⟨c, v₁ - vt⟩ :: α]
    | _, _ => none
  | _ => none

private noncomputable def tryAddMul (α : Assignment ι) (s : CoeffTerm ι) (vt : ℝ) :
    Option (List (Assignment ι)) :=
  match s with
  | .add s₁ (.mul (.var c) s₂) =>
    match s₁.evalPartial α, s₂.evalPartial α, lookupAssignment α c with
    | some v₁, some v₂, none =>
      if decideReal (v₂ = 0) then
        if decideReal (v₁ = vt) then some [α] else some []
      else
        some [⟨c, (vt - v₁) / v₂⟩ :: α]
    | _, _, _ => none
  | _ => none

private noncomputable def trySquare (α : Assignment ι) (s : CoeffTerm ι) (vt : ℝ) :
    Option (List (Assignment ι)) :=
  match s with
  | .pow (.var c) 2 =>
    match lookupAssignment α c with
    | none => some (squareBranches α c vt)
    | some _ => none
  | .mul (.var c) (.var c') =>
    if c = c' then
      match lookupAssignment α c with
      | none => some (squareBranches α c vt)
      | some _ => none
    else none
  | _ => none

/-- Case 3 special-form solver (`main.tex:556-574`): attempts to solve `s = vt` for a single
unassigned coefficient `c` in one of the supported special forms (`s₁ + c`, `c + s₁`,
`c - s₁`, `s₁ - c`, `s₁ + c * s₂`, `c ^ 2`, `c * c`), returning extended branch assignments. -/
noncomputable def trySolveSpecial (α : Assignment ι) (s : CoeffTerm ι) (vt : ℝ) :
    Option (List (Assignment ι)) :=
  tryAddRight α s vt <|>
  tryAddLeft α s vt <|>
  trySubLeft α s vt <|>
  trySubRight α s vt <|>
  tryAddMul α s vt <|>
  trySquare α s vt

private theorem tryAddRight_sound {α : Assignment ι} {s : CoeffTerm ι} {vt : ℝ}
    {branches : List (Assignment ι)} (h : tryAddRight α s vt = some branches) (ρ : ι → ℝ) :
    (∃ β ∈ branches, evalAssignment ρ β) ↔ evalAssignment ρ α ∧ s.eval ρ = vt := by
  cases s with
  | add s₁ s₂ =>
    cases s₂ with
    | var c =>
      simp only [tryAddRight] at h
      cases hs₁ : s₁.evalPartial α with
      | none => simp [hs₁] at h
      | some v₁ =>
        cases hlk : lookupAssignment α c with
        | some _ => simp [hs₁, hlk] at h
        | none =>
          simp only [hs₁, hlk, Option.some.injEq] at h
          subst h
          simp only [List.mem_singleton, exists_eq_left, evalAssignment_cons,
            AssignmentAtom.eval_iff, CoeffTerm.eval_add, CoeffTerm.eval_var]
          constructor
          · rintro ⟨hc, hα⟩
            exact ⟨hα, by rw [CoeffTerm.evalPartial_eq_some hα hs₁, hc]; ring⟩
          · rintro ⟨hα, heq⟩
            rw [CoeffTerm.evalPartial_eq_some hα hs₁] at heq
            exact ⟨by linarith, hα⟩
    | _ => simp [tryAddRight] at h
  | _ => simp [tryAddRight] at h

private theorem tryAddLeft_sound {α : Assignment ι} {s : CoeffTerm ι} {vt : ℝ}
    {branches : List (Assignment ι)} (h : tryAddLeft α s vt = some branches) (ρ : ι → ℝ) :
    (∃ β ∈ branches, evalAssignment ρ β) ↔ evalAssignment ρ α ∧ s.eval ρ = vt := by
  cases s with
  | add s₁ s₂ =>
    cases s₁ with
    | var c =>
      simp only [tryAddLeft] at h
      cases hs₂ : s₂.evalPartial α with
      | none => simp [hs₂] at h
      | some v₁ =>
        cases hlk : lookupAssignment α c with
        | some _ => simp [hs₂, hlk] at h
        | none =>
          simp only [hs₂, hlk, Option.some.injEq] at h
          subst h
          simp only [List.mem_singleton, exists_eq_left, evalAssignment_cons,
            AssignmentAtom.eval_iff, CoeffTerm.eval_add, CoeffTerm.eval_var]
          constructor
          · rintro ⟨hc, hα⟩
            exact ⟨hα, by rw [CoeffTerm.evalPartial_eq_some hα hs₂, hc]; ring⟩
          · rintro ⟨hα, heq⟩
            rw [CoeffTerm.evalPartial_eq_some hα hs₂] at heq
            exact ⟨by linarith, hα⟩
    | _ => simp [tryAddLeft] at h
  | _ => simp [tryAddLeft] at h

private theorem trySubLeft_sound {α : Assignment ι} {s : CoeffTerm ι} {vt : ℝ}
    {branches : List (Assignment ι)} (h : trySubLeft α s vt = some branches) (ρ : ι → ℝ) :
    (∃ β ∈ branches, evalAssignment ρ β) ↔ evalAssignment ρ α ∧ s.eval ρ = vt := by
  cases s with
  | sub s₁ s₂ =>
    cases s₁ with
    | var c =>
      simp only [trySubLeft] at h
      cases hs₂ : s₂.evalPartial α with
      | none => simp [hs₂] at h
      | some v₁ =>
        cases hlk : lookupAssignment α c with
        | some _ => simp [hs₂, hlk] at h
        | none =>
          simp only [hs₂, hlk, Option.some.injEq] at h
          subst h
          simp only [List.mem_singleton, exists_eq_left, evalAssignment_cons,
            AssignmentAtom.eval_iff, CoeffTerm.eval_sub, CoeffTerm.eval_var]
          constructor
          · rintro ⟨hc, hα⟩
            exact ⟨hα, by rw [CoeffTerm.evalPartial_eq_some hα hs₂, hc]; ring⟩
          · rintro ⟨hα, heq⟩
            rw [CoeffTerm.evalPartial_eq_some hα hs₂] at heq
            exact ⟨by linarith, hα⟩
    | _ => simp [trySubLeft] at h
  | _ => simp [trySubLeft] at h

private theorem trySubRight_sound {α : Assignment ι} {s : CoeffTerm ι} {vt : ℝ}
    {branches : List (Assignment ι)} (h : trySubRight α s vt = some branches) (ρ : ι → ℝ) :
    (∃ β ∈ branches, evalAssignment ρ β) ↔ evalAssignment ρ α ∧ s.eval ρ = vt := by
  cases s with
  | sub s₁ s₂ =>
    cases s₂ with
    | var c =>
      simp only [trySubRight] at h
      cases hs₁ : s₁.evalPartial α with
      | none => simp [hs₁] at h
      | some v₁ =>
        cases hlk : lookupAssignment α c with
        | some _ => simp [hs₁, hlk] at h
        | none =>
          simp only [hs₁, hlk, Option.some.injEq] at h
          subst h
          simp only [List.mem_singleton, exists_eq_left, evalAssignment_cons,
            AssignmentAtom.eval_iff, CoeffTerm.eval_sub, CoeffTerm.eval_var]
          constructor
          · rintro ⟨hc, hα⟩
            exact ⟨hα, by rw [CoeffTerm.evalPartial_eq_some hα hs₁, hc]; ring⟩
          · rintro ⟨hα, heq⟩
            rw [CoeffTerm.evalPartial_eq_some hα hs₁] at heq
            exact ⟨by linarith, hα⟩
    | _ => simp [trySubRight] at h
  | _ => simp [trySubRight] at h

private theorem tryAddMul_sound {α : Assignment ι} {s : CoeffTerm ι} {vt : ℝ}
    {branches : List (Assignment ι)} (h : tryAddMul α s vt = some branches) (ρ : ι → ℝ) :
    (∃ β ∈ branches, evalAssignment ρ β) ↔ evalAssignment ρ α ∧ s.eval ρ = vt := by
  cases s with
  | add s₁ s₂ =>
    cases s₂ with
    | mul m₁ m₂ =>
      cases m₁ with
      | var c =>
        simp only [tryAddMul] at h
        cases hs₁ : s₁.evalPartial α with
        | none => simp [hs₁] at h
        | some v₁ =>
          cases hm₂ : m₂.evalPartial α with
          | none => simp [hs₁, hm₂] at h
          | some v₂ =>
            cases hlk : lookupAssignment α c with
            | some _ => simp [hs₁, hm₂, hlk] at h
            | none =>
              simp only [hs₁, hm₂, hlk] at h
              by_cases hv₂ : v₂ = 0
              · simp only [decideReal_pos hv₂, ↓reduceIte] at h
                by_cases hv₁ : v₁ = vt
                · simp only [decideReal_pos hv₁, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simp only [List.mem_singleton, exists_eq_left, CoeffTerm.eval_add,
                    CoeffTerm.eval_mul, CoeffTerm.eval_var]
                  refine ⟨fun hα ↦ ⟨hα, ?_⟩, And.left⟩
                  rw [CoeffTerm.evalPartial_eq_some hα hs₁,
                    CoeffTerm.evalPartial_eq_some hα hm₂, hv₂, mul_zero, add_zero, hv₁]
                · simp only [decideReal_neg hv₁, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at h
                  subst h
                  simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and,
                    CoeffTerm.eval_add, CoeffTerm.eval_mul, CoeffTerm.eval_var]
                  intro hα heq
                  rw [CoeffTerm.evalPartial_eq_some hα hs₁,
                    CoeffTerm.evalPartial_eq_some hα hm₂, hv₂, mul_zero, add_zero] at heq
                  exact hv₁ heq
              · simp only [decideReal_neg hv₂, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at h
                subst h
                simp only [List.mem_singleton, exists_eq_left, evalAssignment_cons,
                  AssignmentAtom.eval_iff, CoeffTerm.eval_add, CoeffTerm.eval_mul,
                  CoeffTerm.eval_var]
                constructor
                · rintro ⟨hc, hα⟩
                  refine ⟨hα, ?_⟩
                  rw [CoeffTerm.evalPartial_eq_some hα hs₁,
                    CoeffTerm.evalPartial_eq_some hα hm₂, hc, div_mul_cancel₀ _ hv₂]
                  ring
                · rintro ⟨hα, heq⟩
                  rw [CoeffTerm.evalPartial_eq_some hα hs₁,
                    CoeffTerm.evalPartial_eq_some hα hm₂] at heq
                  exact ⟨(eq_div_iff hv₂).mpr (by linarith), hα⟩
      | _ => simp [tryAddMul] at h
    | _ => simp [tryAddMul] at h
  | _ => simp [tryAddMul] at h

private theorem trySquare_sound {α : Assignment ι} {s : CoeffTerm ι} {vt : ℝ}
    {branches : List (Assignment ι)} (h : trySquare α s vt = some branches) (ρ : ι → ℝ) :
    (∃ β ∈ branches, evalAssignment ρ β) ↔ evalAssignment ρ α ∧ s.eval ρ = vt := by
  cases s with
  | pow t n =>
    cases t with
    | var c =>
      cases n with
      | zero => simp [trySquare] at h
      | succ n₁ =>
        cases n₁ with
        | zero => simp [trySquare] at h
        | succ n₂ =>
          cases n₂ with
          | zero =>
            simp only [trySquare] at h
            cases hlk : lookupAssignment α c with
            | some _ => simp [hlk] at h
            | none =>
              simp only [hlk, Option.some.injEq] at h
              subst h
              exact squareBranches_sound α c vt ρ
          | succ _ => simp [trySquare] at h
    | _ => simp [trySquare] at h
  | mul s₁ s₂ =>
    cases s₁ with
    | var c =>
      cases s₂ with
      | var c' =>
        simp only [trySquare] at h
        by_cases hcc : c = c'
        · subst hcc
          simp only [↓reduceIte] at h
          cases hlk : lookupAssignment α c with
          | some _ => simp [hlk] at h
          | none =>
            simp only [hlk, Option.some.injEq] at h
            subst h
            simpa only [CoeffTerm.eval_mul, CoeffTerm.eval_var, sq] using
              squareBranches_sound α c vt ρ
        · simp [hcc] at h
      | _ => simp [trySquare] at h
    | _ => simp [trySquare] at h
  | _ => simp [trySquare] at h

/-- Soundness of `trySolveSpecial` (`main.tex:556-574`): whenever `trySolveSpecial α s vt`
returns `some branches`, satisfying one of the branches is equivalent to satisfying `α` and
`s = vt`. -/
theorem trySolveSpecial_sound {α : Assignment ι} {s : CoeffTerm ι} {vt : ℝ}
    {branches : List (Assignment ι)}
    (h : trySolveSpecial α s vt = some branches) (ρ : ι → ℝ) :
    (∃ β ∈ branches, evalAssignment ρ β) ↔ evalAssignment ρ α ∧ s.eval ρ = vt := by
  unfold trySolveSpecial at h
  rcases orElse_eq_some h with h1 | h1
  · exact tryAddRight_sound h1 ρ
  rcases orElse_eq_some h1 with h2 | h2
  · exact tryAddLeft_sound h2 ρ
  rcases orElse_eq_some h2 with h3 | h3
  · exact trySubLeft_sound h3 ρ
  rcases orElse_eq_some h3 with h4 | h4
  · exact trySubRight_sound h4 ρ
  rcases orElse_eq_some h4 with h5 | h5
  · exact tryAddMul_sound h5 ρ
  exact trySquare_sound h5 ρ

/-- Match a single equation `c + d = t'` whose RHS evaluates under `α` (Case 4 helper). -/
private def matchPartnerEq (α : Assignment ι) (c d : ι) (e : EqAtom ι) : Option ℝ :=
  match e with
  | ⟨.add (.var c') (.var d'), t'⟩ =>
    if c' = c ∧ d' = d then t'.evalPartial α else none
  | _ => none

private theorem matchPartnerEq_eval {α : Assignment ι} {c d : ι} {e : EqAtom ι} {vt' : ℝ}
    {ρ : ι → ℝ} (hα : evalAssignment ρ α) (h : matchPartnerEq α c d e = some vt') :
    e.eval ρ ↔ ρ c + ρ d = vt' := by
  cases e with
  | mk lhs rhs =>
    cases lhs with
    | add l₁ l₂ =>
      cases l₁ with
      | var c' =>
        cases l₂ with
        | var d' =>
          simp only [matchPartnerEq] at h
          by_cases hcd : c' = c ∧ d' = d
          · simp only [hcd] at h
            rcases hcd with ⟨rfl, rfl⟩
            have hv := CoeffTerm.evalPartial_eq_some hα h
            simp [EqAtom.eval_iff, hv]
          · simp [hcd] at h
        | _ => simp [matchPartnerEq] at h
      | _ => simp [matchPartnerEq] at h
    | _ => simp [matchPartnerEq] at h

/-- Search `ιs` for a partner equation `c + d = t'` where `t'` evaluates under `α`
(Case 4, `main.tex:575-583`), returning `(vt', remainingEqs)`. -/
def extractPartnerEq (α : Assignment ι) (c d : ι) :
    List (EqAtom ι) → Option (ℝ × List (EqAtom ι))
  | [] => none
  | e :: rest =>
    match matchPartnerEq α c d e with
    | some vt' => some (vt', rest)
    | none =>
      match extractPartnerEq α c d rest with
      | some (vt', rest') => some (vt', e :: rest')
      | none => none

/-- Removing a partner equation strictly decreases the length of the equation list by `1`. -/
theorem extractPartnerEq_length {α : Assignment ι} {c d : ι} {ιs rest : List (EqAtom ι)}
    {vt' : ℝ} (h : extractPartnerEq α c d ιs = some (vt', rest)) :
    rest.length + 1 = ιs.length := by
  induction ιs generalizing rest with
  | nil => simp [extractPartnerEq] at h
  | cons e es ih =>
    simp only [extractPartnerEq] at h
    cases hm : matchPartnerEq α c d e with
    | some v =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simp
    | none =>
      simp only [hm] at h
      cases hrec : extractPartnerEq α c d es with
      | none => simp [hrec] at h
      | some p =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [List.length_cons]
        have := ih hrec
        omega

/-- Semantic equivalence of splitting out a partner equation `c + d = vt'` from `ιs`. -/
theorem extractPartnerEq_eval {α : Assignment ι} {c d : ι} {ιs rest : List (EqAtom ι)}
    {vt' : ℝ} {ρ : ι → ℝ} (hα : evalAssignment ρ α)
    (h : extractPartnerEq α c d ιs = some (vt', rest)) :
    (∀ e ∈ ιs, e.eval ρ) ↔ ρ c + ρ d = vt' ∧ ∀ e ∈ rest, e.eval ρ := by
  induction ιs generalizing rest with
  | nil => simp [extractPartnerEq] at h
  | cons e es ih =>
    simp only [extractPartnerEq] at h
    cases hm : matchPartnerEq α c d e with
    | some v =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.mem_cons, forall_eq_or_imp, matchPartnerEq_eval hα hm]
    | none =>
      simp only [hm] at h
      cases hrec : extractPartnerEq α c d es with
      | none => simp [hrec] at h
      | some p =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih' := ih hrec
        simp only [List.mem_cons, forall_eq_or_imp]
        tauto

/-- Combine recursive solved-form results across a list of branch assignments via disjunction. -/
def mapAppendSolved (f : Assignment ι → Option (SolvedForm ι)) :
    List (Assignment ι) → Option (SolvedForm ι)
  | [] => some []
  | β :: βs =>
    match f β, mapAppendSolved f βs with
    | some d₁, some d₂ => some (d₁ ++ d₂)
    | _, _ => none

omit [DecidableEq ι] in
/-- Soundness of `mapAppendSolved`. -/
theorem mapAppendSolved_sound {f : Assignment ι → Option (SolvedForm ι)}
    {P : Assignment ι → Prop} {ρ : ι → ℝ}
    (hf : ∀ β D, f β = some D → (evalSolvedForm ρ D ↔ P β))
    {branches : List (Assignment ι)} {D : SolvedForm ι}
    (h : mapAppendSolved f branches = some D) :
    evalSolvedForm ρ D ↔ ∃ β ∈ branches, P β := by
  induction branches generalizing D with
  | nil =>
    simp only [mapAppendSolved, Option.some.injEq] at h
    subst h
    simp
  | cons β βs ih =>
    simp only [mapAppendSolved] at h
    cases h1 : f β with
    | none => simp [h1] at h
    | some d₁ =>
      cases h2 : mapAppendSolved f βs with
      | none => simp [h1, h2] at h
      | some d₂ =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        rw [evalSolvedForm_append, hf β d₁ h1, ih h2]
        simp

/-- Phase 2 of the postprocessor (`main.tex:549-592`): solves equations in `ιs` in exact order
(Cases 1–4), accumulating assignment atoms in `α`, and verifies all inequalities in `μs` once
`ιs` is empty. -/
noncomputable def solveEquations (ιs : List (EqAtom ι)) (μs : List (IneqAtom ι))
    (α : Assignment ι) : Option (SolvedForm ι) :=
  match ιs with
  | [] =>
    match evalIneqs μs α with
    | none => none
    | some true => some [α]
    | some false => some []
  | e :: rest =>
    -- Case 1: both sides can be evaluated under `α`.
    match e.lhs.evalPartial α, e.rhs.evalPartial α with
    | some vs, some vt =>
      if decideReal (vs = vt) then
        solveEquations rest μs α
      else
        some []
    | none, some vt =>
      -- Case 2: `e.lhs` is an unassigned variable `c` and `e.rhs` evaluates to `vt`.
      match e.lhs with
      | .var c => solveEquations rest μs (⟨c, vt⟩ :: α)
      | _ =>
        -- Case 3: `e.lhs` matches one of the supported special forms.
        match trySolveSpecial α e.lhs vt with
        | some branches =>
          mapAppendSolved (fun β ↦ solveEquations rest μs β) branches
        | none =>
          -- Case 4: `c + s₁ * d = t` paired with `c + d = t'` in `rest`.
          match e.lhs with
          | .add (.var c) (.mul s₁ (.var d)) =>
            if c ≠ d then
              match lookupAssignment α c, lookupAssignment α d, s₁.evalPartial α with
              | none, none, some v₁ =>
                match hpart : extractPartnerEq α c d rest with
                | some (vt', rest') =>
                  have hlen_le : rest'.length ≤ rest.length := by
                    have hlen := extractPartnerEq_length hpart
                    omega
                  if decideReal (v₁ = 1) then
                    if decideReal (vt = vt') then none else some []
                  else
                    let vd := (vt - vt') / (v₁ - 1)
                    let vc := vt' - vd
                    solveEquations rest' μs (⟨c, vc⟩ :: ⟨d, vd⟩ :: α)
                | none => none
              | _, _, _ => none
            else
              none
          | _ => none
    | _, none => none
termination_by ιs.length

/-- Unfolding equation for `solveEquations` on the empty equation list. -/
private theorem solveEquations_nil (μs : List (IneqAtom ι)) (α : Assignment ι) :
    solveEquations [] μs α =
      match evalIneqs μs α with
      | none => none
      | some true => some [α]
      | some false => some [] := by
  rw [solveEquations]

/-- Unfolding equation for `solveEquations` on a nonempty equation list. -/
private theorem solveEquations_cons (e : EqAtom ι) (rest : List (EqAtom ι))
    (μs : List (IneqAtom ι)) (α : Assignment ι) :
    solveEquations (e :: rest) μs α =
      match e.lhs.evalPartial α, e.rhs.evalPartial α with
      | some vs, some vt =>
        if decideReal (vs = vt) then solveEquations rest μs α else some []
      | none, some vt =>
        match e.lhs with
        | .var c => solveEquations rest μs (⟨c, vt⟩ :: α)
        | _ =>
          match trySolveSpecial α e.lhs vt with
          | some branches =>
            mapAppendSolved (fun β ↦ solveEquations rest μs β) branches
          | none =>
            match e.lhs with
            | .add (.var c) (.mul s₁ (.var d)) =>
              if c ≠ d then
                match lookupAssignment α c, lookupAssignment α d, s₁.evalPartial α with
                | none, none, some v₁ =>
                  match extractPartnerEq α c d rest with
                  | some (vt', rest') =>
                    if decideReal (v₁ = 1) then
                      if decideReal (vt = vt') then none else some []
                    else
                      let vd := (vt - vt') / (v₁ - 1)
                      let vc := vt' - vd
                      solveEquations rest' μs (⟨c, vc⟩ :: ⟨d, vd⟩ :: α)
                  | none => none
                | _, _, _ => none
              else none
            | _ => none
      | _, none => none := by
  rw [solveEquations]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> simp [*]

/-- Soundness of Phase 2 (`solveEquations`, `main.tex:549-592`):
whenever `solveEquations ιs μs α = some D`, for every valuation `ρ`, `D` holds at `ρ` iff
`ρ` satisfies `α`, all equations in `ιs`, and all inequalities in `μs`. -/
theorem solveEquations_sound (ιs : List (EqAtom ι)) (μs : List (IneqAtom ι))
    (α : Assignment ι) {D : SolvedForm ι}
    (h : solveEquations ιs μs α = some D) (ρ : ι → ℝ) :
    evalSolvedForm ρ D ↔
      evalAssignment ρ α ∧ (∀ e ∈ ιs, e.eval ρ) ∧ (∀ m ∈ μs, m.eval ρ) := by
  induction hn : ιs.length using Nat.strong_induction_on generalizing ιs α D with
  | _ n ih =>
    cases ιs with
    | nil =>
      rw [solveEquations_nil] at h
      cases hμ : evalIneqs μs α with
      | none => simp [hμ] at h
      | some b =>
        cases b with
        | true =>
          simp only [hμ, Option.some.injEq] at h
          subst h
          rw [evalSolvedForm_singleton]
          exact ⟨fun hα ↦ ⟨hα, fun _ hm ↦ False.elim (List.not_mem_nil hm),
            (evalIneqs_eq_some hα hμ).mpr rfl⟩, And.left⟩
        | false =>
          simp only [hμ, Option.some.injEq] at h
          subst h
          simp only [evalSolvedForm_nil, false_iff, not_and]
          intro hα _ hμs
          have htrue := (evalIneqs_eq_some hα hμ).mp hμs
          cases htrue
    | cons e rest =>
      cases e with
      | mk lhs rhs =>
        rw [solveEquations_cons] at h
        have hrest_lt : rest.length < n := by rw [← hn]; simp
        cases hl : lhs.evalPartial α with
        | some vs =>
          cases hr : rhs.evalPartial α with
          | none => simp [hl, hr] at h
          | some vt =>
            simp only [hl, hr] at h
            by_cases heq : vs = vt
            · simp only [decideReal_pos heq, ↓reduceIte] at h
              rw [ih rest.length hrest_lt rest α h rfl]
              simp only [List.mem_cons, forall_eq_or_imp]
              constructor
              · rintro ⟨hα, hrest, hμs⟩
                refine ⟨hα, ⟨?_, hrest⟩, hμs⟩
                rw [EqAtom.eval_iff, CoeffTerm.evalPartial_eq_some hα hl,
                  CoeffTerm.evalPartial_eq_some hα hr, heq]
              · rintro ⟨hα, ⟨_, hrest⟩, hμs⟩
                exact ⟨hα, hrest, hμs⟩
            · simp only [decideReal_neg heq, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at h
              subst h
              simp only [evalSolvedForm_nil, false_iff, not_and, List.mem_cons, forall_eq_or_imp]
              intro hα he _
              have h1 := he.1
              rw [EqAtom.eval_iff, CoeffTerm.evalPartial_eq_some hα hl,
                CoeffTerm.evalPartial_eq_some hα hr] at h1
              exact heq h1
        | none =>
          cases hr : rhs.evalPartial α with
          | none => simp [hl, hr] at h
          | some vt =>
            simp only [hl, hr] at h
            have hcase3 : ∀ {branches : List (Assignment ι)},
                trySolveSpecial α lhs vt = some branches →
                mapAppendSolved (fun β ↦ solveEquations rest μs β) branches = some D →
                (evalSolvedForm ρ D ↔
                  evalAssignment ρ α ∧
                  (∀ e ∈ EqAtom.mk lhs rhs :: rest, e.eval ρ) ∧
                  (∀ m ∈ μs, m.eval ρ)) := by
              intro branches hsp hm
              rw [mapAppendSolved_sound
                (P := fun β ↦ evalAssignment ρ β ∧ (∀ e' ∈ rest, e'.eval ρ) ∧
                  (∀ m ∈ μs, m.eval ρ))
                (fun β D' hD' ↦ ih rest.length hrest_lt rest β hD' rfl) hm]
              have hbr : (∃ β ∈ branches, evalAssignment ρ β ∧
                  (∀ e' ∈ rest, e'.eval ρ) ∧ (∀ m ∈ μs, m.eval ρ)) ↔
                  (∃ β ∈ branches, evalAssignment ρ β) ∧
                  (∀ e' ∈ rest, e'.eval ρ) ∧ (∀ m ∈ μs, m.eval ρ) := by
                constructor
                · rintro ⟨β, hβ, h1, h2, h3⟩; exact ⟨⟨β, hβ, h1⟩, h2, h3⟩
                · rintro ⟨⟨β, hβ, h1⟩, h2, h3⟩; exact ⟨β, hβ, h1, h2, h3⟩
              rw [hbr, trySolveSpecial_sound hsp ρ]
              simp only [List.mem_cons, forall_eq_or_imp]
              constructor
              · rintro ⟨⟨hα, hlhs⟩, hrest, hμs⟩
                refine ⟨hα, ⟨?_, hrest⟩, hμs⟩
                rw [EqAtom.eval_iff, hlhs, CoeffTerm.evalPartial_eq_some hα hr]
              · rintro ⟨hα, ⟨he, hrest⟩, hμs⟩
                rw [EqAtom.eval_iff, CoeffTerm.evalPartial_eq_some hα hr] at he
                exact ⟨⟨hα, he⟩, hrest, hμs⟩
            cases lhs with
            | var c =>
              simp only at h
              rw [ih rest.length hrest_lt rest (⟨c, vt⟩ :: α) h rfl]
              simp only [evalAssignment_cons, AssignmentAtom.eval_iff, List.mem_cons,
                forall_eq_or_imp]
              constructor
              · rintro ⟨⟨hc, hα⟩, hrest, hμs⟩
                refine ⟨hα, ⟨?_, hrest⟩, hμs⟩
                rw [EqAtom.eval_iff, CoeffTerm.eval_var,
                  CoeffTerm.evalPartial_eq_some hα hr, hc]
              · rintro ⟨hα, ⟨he, hrest⟩, hμs⟩
                rw [EqAtom.eval_iff, CoeffTerm.eval_var,
                  CoeffTerm.evalPartial_eq_some hα hr] at he
                exact ⟨⟨he, hα⟩, hrest, hμs⟩
            | add l₁ l₂ =>
              cases hsp : trySolveSpecial α (.add l₁ l₂) vt with
              | some branches =>
                simp only [hsp] at h
                exact hcase3 hsp h
              | none =>
                simp only [hsp] at h
                cases l₁ with
                | var c =>
                  cases l₂ with
                  | mul s₁ m₂ =>
                    cases m₂ with
                    | var d =>
                      by_cases hcd : c = d
                      · simp [hcd] at h
                      · simp only [ne_eq, hcd, not_false_eq_true, ↓reduceIte] at h
                        cases hlc : lookupAssignment α c with
                        | some _ => simp [hlc] at h
                        | none =>
                          cases hld : lookupAssignment α d with
                          | some _ => simp [hlc, hld] at h
                          | none =>
                            cases hs₁ : s₁.evalPartial α with
                            | none => simp [hlc, hld, hs₁] at h
                            | some v₁ =>
                              simp only [hlc, hld, hs₁] at h
                              cases hpart : extractPartnerEq α c d rest with
                              | none => simp [hpart] at h
                              | some p =>
                                rcases p with ⟨vt', rest'⟩
                                simp only [hpart] at h
                                have hlt' : rest'.length < n := by
                                  have hlen := extractPartnerEq_length hpart
                                  rw [← hn]
                                  simp only [List.length_cons]
                                  omega
                                by_cases hv₁ : v₁ = 1
                                · simp only [decideReal_pos hv₁, ↓reduceIte] at h
                                  by_cases hvt : vt = vt'
                                  · simp [decideReal_pos hvt] at h
                                  · simp only [decideReal_neg hvt, Bool.false_eq_true, ↓reduceIte,
                                      Option.some.injEq] at h
                                    subst h
                                    simp only [evalSolvedForm_nil, false_iff, not_and,
                                      List.mem_cons, forall_eq_or_imp]
                                    intro hα ⟨he1, hrest⟩ _
                                    have hp := (extractPartnerEq_eval hα hpart).mp hrest
                                    rw [EqAtom.eval_iff, CoeffTerm.eval_add,
                                      CoeffTerm.eval_var, CoeffTerm.eval_mul, CoeffTerm.eval_var,
                                      CoeffTerm.evalPartial_eq_some hα hs₁,
                                      CoeffTerm.evalPartial_eq_some hα hr, hv₁, one_mul] at he1
                                    exact hvt (he1.symm.trans hp.1)
                                · simp only [decideReal_neg hv₁, Bool.false_eq_true,
                                    ↓reduceIte] at h
                                  have hsub_ne : v₁ - 1 ≠ 0 := sub_ne_zero.mpr hv₁
                                  set vd := (vt - vt') / (v₁ - 1)
                                  set vc := vt' - vd
                                  rw [ih rest'.length hlt' rest' (⟨c, vc⟩ :: ⟨d, vd⟩ :: α) h rfl]
                                  simp only [evalAssignment_cons, AssignmentAtom.eval_iff,
                                    List.mem_cons, forall_eq_or_imp]
                                  constructor
                                  · rintro ⟨⟨hrc, hrd, hα⟩, hrest', hμs⟩
                                    refine ⟨hα, ⟨?_, (extractPartnerEq_eval hα hpart).mpr
                                      ⟨?_, hrest'⟩⟩, hμs⟩
                                    · rw [EqAtom.eval_iff, CoeffTerm.eval_add,
                                        CoeffTerm.eval_var, CoeffTerm.eval_mul, CoeffTerm.eval_var,
                                        CoeffTerm.evalPartial_eq_some hα hs₁,
                                        CoeffTerm.evalPartial_eq_some hα hr, hrc, hrd]
                                      have hmul : (v₁ - 1) * vd = vt - vt' :=
                                        mul_div_cancel₀ _ hsub_ne
                                      have hmul' : v₁ * vd - vd = vt - vt' := by linarith
                                      linarith [show vc = vt' - vd from rfl]
                                    · rw [hrc, hrd]; ring
                                  · rintro ⟨hα, ⟨he1, hrest⟩, hμs⟩
                                    rcases (extractPartnerEq_eval hα hpart).mp hrest with
                                      ⟨hcd_eq, hrest'⟩
                                    rw [EqAtom.eval_iff, CoeffTerm.eval_add,
                                      CoeffTerm.eval_var, CoeffTerm.eval_mul, CoeffTerm.eval_var,
                                      CoeffTerm.evalPartial_eq_some hα hs₁,
                                      CoeffTerm.evalPartial_eq_some hα hr] at he1
                                    have hrd : ρ d = vd :=
                                      (eq_div_iff hsub_ne).mpr (by linarith)
                                    have hrc : ρ c = vc := by
                                      have : vc = vt' - vd := rfl
                                      linarith
                                    exact ⟨⟨hrc, hrd, hα⟩, hrest', hμs⟩
                    | _ => simp at h
                  | _ => simp at h
                | _ => simp at h
            | const _ | neg _ | sub _ _ | mul _ _ | pow _ _ =>
              dsimp only at h
              split at h
              · rename_i branches hsp
                exact hcase3 hsp h
              · cases h

end EquationSolving

/-! ## Phase 1: Formula Decomposition and Top-Level Postprocessor (`main.tex:510-536`) -/

section Postprocessor

variable {ι : Type*} [DecidableEq ι]

/-- Total structural size of a list of formulas, used for termination of `decompose`. -/
def formulaListSize (φs : List (QFFormula ι)) : ℕ :=
  φs.foldr (fun φ acc ↦ φ.size + acc) 0

/-- Phase 1 of the postprocessor (`main.tex:510-536`): recursively splits conjunctions and
disjunctions, collects equality atoms into `ιs` and inequality atoms into `μs`, rejects
unsupported connectives, and hands off `(ιs.reverse, μs.reverse, [])` to Phase 2. -/
noncomputable def decompose (φs : List (QFFormula ι)) (ιs : List (EqAtom ι))
    (μs : List (IneqAtom ι)) : Option (SolvedForm ι) :=
  match φs with
  | [] => solveEquations ιs.reverse μs.reverse []
  | .and φ₁ φ₂ :: rest => decompose (φ₁ :: φ₂ :: rest) ιs μs
  | .or φ₁ φ₂ :: rest =>
    match decompose (φ₁ :: rest) ιs μs, decompose (φ₂ :: rest) ιs μs with
    | some d₁, some d₂ => some (d₁ ++ d₂)
    | _, _ => none
  | .eq s t :: rest => decompose rest (⟨s, t⟩ :: ιs) μs
  | .le s t :: rest => decompose rest ιs (⟨.le, s, t⟩ :: μs)
  | .ge s t :: rest => decompose rest ιs (⟨.ge, s, t⟩ :: μs)
  | .lt s t :: rest => decompose rest ιs (⟨.lt, s, t⟩ :: μs)
  | .gt s t :: rest => decompose rest ιs (⟨.gt, s, t⟩ :: μs)
  | .not _ :: _ => none
termination_by formulaListSize φs
decreasing_by
  all_goals simp [formulaListSize, QFFormula.size]
  omega

/-- Top-level postprocessor (`main.tex:510-516`): transforms a conjunctive list of quantifier-free
formulas `φs` into an equivalent solved form (or fails with `none`). -/
noncomputable def postprocess (φs : List (QFFormula ι)) : Option (SolvedForm ι) :=
  decompose φs [] []

/-- Soundness of Phase 1 (`decompose`, `main.tex:510-536`). -/
theorem decompose_sound (φs : List (QFFormula ι)) (ιs : List (EqAtom ι))
    (μs : List (IneqAtom ι)) {D : SolvedForm ι}
    (h : decompose φs ιs μs = some D) (ρ : ι → ℝ) :
    evalSolvedForm ρ D ↔
      (∀ φ ∈ φs, φ.eval ρ) ∧ (∀ e ∈ ιs, e.eval ρ) ∧ (∀ m ∈ μs, m.eval ρ) := by
  induction hn : formulaListSize φs using Nat.strong_induction_on generalizing φs ιs μs D with
  | _ n ih =>
    cases φs with
    | nil =>
      rw [decompose] at h
      rw [solveEquations_sound ιs.reverse μs.reverse [] h ρ]
      simp [List.mem_reverse]
    | cons φ rest =>
      cases φ with
      | and φ₁ φ₂ =>
        rw [decompose] at h
        have hlt : formulaListSize (φ₁ :: φ₂ :: rest) < n := by
          rw [← hn]; simp [formulaListSize, QFFormula.size]; omega
        rw [ih _ hlt (φ₁ :: φ₂ :: rest) ιs μs h rfl]
        simp only [List.mem_cons, forall_eq_or_imp, QFFormula.eval]
        tauto
      | or φ₁ φ₂ =>
        rw [decompose] at h
        have hlt₁ : formulaListSize (φ₁ :: rest) < n := by
          rw [← hn]; simp [formulaListSize, QFFormula.size]
        have hlt₂ : formulaListSize (φ₂ :: rest) < n := by
          rw [← hn]; simp [formulaListSize, QFFormula.size]
        cases h1 : decompose (φ₁ :: rest) ιs μs with
        | none => simp [h1] at h
        | some d₁ =>
          cases h2 : decompose (φ₂ :: rest) ιs μs with
          | none => simp [h1, h2] at h
          | some d₂ =>
            simp only [h1, h2, Option.some.injEq] at h
            subst h
            rw [evalSolvedForm_append,
              ih _ hlt₁ (φ₁ :: rest) ιs μs h1 rfl,
              ih _ hlt₂ (φ₂ :: rest) ιs μs h2 rfl]
            simp only [List.mem_cons, forall_eq_or_imp, QFFormula.eval]
            tauto
      | eq s t =>
        rw [decompose] at h
        have hlt : formulaListSize rest < n := by
          rw [← hn]; simp [formulaListSize, QFFormula.size]
        rw [ih _ hlt rest (⟨s, t⟩ :: ιs) μs h rfl]
        simp only [List.mem_cons, forall_eq_or_imp, QFFormula.eval, EqAtom.eval_iff]
        tauto
      | le s t =>
        rw [decompose] at h
        have hlt : formulaListSize rest < n := by
          rw [← hn]; simp [formulaListSize, QFFormula.size]
        rw [ih _ hlt rest ιs (⟨.le, s, t⟩ :: μs) h rfl]
        simp only [List.mem_cons, forall_eq_or_imp, QFFormula.eval, IneqAtom.eval]
        tauto
      | ge s t =>
        rw [decompose] at h
        have hlt : formulaListSize rest < n := by
          rw [← hn]; simp [formulaListSize, QFFormula.size]
        rw [ih _ hlt rest ιs (⟨.ge, s, t⟩ :: μs) h rfl]
        simp only [List.mem_cons, forall_eq_or_imp, QFFormula.eval, IneqAtom.eval]
        tauto
      | lt s t =>
        rw [decompose] at h
        have hlt : formulaListSize rest < n := by
          rw [← hn]; simp [formulaListSize, QFFormula.size]
        rw [ih _ hlt rest ιs (⟨.lt, s, t⟩ :: μs) h rfl]
        simp only [List.mem_cons, forall_eq_or_imp, QFFormula.eval, IneqAtom.eval]
        tauto
      | gt s t =>
        rw [decompose] at h
        have hlt : formulaListSize rest < n := by
          rw [← hn]; simp [formulaListSize, QFFormula.size]
        rw [ih _ hlt rest ιs (⟨.gt, s, t⟩ :: μs) h rfl]
        simp only [List.mem_cons, forall_eq_or_imp, QFFormula.eval, IneqAtom.eval]
        tauto
      | not φ₁ =>
        rw [decompose] at h
        cases h

/-- Main soundness theorem for the postprocessor (`main.tex:510-511, 526-592`):
whenever `postprocess φs` succeeds and returns a solved form `D`, `D` is logically equivalent
to the conjunction `∀ φ ∈ φs, φ.eval ρ` for every real valuation `ρ : ι → ℝ`. -/
theorem postprocess_sound {φs : List (QFFormula ι)} {D : SolvedForm ι}
    (h : postprocess φs = some D) (ρ : ι → ℝ) :
    evalSolvedForm ρ D ↔ ∀ φ ∈ φs, φ.eval ρ := by
  have hdec := decompose_sound φs [] [] h ρ
  simpa using hdec

end Postprocessor

/-! ## Verified Executions and Failure Examples from `main.tex` -/

section Examples

/-- Worked execution on Problem U91 Z3 QE output (`main.tex:486-488`):
`a = 1 ∧ (b = 0 ∨ b = 1)` postprocesses to the two-disjunct solved form
`(a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1)`. -/
theorem postprocess_u91_z3 :
    postprocess (ι := Fin 2)
      [.eq (.var 0) (.const 1),
       .or (.eq (.var 1) (.const 0)) (.eq (.var 1) (.const 1))] =
    some [[⟨1, 0⟩, ⟨0, 1⟩], [⟨1, 1⟩, ⟨0, 1⟩]] := by
  simp [postprocess, decompose, solveEquations_cons, solveEquations_nil, lookupAssignment,
    CoeffTerm.evalPartial, evalIneqs]

/-- Worked execution on Problem U91 Tarski QE output (`main.tex:490-491`):
`-1 + a = 0 ∧ b ≥ 0 ∧ -1 + b ≤ 0 ∧ (b = 0 ∨ -1 + b = 0)` postprocesses to
`(a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1)`. -/
theorem postprocess_u91_tarski :
    postprocess (ι := Fin 2)
      [.eq (.add (.const (-1)) (.var 0)) (.const 0),
       .ge (.var 1) (.const 0),
       .le (.add (.const (-1)) (.var 1)) (.const 0),
       .or (.eq (.var 1) (.const 0)) (.eq (.add (.const (-1)) (.var 1)) (.const 0))] =
    some [[⟨1, 0⟩, ⟨0, 1⟩], [⟨1, 1⟩, ⟨0, 1⟩]] := by
  have hsub : (0 : ℝ) - -1 = 1 := by norm_num
  simp [postprocess, decompose, solveEquations_cons, solveEquations_nil, lookupAssignment,
    CoeffTerm.evalPartial, trySolveSpecial, tryAddRight, mapAppendSolved, evalIneqs,
    IneqAtom.evalPartial, hsub]

/-- Worked execution on Problem U3 QE output (`main.tex:498-501`):
`-1 + a = 0` over `(a, b)` postprocesses to `[a = 1]` with `b` unconstrained. -/
theorem postprocess_u3 :
    postprocess (ι := Fin 2) [.eq (.add (.const (-1)) (.var 0)) (.const 0)] =
      some [[⟨0, 1⟩]] := by
  have hsub : (0 : ℝ) - -1 = 1 := by norm_num
  simp [postprocess, decompose, solveEquations_cons, solveEquations_nil, lookupAssignment,
    CoeffTerm.evalPartial, trySolveSpecial, tryAddRight, mapAppendSolved, evalIneqs, hsub]

/-- Worked execution on Problem C1 QE output (`main.tex:618`):
`-1 + a = 0` over `(a)` postprocesses to `[a = 1]`. -/
theorem postprocess_c1 :
    postprocess (ι := Fin 1) [.eq (.add (.const (-1)) (.var 0)) (.const 0)] =
      some [[⟨0, 1⟩]] := by
  have hsub : (0 : ℝ) - -1 = 1 := by norm_num
  simp [postprocess, decompose, solveEquations_cons, solveEquations_nil, lookupAssignment,
    CoeffTerm.evalPartial, trySolveSpecial, tryAddRight, mapAppendSolved, evalIneqs, hsub]

/-- Worked execution on branching quadratic equation `c ^ 2 = 1` (`main.tex:534`):
produces the two-disjunct solved form `(c = 1) ∨ (c = -1)`. -/
theorem postprocess_sq_eq_one :
    postprocess (ι := Fin 1) [.eq (.pow (.var 0) 2) (.const 1)] =
      some [[⟨0, 1⟩], [⟨0, -1⟩]] := by
  have hlt : decideReal ((1 : ℝ) < 0) = false := decideReal_neg (by norm_num)
  simp [postprocess, decompose, solveEquations_cons, solveEquations_nil, lookupAssignment,
    CoeffTerm.evalPartial, trySolveSpecial, tryAddRight, tryAddLeft, trySubLeft, trySubRight,
    tryAddMul, trySquare, squareBranches, mapAppendSolved, evalIneqs, hlt]

/-- Worked execution exercising Case 4 (`main.tex:575-583`):
the linear system `c + 2 * d = 5 ∧ c + d = 3` postprocesses to `c = 1 ∧ d = 2`. -/
theorem postprocess_case4_linear_system :
    postprocess (ι := Fin 2)
      [.eq (.add (.var 0) (.mul (.const 2) (.var 1))) (.const 5),
       .eq (.add (.var 0) (.var 1)) (.const 3)] =
      some [[⟨0, 1⟩, ⟨1, 2⟩]] := by
  have hd : ((5 : ℝ) - 3) / (2 - 1) = 2 := by norm_num
  have h32 : (3 : ℝ) - 2 = 1 := by norm_num
  simp [postprocess, decompose, solveEquations_cons, solveEquations_nil, lookupAssignment,
    CoeffTerm.evalPartial, trySolveSpecial, tryAddRight, tryAddLeft, trySubLeft, trySubRight,
    tryAddMul, trySquare, extractPartnerEq, matchPartnerEq, evalIneqs, hd, h32]

/-- Worked execution for unsatisfiable inequalities (`main.tex:532-533, 591`):
`a = 1 ∧ a < 0` postprocesses to `⊥` (empty solved form `[]`). -/
theorem postprocess_unsat_ineq :
    postprocess (ι := Fin 1) [.eq (.var 0) (.const 1), .lt (.var 0) (.const 0)] =
      some [] := by
  have hlt : decideReal ((1 : ℝ) < 0) = false := decideReal_neg (by norm_num)
  simp [postprocess, decompose, solveEquations_cons, solveEquations_nil, lookupAssignment,
    CoeffTerm.evalPartial, evalIneqs, IneqAtom.evalPartial, hlt]

/-- Explicit failure example 1 from `main.tex:597`: `c ^ 3 = 1` fails to produce a solved form. -/
theorem postprocess_cube_fails :
    postprocess (ι := Fin 1) [.eq (.pow (.var 0) 3) (.const 1)] = none := by
  simp [postprocess, decompose, solveEquations_cons, lookupAssignment, CoeffTerm.evalPartial,
    trySolveSpecial, tryAddRight, tryAddLeft, trySubLeft, trySubRight, tryAddMul, trySquare]

/-- Explicit failure example 2 from `main.tex:597`: `2 * c + d = 2 ∧ c + d = 1` fails to
produce a solved form. -/
theorem postprocess_two_c_plus_d_fails :
    postprocess (ι := Fin 2)
      [.eq (.add (.mul (.const 2) (.var 0)) (.var 1)) (.const 2),
       .eq (.add (.var 0) (.var 1)) (.const 1)] = none := by
  simp [postprocess, decompose, solveEquations_cons, lookupAssignment, CoeffTerm.evalPartial,
    trySolveSpecial, tryAddRight, tryAddLeft, trySubLeft, trySubRight, tryAddMul, trySquare]

/-- Unsupported connective failure (`main.tex:525`): negation causes the postprocessor to fail. -/
theorem postprocess_not_fails :
    postprocess (ι := Fin 1) [.not (.eq (.var 0) (.const 0))] = none := by
  simp [postprocess, decompose]

end Examples

end Papers.arxiv_2404_12048
