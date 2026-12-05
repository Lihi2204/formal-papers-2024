module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Paolo Zuliani, Sadegh
   Soudjani, "Automated Verification of Silq Quantum Programs using SMT Solvers",
   arXiv:2406.03119, https://arxiv.org/abs/2406.03119, DOI:
   https://doi.org/10.1109/QSW62656.2024.00027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The QRAM Program Model and Quantum-Controlled Operational Semantics

This module formalizes Section 4.1 of Marco Lewis, Paolo Zuliani, and Sadegh Soudjani,
*Automated Verification of Silq Quantum Programs using SMT Solvers* (`arXiv:2406.03119`):
- Definition 2 (`main.tex:388-390`): registers `R = (x, s, ver)`.
- Definition 3 (`main.tex:391-393, 395, 479`): memories `M : Var → Option (Register Var)` with
  empty memory `M_e`, update `M[x ↦ R]`, SSA version bumping, and deletion.
- Definition 4 (`main.tex:407-415`): unary and binary operation instructions `OP`.
- Definition 5 (`main.tex:424-431, 443`): quantum instructions `QINST` (`QINIT`, `QOP`,
  `QMEAS`, `SKIP`).
- Definition 6 (`main.tex:433-441, 443`): classical instructions `CINST` (`CSET` constant,
  `CSET` operation, `CMEAS`, `RETURN`, `SKIP`).
- Controls `CTRL` / `Γ` (`main.tex:446-453`) and QRAM program models as sequences of tuples
  `(QINST, M_q, CINST, M_c, Γ)` (`main.tex:455-469`), plus Example 1 (`main.tex:470-480`).
- Operational semantics on `Cslib.Quantum.Qubits n` via block-preserving controlled unitaries
  (`controlledUnitary`, `controlledPhase`) and a step relation `QRAMStep` / `QRAMExec`.

## Main definitions

* `Papers.arxiv_2406_03119.Register`: SSA register `(var, size, version)` (Definition 2).
* `Papers.arxiv_2406_03119.Memory`: partial mapping from variables to registers (Definition 3).
* `Papers.arxiv_2406_03119.OpInst`: unary/binary operation instruction (Definition 4).
* `Papers.arxiv_2406_03119.QInst`, `Papers.arxiv_2406_03119.CInst`: quantum and classical
  instructions with `skip` (Definitions 5 and 6).
* `Papers.arxiv_2406_03119.QRAMTuple`, `Papers.arxiv_2406_03119.QRAMProgram`: QRAM program
  model tuples and sequences (`main.tex:455-469`).
* `Papers.arxiv_2406_03119.controlledUnitary`, `Papers.arxiv_2406_03119.controlledPhase`:
  unitary quantum-controlled operations on `Cslib.Quantum.Qubits n`.
* `Papers.arxiv_2406_03119.QRAMStep`, `Papers.arxiv_2406_03119.QRAMExec`: operational
  semantics for executable QRAM programs parameterized by a measurement-outcome admissibility
  predicate.

## Main results

* `Papers.arxiv_2406_03119.controlledMatrix_mem_unitaryGroup`: any unitary matrix preserving
  a basis predicate `P` yields a unitary controlled operator.
* `Papers.arxiv_2406_03119.controlledPhase_pi_eval_apply`: controlling a `phase(π)` gate by
  `P` multiplies each basis state `|x⟩` by `(-1)^{P x}`.
* `Papers.arxiv_2406_03119.pi_smul_one_not_mem_unitaryGroup` and
  `Papers.arxiv_2406_03119.exp_pi_mul_I_smul_one_mem_unitaryGroup`: witnesses for the
  Example 1 (`main.tex:475`) phase notation note (`π I ⊗ I` vs `e^{iπ} (I ⊗ I)`).
* `Papers.arxiv_2406_03119.QRAMExec.norm_eq_one`: unitarity invariant of QRAM execution.
-/

public section

namespace Papers.arxiv_2406_03119

open Cslib.Quantum Cslib.BitString Matrix Finset

universe u v w

/-! ### Registers and Memories (Definitions 2 and 3, `main.tex:386-403`) -/

/-- **Definition 2 (`main.tex:388-390`):**
A register is a triple `(var, size, version)` recording a variable symbol `var`, its bit/qubit
width `size`, and its SSA version number `version`. -/
@[ext]
structure Register (Var : Type u) where
  /-- Variable symbol tracked by the register. -/
  var : Var
  /-- Number of bits or qubits required to represent `var`. -/
  size : ℕ
  /-- Static Single Assignment (SSA) version counter. -/
  version : ℕ
  deriving DecidableEq, Repr

/-- Increment a register's SSA version counter by `1` (`main.tex:395-398`). -/
def Register.bumpVersion {Var : Type u} (r : Register Var) : Register Var :=
  { r with version := r.version + 1 }

@[simp] theorem Register.bumpVersion_var {Var : Type u} (r : Register Var) :
    r.bumpVersion.var = r.var := by
  rfl

@[simp] theorem Register.bumpVersion_size {Var : Type u} (r : Register Var) :
    r.bumpVersion.size = r.size := by
  rfl

@[simp] theorem Register.bumpVersion_version {Var : Type u} (r : Register Var) :
    r.bumpVersion.version = r.version + 1 := by
  rfl

/-- **Definition 3 (`main.tex:391-393, 479`):**
A memory `M` is a partial mapping from variables to registers (`M(y) = ()` is `none`). -/
abbrev Memory (Var : Type u) := Var → Option (Register Var)

namespace Memory

variable {Var : Type u}

/-- The empty memory `M_e` mapping every variable to `none` (`main.tex:479`). -/
def empty : Memory Var := fun _ => none

@[simp] theorem empty_apply (x : Var) : (empty : Memory Var) x = none := by
  rfl

/-- Memory update `M[x ↦ r]` (`main.tex:479`). -/
def update [DecidableEq Var] (M : Memory Var) (x : Var) (r : Register Var) : Memory Var :=
  fun y => if y = x then some r else M y

@[simp] theorem update_self [DecidableEq Var] (M : Memory Var) (x : Var) (r : Register Var) :
    M.update x r x = some r := by
  simp [update]

theorem update_ne [DecidableEq Var] (M : Memory Var) {x y : Var} (r : Register Var)
    (h : y ≠ x) : M.update x r y = M y := by
  simp [update, h]

/-- Initialize variable `x` with width `s` at SSA version `0`. -/
def initReg [DecidableEq Var] (M : Memory Var) (x : Var) (s : ℕ) : Memory Var :=
  M.update x ⟨x, s, 0⟩

/-- Increment the SSA version of variable `x` if it is present in memory (`main.tex:395`). -/
def bump [DecidableEq Var] (M : Memory Var) (x : Var) : Memory Var :=
  match M x with
  | none => M
  | some r => M.update x r.bumpVersion

/-- Remove variable `x` from memory (e.g. from quantum memory upon measurement). -/
def erase [DecidableEq Var] (M : Memory Var) (x : Var) : Memory Var :=
  fun y => if y = x then none else M y

@[simp] theorem erase_self [DecidableEq Var] (M : Memory Var) (x : Var) :
    M.erase x x = none := by
  simp [erase]

theorem erase_ne [DecidableEq Var] (M : Memory Var) {x y : Var} (h : y ≠ x) :
    M.erase x y = M y := by
  simp [erase, h]

/-- A memory is consistent when every bound register carries the key variable's own name
(`main.tex:392`). -/
def IsConsistent (M : Memory Var) : Prop :=
  ∀ x r, M x = some r → r.var = x

theorem isConsistent_empty : (empty : Memory Var).IsConsistent := by
  intro x r h
  simp [empty] at h

theorem isConsistent_update [DecidableEq Var] {M : Memory Var} (hM : M.IsConsistent)
    {x : Var} {r : Register Var} (hr : r.var = x) :
    (M.update x r).IsConsistent := by
  intro y r' hy
  by_cases h : y = x
  · subst h
    simp only [update_self, Option.some.injEq] at hy
    rw [← hy, hr]
  · rw [update_ne _ _ h] at hy
    exact hM y r' hy

theorem isConsistent_initReg [DecidableEq Var] {M : Memory Var} (hM : M.IsConsistent)
    (x : Var) (s : ℕ) : (M.initReg x s).IsConsistent :=
  isConsistent_update hM rfl

theorem isConsistent_bump [DecidableEq Var] {M : Memory Var} (hM : M.IsConsistent) (x : Var) :
    (M.bump x).IsConsistent := by
  unfold bump
  cases hx : M x with
  | none => exact hM
  | some r => exact isConsistent_update hM (hM x r hx)

theorem isConsistent_erase [DecidableEq Var] {M : Memory Var} (hM : M.IsConsistent) (x : Var) :
    (M.erase x).IsConsistent := by
  intro y r hy
  by_cases h : y = x
  · subst h
    simp at hy
  · rw [erase_ne _ h] at hy
    exact hM y r hy

/-- SSA version monotonicity between two memory snapshots (`main.tex:397-398`). -/
def VersionLe (M₁ M₂ : Memory Var) : Prop :=
  ∀ x r₁ r₂, M₁ x = some r₁ → M₂ x = some r₂ → r₁.version ≤ r₂.version

theorem versionLe_refl (M : Memory Var) : M.VersionLe M := by
  intro x r₁ r₂ h₁ h₂
  rw [h₁] at h₂
  cases h₂
  exact le_rfl

theorem versionLe_bump [DecidableEq Var] (M : Memory Var) (x : Var) :
    M.VersionLe (M.bump x) := by
  intro y r₁ r₂ h₁ h₂
  unfold bump at h₂
  cases hx : M x with
  | none =>
    simp only [hx] at h₂
    rw [h₁] at h₂
    cases h₂
    exact le_rfl
  | some r =>
    simp only [hx] at h₂
    by_cases hyx : y = x
    · subst hyx
      rw [h₁] at hx
      cases hx
      simp only [update_self, Option.some.injEq] at h₂
      rw [← h₂]
      exact Nat.le_succ _
    · rw [update_ne _ _ hyx] at h₂
      rw [h₁] at h₂
      cases h₂
      exact le_rfl

theorem bump_version_gt [DecidableEq Var] {M : Memory Var} {x : Var} {r : Register Var}
    (hx : M x = some r) :
    ∃ r', M.bump x x = some r' ∧ r.version < r'.version := by
  refine ⟨r.bumpVersion, ?_, Nat.lt_succ_self _⟩
  simp [bump, hx]

end Memory

/-! ### Operations, Instructions, Controls, and QRAM Program Model (Definitions 4–6) -/

/-- **Definition 4 (`main.tex:407-415`):**
An operation instruction `OP ::= UNARY(◇, a) | BINARY(l, ★, r)`. -/
inductive OpInst (UnOp : Type u) (BinOp : Type v) (Arg : Type w) where
  /-- Unary operation `UNARY(op, arg)`. -/
  | unary (op : UnOp) (arg : Arg)
  /-- Binary operation `BINARY(lhs, op, rhs)`. -/
  | binary (lhs : Arg) (op : BinOp) (rhs : Arg)
  deriving DecidableEq, Repr

/-- Standard built-in unary operators (`main.tex:406, 448, 479`). -/
inductive StdUnOp where
  /-- Arithmetic negation (`-a`). -/
  | neg
  /-- Logical negation (`¬a`). -/
  | lnot
  /-- Square root (`sqrt(a)`). -/
  | sqrt
  /-- Named function / oracle application (`f(a)`). -/
  | fnApp (name : String)
  deriving DecidableEq, Repr

/-- Standard built-in binary operators (`main.tex:406, 448, 479`). -/
inductive StdBinOp where
  /-- Addition (`+`). -/
  | add
  /-- Subtraction (`-`). -/
  | sub
  /-- Multiplication (`*`). -/
  | mul
  /-- Inequality check (`≤`). -/
  | le
  /-- Strict inequality check (`<`). -/
  | lt
  /-- Equality check (`==`). -/
  | eq
  /-- Logical conjunction (`∧`). -/
  | land
  /-- Logical disjunction (`∨`). -/
  | lor
  deriving DecidableEq, Repr

/-- Logical-only unary operations permitted in a control `CTRL` (`main.tex:448`). -/
inductive CtrlUnOp where
  /-- Logical negation (`¬`). -/
  | lnot
  /-- Boolean predicate / oracle application (`f(x)`). -/
  | predApp (name : String)
  deriving DecidableEq, Repr

/-- Logical-only binary operations permitted in a control `CTRL` (`main.tex:448`). -/
inductive CtrlBinOp where
  /-- Inequality check (`≤`). -/
  | le
  /-- Strict inequality check (`<`). -/
  | lt
  /-- Equality check (`==`). -/
  | eq
  /-- Logical conjunction (`∧`). -/
  | land
  /-- Logical disjunction (`∨`). -/
  | lor
  deriving DecidableEq, Repr

/-- A syntactic control `CTRL` is an `OpInst` restricted to logical operations (`main.tex:448`). -/
abbrev ControlOp (Arg : Type w) := OpInst CtrlUnOp CtrlBinOp Arg

/-- Semantic evaluation of a syntactic control `ControlOp Arg` to a `Bool`, given an argument
evaluator `evalArg` and predicate interpretation `evalPred` (`main.tex:448, 479`). -/
def ControlOp.eval {Arg : Type w} (evalArg : Arg → ℤ) (evalPred : String → ℤ → Bool) :
    ControlOp Arg → Bool
  | .unary .lnot a => decide (evalArg a = 0)
  | .unary (.predApp name) a => evalPred name (evalArg a)
  | .binary l .le r => decide (evalArg l ≤ evalArg r)
  | .binary l .lt r => decide (evalArg l < evalArg r)
  | .binary l .eq r => decide (evalArg l = evalArg r)
  | .binary l .land r => decide (evalArg l ≠ 0) && decide (evalArg r ≠ 0)
  | .binary l .lor r => decide (evalArg l ≠ 0) || decide (evalArg r ≠ 0)

/-- Evaluating Example 1's control `BINARY(UNARY(f, x), ==, 1)` (`main.tex:479`) on a bit
string `x` yields `f x`. -/
theorem controlOp_eval_oracle_eq_one (f : (Fin 2 → Bool) → Bool) (x : Fin 2 → Bool) :
    ControlOp.eval (Arg := Option (Fin 2 → Bool))
      (fun a => match a with | none => 1 | some b => (f b).toNat)
      (fun _ _ => false)
      (.binary (some x) .eq none) = f x := by
  cases hf : f x <;> simp [ControlOp.eval, hf]

/-- **Definition 5 (`main.tex:424-431, 443`):**
The quantum instructions `QINST`, including `SKIP`. -/
inductive QInst (Var : Type u) (QVal : Type v) (UOp : Type w) where
  /-- No-op quantum instruction (`SKIP`). -/
  | skip
  /-- Initialize variable `var` with `qubits` qubits in state `initVal` (`QINIT(x, n, c)`). -/
  | qinit (var : Var) (qubits : ℕ) (initVal : QVal)
  /-- Unitary evolution of `var` using `unitary` (`QOP(U, x)`). -/
  | qop (unitary : UOp) (var : Var)
  /-- Measure quantum variable `var` (`QMEAS(x)`). -/
  | qmeas (var : Var)
  deriving DecidableEq, Repr

/-- **Definition 6 (`main.tex:433-441, 443`):**
The classical instructions `CINST`, including `SKIP`. -/
inductive CInst (Var : Type u) (CVal : Type v) (Op : Type w) where
  /-- No-op classical instruction (`SKIP`). -/
  | skip
  /-- Set classical variable `var` of width `bits` to constant `val` (`CSET(x, s, c)`). -/
  | csetVal (var : Var) (bits : ℕ) (val : CVal)
  /-- Set classical variable `var` of width `bits` to result of `op` (`CSET(x, s, OP)`). -/
  | csetOp (var : Var) (bits : ℕ) (op : Op)
  /-- Capture the result of a measurement in variable `var` (`CMEAS(x')`). -/
  | cmeas (var : Var)
  /-- Return a classical variable `var` (`RETURN(x)`). -/
  | ret (var : Var)
  deriving DecidableEq, Repr

/-- **QRAM Program Model tuple (`main.tex:458-461`):**
A 5-tuple `(QINST, M_q, CINST, M_c, Γ)` pairing quantum and classical instructions, the
post-instruction quantum and classical memories, and the active control stack `Γ`. -/
@[ext]
structure QRAMTuple (Var QVal UOp CVal Op Ctrl : Type*) where
  /-- Quantum instruction executed in this step. -/
  qinst : QInst Var QVal UOp
  /-- Quantum memory after executing this step. -/
  memQ : Memory Var
  /-- Classical instruction executed in this step. -/
  cinst : CInst Var CVal Op
  /-- Classical memory after executing this step. -/
  memC : Memory Var
  /-- Active list of classical and quantum controls `Γ`. -/
  controls : List Ctrl

/-- A **QRAM Program Model** is a finite sequence of QRAM tuples (`main.tex:456-461`). -/
abbrev QRAMProgram (Var QVal UOp CVal Op Ctrl : Type*) :=
  List (QRAMTuple Var QVal UOp CVal Op Ctrl)

/-- Well-formedness of a QRAM tuple (`main.tex:443-444, 463-465`):
at most one of `qinst` and `cinst` is non-`skip`, except for paired measurement
(`qmeas` with `cmeas`), and both memories are consistent. -/
def QRAMTuple.IsWellFormed {Var QVal UOp CVal Op Ctrl : Type*}
    (t : QRAMTuple Var QVal UOp CVal Op Ctrl) : Prop :=
  (t.qinst = .skip ∨ t.cinst = .skip ∨
      ((∃ x, t.qinst = .qmeas x) ∧ (∃ x', t.cinst = .cmeas x'))) ∧
    t.memQ.IsConsistent ∧ t.memC.IsConsistent

theorem QRAMTuple.isWellFormed_of_cskip {Var QVal UOp CVal Op Ctrl : Type*}
    {t : QRAMTuple Var QVal UOp CVal Op Ctrl}
    (hc : t.cinst = .skip) (hQ : t.memQ.IsConsistent) (hC : t.memC.IsConsistent) :
    t.IsWellFormed :=
  ⟨Or.inr (Or.inl hc), hQ, hC⟩

theorem QRAMTuple.isWellFormed_of_qskip {Var QVal UOp CVal Op Ctrl : Type*}
    {t : QRAMTuple Var QVal UOp CVal Op Ctrl}
    (hq : t.qinst = .skip) (hQ : t.memQ.IsConsistent) (hC : t.memC.IsConsistent) :
    t.IsWellFormed :=
  ⟨Or.inl hq, hQ, hC⟩

theorem QRAMTuple.isWellFormed_of_meas {Var QVal UOp CVal Op Ctrl : Type*}
    {t : QRAMTuple Var QVal UOp CVal Op Ctrl} {x x' : Var}
    (hq : t.qinst = .qmeas x) (hc : t.cinst = .cmeas x')
    (hQ : t.memQ.IsConsistent) (hC : t.memC.IsConsistent) :
    t.IsWellFormed :=
  ⟨Or.inr (Or.inr ⟨⟨x, hq⟩, ⟨x', hc⟩⟩), hQ, hC⟩

/-- A QRAM program model is well-formed if every tuple in the sequence is well-formed. -/
def QRAMProgram.IsWellFormed {Var QVal UOp CVal Op Ctrl : Type*}
    (P : QRAMProgram Var QVal UOp CVal Op Ctrl) : Prop :=
  ∀ t ∈ P, t.IsWellFormed

theorem QRAMProgram.isWellFormed_iff {Var QVal UOp CVal Op Ctrl : Type*}
    (P : QRAMProgram Var QVal UOp CVal Op Ctrl) :
    QRAMProgram.IsWellFormed P ↔ ∀ t ∈ P, t.IsWellFormed := by
  rfl

/-- A QRAM tuple maintains disjoint quantum and classical memory namespaces (`main.tex:400`). -/
def QRAMTuple.HasDisjointMemory {Var QVal UOp CVal Op Ctrl : Type*}
    (t : QRAMTuple Var QVal UOp CVal Op Ctrl) : Prop :=
  ∀ x, t.memQ x = none ∨ t.memC x = none

/-! ### Controlled Unitary Operators on `Cslib.Quantum.Qubits n` -/

section ControlledUnitaryBasic

variable {ι : Type*}

/-- A matrix `U` preserves a Boolean basis predicate `P` when it has zero matrix elements
between the `P = true` and `P = false` subspaces. -/
def PreservesPred (P : ι → Bool) (U : Matrix ι ι ℂ) : Prop :=
  ∀ y x, P y ≠ P x → U y x = 0

theorem preservesPred_iff {P : ι → Bool} {U : Matrix ι ι ℂ} :
    PreservesPred P U ↔ ∀ y x, P y ≠ P x → U y x = 0 := by
  rfl

theorem preservesPred_const_true (U : Matrix ι ι ℂ) :
    PreservesPred (fun _ => true) U := by
  intro y x hne
  exact absurd rfl hne

variable [DecidableEq ι]

/-- Quantum-controlled version of a matrix `U` gated by basis predicate `P`: acts as `U` on
the `P = true` subspace and as the identity on the `P = false` subspace (`main.tex:446-453`). -/
def controlledMatrix (P : ι → Bool) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun y x =>
    if P y ∧ P x then U y x
    else if y = x ∧ ¬ P x then 1
    else 0

theorem controlledMatrix_apply (P : ι → Bool) (U : Matrix ι ι ℂ) (y x : ι) :
    controlledMatrix P U y x =
      if P y ∧ P x then U y x else if y = x ∧ ¬ P x then 1 else 0 := by
  rfl

end ControlledUnitaryBasic

section ControlledUnitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Unitarity of quantum-controlled operations:**
If `U ∈ unitaryGroup ι ℂ` preserves the control predicate `P` (i.e. commutes with the control
projector), then `controlledMatrix P U` is unitary. -/
theorem controlledMatrix_mem_unitaryGroup {P : ι → Bool} {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hP : PreservesPred P U) :
    controlledMatrix P U ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, controlledMatrix_apply]
  by_cases hy : P y = true <;> by_cases hx : P x = true
  · have hmul := congrFun (congrFun hU y) x
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    simp only [Matrix.star_apply] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : P z = true
    · simp [hy, hx, hz]
    · have hne : P y ≠ P z := by simp [hy, hz]
      have hyz : y ≠ z := fun h => by subst h; exact hz hy
      simp [hy, hx, hz, hP y z hne, hyz]
  · have hyx : y ≠ x := fun h => by subst h; exact hx hy
    simp only [hyx, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : P z = true
    · simp [hy, hx, hz]
    · have hyz : y ≠ z := fun h => by subst h; exact hz hy
      simp [hy, hx, hz, hyz]
  · have hyx : y ≠ x := fun h => by subst h; exact hy hx
    simp only [hyx, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : P z = true
    · simp [hy, hx, hz]
    · have hxz : x ≠ z := fun h => by subst h; exact hz hx
      simp [hy, hx, hz, hxz]
  · have hsum : (∑ z : ι,
        (if P y = true ∧ P z = true then U y z else if y = z ∧ ¬ P z = true then 1 else 0) *
        star (if P x = true ∧ P z = true then U x z
          else if x = z ∧ ¬ P z = true then 1 else 0)) =
        ∑ z : ι, if z = y then (if x = y then (1 : ℂ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzy : z = y
      · subst hzy
        by_cases hxz : x = z <;> simp [hy, hx, hxz]
      · have hyz : y ≠ z := fun h => hzy h.symm
        simp [hy, hx, hyz, hzy]
    rw [hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h : y = x
    · subst h; simp
    · have h' : x ≠ y := fun hxy => h hxy.symm
      simp [h, h']

/-- The unitary operator `controlledUnitary P U hP` on `ι` gated by quantum control `P`. -/
def controlledUnitary (P : ι → Bool) (U : unitaryGroup ι ℂ)
    (hP : PreservesPred P (U : Matrix ι ι ℂ)) : unitaryGroup ι ℂ :=
  ⟨controlledMatrix P U, controlledMatrix_mem_unitaryGroup U.2 hP⟩

theorem controlledUnitary_apply (P : ι → Bool) (U : unitaryGroup ι ℂ)
    (hP : PreservesPred P (U : Matrix ι ι ℂ)) (y x : ι) :
    (controlledUnitary P U hP : Matrix ι ι ℂ) y x = controlledMatrix P U y x := by
  rfl

theorem controlledUnitary_true (U : unitaryGroup ι ℂ)
    (hP : PreservesPred (fun _ => true) (U : Matrix ι ι ℂ)) :
    controlledUnitary (fun _ => true) U hP = U := by
  ext y x
  rw [controlledUnitary_apply, controlledMatrix_apply]
  simp

theorem controlledUnitary_congr {P Q : ι → Bool} (hPQ : P = Q) (U : unitaryGroup ι ℂ)
    (hP : PreservesPred P (U : Matrix ι ι ℂ)) (hQ : PreservesPred Q (U : Matrix ι ι ℂ)) :
    controlledUnitary P U hP = controlledUnitary Q U hQ := by
  subst hPQ
  rfl

/-- Action of `controlledUnitary P U hP` on amplitudes: applies `U` on basis states satisfying
`P` and leaves basis states falsifying `P` unchanged. -/
theorem controlledUnitary_eval_apply (P : ι → Bool) (U : unitaryGroup ι ℂ)
    (hP : PreservesPred P (U : Matrix ι ι ℂ)) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (unitaryEquiv (controlledUnitary P U hP) ψ).ofLp y =
      if P y then ((U : Matrix ι ι ℂ) *ᵥ ψ.ofLp) y else ψ.ofLp y := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  change (∑ x : ι, controlledMatrix P U y x * ψ.ofLp x) = _
  by_cases hy : P y = true
  · simp only [hy, ↓reduceIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P x = true
    · simp [controlledMatrix_apply, hy, hx]
    · have hne : P y ≠ P x := by simp [hy, hx]
      have hyx : y ≠ x := fun h => by subst h; exact hx hy
      simp [controlledMatrix_apply, hy, hx, hP y x hne, hyx]
  · simp only [hy, Bool.false_eq_true, ↓reduceIte]
    have hsum : (∑ x : ι, controlledMatrix P U y x * ψ.ofLp x) =
        ∑ x : ι, if x = y then ψ.ofLp y else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxy : x = y
      · subst hxy
        simp [controlledMatrix_apply, hy]
      · have hyx : y ≠ x := fun h => hxy h.symm
        simp [controlledMatrix_apply, hy, hyx, hxy]
    rw [hsum, Finset.sum_ite_eq']
    simp

/-- Unitary global phase gate `e^{iθ} I` on `ι`. -/
noncomputable def globalPhase (θ : ℝ) : unitaryGroup ι ℂ :=
  ⟨Complex.exp (Complex.I * θ) • (1 : Matrix ι ι ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hnorm : Complex.exp (Complex.I * θ) *
        star (Complex.exp (Complex.I * θ)) = 1 := by
      change Complex.exp (Complex.I * θ) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = 1
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      hnorm, one_smul]⟩

theorem preservesPred_globalPhase (P : ι → Bool) (θ : ℝ) :
    PreservesPred P ((globalPhase θ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) := by
  intro y x hne
  have hyx : y ≠ x := fun h => hne (congrArg P h)
  change (Complex.exp (Complex.I * θ) • (1 : Matrix ι ι ℂ)) y x = 0
  simp [hyx]

/-- Controlled phase unitary `if P(x) { phase(θ); }` on `ι` (`main.tex:305, 475`). -/
noncomputable def controlledPhase (θ : ℝ) (P : ι → Bool) : unitaryGroup ι ℂ :=
  controlledUnitary P (globalPhase θ) (preservesPred_globalPhase P θ)

theorem controlledPhase_eq_controlledUnitary (θ : ℝ) (P : ι → Bool) :
    controlledPhase θ P = controlledUnitary P (globalPhase θ) (preservesPred_globalPhase P θ) := by
  rfl

/-- Action of `controlledPhase θ P` multiplies basis amplitude `|y⟩` by `e^{iθ}` if `P y`
and `1` otherwise. -/
theorem controlledPhase_eval_apply (θ : ℝ) (P : ι → Bool) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (unitaryEquiv (controlledPhase θ P) ψ).ofLp y =
      (if P y then Complex.exp (Complex.I * θ) else 1) * ψ.ofLp y := by
  rw [controlledPhase, controlledUnitary_eval_apply]
  by_cases hy : P y = true
  · simp only [hy, ↓reduceIte]
    change (((Complex.exp (Complex.I * θ) • (1 : Matrix ι ι ℂ)) *ᵥ ψ.ofLp) y) = _
    simp [Matrix.smul_mulVec]
  · simp [hy]

/-- Action of `controlledPhase π P` implements the exact `(-1)^{P y}` phase oracle
`if P(x) { phase(pi); }` (`main.tex:305`). -/
theorem controlledPhase_pi_eval_apply (P : ι → Bool) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (unitaryEquiv (controlledPhase Real.pi P) ψ).ofLp y =
      ((signVal (P y) : ℝ) : ℂ) * ψ.ofLp y := by
  rw [controlledPhase_eval_apply]
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  cases P y <;> simp [hexp]

/-! ### Formalization Note Witnesses for Example 1 (`main.tex:475`) -/

/-- **Formalization note witness (`main.tex:475`):**
In Example 1, the third tuple writes the phase gate shorthand `π I ⊗ I` for `phase(pi)`.
As a literal scalar matrix `π • I`, it is not unitary (since `π² ≠ 1`), whereas the
corresponding quantum phase gate `e^{iπ} • I = -I` is unitary. -/
theorem pi_smul_one_not_mem_unitaryGroup [Nonempty ι] :
    ((Real.pi : ℂ) • (1 : Matrix ι ι ℂ)) ∉ unitaryGroup ι ℂ := by
  intro hmem
  rw [Matrix.mem_unitaryGroup_iff] at hmem
  rw [star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at hmem
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hdiag := congrFun (congrFun hmem i₀) i₀
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.star_def, Complex.conj_ofReal] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.one_re] at hre
  have hge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith

/-- The phase-rotation operator `e^{iπ} • I` corresponding to `phase(pi)` in Figure 2
(`main.tex:305`) is unitary on every finite basis `ι`. -/
theorem exp_pi_mul_I_smul_one_mem_unitaryGroup :
    (Complex.exp (Complex.I * Real.pi) • (1 : Matrix ι ι ℂ)) ∈ unitaryGroup ι ℂ :=
  (globalPhase (ι := ι) Real.pi).2

end ControlledUnitary

/-! ### Executable QRAM Semantics (`main.tex:455-469`) -/

/-- A control entry in an executable `n`-qubit QRAM model is either a classical predicate on
the classical store `Var → ℤ` or a quantum predicate on computational basis states
`Fin n → Bool` (`main.tex:446-453`). -/
inductive ExecControl (n : ℕ) (Var : Type*) where
  /-- Classical `if` condition evaluated on the classical store. -/
  | classical (pred : (Var → ℤ) → Prop)
  /-- Quantum `if` condition evaluated on computational basis states. -/
  | quantum (pred : (Fin n → Bool) → Bool)

/-- Conjunction of all classical controls in a control stack `Γ`. -/
def ExecControl.allClassical {n : ℕ} {Var : Type*} (Γ : List (ExecControl n Var))
    (σ : Var → ℤ) : Prop :=
  ∀ c ∈ Γ, match c with
    | .classical p => p σ
    | .quantum _ => True

theorem ExecControl.allClassical_nil {n : ℕ} {Var : Type*} (σ : Var → ℤ) :
    ExecControl.allClassical ([] : List (ExecControl n Var)) σ := by
  intro c hc
  cases hc

theorem ExecControl.allClassical_cons_quantum {n : ℕ} {Var : Type*}
    (q : (Fin n → Bool) → Bool) (Γ : List (ExecControl n Var)) (σ : Var → ℤ) :
    ExecControl.allClassical (.quantum q :: Γ) σ ↔ ExecControl.allClassical Γ σ := by
  constructor
  · intro h c hc
    exact h c (List.mem_cons_of_mem _ hc)
  · intro h c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · trivial
    · exact h c hc'

/-- Conjunction of all quantum controls in a control stack `Γ`. -/
def ExecControl.allQuantum {n : ℕ} {Var : Type*} (Γ : List (ExecControl n Var))
    (b : Fin n → Bool) : Bool :=
  Γ.foldr (fun c acc => match c with
    | .classical _ => acc
    | .quantum q => q b && acc) true

theorem ExecControl.allQuantum_nil {n : ℕ} {Var : Type*} (b : Fin n → Bool) :
    ExecControl.allQuantum ([] : List (ExecControl n Var)) b = true := by
  rfl

theorem ExecControl.allQuantum_cons_quantum {n : ℕ} {Var : Type*}
    (q : (Fin n → Bool) → Bool) (Γ : List (ExecControl n Var)) (b : Fin n → Bool) :
    ExecControl.allQuantum (.quantum q :: Γ) b = (q b && ExecControl.allQuantum Γ b) := by
  rfl

theorem ExecControl.allQuantum_cons_classical {n : ℕ} {Var : Type*}
    (p : (Var → ℤ) → Prop) (Γ : List (ExecControl n Var)) (b : Fin n → Bool) :
    ExecControl.allQuantum (.classical p :: Γ) b = ExecControl.allQuantum Γ b := by
  rfl

/-- Runtime state of an `n`-qubit QRAM execution: quantum state vector in `Qubits n`,
classical variable store `Var → ℤ`, and optional returned classical value. -/
@[ext]
structure QRAMState (n : ℕ) (Var : Type*) where
  /-- Current `n`-qubit quantum state vector. -/
  qstate : Qubits n
  /-- Current classical variable assignment. -/
  cstore : Var → ℤ
  /-- Classical return value once `RETURN` has executed. -/
  retVal : Option ℤ

/-- An executable `n`-qubit QRAM tuple with unitary quantum operations, integer classical
values, and classical/quantum controls. -/
abbrev ExecQTuple (n : ℕ) (Var : Type*) :=
  QRAMTuple Var (Fin n → Bool) (unitaryGroup (Fin n → Bool) ℂ) ℤ ((Var → ℤ) → ℤ)
    (ExecControl n Var)

/-- Executable `n`-qubit QRAM program model. -/
abbrev ExecQRAMProgram (n : ℕ) (Var : Type*) := List (ExecQTuple n Var)

/-- Single-step operational semantics of an executable QRAM tuple, parameterized by a
measurement-outcome admissibility predicate `allowMeas : Qubits n → (Fin n → Bool) → Prop`
(instantiated in `SilSpeq.lean` by the measurement flag `rand`, `cert`, or `whp(x)`). -/
inductive QRAMStep {n : ℕ} {Var : Type*} [DecidableEq Var]
    (allowMeas : Qubits n → (Fin n → Bool) → Prop) :
    ExecQTuple n Var → QRAMState n Var → QRAMState n Var → Prop where
  /-- Classical control guard is false: the tuple acts as a no-op. -/
  | ctrlFalse {t : ExecQTuple n Var} {s : QRAMState n Var}
      (h : ¬ ExecControl.allClassical t.controls s.cstore) :
      QRAMStep allowMeas t s s
  /-- Both instructions are `SKIP`. -/
  | skip {t : ExecQTuple n Var} {s : QRAMState n Var}
      (hc : ExecControl.allClassical t.controls s.cstore)
      (hq : t.qinst = .skip) (hcs : t.cinst = .skip) :
      QRAMStep allowMeas t s s
  /-- Quantum initialization `QINIT(x, m, b)` sets the quantum state to `|b⟩`. -/
  | qinit {t : ExecQTuple n Var} {s : QRAMState n Var} {x : Var} {m : ℕ} {b : Fin n → Bool}
      (hc : ExecControl.allClassical t.controls s.cstore)
      (hq : t.qinst = .qinit x m b) (hcs : t.cinst = .skip) :
      QRAMStep allowMeas t s { s with qstate := ket b }
  /-- Controlled quantum unitary evolution `QOP(U, x)` under quantum control stack `Γ`. -/
  | qop {t : ExecQTuple n Var} {s : QRAMState n Var}
      {U : unitaryGroup (Fin n → Bool) ℂ} {x : Var}
      (hc : ExecControl.allClassical t.controls s.cstore)
      (hq : t.qinst = .qop U x) (hcs : t.cinst = .skip)
      (hP : PreservesPred (ExecControl.allQuantum t.controls) (U : Matrix _ _ ℂ)) :
      QRAMStep allowMeas t s
        { s with qstate := unitaryEquiv (controlledUnitary _ U hP) s.qstate }
  /-- Paired computational-basis measurement `QMEAS(x)` / `CMEAS(x')`: collapses the quantum
  state to `|b⟩` for an outcome `b` satisfying `allowMeas s.qstate b`, and stores the unsigned
  integer encoding `Cslib.BitString.equivFin n b` in classical variable `x'`. -/
  | meas {t : ExecQTuple n Var} {s : QRAMState n Var} {x x' : Var} {b : Fin n → Bool}
      (hc : ExecControl.allClassical t.controls s.cstore)
      (hq : t.qinst = .qmeas x) (hcs : t.cinst = .cmeas x')
      (hallow : allowMeas s.qstate b) :
      QRAMStep allowMeas t s
        { qstate := ket b
          cstore := Function.update s.cstore x' (Cslib.BitString.equivFin n b : ℕ)
          retVal := s.retVal }
  /-- Classical constant assignment `CSET(x, s, c)`. -/
  | csetVal {t : ExecQTuple n Var} {s : QRAMState n Var} {x : Var} {bits : ℕ} {v : ℤ}
      (hc : ExecControl.allClassical t.controls s.cstore)
      (hq : t.qinst = .skip) (hcs : t.cinst = .csetVal x bits v) :
      QRAMStep allowMeas t s { s with cstore := Function.update s.cstore x v }
  /-- Classical operation assignment `CSET(x, s, op)`. -/
  | csetOp {t : ExecQTuple n Var} {s : QRAMState n Var} {x : Var} {bits : ℕ}
      {op : (Var → ℤ) → ℤ}
      (hc : ExecControl.allClassical t.controls s.cstore)
      (hq : t.qinst = .skip) (hcs : t.cinst = .csetOp x bits op) :
      QRAMStep allowMeas t s { s with cstore := Function.update s.cstore x (op s.cstore) }
  /-- Classical return `RETURN(x)` records `s.cstore x` as the program output. -/
  | ret {t : ExecQTuple n Var} {s : QRAMState n Var} {x : Var}
      (hc : ExecControl.allClassical t.controls s.cstore)
      (hq : t.qinst = .skip) (hcs : t.cinst = .ret x) :
      QRAMStep allowMeas t s { s with retVal := some (s.cstore x) }

/-- Multi-step big-step execution of an executable QRAM program sequence. -/
inductive QRAMExec {n : ℕ} {Var : Type*} [DecidableEq Var]
    (allowMeas : Qubits n → (Fin n → Bool) → Prop) :
    ExecQRAMProgram n Var → QRAMState n Var → QRAMState n Var → Prop where
  /-- Empty program leaves the state unchanged. -/
  | nil (s : QRAMState n Var) : QRAMExec allowMeas [] s s
  /-- Sequential composition of one tuple step followed by the remaining program. -/
  | cons {t : ExecQTuple n Var} {P : ExecQRAMProgram n Var}
      {s₁ s₂ s₃ : QRAMState n Var}
      (hstep : QRAMStep allowMeas t s₁ s₂)
      (hrest : QRAMExec allowMeas P s₂ s₃) :
      QRAMExec allowMeas (t :: P) s₁ s₃

/-- Every single QRAM step preserves unit norm of the quantum state vector. -/
theorem QRAMStep.norm_eq_one {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {t : ExecQTuple n Var} {s₁ s₂ : QRAMState n Var}
    (hstep : QRAMStep allowMeas t s₁ s₂) (hnorm : ‖s₁.qstate‖ = 1) :
    ‖s₂.qstate‖ = 1 := by
  cases hstep with
  | ctrlFalse _ | skip _ _ _ | csetVal _ _ _ | csetOp _ _ _ | ret _ _ _ =>
    exact hnorm
  | qinit _ _ _ =>
    exact norm_ket _
  | qop _ _ _ _ =>
    simpa using hnorm
  | meas _ _ _ _ =>
    exact norm_ket _

/-- Every multi-step QRAM execution preserves unit norm of the quantum state vector. -/
theorem QRAMExec.norm_eq_one {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {P : ExecQRAMProgram n Var} {s₁ s₂ : QRAMState n Var}
    (hexec : QRAMExec allowMeas P s₁ s₂) (hnorm : ‖s₁.qstate‖ = 1) :
    ‖s₂.qstate‖ = 1 := by
  induction hexec with
  | nil _ => exact hnorm
  | cons hstep _ ih => exact ih (hstep.norm_eq_one hnorm)

/-- Concatenation of two QRAM program executions. -/
theorem QRAMExec.append {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {P₁ P₂ : ExecQRAMProgram n Var} {s₁ s₂ s₃ : QRAMState n Var}
    (h₁ : QRAMExec allowMeas P₁ s₁ s₂) (h₂ : QRAMExec allowMeas P₂ s₂ s₃) :
    QRAMExec allowMeas (P₁ ++ P₂) s₁ s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Inversion lemma for `QRAMStep` on a `QINIT` tuple whose classical controls hold. -/
theorem QRAMStep.inv_qinit {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {t : ExecQTuple n Var} {s₁ s₂ : QRAMState n Var} {x : Var} {m : ℕ} {b : Fin n → Bool}
    (hstep : QRAMStep allowMeas t s₁ s₂)
    (hc : ExecControl.allClassical t.controls s₁.cstore)
    (hq : t.qinst = .qinit x m b) :
    s₂ = { s₁ with qstate := ket b } := by
  cases hstep with
  | ctrlFalse h => exact absurd hc h
  | qinit _ hq' _ =>
    rw [hq] at hq'
    simp only [QInst.qinit.injEq] at hq'
    rcases hq' with ⟨_, _, rfl⟩
    rfl
  | skip _ hq' _ | qop _ hq' _ _ | meas _ hq' _ _ | csetVal _ hq' _ | csetOp _ hq' _
    | ret _ hq' _ =>
    rw [hq] at hq'; cases hq'

/-- Inversion lemma for `QRAMStep` on a `QOP` tuple whose classical controls hold. -/
theorem QRAMStep.inv_qop {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {t : ExecQTuple n Var} {s₁ s₂ : QRAMState n Var}
    {U : unitaryGroup (Fin n → Bool) ℂ} {x : Var}
    (hstep : QRAMStep allowMeas t s₁ s₂)
    (hc : ExecControl.allClassical t.controls s₁.cstore)
    (hq : t.qinst = .qop U x)
    (hP : PreservesPred (ExecControl.allQuantum t.controls) (U : Matrix _ _ ℂ)) :
    s₂ = { s₁ with qstate := unitaryEquiv (controlledUnitary _ U hP) s₁.qstate } := by
  cases hstep with
  | ctrlFalse h => exact absurd hc h
  | qop _ hq' _ hP' =>
    rw [hq] at hq'
    simp only [QInst.qop.injEq] at hq'
    rcases hq' with ⟨rfl, _⟩
    rfl
  | skip _ hq' _ | qinit _ hq' _ | meas _ hq' _ _ | csetVal _ hq' _ | csetOp _ hq' _
    | ret _ hq' _ =>
    rw [hq] at hq'; cases hq'

/-- Inversion lemma for `QRAMStep` on a paired `QMEAS` / `CMEAS` tuple. -/
theorem QRAMStep.inv_meas {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {t : ExecQTuple n Var} {s₁ s₂ : QRAMState n Var} {x x' : Var}
    (hstep : QRAMStep allowMeas t s₁ s₂)
    (hc : ExecControl.allClassical t.controls s₁.cstore)
    (hq : t.qinst = .qmeas x) (hcs : t.cinst = .cmeas x') :
    ∃ b : Fin n → Bool, allowMeas s₁.qstate b ∧
      s₂ = { qstate := ket b
             cstore := Function.update s₁.cstore x' (Cslib.BitString.equivFin n b : ℕ)
             retVal := s₁.retVal } := by
  cases hstep with
  | ctrlFalse h => exact absurd hc h
  | meas _ _ hcs' hallow =>
    rw [hcs] at hcs'
    simp only [CInst.cmeas.injEq] at hcs'
    subst hcs'
    exact ⟨_, hallow, rfl⟩
  | skip _ hq' _ | qinit _ hq' _ | qop _ hq' _ _ | csetVal _ hq' _ | csetOp _ hq' _
    | ret _ hq' _ =>
    rw [hq] at hq'; cases hq'

/-- Inversion lemma for `QRAMStep` on a `CSET(x, s, op)` tuple. -/
theorem QRAMStep.inv_csetOp {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {t : ExecQTuple n Var} {s₁ s₂ : QRAMState n Var} {x : Var} {bits : ℕ}
    {op : (Var → ℤ) → ℤ}
    (hstep : QRAMStep allowMeas t s₁ s₂)
    (hc : ExecControl.allClassical t.controls s₁.cstore)
    (hcs : t.cinst = .csetOp x bits op) :
    s₂ = { s₁ with cstore := Function.update s₁.cstore x (op s₁.cstore) } := by
  cases hstep with
  | ctrlFalse h => exact absurd hc h
  | csetOp _ _ hcs' =>
    rw [hcs] at hcs'
    simp only [CInst.csetOp.injEq] at hcs'
    rcases hcs' with ⟨rfl, _, rfl⟩
    rfl
  | skip _ _ hcs' | qinit _ _ hcs' | qop _ _ hcs' _ | meas _ _ hcs' _
    | csetVal _ _ hcs' | ret _ _ hcs' =>
    rw [hcs] at hcs'; cases hcs'

/-- Inversion lemma for `QRAMStep` on a `RETURN(x)` tuple. -/
theorem QRAMStep.inv_ret {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {t : ExecQTuple n Var} {s₁ s₂ : QRAMState n Var} {x : Var}
    (hstep : QRAMStep allowMeas t s₁ s₂)
    (hc : ExecControl.allClassical t.controls s₁.cstore)
    (hcs : t.cinst = .ret x) :
    s₂ = { s₁ with retVal := some (s₁.cstore x) } := by
  cases hstep with
  | ctrlFalse h => exact absurd hc h
  | ret _ _ hcs' =>
    rw [hcs] at hcs'
    simp only [CInst.ret.injEq] at hcs'
    subst hcs'
    rfl
  | skip _ _ hcs' | qinit _ _ hcs' | qop _ _ hcs' _ | meas _ _ hcs' _
    | csetVal _ _ hcs' | csetOp _ _ hcs' =>
    rw [hcs] at hcs'; cases hcs'

/-- Inversion lemma for `QRAMExec` on the empty program. -/
theorem QRAMExec.inv_nil {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {s₁ s₂ : QRAMState n Var}
    (hexec : QRAMExec allowMeas [] s₁ s₂) : s₂ = s₁ := by
  cases hexec
  rfl

/-- Inversion lemma for `QRAMExec` on a non-empty program `t :: P`. -/
theorem QRAMExec.inv_cons {n : ℕ} {Var : Type*} [DecidableEq Var]
    {allowMeas : Qubits n → (Fin n → Bool) → Prop}
    {t : ExecQTuple n Var} {P : ExecQRAMProgram n Var} {s₁ s₃ : QRAMState n Var}
    (hexec : QRAMExec allowMeas (t :: P) s₁ s₃) :
    ∃ s₂, QRAMStep allowMeas t s₁ s₂ ∧ QRAMExec allowMeas P s₂ s₃ := by
  cases hexec with
  | cons hstep hrest => exact ⟨_, hstep, hrest⟩

end Papers.arxiv_2406_03119
