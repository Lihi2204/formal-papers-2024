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

public import CslibFrontier.Logics.RealArithmetic.Basic
public import Papers.arxiv_2406_03119.QRAM
public import Papers.arxiv_2406_03119.SilSpeq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SMT Proof Obligations and `QF_NRA` Quantum-State Encoding

This module formalizes Section 5 of Marco Lewis, Paolo Zuliani, and Sadegh Soudjani,
*Automated Verification of Silq Quantum Programs using SMT Solvers* (`arXiv:2406.03119`):
- Section 5.1 (`main.tex:623-639`): conversion of quantum states into pairs of real variables
  `(Re ψ_b, Im ψ_b)` in quantifier-free non-linear real arithmetic (`QF_NRA`, instantiated via
  `Cslib.Logic.RealArithmetic.Term` and `Formula` from `CslibFrontier`), exact preservation of
  unitary evolution and Born measurement probabilities, algebraic characterization of `1 / √2`
  in `QF_NRA`, and the real-only half-variable optimization (`main.tex:638`).
- Section 5.2 (`main.tex:641-649`, Equation (2) `\label{eq:SMTcheck}`): soundness and
  completeness of the SMT refutation check `prog ∧ pre ∧ ¬post` together with the non-vacuity
  check `prog ∧ pre` (both abstractly and over `Cslib.Logic.RealArithmetic.Formula.solutionSet`).

## Main definitions

* `Papers.arxiv_2406_03119.IsSat`, `Papers.arxiv_2406_03119.IsUnsat`: satisfiability and
  unsatisfiability predicates on semantic obligation sets.
* `Papers.arxiv_2406_03119.complexStateEquiv`: bijection between `EuclideanSpace ℂ ι` and
  real/imaginary coordinate pairs `ι → ℝ × ℝ` (`main.tex:630-631`).
* `Papers.arxiv_2406_03119.IsRealState`, `Papers.arxiv_2406_03119.IsRealMatrix`:
  real-valued quantum states and unitaries admitting the half-variable encoding (`main.tex:638`).
* `Papers.arxiv_2406_03119.bornProbTerm`, `Papers.arxiv_2406_03119.invSqrtTwoFormula`,
  `Papers.arxiv_2406_03119.randFormula`, `Papers.arxiv_2406_03119.certFormula`,
  `Papers.arxiv_2406_03119.whpRatFormula`: `Cslib.Logic.RealArithmetic` (`QF_NRA`) encodings
  of Born probabilities, `1 / √2`, and `SilSpeq` measurement flags.
* `Papers.arxiv_2406_03119.QRAMVerified`: end-to-end non-vacuous correctness of a QRAM
  program against a `SilSpeqSpec`.

## Main results

* `Papers.arxiv_2406_03119.smt_refutation_iff`,
  `Papers.arxiv_2406_03119.smt_verified_nonvacuous_iff`,
  `Papers.arxiv_2406_03119.formula_verified_nonvacuous_iff`: soundness and completeness of
  Equation (2) (`main.tex:644`).
* `Papers.arxiv_2406_03119.bornProb_eq_re_im`,
  `Papers.arxiv_2406_03119.mulVec_encodeComplexState`: exactness of the real/imaginary
  splitting under unitary matrix action and Born probabilities.
* `Papers.arxiv_2406_03119.isRealState_unitaryEquiv`: invariance and halving of real
  obligations for real-amplitude programs (`main.tex:638`).
* `Papers.arxiv_2406_03119.mem_solutionSet_invSqrtTwoFormula`,
  `Papers.arxiv_2406_03119.mem_solutionSet_whpRatFormula`: exact `QF_NRA` semantics.
* `Papers.arxiv_2406_03119.qramVerified_iff_smt`: equivalence between QRAM operational
  correctness and Equation (2) SMT refutation + non-vacuity.
-/

public section

namespace Papers.arxiv_2406_03119

open Cslib.Quantum Cslib.Logic.RealArithmetic Matrix Finset

universe u v

/-! ### Equation (2) SMT Verification Soundness and Completeness (`main.tex:641-649`) -/

/-- Satisfiability of a semantic constraint predicate (`∃ m, φ m`). -/
def IsSat {α : Type u} (φ : α → Prop) : Prop :=
  ∃ m, φ m

/-- Unsatisfiability of a semantic constraint predicate (`¬ ∃ m, φ m`). -/
def IsUnsat {α : Type u} (φ : α → Prop) : Prop :=
  ¬ IsSat φ

/-- **Equation (2) (`eq:SMTcheck`, `main.tex:644-647`):**
`prog ∧ pre ∧ ¬post` is satisfiable iff there exists an execution satisfying `prog` and `pre`
that violates `post`. -/
theorem smt_counterexample_iff {α : Type u} (prog pre post : α → Prop) :
    IsSat (fun m => prog m ∧ pre m ∧ ¬ post m) ↔ ∃ m, prog m ∧ pre m ∧ ¬ post m :=
  Iff.rfl

/-- **Equation (2) (`eq:SMTcheck`, `main.tex:644-648`):**
`prog ∧ pre ∧ ¬post` is unsatisfiable iff every execution satisfying `prog` and `pre` satisfies
`post`. -/
theorem smt_refutation_iff {α : Type u} (prog pre post : α → Prop) :
    IsUnsat (fun m => prog m ∧ pre m ∧ ¬ post m) ↔ ∀ m, prog m → pre m → post m := by
  classical
  simp only [IsUnsat, IsSat, not_exists, not_and, not_not]

/-- **Section 5.2 (`main.tex:648`):**
Unsatisfiability of `prog ∧ pre ∧ ¬post` together with satisfiability of `prog ∧ pre` holds
iff at least one valid execution exists and every valid execution satisfies `post`. -/
theorem smt_verified_nonvacuous_iff {α : Type u} (prog pre post : α → Prop) :
    (IsUnsat (fun m => prog m ∧ pre m ∧ ¬ post m) ∧ IsSat (fun m => prog m ∧ pre m)) ↔
      ((∀ m, prog m → pre m → post m) ∧ ∃ m, prog m ∧ pre m) := by
  rw [smt_refutation_iff]
  rfl

/-- **Equation (2) over `Cslib.Logic.RealArithmetic.Formula` (`QF_NRA`):**
The refutation formula `prog ∧ pre ∧ ¬post` has empty real solution set iff every model of
`prog ∧ pre` lies in `post.solutionSet`. -/
theorem formula_refutation_iff {N : ℕ} (prog pre post : Formula N) :
    (prog.and (pre.and post.not)).solutionSet = ∅ ↔
      prog.solutionSet ∩ pre.solutionSet ⊆ post.solutionSet := by
  classical
  simp only [Formula.solutionSet, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
    Set.mem_compl_iff, not_and, not_not, Set.subset_def, and_imp]

/-- **Section 5.2 over `Cslib.Logic.RealArithmetic.Formula` (`QF_NRA`):**
`prog ∧ pre ∧ ¬post` is UNSAT and `prog ∧ pre` is SAT in `ℝᴺ` iff the program-precondition
solution set is nonempty and contained in `post.solutionSet`. -/
theorem formula_verified_nonvacuous_iff {N : ℕ} (prog pre post : Formula N) :
    ((prog.and (pre.and post.not)).solutionSet = ∅ ∧ (prog.and pre).solutionSet.Nonempty) ↔
      (prog.solutionSet ∩ pre.solutionSet ⊆ post.solutionSet ∧
        (prog.solutionSet ∩ pre.solutionSet).Nonempty) := by
  rw [formula_refutation_iff]
  rfl

/-! ### Real/Imaginary Quantum State Splitting (`main.tex:628-638`) -/

section RealImagSplitting

variable {ι : Type*}

/-- Encode a complex amplitude vector `ψ : EuclideanSpace ℂ ι` as pairs of real variables
`(Re ψ_b, Im ψ_b)` (`main.tex:630-631`). -/
def encodeComplexState (ψ : EuclideanSpace ℂ ι) : ι → ℝ × ℝ :=
  fun b => ((ψ.ofLp b).re, (ψ.ofLp b).im)

/-- Decode a table of real/imaginary coordinate pairs into a complex amplitude vector. -/
def decodeComplexState (v : ι → ℝ × ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun b => ⟨(v b).1, (v b).2⟩

/-- Exact bijection between `EuclideanSpace ℂ ι` and `(ι → ℝ × ℝ)`. -/
def complexStateEquiv (ι : Type*) : EuclideanSpace ℂ ι ≃ (ι → ℝ × ℝ) where
  toFun := encodeComplexState
  invFun := decodeComplexState
  left_inv ψ := by
    ext b
    simp [encodeComplexState, decodeComplexState]
  right_inv v := by
    funext b
    ext <;> rfl

/-- Born probability `|ψ_b|²` equals the quadratic real expression `Re(ψ_b)² + Im(ψ_b)²`. -/
theorem bornProb_eq_re_im (ψ : EuclideanSpace ℂ ι) (b : ι) :
    ‖ψ.ofLp b‖ ^ 2 = (encodeComplexState ψ b).1 ^ 2 + (encodeComplexState ψ b).2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  dsimp [encodeComplexState]
  ring

/-- Total squared norm `‖ψ‖²` equals `∑ b, (Re(ψ_b)² + Im(ψ_b)²)`. -/
theorem norm_sq_eq_sum_re_im [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ‖ψ‖ ^ 2 = ∑ b : ι, ((encodeComplexState ψ b).1 ^ 2 + (encodeComplexState ψ b).2 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun b _ => bornProb_eq_re_im ψ b

/-- Unitary matrix-vector multiplication `U *ᵥ ψ` splits exactly into bilinear real obligations
for the real and imaginary parts (`main.tex:630-634`). -/
theorem mulVec_encodeComplexState [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (encodeComplexState (unitaryEquiv U ψ) y).1 =
        ∑ x : ι, (((U : Matrix ι ι ℂ) y x).re * (encodeComplexState ψ x).1 -
          ((U : Matrix ι ι ℂ) y x).im * (encodeComplexState ψ x).2) ∧
      (encodeComplexState (unitaryEquiv U ψ) y).2 =
        ∑ x : ι, (((U : Matrix ι ι ℂ) y x).re * (encodeComplexState ψ x).2 +
          ((U : Matrix ι ι ℂ) y x).im * (encodeComplexState ψ x).1) := by
  constructor <;>
    simp [encodeComplexState, unitaryEquiv_apply, Matrix.mulVec, dotProduct]

/-- A quantum state has purely real amplitudes (`Im ψ_b = 0` for all `b`, `main.tex:638`). -/
def IsRealState (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ b, (ψ.ofLp b).im = 0

/-- A complex matrix has purely real entries (`Im U_{yx} = 0` for all `y, x`, `main.tex:638`). -/
def IsRealMatrix (U : Matrix ι ι ℂ) : Prop :=
  ∀ y x, (U y x).im = 0

/-- Every computational basis state `|b⟩` is purely real. -/
theorem isRealState_ket [DecidableEq ι] (b : ι) : IsRealState (ket b) := by
  intro y
  by_cases h : y = b <;> simp [ket_apply, h]

/-- **Section 5.1 real-amplitude optimization (`main.tex:638`):**
Applying a real unitary matrix to a real quantum state yields a real quantum state whose
amplitudes evolve by real matrix multiplication alone, halving the number of real SMT
variables from `2 · 2ⁿ` to `2ⁿ`. -/
theorem isRealState_unitaryEquiv [Fintype ι] [DecidableEq ι]
    {U : unitaryGroup ι ℂ} {ψ : EuclideanSpace ℂ ι}
    (hU : IsRealMatrix (U : Matrix ι ι ℂ)) (hψ : IsRealState ψ) :
    IsRealState (unitaryEquiv U ψ) ∧
      ∀ y, ((unitaryEquiv U ψ).ofLp y).re =
        ∑ x : ι, ((U : Matrix ι ι ℂ) y x).re * (ψ.ofLp x).re := by
  have hsplit := mulVec_encodeComplexState U ψ
  refine ⟨fun y => ?_, fun y => ?_⟩
  · have him := (hsplit y).2
    change (((unitaryEquiv U ψ).ofLp y).im) = _ at him
    rw [him]
    exact Finset.sum_eq_zero fun x _ => by
      dsimp [encodeComplexState]
      rw [hψ x, hU y x]
      ring
  · have hre := (hsplit y).1
    change (((unitaryEquiv U ψ).ofLp y).re) = _ at hre
    rw [hre]
    exact Finset.sum_congr rfl fun x _ => by
      dsimp [encodeComplexState]
      rw [hψ x, hU y x]
      ring

/-- For a real quantum state, the Born probability simplifies to `Re(ψ_b)²`. -/
theorem isRealState_bornProb {ψ : EuclideanSpace ℂ ι} (hψ : IsRealState ψ) (b : ι) :
    ‖ψ.ofLp b‖ ^ 2 = (ψ.ofLp b).re ^ 2 := by
  rw [bornProb_eq_re_im]
  dsimp [encodeComplexState]
  rw [hψ b]
  ring

end RealImagSplitting

/-! ### `Cslib.Logic.RealArithmetic` (`QF_NRA`) Obligation Builders (`main.tex:628-638`) -/

section QFNRA

variable {N : ℕ}

/-- Difference term `a - b` in `Cslib.Logic.RealArithmetic.Term`. -/
def termSub (a b : Term N) : Term N :=
  .add a (.mul (.const (-1)) b)

/-- Square term `a²` in `Cslib.Logic.RealArithmetic.Term`. -/
def termSq (a : Term N) : Term N :=
  .mul a a

/-- Finite sum of `Term N` expressions. -/
def termSum : List (Term N) → Term N
  | [] => .const 0
  | t :: ts => .add t (termSum ts)

/-- Equality formula `a = b` (`a - b = 0`) in `QF_NRA`. -/
def formulaEq (a b : Term N) : Formula N :=
  .eqZero (termSub a b)

/-- Strict inequality formula `a < b` (`a - b < 0`) in `QF_NRA`. -/
def formulaLt (a b : Term N) : Formula N :=
  .ltZero (termSub a b)

/-- Non-strict inequality formula `a ≤ b` (`¬(b < a)`) in `QF_NRA`. -/
def formulaLe (a b : Term N) : Formula N :=
  .not (formulaLt b a)

/-- Conjunction of a list of `QF_NRA` formulas. -/
def formulaAndList : List (Formula N) → Formula N
  | [] => .not .false
  | f :: fs => .and f (formulaAndList fs)

/-- Disjunction of a list of `QF_NRA` formulas. -/
def formulaOrList : List (Formula N) → Formula N
  | [] => .false
  | f :: fs => .or f (formulaOrList fs)

theorem eval_termSub (x : Fin N → ℝ) (a b : Term N) :
    (termSub a b).eval x = a.eval x - b.eval x := by
  simp only [termSub, Term.eval, Int.cast_neg, Int.cast_one]
  ring

theorem eval_termSq (x : Fin N → ℝ) (a : Term N) :
    (termSq a).eval x = a.eval x ^ 2 := by
  simp only [termSq, Term.eval, sq]

theorem mem_solutionSet_formulaEq (x : Fin N → ℝ) (a b : Term N) :
    x ∈ (formulaEq a b).solutionSet ↔ a.eval x = b.eval x := by
  simp only [formulaEq, Formula.solutionSet, Set.mem_ofPred_eq, eval_termSub, sub_eq_zero]

theorem mem_solutionSet_formulaLt (x : Fin N → ℝ) (a b : Term N) :
    x ∈ (formulaLt a b).solutionSet ↔ a.eval x < b.eval x := by
  simp only [formulaLt, Formula.solutionSet, Set.mem_ofPred_eq, eval_termSub, sub_lt_zero]

theorem mem_solutionSet_formulaLe (x : Fin N → ℝ) (a b : Term N) :
    x ∈ (formulaLe a b).solutionSet ↔ a.eval x ≤ b.eval x := by
  simp only [formulaLe, Formula.solutionSet, Set.mem_compl_iff, mem_solutionSet_formulaLt, not_lt]

theorem mem_solutionSet_formulaAndList (x : Fin N → ℝ) (fs : List (Formula N)) :
    x ∈ (formulaAndList fs).solutionSet ↔ ∀ f ∈ fs, x ∈ f.solutionSet := by
  induction fs with
  | nil => simp [formulaAndList, Formula.solutionSet]
  | cons f fs ih =>
    simp only [formulaAndList, Formula.solutionSet, Set.mem_inter_iff, List.mem_cons,
      forall_eq_or_imp, ih]

theorem mem_solutionSet_formulaOrList (x : Fin N → ℝ) (fs : List (Formula N)) :
    x ∈ (formulaOrList fs).solutionSet ↔ ∃ f ∈ fs, x ∈ f.solutionSet := by
  induction fs with
  | nil => simp [formulaOrList, Formula.solutionSet]
  | cons f fs ih =>
    simp only [formulaOrList, Formula.solutionSet, Set.mem_union, List.mem_cons,
      exists_eq_or_imp, ih]

/-- `QF_NRA` Born-probability term `r² + i²` for real/imaginary coordinate variables
`reVar, imVar : Fin N`. -/
def bornProbTerm (reVar imVar : Fin N) : Term N :=
  .add (termSq (.var reVar)) (termSq (.var imVar))

theorem eval_bornProbTerm (x : Fin N → ℝ) (reVar imVar : Fin N) :
    (bornProbTerm reVar imVar).eval x = x reVar ^ 2 + x imVar ^ 2 := by
  simp only [bornProbTerm, Term.eval, eval_termSq]

/-- `QF_NRA` algebraic specification `2 * s² = 1 ∧ 0 < s` characterizing `s = 1 / √2`
with purely integer polynomial coefficients. -/
def invSqrtTwoFormula (s : Fin N) : Formula N :=
  .and (formulaEq (.mul (.const 2) (termSq (.var s))) (.const 1)) (formulaLt (.const 0) (.var s))

/-- The `QF_NRA` formula `invSqrtTwoFormula s` holds at `x` iff `x s = (√2)⁻¹`. -/
theorem mem_solutionSet_invSqrtTwoFormula (x : Fin N → ℝ) (s : Fin N) :
    x ∈ (invSqrtTwoFormula s).solutionSet ↔ x s = (Real.sqrt 2)⁻¹ := by
  simp only [invSqrtTwoFormula, Formula.solutionSet, Set.mem_inter_iff,
    mem_solutionSet_formulaEq, mem_solutionSet_formulaLt, Term.eval, eval_termSq,
    Int.cast_ofNat, Int.cast_one, Int.cast_zero]
  constructor
  · rintro ⟨hsq, hpos⟩
    have hinv_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    have hinv_sq : 2 * ((Real.sqrt 2)⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  · intro h
    rw [h, inv_pow, Real.sq_sqrt (by norm_num)]
    constructor
    · norm_num
    · positivity

/-- `QF_NRA` encoding of the `rand` flag (`0 < r² + i²`). -/
def randFormula (reVar imVar : Fin N) : Formula N :=
  formulaLt (.const 0) (bornProbTerm reVar imVar)

/-- `QF_NRA` encoding of the `cert` flag (`r² + i² = 1`). -/
def certFormula (reVar imVar : Fin N) : Formula N :=
  formulaEq (bornProbTerm reVar imVar) (.const 1)

/-- `QF_NRA` encoding of `whp(p / q)` for rational threshold `p / q` (`q > 0`):
`0 < r² + i² ∧ p ≤ q · (r² + i²)`. -/
def whpRatFormula (reVar imVar : Fin N) (p q : ℤ) : Formula N :=
  .and (randFormula reVar imVar)
    (formulaLe (.const p) (.mul (.const q) (bornProbTerm reVar imVar)))

theorem mem_solutionSet_randFormula (x : Fin N → ℝ) (reVar imVar : Fin N) :
    x ∈ (randFormula reVar imVar).solutionSet ↔ 0 < x reVar ^ 2 + x imVar ^ 2 := by
  simp [randFormula, mem_solutionSet_formulaLt, eval_bornProbTerm, Term.eval]

theorem mem_solutionSet_certFormula (x : Fin N → ℝ) (reVar imVar : Fin N) :
    x ∈ (certFormula reVar imVar).solutionSet ↔ x reVar ^ 2 + x imVar ^ 2 = 1 := by
  simp [certFormula, mem_solutionSet_formulaEq, eval_bornProbTerm, Term.eval]

theorem mem_solutionSet_whpRatFormula (x : Fin N → ℝ) (reVar imVar : Fin N)
    {p q : ℤ} (hq : (0 : ℤ) < q) :
    x ∈ (whpRatFormula reVar imVar p q).solutionSet ↔
      0 < x reVar ^ 2 + x imVar ^ 2 ∧ (p : ℝ) / (q : ℝ) ≤ x reVar ^ 2 + x imVar ^ 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  simp only [whpRatFormula, Formula.solutionSet, Set.mem_inter_iff,
    mem_solutionSet_randFormula, mem_solutionSet_formulaLe, Term.eval, eval_bornProbTerm]
  rw [div_le_iff₀ hqR, mul_comm]

end QFNRA

/-! ### Operational Correctness vs. Equation (2) SMT Verification -/

/-- End-to-end non-vacuous verification of an executable QRAM program `P` against a
`SilSpeqSpec` (`main.tex:641-649`): at least one input satisfies `pre` and reaches a final
state under `spec.flag`, and every reachable final state for an input satisfying `pre` returns
a classical value satisfying `spec.post`. -/
def QRAMVerified {n : ℕ} {Var Input : Type*} [DecidableEq Var]
    (P : Input → ExecQRAMProgram n Var) (init : Input → QRAMState n Var)
    (spec : SilSpeqSpec Input ℤ) : Prop :=
  (∃ inp s, spec.pre inp ∧ QRAMExec spec.flag.Satisfies (P inp) (init inp) s) ∧
    ∀ inp s, spec.pre inp → QRAMExec spec.flag.Satisfies (P inp) (init inp) s →
      ∃ r, s.retVal = some r ∧ spec.post inp r

theorem qramVerified_iff {n : ℕ} {Var Input : Type*} [DecidableEq Var]
    (P : Input → ExecQRAMProgram n Var) (init : Input → QRAMState n Var)
    (spec : SilSpeqSpec Input ℤ) :
    QRAMVerified P init spec ↔
      (∃ inp s, spec.pre inp ∧ QRAMExec spec.flag.Satisfies (P inp) (init inp) s) ∧
        ∀ inp s, spec.pre inp → QRAMExec spec.flag.Satisfies (P inp) (init inp) s →
          ∃ r, s.retVal = some r ∧ spec.post inp r := by
  rfl

/-- **Soundness and completeness of `SilVer`'s SMT verification check (`main.tex:644-649`):**
`QRAMVerified` holds iff the Equation (2) refutation obligation `prog ∧ pre ∧ ¬post` is UNSAT
and `prog ∧ pre` is SAT over execution traces `(inp, s)`. -/
theorem qramVerified_iff_smt {n : ℕ} {Var Input : Type*} [DecidableEq Var]
    (P : Input → ExecQRAMProgram n Var) (init : Input → QRAMState n Var)
    (spec : SilSpeqSpec Input ℤ) :
    QRAMVerified P init spec ↔
      IsUnsat (fun p : Input × QRAMState n Var =>
          QRAMExec spec.flag.Satisfies (P p.1) (init p.1) p.2 ∧
            spec.pre p.1 ∧ ¬ (∃ r, p.2.retVal = some r ∧ spec.post p.1 r)) ∧
        IsSat (fun p : Input × QRAMState n Var =>
          QRAMExec spec.flag.Satisfies (P p.1) (init p.1) p.2 ∧ spec.pre p.1) := by
  rw [smt_verified_nonvacuous_iff]
  constructor
  · rintro ⟨⟨inp, s, hpre, hexec⟩, hall⟩
    exact ⟨fun ⟨inp', s'⟩ hexec' hpre' => hall inp' s' hpre' hexec',
      ⟨⟨inp, s⟩, hexec, hpre⟩⟩
  · rintro ⟨hall, ⟨⟨inp, s⟩, hexec, hpre⟩⟩
    exact ⟨⟨inp, s, hpre, hexec⟩, fun inp' s' hpre' hexec' => hall ⟨inp', s'⟩ hexec' hpre'⟩

end Papers.arxiv_2406_03119
