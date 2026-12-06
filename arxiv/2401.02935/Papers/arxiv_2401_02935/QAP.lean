module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Cruz, "Towards a zk-SNARK compiler
   for Wolfram language", arXiv:2401.02935, https://arxiv.org/abs/2401.02935. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Papers.arxiv_2401_02935.ThreeColoring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Arithmetic Circuits and Quadratic Arithmetic Programs (QAP)

This module formalizes Sections 3.2 and 3.3 (`main.tex:195-225`, Equation `(eqT)`) of
Armando Cruz, *Towards a zk-SNARK compiler for Wolfram language* (`arXiv:2401.02935`).

## Main definitions

* `Papers.arxiv_2401_02935.CircuitSymbol`: wire symbol type `Option (Wire n N)` pairing the
  constant symbol `one` (`none`, `main.tex:208`) with input and internal gate wires.
* `Papers.arxiv_2401_02935.IsCircuitSolution` and
  `Papers.arxiv_2401_02935.IsProgramSolution`: gate-only and output-constrained valid
  assignments to all wires of a canonical `Cslib.Circuits.Circuit (arithSignature F) n m`
  (`main.tex:204`).
* `Papers.arxiv_2401_02935.QAP`: Quadratic Arithmetic Program `Q = ({vᵢ}, {wᵢ}, {kᵢ}, T)` over
  a commutative ring (`main.tex:222-223`), with `evalV`, `evalW`, `evalK`, `polyF`, `IsSolution`,
  and `HasDegreeBound`.
* `Papers.arxiv_2401_02935.compileCircuitToQAP`: Lagrange-interpolation compiler turning any
  arithmetic circuit over a field `F` with `N` distinct gate roots `r : Fin N ↪ F` into a `QAP`.
* `Papers.arxiv_2401_02935.circuitF1` and `Papers.arxiv_2401_02935.circuitF2Vertex`:
  explicit arithmetic circuits computing `polyF1` (`main.tex:197-205`, 24 gates) and the
  repaired per-vertex color-domain polynomial `polyF2Vertex` (12 gates).

## Main results

* `Papers.arxiv_2401_02935.isCircuitSolution_iff_eq_trace` and
  `Papers.arxiv_2401_02935.isProgramSolution_iff_eq_trace`: wire assignments are valid
  circuit/program solutions iff they equal `Program.trace` on their input projection (and satisfy
  `outCond`).
* `Papers.arxiv_2401_02935.compileCircuitToQAP_hasDegreeBound`,
  `Papers.arxiv_2401_02935.compileCircuitToQAP_output_wire_iff`, and
  `Papers.arxiv_2401_02935.compileCircuitToQAP_input_wire_mul_iff`: degree, output-wire, and
  input-wire properties (`main.tex:210-215`).
* `Papers.arxiv_2401_02935.compileCircuitToQAP_isSolution_iff`,
  `Papers.arxiv_2401_02935.compileCircuitToQAP_isProgramSolution_iff`, and
  `Papers.arxiv_2401_02935.compileCircuitToQAP_zero_isSolution`: Equation `(eqT)`
  (`main.tex:216-221`), proving `Q.IsSolution t ↔ IsCircuitSolution c t` for `t none = 1` (plus
  the output-predicate extension and necessity of `t none = 1`).
* `Papers.arxiv_2401_02935.compileCircuitToQAP_exists_quotient_degree_le`: existence and
  degree bound `≤ c.size` for the QAP quotient polynomial `H`.
* `Papers.arxiv_2401_02935.non_distinct_roots_dvd_counterexample`: formalization-note
  counterexample showing why `1, …, N` must be distinct in `F` for `T ∣ F ↔ ∀ d, F(d) = 0`.
-/

public section

namespace Papers.arxiv_2401_02935

open Cslib.Circuits
open Polynomial

/-! ### Section 3.2: Arithmetic Circuits and Valid Wire Solutions (`main.tex:195-205`) -/

/-- Symbols of an arithmetic circuit with `n` inputs and `N` gates: `none` denotes the constant
symbol `one` (`main.tex:208`), and `some w` denotes input or internal gate wire `w`. -/
abbrev CircuitSymbol (n N : ℕ) : Type := Option (Wire n N)

/-- An assignment `t : CircuitSymbol n c.size → F` is a valid solution to the arithmetic circuit
`c` (`main.tex:204`) when `t none = 1` and every internal gate wire holds the result of its gate
operation applied to its argument wires. -/
def IsCircuitSolution {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (t : CircuitSymbol n c.size → F) : Prop :=
  t none = 1 ∧
    ∀ d : Fin c.size,
      (c.program.lines d).eval (arithInterpretation F)
        (fun i ↦ t (some (.input i))) (fun g ↦ t (some (.gate g))) = t (some (.gate d))

/-- The canonical circuit solution induced by an input assignment `x : Fin n → F`: assigns `1`
to `one` and `c.program.trace (arithInterpretation F) x w` to every wire `w`. -/
def circuitTraceSolution {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (x : Fin n → F) : CircuitSymbol n c.size → F
  | none => 1
  | some w => c.program.trace (arithInterpretation F) x w

/-- `circuitTraceSolution` evaluates to `1` on the constant symbol `one`. -/
@[simp] theorem circuitTraceSolution_none {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (x : Fin n → F) :
    circuitTraceSolution c x none = 1 := by
  rfl

/-- `circuitTraceSolution` evaluates to `x i` on input wire `i`. -/
@[simp] theorem circuitTraceSolution_input {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (x : Fin n → F) (i : Fin n) :
    circuitTraceSolution c x (some (.input i)) = x i := by
  rfl

/-- `circuitTraceSolution` evaluates to `c.eval (arithInterpretation F) x j` on output wire `j`. -/
@[simp] theorem circuitTraceSolution_output {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (x : Fin n → F) (j : Fin m) :
    circuitTraceSolution c x (some (c.outputs j)) = c.eval (arithInterpretation F) x j := by
  rfl

/-- Every input `x` induces a valid solution `circuitTraceSolution c x`. -/
theorem isCircuitSolution_circuitTraceSolution {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (x : Fin n → F) :
    IsCircuitSolution c (circuitTraceSolution c x) := by
  refine ⟨rfl, fun d ↦ ?_⟩
  simpa [circuitTraceSolution, Program.trace] using
    c.program.lines_eval (arithInterpretation F) x d

/-- Characterization of valid circuit solutions (`main.tex:204`): an assignment `t` satisfies all
gate equations iff `t none = 1` and `t` coincides with `circuitTraceSolution c` on its inputs. -/
theorem isCircuitSolution_iff_eq_trace {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (t : CircuitSymbol n c.size → F) :
    IsCircuitSolution c t ↔ t = circuitTraceSolution c (fun i ↦ t (some (.input i))) := by
  constructor
  · rintro ⟨h1, hgates⟩
    have hvals : (fun g : Fin c.size ↦ t (some (.gate g))) =
        c.program.eval (arithInterpretation F) (fun i ↦ t (some (.input i))) :=
      c.program.eq_eval_of_forall_lines_eval (arithInterpretation F)
        (fun i ↦ t (some (.input i))) (fun g ↦ t (some (.gate g))) hgates
    funext s
    cases s with
    | none => exact h1
    | some w =>
      cases w with
      | input i => rfl
      | gate g => exact congrFun hvals g
  · intro ht
    rw [ht]
    exact isCircuitSolution_circuitTraceSolution c (fun i ↦ t (some (.input i)))

/-- An assignment `t : CircuitSymbol n c.size → F` is a solution to the arithmetic program
`(c, outCond)` (`main.tex:204`) when it satisfies all gate equations (`IsCircuitSolution c t`)
and its output wires satisfy the program condition `outCond`. -/
def IsProgramSolution {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (outCond : (Fin m → F) → Prop)
    (t : CircuitSymbol n c.size → F) : Prop :=
  IsCircuitSolution c t ∧ outCond (fun j ↦ t (some (c.outputs j)))

/-- Characterization of `IsProgramSolution` (`main.tex:204`): `t` is a valid program solution iff
it agrees with `circuitTraceSolution c` on its inputs and `c.eval` satisfies `outCond`. -/
theorem isProgramSolution_iff_eq_trace {F : Type*} [CommRing F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (outCond : (Fin m → F) → Prop)
    (t : CircuitSymbol n c.size → F) :
    IsProgramSolution c outCond t ↔
      t = circuitTraceSolution c (fun i ↦ t (some (.input i))) ∧
        outCond (c.eval (arithInterpretation F) (fun i ↦ t (some (.input i)))) := by
  constructor
  · rintro ⟨hsol, hout⟩
    have ht := (isCircuitSolution_iff_eq_trace c t).mp hsol
    refine ⟨ht, ?_⟩
    have hOutEq :
        (fun j : Fin m ↦ t (some (c.outputs j))) =
          c.eval (arithInterpretation F) (fun i ↦ t (some (.input i))) := by
      funext j
      rw [congrFun ht (some (c.outputs j)), circuitTraceSolution_output]
    rwa [← hOutEq]
  · rintro ⟨ht, hout⟩
    refine ⟨(isCircuitSolution_iff_eq_trace c t).mpr ht, ?_⟩
    have hOutEq :
        (fun j : Fin m ↦ t (some (c.outputs j))) =
          c.eval (arithInterpretation F) (fun i ↦ t (some (.input i))) := by
      funext j
      rw [congrFun ht (some (c.outputs j)), circuitTraceSolution_output]
    rwa [hOutEq]

/-! ### Section 3.3: Quadratic Arithmetic Programs (`main.tex:207-225`) -/

/-- A Quadratic Arithmetic Program `Q = ({vᵢ}, {wᵢ}, {kᵢ}, T)` over a commutative ring `F`,
indexed by a finite symbol set `I`, with degree bound / gate count `N` (`main.tex:222-223`). -/
@[ext] structure QAP (F : Type*) [CommRing F] (I : Type*) [Fintype I] (N : ℕ) where
  /-- Left-input polynomials `vᵢ(x)`. -/
  v : I → Polynomial F
  /-- Right-input polynomials `wᵢ(x)`. -/
  w : I → Polynomial F
  /-- Output polynomials `kᵢ(x)`. -/
  k : I → Polynomial F
  /-- Target polynomial `T(x)`. -/
  target : Polynomial F

namespace QAP

variable {F : Type*} [CommRing F] {I : Type*} [Fintype I] {N : ℕ}

/-- Linear combination `v(x) = ∑ i, t(i) vᵢ(x)` for wire assignment `t`. -/
noncomputable def evalV (Q : QAP F I N) (t : I → F) : Polynomial F :=
  ∑ i : I, C (t i) * Q.v i

/-- Linear combination `w(x) = ∑ i, t(i) wᵢ(x)` for wire assignment `t`. -/
noncomputable def evalW (Q : QAP F I N) (t : I → F) : Polynomial F :=
  ∑ i : I, C (t i) * Q.w i

/-- Linear combination `k(x) = ∑ i, t(i) kᵢ(x)` for wire assignment `t`. -/
noncomputable def evalK (Q : QAP F I N) (t : I → F) : Polynomial F :=
  ∑ i : I, C (t i) * Q.k i

/-- Unified QAP polynomial `F(x) = v(x) w(x) - k(x)` (`eqT`, `main.tex:218`). -/
noncomputable def polyF (Q : QAP F I N) (t : I → F) : Polynomial F :=
  Q.evalV t * Q.evalW t - Q.evalK t

/-- QAP divisibility condition (`main.tex:221`): `t` is a QAP solution iff `T(x) ∣ F(x)`. -/
def IsSolution (Q : QAP F I N) (t : I → F) : Prop :=
  Q.target ∣ Q.polyF t

/-- Quotient characterization of QAP solutions (`eqT`, `main.tex:218-221`): `t` is a QAP solution
iff there exists a quotient polynomial `H` with `F(x) = H(x) T(x)`. -/
theorem isSolution_iff_exists_quotient (Q : QAP F I N) (t : I → F) :
    Q.IsSolution t ↔ ∃ H : Polynomial F, Q.polyF t = H * Q.target := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H, by rw [hH, mul_comm]⟩
  · rintro ⟨H, hH⟩
    exact ⟨H, by rw [hH, mul_comm]⟩

/-- Degree-bound predicate (`main.tex:210`): all QAP polynomials have degree at most `N`. -/
def HasDegreeBound (Q : QAP F I N) : Prop :=
  ∀ i : I, (Q.v i).natDegree ≤ N ∧ (Q.w i).natDegree ≤ N ∧ (Q.k i).natDegree ≤ N

/-- Evaluation of `evalV` at `x : F`. -/
@[simp] theorem eval_evalV (Q : QAP F I N) (t : I → F) (x : F) :
    (Q.evalV t).eval x = ∑ i : I, t i * (Q.v i).eval x := by
  rw [evalV, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Evaluation of `evalW` at `x : F`. -/
@[simp] theorem eval_evalW (Q : QAP F I N) (t : I → F) (x : F) :
    (Q.evalW t).eval x = ∑ i : I, t i * (Q.w i).eval x := by
  rw [evalW, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Evaluation of `evalK` at `x : F`. -/
@[simp] theorem eval_evalK (Q : QAP F I N) (t : I → F) (x : F) :
    (Q.evalK t).eval x = ∑ i : I, t i * (Q.k i).eval x := by
  rw [evalK, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Evaluation of `polyF` in terms of `evalV`, `evalW`, and `evalK` (`eqT`, `main.tex:218`). -/
theorem eval_polyF_eq (Q : QAP F I N) (t : I → F) (x : F) :
    (Q.polyF t).eval x = (Q.evalV t).eval x * (Q.evalW t).eval x - (Q.evalK t).eval x := by
  change (Q.evalV t * Q.evalW t - Q.evalK t).eval x = _
  simp

/-- Evaluation of `polyF` at `x : F` (`eqT`, `main.tex:218`). -/
@[simp] theorem eval_polyF (Q : QAP F I N) (t : I → F) (x : F) :
    (Q.polyF t).eval x =
      (∑ i : I, t i * (Q.v i).eval x) * (∑ i : I, t i * (Q.w i).eval x) -
        ∑ i : I, t i * (Q.k i).eval x := by
  rw [Q.eval_polyF_eq, Q.eval_evalV, Q.eval_evalW, Q.eval_evalK]

/-- Degree bound for `evalV` under `HasDegreeBound`. -/
theorem natDegree_evalV_le (Q : QAP F I N) (hdeg : Q.HasDegreeBound) (t : I → F) :
    (Q.evalV t).natDegree ≤ N := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le N, fun i _ ↦ ?_⟩
  exact (Polynomial.natDegree_C_mul_le (t i) (Q.v i)).trans (hdeg i).1

/-- Degree bound for `evalW` under `HasDegreeBound`. -/
theorem natDegree_evalW_le (Q : QAP F I N) (hdeg : Q.HasDegreeBound) (t : I → F) :
    (Q.evalW t).natDegree ≤ N := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le N, fun i _ ↦ ?_⟩
  exact (Polynomial.natDegree_C_mul_le (t i) (Q.w i)).trans (hdeg i).2.1

/-- Degree bound for `evalK` under `HasDegreeBound`. -/
theorem natDegree_evalK_le (Q : QAP F I N) (hdeg : Q.HasDegreeBound) (t : I → F) :
    (Q.evalK t).natDegree ≤ N := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le N, fun i _ ↦ ?_⟩
  exact (Polynomial.natDegree_C_mul_le (t i) (Q.k i)).trans (hdeg i).2.2

/-- Degree bound for `polyF`: `deg(F) ≤ 2N` under `HasDegreeBound` (`main.tex:228`). -/
theorem natDegree_polyF_le (Q : QAP F I N) (hdeg : Q.HasDegreeBound) (t : I → F) :
    (Q.polyF t).natDegree ≤ 2 * N := by
  have hmul : (Q.evalV t * Q.evalW t).natDegree ≤ 2 * N := by
    calc
      (Q.evalV t * Q.evalW t).natDegree ≤ (Q.evalV t).natDegree + (Q.evalW t).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ N + N := Nat.add_le_add (Q.natDegree_evalV_le hdeg t) (Q.natDegree_evalW_le hdeg t)
      _ = 2 * N := by omega
  have hk : (Q.evalK t).natDegree ≤ 2 * N :=
    (Q.natDegree_evalK_le hdeg t).trans (by omega)
  exact (Polynomial.natDegree_sub_le_of_le hmul hk).trans (by simp)

/-- For a monic degree-`N` target polynomial, every valid QAP solution `t` has a quotient `H`
with `Q.polyF t = H * Q.target` and `H.natDegree ≤ N`. -/
theorem exists_quotient_natDegree_le (Q : QAP F I N) (hdeg : Q.HasDegreeBound)
    (hmonic : Q.target.Monic) (htdeg : Q.target.natDegree = N) {t : I → F}
    (hsol : Q.IsSolution t) :
    ∃ H : Polynomial F, Q.polyF t = H * Q.target ∧ H.natDegree ≤ N := by
  obtain ⟨H, hH⟩ := hsol
  refine ⟨H, by rw [hH, mul_comm], ?_⟩
  by_cases hH0 : H = 0
  · simp [hH0]
  · have hdegF := Q.natDegree_polyF_le hdeg t
    rw [hH, hmonic.natDegree_mul' hH0, htdeg] at hdegF
    omega

end QAP

/-! ### Circuit-to-QAP Compiler via Lagrange Interpolation (`main.tex:207-225`) -/

section Compiler

variable {F : Type*} [Field F]

/-- Left-wire coefficient of symbol `i` at gate `d` of arithmetic circuit `c`. -/
def gateLeftCoeff {n m : ℕ} (c : Circuit (arithSignature F) n m) (d : Fin c.size)
    (i : CircuitSymbol n c.size) : F :=
  match c.program.lines d with
  | ⟨.add, wires⟩ => (if i = some (wires 0) then 1 else 0) + (if i = some (wires 1) then 1 else 0)
  | ⟨.mul, wires⟩ => if i = some (wires 0) then 1 else 0
  | ⟨.const a, _⟩ => if i = none then a else 0

/-- Right-wire coefficient of symbol `i` at gate `d` of arithmetic circuit `c`. -/
def gateRightCoeff {n m : ℕ} (c : Circuit (arithSignature F) n m) (d : Fin c.size)
    (i : CircuitSymbol n c.size) : F :=
  match c.program.lines d with
  | ⟨.add, _⟩ => if i = none then 1 else 0
  | ⟨.mul, wires⟩ => if i = some (wires 1) then 1 else 0
  | ⟨.const _, _⟩ => if i = none then 1 else 0

/-- Output-wire coefficient of symbol `i` at gate `d`: `1` iff `i = some (.gate d)`. -/
def gateOutCoeff {n N : ℕ} (d : Fin N) (i : CircuitSymbol n N) : F :=
  if i = some (.gate d) then 1 else 0

/-- Target polynomial `T(x) = ∏ d, (x - r d)` for an injective sequence of gate roots `r`. -/
noncomputable def targetPoly {N : ℕ} (r : Fin N ↪ F) : Polynomial F :=
  ∏ d : Fin N, (X - C (r d))

/-- `targetPoly r` is monic. -/
theorem targetPoly_monic {N : ℕ} (r : Fin N ↪ F) : (targetPoly r).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun d _ ↦ Polynomial.monic_X_sub_C (r d)

/-- `targetPoly r` has degree exactly `N`. -/
theorem targetPoly_natDegree {N : ℕ} (r : Fin N ↪ F) : (targetPoly r).natDegree = N := by
  rw [targetPoly, Polynomial.natDegree_prod_of_monic _ _ (fun d _ ↦ Polynomial.monic_X_sub_C (r d))]
  simp

/-- Evaluation of `targetPoly r` at `x`. -/
@[simp] theorem eval_targetPoly {N : ℕ} (r : Fin N ↪ F) (x : F) :
    (targetPoly r).eval x = ∏ d : Fin N, (x - r d) := by
  simp [targetPoly, Polynomial.eval_prod]

/-- Linear factors `X - C a` and `X - C b` are coprime in `F[X]` whenever `a ≠ b`. -/
private theorem isCoprime_X_sub_C_of_ne {a b : F} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have h1 : C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) =
      C ((b - a)⁻¹ * (b - a)) := by
    rw [map_mul, map_sub]
    ring
  rw [h1, inv_mul_cancel₀ hne, map_one]

/-- Divisibility by a product of distinct linear factors holds iff every root vanishes. -/
private theorem prod_X_sub_C_dvd_iff {ι : Type*} (s : Finset ι)
    {r : ι → F} (hr : Set.InjOn r s) (P : Polynomial F) :
    (∏ d ∈ s, (X - C (r d))) ∣ P ↔ ∀ d ∈ s, P.eval (r d) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hrs : Set.InjOn r s := hr.mono (Finset.subset_insert a s)
    have hcop : IsCoprime (X - C (r a)) (∏ d ∈ s, (X - C (r d))) := by
      refine IsCoprime.prod_right fun d hd ↦ isCoprime_X_sub_C_of_ne ?_
      intro hEq
      exact ha (hr (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hd) hEq ▸ hd)
    rw [Finset.prod_insert ha]
    constructor
    · intro hdvd d hd
      rcases Finset.mem_insert.mp hd with rfl | hds
      · exact (Polynomial.dvd_iff_isRoot.mp (dvd_of_mul_right_dvd hdvd))
      · exact (ih hrs).mp (dvd_of_mul_left_dvd hdvd) d hds
    · intro hall
      refine hcop.mul_dvd ?_ ((ih hrs).mpr fun d hd ↦ hall d (Finset.mem_insert_of_mem hd))
      exact Polynomial.dvd_iff_isRoot.mpr (hall a (Finset.mem_insert_self a s))

/-- Square-free divisibility characterization (`main.tex:221`): for distinct gate roots
`r : Fin N ↪ F`, `targetPoly r ∣ P` iff `P` vanishes at every `r d`. -/
theorem targetPoly_dvd_iff {N : ℕ} (r : Fin N ↪ F) (P : Polynomial F) :
    targetPoly r ∣ P ↔ ∀ d : Fin N, P.eval (r d) = 0 := by
  simpa [targetPoly] using
    prod_X_sub_C_dvd_iff (Finset.univ : Finset (Fin N)) (r.injective.injOn) P

/-- Lagrange basis polynomial on `s` at node `j` for evaluation points `r`. -/
noncomputable def lagrangeBasis {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → F) (j : ι) :
    Polynomial F :=
  ∏ k ∈ s.erase j, C (r j - r k)⁻¹ * (X - C (r k))

/-- Lagrange interpolating polynomial on `s` taking values `y j` at nodes `r j`. -/
noncomputable def lagrangeInterpolate {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → F)
    (y : ι → F) : Polynomial F :=
  ∑ j ∈ s, C (y j) * lagrangeBasis s r j

/-- Evaluation of `lagrangeBasis s r j` at its own node `r j` equals `1`. -/
theorem eval_lagrangeBasis_self {ι : Type*} [DecidableEq ι] {s : Finset ι} {r : ι → F}
    (hr : Set.InjOn r s) {j : ι} (hj : j ∈ s) :
    (lagrangeBasis s r j).eval (r j) = 1 := by
  simp only [lagrangeBasis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.prod_eq_one
  intro k hk
  have hks : k ∈ s := Finset.mem_of_mem_erase hk
  have hne : k ≠ j := Finset.ne_of_mem_erase hk
  have hrne : r j - r k ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hne (hr hks hj hEq.symm)
  exact inv_mul_cancel₀ hrne

/-- Evaluation of `lagrangeBasis s r j` at another node `r i` (`i ≠ j`) equals `0`. -/
theorem eval_lagrangeBasis_of_ne {ι : Type*} [DecidableEq ι] {s : Finset ι} (r : ι → F)
    {i j : ι} (hi : i ∈ s) (hne : i ≠ j) :
    (lagrangeBasis s r j).eval (r i) = 0 := by
  simp only [lagrangeBasis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hi⟩) (by simp)

/-- Lagrange interpolation reproduces prescribed values `y i` at every node `r i` (`i ∈ s`). -/
theorem eval_lagrangeInterpolate {ι : Type*} [DecidableEq ι] {s : Finset ι} {r : ι → F}
    (hr : Set.InjOn r s) (y : ι → F) {i : ι} (hi : i ∈ s) :
    (lagrangeInterpolate s r y).eval (r i) = y i := by
  rw [lagrangeInterpolate, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Finset.sum_eq_single i]
  · rw [eval_lagrangeBasis_self hr hi, mul_one]
  · intro j hj hji
    rw [eval_lagrangeBasis_of_ne r hi hji.symm, mul_zero]
  · intro hnot
    exact absurd hi hnot

/-- Degree bound for `lagrangeInterpolate s r y`: at most `s.card`. -/
theorem natDegree_lagrangeInterpolate_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r y : ι → F) : (lagrangeInterpolate s r y).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le (y j) (lagrangeBasis s r j)).trans ?_
  calc
    (lagrangeBasis s r j).natDegree
        ≤ ∑ k ∈ s.erase j, (C (r j - r k)⁻¹ * (X - C (r k))).natDegree := by
          rw [lagrangeBasis]
          exact Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ s.erase j, 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = (s.erase j).card := by simp
    _ ≤ s.card := Finset.card_erase_le

/-- Compile any arithmetic circuit `c : Circuit (arithSignature F) n m` into a QAP over `F`
using Lagrange interpolation at distinct gate roots `r : Fin c.size ↪ F` (`main.tex:207-225`). -/
noncomputable def compileCircuitToQAP {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) : QAP F (CircuitSymbol n c.size) c.size where
  v i := lagrangeInterpolate Finset.univ r fun d ↦ gateLeftCoeff c d i
  w i := lagrangeInterpolate Finset.univ r fun d ↦ gateRightCoeff c d i
  k i := lagrangeInterpolate Finset.univ r fun d ↦ gateOutCoeff d i
  target := targetPoly r

/-- Degree bound for `compileCircuitToQAP` (`main.tex:210`): every QAP polynomial has degree at
most the number of gates `c.size`. -/
theorem compileCircuitToQAP_hasDegreeBound {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) : (compileCircuitToQAP c r).HasDegreeBound := by
  intro i
  have hcard : (Finset.univ : Finset (Fin c.size)).card = c.size := Fintype.card_fin c.size
  refine ⟨?_, ?_, ?_⟩ <;>
    simpa [compileCircuitToQAP, hcard] using
      natDegree_lagrangeInterpolate_le (Finset.univ : Finset (Fin c.size)) r _

/-- Evaluation of compiled `vᵢ` at gate root `r d`. -/
@[simp] theorem eval_compileCircuitToQAP_v {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (i : CircuitSymbol n c.size) (d : Fin c.size) :
    ((compileCircuitToQAP c r).v i).eval (r d) = gateLeftCoeff c d i :=
  eval_lagrangeInterpolate (r.injective.injOn) _ (Finset.mem_univ d)

/-- Evaluation of compiled `wᵢ` at gate root `r d`. -/
@[simp] theorem eval_compileCircuitToQAP_w {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (i : CircuitSymbol n c.size) (d : Fin c.size) :
    ((compileCircuitToQAP c r).w i).eval (r d) = gateRightCoeff c d i :=
  eval_lagrangeInterpolate (r.injective.injOn) _ (Finset.mem_univ d)

/-- Evaluation of compiled `kᵢ` at gate root `r d`. -/
@[simp] theorem eval_compileCircuitToQAP_k {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (i : CircuitSymbol n c.size) (d : Fin c.size) :
    ((compileCircuitToQAP c r).k i).eval (r d) = gateOutCoeff d i :=
  eval_lagrangeInterpolate (r.injective.injOn) _ (Finset.mem_univ d)

/-- Property 1 of `main.tex:214`: `kᵢ(r d) = 1` if and only if symbol `i` is the output wire of
the `d`-th gate. -/
theorem compileCircuitToQAP_output_wire_iff {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (i : CircuitSymbol n c.size) (d : Fin c.size) :
    ((compileCircuitToQAP c r).k i).eval (r d) = 1 ↔ i = some (.gate d) := by
  simp only [eval_compileCircuitToQAP_k, gateOutCoeff]
  split_ifs with h
  · simp [h]
  · simp [h, zero_ne_one]

/-- Property 2 of `main.tex:215` for a multiplication gate `d`: `vᵢ(r d) ≠ 0 ∨ wᵢ(r d) ≠ 0` iff
`i` is one of the two input wires of gate `d`. -/
theorem compileCircuitToQAP_input_wire_mul_iff {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (i : CircuitSymbol n c.size) (d : Fin c.size)
    {wires : Fin 2 → Wire n c.size} (hd : c.program.lines d = ⟨.mul, wires⟩) :
    (((compileCircuitToQAP c r).v i).eval (r d) ≠ 0 ∨
      ((compileCircuitToQAP c r).w i).eval (r d) ≠ 0) ↔
      i = some (wires 0) ∨ i = some (wires 1) := by
  simp only [eval_compileCircuitToQAP_v, eval_compileCircuitToQAP_w, gateLeftCoeff,
    gateRightCoeff, hd]
  split_ifs with h0 h1 h1 <;> simp [h0, h1]

/-- Property 2 of `main.tex:215` for an addition gate `d` (assuming distinct inputs or `2 ≠ 0`):
`vᵢ(r d) ≠ 0 ∨ wᵢ(r d) ≠ 0` iff `i` is one of the two inputs or the constant symbol `one`. -/
theorem compileCircuitToQAP_input_wire_add_iff {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (i : CircuitSymbol n c.size) (d : Fin c.size)
    {wires : Fin 2 → Wire n c.size} (hd : c.program.lines d = ⟨.add, wires⟩)
    (hchar : wires 0 ≠ wires 1 ∨ (2 : F) ≠ 0) :
    (((compileCircuitToQAP c r).v i).eval (r d) ≠ 0 ∨
      ((compileCircuitToQAP c r).w i).eval (r d) ≠ 0) ↔
      i = some (wires 0) ∨ i = some (wires 1) ∨ i = none := by
  simp only [eval_compileCircuitToQAP_v, eval_compileCircuitToQAP_w, gateLeftCoeff,
    gateRightCoeff, hd]
  by_cases h0 : i = some (wires 0)
  · by_cases h1 : i = some (wires 1)
    · have hw : wires 0 = wires 1 := Option.some.inj (h0.symm.trans h1)
      have h2 : (2 : F) ≠ 0 := hchar.resolve_left (not_not.mpr hw)
      have h11 : (1 : F) + 1 ≠ 0 := by rwa [one_add_one_eq_two]
      simp [h0, hw, h11]
    · have hne : wires 0 ≠ wires 1 := fun hw ↦ h1 (h0.trans (congrArg some hw))
      simp [h0, hne]
  · by_cases h1 : i = some (wires 1)
    · have hne : wires 1 ≠ wires 0 := fun hw ↦ h0 (h1.trans (congrArg some hw))
      simp [h1, hne]
    · by_cases hn : i = none <;> simp [h0, h1, hn]

/-- Property 2 of `main.tex:215` for a constant gate `d`: `vᵢ(r d) ≠ 0 ∨ wᵢ(r d) ≠ 0` iff `i`
is the constant symbol `one` (`none`). -/
theorem compileCircuitToQAP_input_wire_const_iff {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (i : CircuitSymbol n c.size) (d : Fin c.size)
    {a : F} {wires : Fin 0 → Wire n c.size} (hd : c.program.lines d = ⟨.const a, wires⟩) :
    (((compileCircuitToQAP c r).v i).eval (r d) ≠ 0 ∨
      ((compileCircuitToQAP c r).w i).eval (r d) ≠ 0) ↔ i = none := by
  simp only [eval_compileCircuitToQAP_v, eval_compileCircuitToQAP_w, gateLeftCoeff,
    gateRightCoeff, hd]
  by_cases hn : i = none <;> simp [hn]

/-- Pointwise evaluation of `polyF` at gate root `r d` equals gate evaluation minus gate output
whenever `t none = 1`. -/
theorem compileCircuitToQAP_eval_polyF_at_root {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (t : CircuitSymbol n c.size → F) (h1 : t none = 1) (d : Fin c.size) :
    ((compileCircuitToQAP c r).polyF t).eval (r d) =
      (c.program.lines d).eval (arithInterpretation F)
        (fun i ↦ t (some (.input i))) (fun g ↦ t (some (.gate g))) -
      t (some (.gate d)) := by
  rw [QAP.eval_polyF]
  simp only [eval_compileCircuitToQAP_v, eval_compileCircuitToQAP_w, eval_compileCircuitToQAP_k]
  have hK : ∑ i : CircuitSymbol n c.size, t i * gateOutCoeff d i = t (some (.gate d)) := by
    simp [gateOutCoeff]
  rw [hK]
  have hwire (w : Wire n c.size) :
      Wire.elim (fun i ↦ t (some (.input i))) (fun g ↦ t (some (.gate g))) w = t (some w) := by
    cases w <;> rfl
  rcases hl : c.program.lines d with ⟨op, wires⟩
  cases op with
  | add =>
    have hV : ∑ i : CircuitSymbol n c.size, t i * gateLeftCoeff c d i =
        t (some (wires 0)) + t (some (wires 1)) := by
      simp only [gateLeftCoeff, hl, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hW : ∑ i : CircuitSymbol n c.size, t i * gateRightCoeff c d i = 1 := by
      simp [gateRightCoeff, hl, h1]
    rw [hV, hW, mul_one]
    simp [Line.eval, arithInterpretation, hwire]
  | mul =>
    have hV : ∑ i : CircuitSymbol n c.size, t i * gateLeftCoeff c d i = t (some (wires 0)) := by
      simp [gateLeftCoeff, hl]
    have hW : ∑ i : CircuitSymbol n c.size, t i * gateRightCoeff c d i = t (some (wires 1)) := by
      simp [gateRightCoeff, hl]
    rw [hV, hW]
    simp [Line.eval, arithInterpretation, hwire]
  | const a =>
    have hV : ∑ i : CircuitSymbol n c.size, t i * gateLeftCoeff c d i = a := by
      simp [gateLeftCoeff, hl, h1]
    have hW : ∑ i : CircuitSymbol n c.size, t i * gateRightCoeff c d i = 1 := by
      simp [gateRightCoeff, hl, h1]
    rw [hV, hW, mul_one]
    simp [Line.eval, arithInterpretation]

/-- Main QAP characterization theorem (`eqT`, `main.tex:216-221`): for any arithmetic circuit `c`,
distinct gate roots `r`, and assignment `t` with `t none = 1`, `t` is a solution to the compiled
QAP (`T ∣ F`) if and only if `t` is a valid solution to the arithmetic circuit `c`. -/
theorem compileCircuitToQAP_isSolution_iff {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (t : CircuitSymbol n c.size → F) (h1 : t none = 1) :
    (compileCircuitToQAP c r).IsSolution t ↔ IsCircuitSolution c t := by
  rw [QAP.IsSolution, compileCircuitToQAP, targetPoly_dvd_iff]
  change (∀ d : Fin c.size, ((compileCircuitToQAP c r).polyF t).eval (r d) = 0) ↔
    IsCircuitSolution c t
  simp only [compileCircuitToQAP_eval_polyF_at_root c r t h1, sub_eq_zero, IsCircuitSolution, h1,
    true_and]

/-- Full Section 3.2/3.3 program characterization (`main.tex:204,216-221`): when `t none = 1`, `t`
satisfies the compiled QAP and the output condition `outCond` iff `IsProgramSolution c outCond t`.
-/
theorem compileCircuitToQAP_isProgramSolution_iff {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) (outCond : (Fin m → F) → Prop) (t : CircuitSymbol n c.size → F)
    (h1 : t none = 1) :
    ((compileCircuitToQAP c r).IsSolution t ∧ outCond (fun j ↦ t (some (c.outputs j)))) ↔
      IsProgramSolution c outCond t := by
  rw [compileCircuitToQAP_isSolution_iff c r t h1, IsProgramSolution]

/-- Necessity of `t none = 1` in `compileCircuitToQAP_isSolution_iff` (`main.tex:208`):
the all-zero assignment `0` trivially solves every compiled QAP (`F = 0`), even for circuits with
nonzero constant gates where `IsCircuitSolution` fails. -/
theorem compileCircuitToQAP_zero_isSolution {n m : ℕ} (c : Circuit (arithSignature F) n m)
    (r : Fin c.size ↪ F) :
    (compileCircuitToQAP c r).IsSolution (0 : CircuitSymbol n c.size → F) := by
  rw [QAP.IsSolution, compileCircuitToQAP, targetPoly_dvd_iff]
  intro d
  simp

/-- Concrete 1-gate witness showing that without `t none = 1`, `Q.IsSolution t` does not imply
`IsCircuitSolution c t`: for the single-gate circuit `c` outputting constant `1`, `t = 0` solves
the compiled QAP yet fails `IsCircuitSolution c 0`. -/
theorem constOneCircuit_zero_qap_not_circuitSolution :
    let c : Circuit (arithSignature F) 0 1 :=
      ⟨Program.empty.gate ⟨.const 1, Fin.elim0⟩, fun _ ↦ .gate 0⟩
    let r : Fin c.size ↪ F := ⟨fun _ ↦ 1, fun a b _ ↦ by
      have ha : a.1 < 1 := a.2
      have hb : b.1 < 1 := b.2
      ext
      omega⟩
    (compileCircuitToQAP c r).IsSolution 0 ∧ ¬ IsCircuitSolution c 0 := by
  intro c r
  refine ⟨compileCircuitToQAP_zero_isSolution c r, ?_⟩
  intro hsol
  have h1 : (0 : F) = 1 := hsol.1
  exact zero_ne_one h1

/-- Existence and degree bound `≤ c.size` of the quotient polynomial `H` for any valid solution
of `compileCircuitToQAP c r` (`main.tex:221,237`). -/
theorem compileCircuitToQAP_exists_quotient_degree_le {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (r : Fin c.size ↪ F)
    {t : CircuitSymbol n c.size → F} (hsol : IsCircuitSolution c t) :
    ∃ H : Polynomial F,
      (compileCircuitToQAP c r).polyF t = H * (compileCircuitToQAP c r).target ∧
        H.natDegree ≤ c.size :=
  (compileCircuitToQAP c r).exists_quotient_natDegree_le
    (compileCircuitToQAP_hasDegreeBound c r)
    (targetPoly_monic r)
    (targetPoly_natDegree r)
    ((compileCircuitToQAP_isSolution_iff c r t hsol.1).mpr hsol)

/-- Canonical integer gate roots `1, 2, …, N` in a field `F` (`main.tex:212`) whenever `N` is
smaller than the characteristic (or `ringChar F = 0`). -/
def natRoots (N : ℕ) (hchar : ringChar F = 0 ∨ N < ringChar F) : Fin N ↪ F where
  toFun d := ((d.1 + 1 : ℕ) : F)
  inj' d₁ d₂ hEq := by
    ext
    rcases hchar with h0 | hlt
    · have hcp : CharP F 0 := h0 ▸ ringChar.charP F
      have : CharZero F := CharP.charP_to_charZero F
      have := Nat.cast_injective (R := F) hEq
      omega
    · have hcast : ∀ a b : ℕ, ((a : F) = (b : F)) → a % ringChar F = b % ringChar F := by
        intro a b hab
        wlog hle : a ≤ b generalizing a b
        · exact (this b a hab.symm (by omega)).symm
        have hdiff : ((b - a : ℕ) : F) = 0 := by
          rw [Nat.cast_sub hle, hab, sub_self]
        have hdvd : ringChar F ∣ (b - a) := (ringChar.spec F (b - a)).mp hdiff
        obtain ⟨k, hk⟩ := hdvd
        have hba : b = a + ringChar F * k := by omega
        rw [hba, Nat.add_mul_mod_self_left]
      have hmod : (d₁.1 + 1) % ringChar F = (d₂.1 + 1) % ringChar F :=
        hcast (d₁.1 + 1) (d₂.1 + 1) hEq
      have h1 : d₁.1 + 1 ≤ N := d₁.2
      have h2 : d₂.1 + 1 ≤ N := d₂.2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega

/-- Formalization-note counterexample (`main.tex:212,221`): when `1, …, N` are not distinct in `F`
(here `F = ZMod 2`, `N = 3`), `P(d) = 0` for all `1 ≤ d ≤ 3` does NOT imply
`∏_{d=1}^3 (X - d) ∣ P`, because `1 = 3` in `ZMod 2` creates a repeated root. -/
theorem non_distinct_roots_dvd_counterexample :
    (∀ d : Fin 3, (X * (X - 1) : Polynomial (ZMod 2)).eval ((d.1 + 1 : ℕ) : ZMod 2) = 0) ∧
      ¬ ((∏ d : Fin 3, (X - C ((d.1 + 1 : ℕ) : ZMod 2)) : Polynomial (ZMod 2)) ∣
        (X * (X - 1) : Polynomial (ZMod 2))) := by
  let P : Polynomial (ZMod 2) := X * (X - 1)
  let T : Polynomial (ZMod 2) := ∏ d : Fin 3, (X - C ((d.1 + 1 : ℕ) : ZMod 2))
  change (∀ d : Fin 3, P.eval ((d.1 + 1 : ℕ) : ZMod 2) = 0) ∧ ¬ (T ∣ P)
  constructor
  · intro d
    simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases d <;> decide
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rintro ⟨Q, hQ⟩
    have hPdeg : P.natDegree = 2 := by
      have h1 : (X : Polynomial (ZMod 2)).Monic := Polynomial.monic_X
      have h2 : (X - C (1 : ZMod 2)).Monic := Polynomial.monic_X_sub_C (1 : ZMod 2)
      have hPeq : P = X * (X - C (1 : ZMod 2)) := by simp [P]
      rw [hPeq, h1.natDegree_mul h2, Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hPdeg
      omega
    have hQne : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hPne hQ
    have hTmonic : T.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun d _ ↦ Polynomial.monic_X_sub_C _
    have hTdeg : T.natDegree = 3 := by
      have hTd : T.natDegree = ∑ d : Fin 3, (X - C ((d.1 + 1 : ℕ) : ZMod 2)).natDegree :=
        Polynomial.natDegree_prod_of_monic _ _ fun d _ ↦ Polynomial.monic_X_sub_C _
      rw [hTd]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hmuldeg : P.natDegree = T.natDegree + Q.natDegree := by
      rw [hQ, hTmonic.natDegree_mul' hQne]
    omega

end Compiler

/-! ### Concrete Arithmetic Circuit for `f₁` (`main.tex:195-205`, Figure 2) -/

section ConcreteCircuits

variable {F : Type*} [CommRing F]

/-- Append a constant gate `c` to a straight-line arithmetic program. -/
private def appendConst {n g : ℕ} (p : Program (arithSignature F) n g) (c : F) :
    Program (arithSignature F) n (g + 1) :=
  p.gate ⟨.const c, Fin.elim0⟩

/-- Append an addition gate `u + v` to a straight-line arithmetic program. -/
private def appendAdd {n g : ℕ} (p : Program (arithSignature F) n g) (u v : Wire n g) :
    Program (arithSignature F) n (g + 1) :=
  p.gate ⟨.add, ![u, v]⟩

/-- Append a multiplication gate `u * v` to a straight-line arithmetic program. -/
private def appendMul {n g : ℕ} (p : Program (arithSignature F) n g) (u v : Wire n g) :
    Program (arithSignature F) n (g + 1) :=
  p.gate ⟨.mul, ![u, v]⟩

/-- Append a 2-gate subtraction gadget `u + negOne * v` to an arithmetic program. -/
private def appendSub {n g : ℕ} (p : Program (arithSignature F) n g)
    (negOne u v : Wire n g) : Program (arithSignature F) n (g + 2) :=
  appendAdd (appendMul p negOne v) u.castSucc (Wire.gate (Fin.last g))

private theorem trace_appendConst_last {n g : ℕ} (p : Program (arithSignature F) n g)
    (c : F) (x : Fin n → F) :
    (appendConst p c).trace (arithInterpretation F) x (.gate (Fin.last g)) = c := by
  simp [appendConst, Program.trace, Program.eval_gate_last, Line.eval, arithInterpretation]

private theorem trace_appendAdd_last {n g : ℕ} (p : Program (arithSignature F) n g)
    (u v : Wire n g) (x : Fin n → F) :
    (appendAdd p u v).trace (arithInterpretation F) x (.gate (Fin.last g)) =
      p.trace (arithInterpretation F) x u + p.trace (arithInterpretation F) x v := by
  simp [appendAdd, Program.trace, Program.eval_gate_last, Line.eval, arithInterpretation]

private theorem trace_appendMul_last {n g : ℕ} (p : Program (arithSignature F) n g)
    (u v : Wire n g) (x : Fin n → F) :
    (appendMul p u v).trace (arithInterpretation F) x (.gate (Fin.last g)) =
      p.trace (arithInterpretation F) x u * p.trace (arithInterpretation F) x v := by
  simp [appendMul, Program.trace, Program.eval_gate_last, Line.eval, arithInterpretation]

private theorem trace_appendSub_last {n g : ℕ} (p : Program (arithSignature F) n g)
    (negOne u v : Wire n g) (x : Fin n → F)
    (hneg : p.trace (arithInterpretation F) x negOne = -1) :
    (appendSub p negOne u v).trace (arithInterpretation F) x (.gate (Fin.last (g + 1))) =
      p.trace (arithInterpretation F) x u - p.trace (arithInterpretation F) x v := by
  rw [appendSub, trace_appendAdd_last, appendMul, Program.trace_gate_castSucc,
    ← appendMul, trace_appendMul_last, hneg]
  ring

private theorem trace_appendSub_castAdd {n g : ℕ} (p : Program (arithSignature F) n g)
    (negOne u v : Wire n g) (x : Fin n → F) (w : Wire n g) :
    (appendSub p negOne u v).trace (arithInterpretation F) x w.castSucc.castSucc =
      p.trace (arithInterpretation F) x w := by
  rw [appendSub, appendAdd, Program.trace_gate_castSucc, appendMul, Program.trace_gate_castSucc]

/-- Helper lifting wire index `k` across a gate-count extension. -/
private def wGate {n g : ℕ} (k : ℕ) (hk : k < g) : Wire n g :=
  Wire.gate ⟨k, hk⟩

end ConcreteCircuits

/-- Explicit 24-gate arithmetic circuit computing `f₁(c₁, …, c₅)` (`main.tex:195-205`, Figure 2)
over any commutative ring `F`: 1 constant gate `-1`, 16 gates computing the 8 edge differences,
and 7 multiplication gates forming their product. -/
def circuitF1 (F : Type*) [CommRing F] : Circuit (arithSignature F) 5 1 :=
  let p0 : Program (arithSignature F) 5 1 := appendConst .empty (-1 : F)
  let p1 := appendSub p0 (wGate 0 (by omega)) (.input 0) (.input 1)
  let p2 := appendSub p1 (wGate 0 (by omega)) (.input 0) (.input 2)
  let p3 := appendSub p2 (wGate 0 (by omega)) (.input 0) (.input 3)
  let p4 := appendSub p3 (wGate 0 (by omega)) (.input 0) (.input 4)
  let p5 := appendSub p4 (wGate 0 (by omega)) (.input 1) (.input 4)
  let p6 := appendSub p5 (wGate 0 (by omega)) (.input 1) (.input 2)
  let p7 := appendSub p6 (wGate 0 (by omega)) (.input 2) (.input 3)
  let p8 := appendSub p7 (wGate 0 (by omega)) (.input 3) (.input 4)
  let m1 := appendMul p8 (wGate 2 (by omega)) (wGate 4 (by omega))
  let m2 := appendMul m1 (wGate 17 (by omega)) (wGate 6 (by omega))
  let m3 := appendMul m2 (wGate 18 (by omega)) (wGate 8 (by omega))
  let m4 := appendMul m3 (wGate 19 (by omega)) (wGate 10 (by omega))
  let m5 := appendMul m4 (wGate 20 (by omega)) (wGate 12 (by omega))
  let m6 := appendMul m5 (wGate 21 (by omega)) (wGate 14 (by omega))
  let m7 := appendMul m6 (wGate 22 (by omega)) (wGate 16 (by omega))
  ⟨m7, fun _ ↦ wGate 23 (by omega)⟩

/-- `circuitF1 F` has `24` arithmetic gates. -/
@[simp] theorem circuitF1_size (F : Type*) [CommRing F] : (circuitF1 F).size = 24 := by
  rfl

/-- `circuitF1 F` faithfully computes `polyF1` over every commutative ring `F`
(`main.tex:195-205`). -/
theorem circuitF1_computes (F : Type*) [CommRing F] :
    (circuitF1 F).Computes (arithInterpretation F) (single (polyF1 (F := F))) := by
  intro c
  funext j
  fin_cases j
  rw [single_apply]
  change (circuitF1 F).program.trace (arithInterpretation F) c ((circuitF1 F).outputs 0) = polyF1 c
  dsimp only [circuitF1]
  set p0 : Program (arithSignature F) 5 1 := appendConst .empty (-1 : F)
  set p1 := appendSub p0 (wGate 0 (by omega)) (.input 0) (.input 1)
  set p2 := appendSub p1 (wGate 0 (by omega)) (.input 0) (.input 2)
  set p3 := appendSub p2 (wGate 0 (by omega)) (.input 0) (.input 3)
  set p4 := appendSub p3 (wGate 0 (by omega)) (.input 0) (.input 4)
  set p5 := appendSub p4 (wGate 0 (by omega)) (.input 1) (.input 4)
  set p6 := appendSub p5 (wGate 0 (by omega)) (.input 1) (.input 2)
  set p7 := appendSub p6 (wGate 0 (by omega)) (.input 2) (.input 3)
  set p8 := appendSub p7 (wGate 0 (by omega)) (.input 3) (.input 4)
  set m1 := appendMul p8 (wGate 2 (by omega)) (wGate 4 (by omega))
  set m2 := appendMul m1 (wGate 17 (by omega)) (wGate 6 (by omega))
  set m3 := appendMul m2 (wGate 18 (by omega)) (wGate 8 (by omega))
  set m4 := appendMul m3 (wGate 19 (by omega)) (wGate 10 (by omega))
  set m5 := appendMul m4 (wGate 20 (by omega)) (wGate 12 (by omega))
  set m6 := appendMul m5 (wGate 21 (by omega)) (wGate 14 (by omega))
  set m7 := appendMul m6 (wGate 22 (by omega)) (wGate 16 (by omega))
  have h0_p0 : p0.trace (arithInterpretation F) c (wGate 0 (by omega)) = -1 :=
    trace_appendConst_last .empty (-1 : F) c
  have h0_p1 : p1.trace (arithInterpretation F) c (wGate 0 (by omega)) = -1 := by
    simpa [wGate] using (trace_appendSub_castAdd p0 _ _ _ c (wGate 0 (by omega))).trans h0_p0
  have h0_p2 : p2.trace (arithInterpretation F) c (wGate 0 (by omega)) = -1 := by
    simpa [wGate] using (trace_appendSub_castAdd p1 _ _ _ c (wGate 0 (by omega))).trans h0_p1
  have h0_p3 : p3.trace (arithInterpretation F) c (wGate 0 (by omega)) = -1 := by
    simpa [wGate] using (trace_appendSub_castAdd p2 _ _ _ c (wGate 0 (by omega))).trans h0_p2
  have h0_p4 : p4.trace (arithInterpretation F) c (wGate 0 (by omega)) = -1 := by
    simpa [wGate] using (trace_appendSub_castAdd p3 _ _ _ c (wGate 0 (by omega))).trans h0_p3
  have h0_p5 : p5.trace (arithInterpretation F) c (wGate 0 (by omega)) = -1 := by
    simpa [wGate] using (trace_appendSub_castAdd p4 _ _ _ c (wGate 0 (by omega))).trans h0_p4
  have h0_p6 : p6.trace (arithInterpretation F) c (wGate 0 (by omega)) = -1 := by
    simpa [wGate] using (trace_appendSub_castAdd p5 _ _ _ c (wGate 0 (by omega))).trans h0_p5
  have h0_p7 : p7.trace (arithInterpretation F) c (wGate 0 (by omega)) = -1 := by
    simpa [wGate] using (trace_appendSub_castAdd p6 _ _ _ c (wGate 0 (by omega))).trans h0_p6
  have hd1 : p1.trace (arithInterpretation F) c (wGate 2 (by omega)) = c 0 - c 1 :=
    trace_appendSub_last p0 _ _ _ c h0_p0
  have hd2 : p2.trace (arithInterpretation F) c (wGate 4 (by omega)) = c 0 - c 2 :=
    trace_appendSub_last p1 _ _ _ c h0_p1
  have hd3 : p3.trace (arithInterpretation F) c (wGate 6 (by omega)) = c 0 - c 3 :=
    trace_appendSub_last p2 _ _ _ c h0_p2
  have hd4 : p4.trace (arithInterpretation F) c (wGate 8 (by omega)) = c 0 - c 4 :=
    trace_appendSub_last p3 _ _ _ c h0_p3
  have hd5 : p5.trace (arithInterpretation F) c (wGate 10 (by omega)) = c 1 - c 4 :=
    trace_appendSub_last p4 _ _ _ c h0_p4
  have hd6 : p6.trace (arithInterpretation F) c (wGate 12 (by omega)) = c 1 - c 2 :=
    trace_appendSub_last p5 _ _ _ c h0_p5
  have hd7 : p7.trace (arithInterpretation F) c (wGate 14 (by omega)) = c 2 - c 3 :=
    trace_appendSub_last p6 _ _ _ c h0_p6
  have hd8 : p8.trace (arithInterpretation F) c (wGate 16 (by omega)) = c 3 - c 4 :=
    trace_appendSub_last p7 _ _ _ c h0_p7
  have liftSub {g k : ℕ} (p : Program (arithSignature F) 5 g) {negOne u v : Wire 5 g}
      (hk : k < g) :
      (appendSub p negOne u v).trace (arithInterpretation F) c (wGate k (by omega)) =
        p.trace (arithInterpretation F) c (wGate k hk) :=
    trace_appendSub_castAdd p negOne u v c (wGate k hk)
  have liftMul {g k : ℕ} (p : Program (arithSignature F) 5 g) {u v : Wire 5 g} (hk : k < g) :
      (appendMul p u v).trace (arithInterpretation F) c (wGate k (by omega)) =
        p.trace (arithInterpretation F) c (wGate k hk) :=
    Program.trace_gate_castSucc p _ (arithInterpretation F) c (wGate k hk)
  have h2_p8 : p8.trace (arithInterpretation F) c (wGate 2 (by omega)) = c 0 - c 1 := by
    rw [liftSub p7 (by omega), liftSub p6 (by omega), liftSub p5 (by omega), liftSub p4 (by omega),
      liftSub p3 (by omega), liftSub p2 (by omega), liftSub p1 (by omega)]
    exact hd1
  have h4_p8 : p8.trace (arithInterpretation F) c (wGate 4 (by omega)) = c 0 - c 2 := by
    rw [liftSub p7 (by omega), liftSub p6 (by omega), liftSub p5 (by omega), liftSub p4 (by omega),
      liftSub p3 (by omega), liftSub p2 (by omega)]
    exact hd2
  have h6_p8 : p8.trace (arithInterpretation F) c (wGate 6 (by omega)) = c 0 - c 3 := by
    rw [liftSub p7 (by omega), liftSub p6 (by omega), liftSub p5 (by omega), liftSub p4 (by omega),
      liftSub p3 (by omega)]
    exact hd3
  have h8_p8 : p8.trace (arithInterpretation F) c (wGate 8 (by omega)) = c 0 - c 4 := by
    rw [liftSub p7 (by omega), liftSub p6 (by omega), liftSub p5 (by omega), liftSub p4 (by omega)]
    exact hd4
  have h10_p8 : p8.trace (arithInterpretation F) c (wGate 10 (by omega)) = c 1 - c 4 := by
    rw [liftSub p7 (by omega), liftSub p6 (by omega), liftSub p5 (by omega)]
    exact hd5
  have h12_p8 : p8.trace (arithInterpretation F) c (wGate 12 (by omega)) = c 1 - c 2 := by
    rw [liftSub p7 (by omega), liftSub p6 (by omega)]
    exact hd6
  have h14_p8 : p8.trace (arithInterpretation F) c (wGate 14 (by omega)) = c 2 - c 3 := by
    rw [liftSub p7 (by omega)]
    exact hd7
  have hm1 : m1.trace (arithInterpretation F) c (wGate 17 (by omega)) =
      (c 0 - c 1) * (c 0 - c 2) := by
    rw [show wGate 17 (by omega) = Wire.gate (Fin.last 17) from rfl,
      trace_appendMul_last, h2_p8, h4_p8]
  have hm2 : m2.trace (arithInterpretation F) c (wGate 18 (by omega)) =
      (c 0 - c 1) * (c 0 - c 2) * (c 0 - c 3) := by
    rw [show wGate 18 (by omega) = Wire.gate (Fin.last 18) from rfl,
      trace_appendMul_last, hm1, liftMul p8 (by omega), h6_p8]
  have hm3 : m3.trace (arithInterpretation F) c (wGate 19 (by omega)) =
      (c 0 - c 1) * (c 0 - c 2) * (c 0 - c 3) * (c 0 - c 4) := by
    rw [show wGate 19 (by omega) = Wire.gate (Fin.last 19) from rfl,
      trace_appendMul_last, hm2, liftMul m1 (by omega), liftMul p8 (by omega), h8_p8]
  have hm4 : m4.trace (arithInterpretation F) c (wGate 20 (by omega)) =
      (c 0 - c 1) * (c 0 - c 2) * (c 0 - c 3) * (c 0 - c 4) * (c 1 - c 4) := by
    rw [show wGate 20 (by omega) = Wire.gate (Fin.last 20) from rfl,
      trace_appendMul_last, hm3, liftMul m2 (by omega), liftMul m1 (by omega),
      liftMul p8 (by omega), h10_p8]
  have hm5 : m5.trace (arithInterpretation F) c (wGate 21 (by omega)) =
      (c 0 - c 1) * (c 0 - c 2) * (c 0 - c 3) * (c 0 - c 4) * (c 1 - c 4) * (c 1 - c 2) := by
    rw [show wGate 21 (by omega) = Wire.gate (Fin.last 21) from rfl,
      trace_appendMul_last, hm4, liftMul m3 (by omega), liftMul m2 (by omega),
      liftMul m1 (by omega), liftMul p8 (by omega), h12_p8]
  have hm6 : m6.trace (arithInterpretation F) c (wGate 22 (by omega)) =
      (c 0 - c 1) * (c 0 - c 2) * (c 0 - c 3) * (c 0 - c 4) * (c 1 - c 4) * (c 1 - c 2) *
        (c 2 - c 3) := by
    rw [show wGate 22 (by omega) = Wire.gate (Fin.last 22) from rfl,
      trace_appendMul_last, hm5, liftMul m4 (by omega), liftMul m3 (by omega),
      liftMul m2 (by omega), liftMul m1 (by omega), liftMul p8 (by omega), h14_p8]
  rw [show wGate 23 (by omega) = Wire.gate (Fin.last 23) from rfl,
    trace_appendMul_last, hm6, liftMul m5 (by omega), liftMul m4 (by omega),
    liftMul m3 (by omega), liftMul m2 (by omega), liftMul m1 (by omega),
    liftMul p8 (by omega), hd8]
  rfl

/-- Explicit 12-gate arithmetic circuit computing the per-vertex 3-coloring cubic
`(1 - x)(2 - x)(3 - x)` (`polyF2Vertex`) over any commutative ring `F`. -/
def circuitF2Vertex (F : Type*) [CommRing F] : Circuit (arithSignature F) 1 1 :=
  let p0 : Program (arithSignature F) 1 1 := appendConst .empty (-1 : F)
  let p1 := appendConst p0 (1 : F)
  let p2 := appendConst p1 (2 : F)
  let p3 := appendConst p2 (3 : F)
  let p4 := appendSub p3 (wGate 0 (by omega)) (wGate 1 (by omega)) (.input 0)
  let p5 := appendSub p4 (wGate 0 (by omega)) (wGate 2 (by omega)) (.input 0)
  let p6 := appendSub p5 (wGate 0 (by omega)) (wGate 3 (by omega)) (.input 0)
  let p7 := appendMul p6 (wGate 5 (by omega)) (wGate 7 (by omega))
  let p8 := appendMul p7 (wGate 10 (by omega)) (wGate 9 (by omega))
  ⟨p8, fun _ ↦ wGate 11 (by omega)⟩

/-- `circuitF2Vertex F` has `12` arithmetic gates. -/
@[simp] theorem circuitF2Vertex_size (F : Type*) [CommRing F] :
    (circuitF2Vertex F).size = 12 := by
  rfl

/-- `circuitF2Vertex F` faithfully computes `polyF2Vertex` over every commutative ring `F`. -/
theorem circuitF2Vertex_computes (F : Type*) [CommRing F] :
    (circuitF2Vertex F).Computes (arithInterpretation F)
      (single fun x : Fin 1 → F ↦ polyF2Vertex (x 0)) := by
  intro x
  funext j
  fin_cases j
  rw [single_apply]
  change (circuitF2Vertex F).program.trace (arithInterpretation F) x
      ((circuitF2Vertex F).outputs 0) = polyF2Vertex (x 0)
  dsimp only [circuitF2Vertex]
  set p0 : Program (arithSignature F) 1 1 := appendConst .empty (-1 : F)
  set p1 := appendConst p0 (1 : F)
  set p2 := appendConst p1 (2 : F)
  set p3 := appendConst p2 (3 : F)
  set p4 := appendSub p3 (wGate 0 (by omega)) (wGate 1 (by omega)) (.input 0)
  set p5 := appendSub p4 (wGate 0 (by omega)) (wGate 2 (by omega)) (.input 0)
  set p6 := appendSub p5 (wGate 0 (by omega)) (wGate 3 (by omega)) (.input 0)
  set p7 := appendMul p6 (wGate 5 (by omega)) (wGate 7 (by omega))
  set p8 := appendMul p7 (wGate 10 (by omega)) (wGate 9 (by omega))
  have liftConst {g k : ℕ} (p : Program (arithSignature F) 1 g) {a : F} (hk : k < g) :
      (appendConst p a).trace (arithInterpretation F) x (wGate k (by omega)) =
        p.trace (arithInterpretation F) x (wGate k hk) :=
    Program.trace_gate_castSucc p _ (arithInterpretation F) x (wGate k hk)
  have liftSub {g k : ℕ} (p : Program (arithSignature F) 1 g) {negOne u v : Wire 1 g}
      (hk : k < g) :
      (appendSub p negOne u v).trace (arithInterpretation F) x (wGate k (by omega)) =
        p.trace (arithInterpretation F) x (wGate k hk) :=
    trace_appendSub_castAdd p negOne u v x (wGate k hk)
  have liftMul {g k : ℕ} (p : Program (arithSignature F) 1 g) {u v : Wire 1 g} (hk : k < g) :
      (appendMul p u v).trace (arithInterpretation F) x (wGate k (by omega)) =
        p.trace (arithInterpretation F) x (wGate k hk) :=
    Program.trace_gate_castSucc p _ (arithInterpretation F) x (wGate k hk)
  have h0_p0 : p0.trace (arithInterpretation F) x (wGate 0 (by omega)) = -1 :=
    trace_appendConst_last .empty (-1 : F) x
  have h1_p1 : p1.trace (arithInterpretation F) x (wGate 1 (by omega)) = 1 :=
    trace_appendConst_last p0 (1 : F) x
  have h2_p2 : p2.trace (arithInterpretation F) x (wGate 2 (by omega)) = 2 :=
    trace_appendConst_last p1 (2 : F) x
  have h3_p3 : p3.trace (arithInterpretation F) x (wGate 3 (by omega)) = 3 :=
    trace_appendConst_last p2 (3 : F) x
  have h0_p3 : p3.trace (arithInterpretation F) x (wGate 0 (by omega)) = -1 := by
    rw [liftConst p2 (by omega), liftConst p1 (by omega), liftConst p0 (by omega)]; exact h0_p0
  have h1_p3 : p3.trace (arithInterpretation F) x (wGate 1 (by omega)) = 1 := by
    rw [liftConst p2 (by omega), liftConst p1 (by omega)]; exact h1_p1
  have h2_p3 : p3.trace (arithInterpretation F) x (wGate 2 (by omega)) = 2 := by
    rw [liftConst p2 (by omega)]; exact h2_p2
  have h0_p4 : p4.trace (arithInterpretation F) x (wGate 0 (by omega)) = -1 := by
    rw [liftSub p3 (by omega)]; exact h0_p3
  have h0_p5 : p5.trace (arithInterpretation F) x (wGate 0 (by omega)) = -1 := by
    rw [liftSub p4 (by omega)]; exact h0_p4
  have h2_p4 : p4.trace (arithInterpretation F) x (wGate 2 (by omega)) = 2 := by
    rw [liftSub p3 (by omega)]; exact h2_p3
  have h3_p5 : p5.trace (arithInterpretation F) x (wGate 3 (by omega)) = 3 := by
    rw [liftSub p4 (by omega), liftSub p3 (by omega)]; exact h3_p3
  have hd1 : p4.trace (arithInterpretation F) x (wGate 5 (by omega)) = 1 - x 0 := by
    rw [show wGate 5 (by omega) = Wire.gate (Fin.last 5) from rfl,
      trace_appendSub_last p3 _ _ _ x h0_p3, h1_p3]
    rfl
  have hd2 : p5.trace (arithInterpretation F) x (wGate 7 (by omega)) = 2 - x 0 := by
    rw [show wGate 7 (by omega) = Wire.gate (Fin.last 7) from rfl,
      trace_appendSub_last p4 _ _ _ x h0_p4, h2_p4]
    rfl
  have hd3 : p6.trace (arithInterpretation F) x (wGate 9 (by omega)) = 3 - x 0 := by
    rw [show wGate 9 (by omega) = Wire.gate (Fin.last 9) from rfl,
      trace_appendSub_last p5 _ _ _ x h0_p5, h3_p5]
    rfl
  have hd1_p6 : p6.trace (arithInterpretation F) x (wGate 5 (by omega)) = 1 - x 0 := by
    rw [liftSub p5 (by omega), liftSub p4 (by omega)]; exact hd1
  have hd2_p6 : p6.trace (arithInterpretation F) x (wGate 7 (by omega)) = 2 - x 0 := by
    rw [liftSub p5 (by omega)]; exact hd2
  have hm1 : p7.trace (arithInterpretation F) x (wGate 10 (by omega)) = (1 - x 0) * (2 - x 0) := by
    rw [show wGate 10 (by omega) = Wire.gate (Fin.last 10) from rfl,
      trace_appendMul_last, hd1_p6, hd2_p6]
  rw [show wGate 11 (by omega) = Wire.gate (Fin.last 11) from rfl,
    trace_appendMul_last, hm1, liftMul p6 (by omega), hd3]
  rfl

/-- Prime instance for `101`, used in concrete `ZMod 101` compilation witnesses. -/
local instance instFactPrime101 : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- Distinct integer roots `1, …, 24` in `ZMod 101` for compiling `circuitF1`. -/
def circuitF1ZMod101Roots : Fin (circuitF1 (ZMod 101)).size ↪ ZMod 101 :=
  natRoots (circuitF1 (ZMod 101)).size (Or.inr (by rw [ZMod.ringChar_zmod_n]; decide))

/-- Concrete non-degenerate QAP compilation witness for `circuitF1` over `ZMod 101`: the valid
3-coloring `![1, 2, 3, 2, 3]` yields a QAP solution with nonzero output, while tampering with
the output wire breaks QAP divisibility. -/
theorem circuitF1_qap_witness :
    (compileCircuitToQAP (circuitF1 (ZMod 101)) circuitF1ZMod101Roots).IsSolution
        (circuitTraceSolution (circuitF1 (ZMod 101)) ![1, 2, 3, 2, 3]) ∧
      circuitTraceSolution (circuitF1 (ZMod 101)) ![1, 2, 3, 2, 3]
        (some ((circuitF1 (ZMod 101)).outputs 0)) ≠ 0 ∧
      ¬ (compileCircuitToQAP (circuitF1 (ZMod 101)) circuitF1ZMod101Roots).IsSolution
        (Function.update (circuitTraceSolution (circuitF1 (ZMod 101)) ![1, 2, 3, 2, 3])
          (some ((circuitF1 (ZMod 101)).outputs 0)) 0) := by
  let c := circuitF1 (ZMod 101)
  let r := circuitF1ZMod101Roots
  let Q := compileCircuitToQAP c r
  let x : Fin 5 → ZMod 101 := ![1, 2, 3, 2, 3]
  let t := circuitTraceSolution c x
  let tBad : CircuitSymbol 5 c.size → ZMod 101 := Function.update t (some (c.outputs 0)) 0
  have hsol : IsCircuitSolution c t := isCircuitSolution_circuitTraceSolution c x
  have hQsol : Q.IsSolution t := (compileCircuitToQAP_isSolution_iff c r t hsol.1).mpr hsol
  have hout : t (some (c.outputs 0)) = polyF1 x := by
    dsimp only [t]
    rw [circuitTraceSolution_output, circuitF1_computes (ZMod 101) x, single_apply]
  have hout_ne : t (some (c.outputs 0)) ≠ 0 := by
    rw [hout]
    decide
  have htBad1 : tBad none = 1 := by
    simp [tBad, t]
  have hnotBad : ¬ Q.IsSolution tBad := by
    intro hbad
    have hbadSol : IsCircuitSolution c tBad :=
      (compileCircuitToQAP_isSolution_iff c r tBad htBad1).mp hbad
    have hEq := (isCircuitSolution_iff_eq_trace c tBad).mp hbadSol
    have hIn : (fun i : Fin 5 ↦ tBad (some (.input i))) = x := by
      funext i
      have hne : (some (.input i) : CircuitSymbol 5 c.size) ≠ some (c.outputs 0) := by
        simp [c, circuitF1, wGate]
      simp [tBad, t, hne]
    rw [hIn] at hEq
    have h0 : tBad (some (c.outputs 0)) = t (some (c.outputs 0)) :=
      congrFun hEq (some (c.outputs 0))
    simp only [tBad, Function.update_self] at h0
    exact hout_ne h0.symm
  exact ⟨hQsol, hout_ne, hnotBad⟩

end Papers.arxiv_2401_02935
