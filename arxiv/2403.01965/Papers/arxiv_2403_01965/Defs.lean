module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Varun Ramanathan, Ramprasad
   Saptharishi, Ben Lee Volk, "Towards Deterministic Algorithms for Constant-Depth Factors of
   Constant-Depth Circuits", arXiv:2403.01965, https://arxiv.org/abs/2403.01965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Program
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Constant-Depth Factoring (`arXiv:2403.01965`)

This module defines the shared mathematical carriers used across the formalization of
*Towards Deterministic Algorithms for Constant-Depth Factors of Constant-Depth Circuits*
(`arXiv:2403.01965`):

- **Arithmetic circuits with division gates** (`ArithDivOp`, `arithDivSignature`,
  `ArithDivCircuit`), evaluated partially in `Option (FractionRing (MvPolynomial (Fin n) K))` so
  that division by an identically zero polynomial yields `none` (capturing spurious circuits that
  are not well-defined), together with lifting from division-free `Cslib.Circuits.Circuit`,
  numerator-denominator normal form (`ofDivPair`), and general division elimination
  (`divElimCircuit`).
- **Bit-complexity measures** (`ratBitComplexity`, `polyBitComplexity`, `adjoinRootBitComplexity`,
  `spFormulaBitComplexity`, `arithCircuitBitComplexity`, `arithDivCircuitBitComplexity`) matching
  Section 3 of `2023-KRSV-Sparse.tex`.
- **Pseudo-quotients and pseudo-resultants** (`mvPseudoQuotient`, `mvPseudoQuotientAt`,
  `uniPseudoQuotient`, `derivSq`, `uniDerivSq`, `uniPseudoResultant`, `pseudoResultant`,
  `pseudoResultantDen`, `pseudoQuotientNum`, `pseudoResultantNum`), corresponding to
  Definition `defn:pseudo-quotient` (L281) and Definition `def:pseudo-resultant` (L305).
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

universe u

/-! ### Arithmetic circuits with division gates -/

/-- The gate operations of a commutative arithmetic circuit with division gates over a field `K`:
binary addition, binary multiplication, binary division, and nullary constants from `K`. -/
inductive ArithDivOp (K : Type u) : Type u
  /-- Binary addition gate. -/
  | add
  /-- Binary multiplication gate. -/
  | mul
  /-- Binary division gate. -/
  | div
  /-- Nullary constant gate. -/
  | const (a : K)
  deriving DecidableEq

/-- The arity of an arithmetic-with-division gate operation. -/
abbrev ArithDivOp.arity {K : Type u} : ArithDivOp K → ℕ
  | .add | .mul | .div => 2
  | .const _ => 0

/-- The circuit signature of arithmetic circuits with division gates over `K`. -/
abbrev arithDivSignature (K : Type u) : Signature.{u} :=
  ⟨ArithDivOp K, ArithDivOp.arity⟩

/-- A single-output arithmetic circuit with division gates in `n` variables over `K`. -/
abbrev ArithDivCircuit (K : Type u) (n : ℕ) : Type u :=
  Circuit (arithDivSignature K) n 1

/-- Partial field arithmetic on `Option L` for a field `L`, returning `none` upon division by `0`
or whenever an operand is `none`. -/
noncomputable def arithDivOptionInterp {K L : Type*} [Field L] (constant : K → L) :
    Interpretation (arithDivSignature K) (Option L)
  | .add, x => Option.bind (x 0) fun a => Option.map (a + ·) (x 1)
  | .mul, x => Option.bind (x 0) fun a => Option.map (a * ·) (x 1)
  | .div, x => Option.bind (x 0) fun a => Option.bind (x 1) fun b =>
      @ite _ (b = 0) (Classical.propDecidable _) none (some (a / b))
  | .const c, _ => some (constant c)

@[simp] theorem arithDivOptionInterp_add {K L : Type*} [Field L] (constant : K → L)
    (a b : Option L) :
    arithDivOptionInterp constant .add ![a, b] =
      Option.bind a fun x => Option.map (x + ·) b := by rfl

@[simp] theorem arithDivOptionInterp_mul {K L : Type*} [Field L] (constant : K → L)
    (a b : Option L) :
    arithDivOptionInterp constant .mul ![a, b] =
      Option.bind a fun x => Option.map (x * ·) b := by rfl

@[simp] theorem arithDivOptionInterp_const {K L : Type*} [Field L] (constant : K → L)
    (c : K) (x : Fin 0 → Option L) :
    arithDivOptionInterp constant (.const c) x = some (constant c) := by rfl

/-- Partial evaluation of a division circuit in the rational function field
`FractionRing (MvPolynomial (Fin n) K)`. Yields `none` if any division gate receives an
identically zero denominator. -/
noncomputable def evalRat {K : Type u} [Field K] {n : ℕ}
    (c : ArithDivCircuit K n) : Option (FractionRing (MvPolynomial (Fin n) K)) :=
  c.eval (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
    (fun i => some (algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (X i))) 0

/-- A division circuit is *well-defined* when its formal evaluation in the rational function field
never divides by an identically zero polynomial. -/
@[expose] def WellDefined {K : Type u} [Field K] {n : ℕ} (c : ArithDivCircuit K n) : Prop :=
  (evalRat c).isSome

/-- A division circuit *computes* the multivariate polynomial `p` when it is well-defined and its
rational function value equals `p`. -/
@[expose] def ComputesPoly {K : Type u} [Field K] {n : ℕ}
    (c : ArithDivCircuit K n) (p : MvPolynomial (Fin n) K) : Prop :=
  evalRat c = some (algebraMap (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K)) p)

theorem wellDefined_of_computesPoly {K : Type u} [Field K] {n : ℕ}
    {c : ArithDivCircuit K n} {p : MvPolynomial (Fin n) K} (h : ComputesPoly c p) :
    WellDefined c := by
  rw [WellDefined, h]
  rfl

/-- Lift a division-free arithmetic gate operation to an arithmetic-with-division gate operation. -/
def arithOpToDiv {K : Type u} : ArithOp K → ArithDivOp K
  | .add => .add
  | .mul => .mul
  | .const a => .const a

/-- Lift a division-free program line into the division signature. -/
def lineToDiv {K : Type u} {n g : ℕ} (l : Line (arithSignature K) n g) :
    Line (arithDivSignature K) n g :=
  match l with
  | ⟨.add, w⟩ => ⟨.add, w⟩
  | ⟨.mul, w⟩ => ⟨.mul, w⟩
  | ⟨.const a, w⟩ => ⟨.const a, w⟩

/-- Lift a division-free program into the division signature. -/
def programToDiv {K : Type u} {n : ℕ} :
    ∀ {g : ℕ}, Program (arithSignature K) n g → Program (arithDivSignature K) n g
  | _, .empty => .empty
  | _, .gate p l => .gate (programToDiv p) (lineToDiv l)

/-- Lift a division-free arithmetic circuit to an arithmetic circuit with division gates of the
exact same size. -/
def circuitToDiv {K : Type u} {n m : ℕ} (c : Circuit (arithSignature K) n m) :
    Circuit (arithDivSignature K) n m where
  size := c.size
  program := programToDiv c.program
  outputs := c.outputs

@[simp] theorem size_circuitToDiv {K : Type u} {n m : ℕ}
    (c : Circuit (arithSignature K) n m) : (circuitToDiv c).size = c.size := by rfl

private theorem trace_programToDiv {K : Type u} [Field K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (w : Wire n g) :
    (programToDiv p).trace
      (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
      (fun i => some (algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (X i))) w =
      some (algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K))
        (p.trace (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X w)) := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate k => exact Fin.elim0 k
  | gate p l ih =>
    cases w with
    | input i => rfl
    | gate k =>
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [programToDiv, Program.trace_gate_last]
        cases l with
        | mk op wires =>
          cases op with
          | add =>
            simp only [lineToDiv, arithDivOptionInterp, arithInterpretationWith]
            rw [ih (wires 0), ih (wires 1)]
            simp [map_add]
          | mul =>
            simp only [lineToDiv, arithDivOptionInterp, arithInterpretationWith]
            rw [ih (wires 0), ih (wires 1)]
            simp [map_mul]
          | const a =>
            simp only [lineToDiv, arithDivOptionInterp, arithInterpretationWith]
            congr 1
      · change ((programToDiv p).gate (lineToDiv l)).trace _ _ (Wire.gate j).castSucc =
          some (algebraMap _ _ ((p.gate l).trace _ _ (Wire.gate j).castSucc))
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact ih (Wire.gate j)

/-- A lifted division-free circuit computes its formal polynomial without ever dividing by zero. -/
theorem computesPoly_circuitToDiv {K : Type u} [Field K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) :
    ComputesPoly (circuitToDiv c) (c.polynomial 0) :=
  trace_programToDiv c.program (c.outputs 0)

/-- A single binary division gate taking two inputs and outputting `x 0 / x 1`. -/
def divGateCircuit (K : Type u) : Circuit (arithDivSignature K) 2 1 where
  size := 1
  program := .gate .empty ⟨.div, fun i => .input i⟩
  outputs := fun _ => .gate 0

@[simp] theorem size_divGateCircuit (K : Type u) : (divGateCircuit K).size = 1 := by rfl

/-- Form a single-output division circuit `num / den` with one division gate at the root from two
division-free arithmetic circuits `num` and `den`. -/
def ofDivPair {K : Type u} {n : ℕ}
    (num den : Circuit (arithSignature K) n 1) : ArithDivCircuit K n :=
  (divGateCircuit K).comp ((circuitToDiv num).append (circuitToDiv den))

theorem size_ofDivPair {K : Type u} {n : ℕ} (num den : Circuit (arithSignature K) n 1) :
    (ofDivPair num den).size = num.size + den.size + 1 := by
  simp [ofDivPair, Circuit.size_comp, Circuit.size_append]

/-- Evaluation of `ofDivPair num den` in the rational function field: defined iff
`den.polynomial 0 ≠ 0`, in which case it equals `num / den`. -/
theorem evalRat_ofDivPair {K : Type u} [Field K] {n : ℕ}
    (num den : Circuit (arithSignature K) n 1) :
    evalRat (ofDivPair num den) =
      @ite _ (den.polynomial 0 = 0) (Classical.propDecidable _) none
        (some (algebraMap (MvPolynomial (Fin n) K)
            (FractionRing (MvPolynomial (Fin n) K)) (num.polynomial 0) /
          algebraMap (MvPolynomial (Fin n) K)
            (FractionRing (MvPolynomial (Fin n) K)) (den.polynomial 0))) := by
  classical
  let φ := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hnum : evalRat (circuitToDiv num) = some (φ (num.polynomial 0)) :=
    computesPoly_circuitToDiv num
  have hden : evalRat (circuitToDiv den) = some (φ (den.polynomial 0)) :=
    computesPoly_circuitToDiv den
  have h0 : Fin.append
      ((circuitToDiv num).eval
        (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (φ (X i))))
      ((circuitToDiv den).eval
        (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (φ (X i)))) (0 : Fin 2) = some (φ (num.polynomial 0)) := hnum
  have h1 : Fin.append
      ((circuitToDiv num).eval
        (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (φ (X i))))
      ((circuitToDiv den).eval
        (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (φ (X i)))) (1 : Fin 2) = some (φ (den.polynomial 0)) := hden
  have hcomp : evalRat (ofDivPair num den) =
      arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))) .div
        (Fin.append
          ((circuitToDiv num).eval
            (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
            (fun i => some (φ (X i))))
          ((circuitToDiv den).eval
            (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
            (fun i => some (φ (X i))))) := by
    simp only [evalRat, ofDivPair, Circuit.eval_comp, Circuit.eval_append]
    rfl
  rw [hcomp]
  simp only [arithDivOptionInterp, h0, h1, Option.bind_some]
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  by_cases hzero : den.polynomial 0 = 0
  · simp [hzero]
  · have hne : φ (den.polynomial 0) ≠ 0 := fun h => hzero (hinj (h.trans (map_zero φ).symm))
    simp [hzero, hne, φ]

/-- Characterization of when `ofDivPair num den` computes a polynomial `p`: the denominator is
nonzero and `num = den * p`. -/
theorem computesPoly_ofDivPair_iff {K : Type u} [Field K] {n : ℕ}
    (num den : Circuit (arithSignature K) n 1) (p : MvPolynomial (Fin n) K) :
    ComputesPoly (ofDivPair num den) p ↔
      den.polynomial 0 ≠ 0 ∧ num.polynomial 0 = den.polynomial 0 * p := by
  classical
  let φ := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  rw [ComputesPoly, evalRat_ofDivPair]
  by_cases hd : den.polynomial 0 = 0
  · simp [hd]
  · have hne : φ (den.polynomial 0) ≠ 0 := fun h => hd (hinj (h.trans (map_zero φ).symm))
    simp only [hd, ↓reduceIte, Option.some.injEq, ne_eq, not_false_eq_true, true_and]
    rw [div_eq_iff hne, mul_comm, ← map_mul]
    exact ⟨fun h => hinj h, fun h => congrArg φ h⟩

/-- A circuit in `n` variables computing the constant `a` with 1 gate. -/
def arithConstCircuit {K : Type u} (n : ℕ) (a : K) : Circuit (arithSignature K) n 1 where
  size := 1
  program := .gate .empty ⟨.const a, Fin.elim0⟩
  outputs := fun _ => .gate 0

@[simp] theorem size_arithConstCircuit {K : Type u} (n : ℕ) (a : K) :
    (arithConstCircuit n a).size = 1 := by rfl

@[simp] theorem polynomial_arithConstCircuit {K : Type u} [CommSemiring K] (n : ℕ) (a : K) :
    (arithConstCircuit n a).polynomial 0 = C a := by rfl

/-- Substitute `0` for the last variable `y` in an `(n + 1)`-variable division-free circuit. -/
def substLastZeroArith {K : Type u} [Zero K] {n m : ℕ}
    (c : Circuit (arithSignature K) (n + 1) m) : Circuit (arithSignature K) n m :=
  c.comp ((Circuit.id (arithSignature K) n).append (arithConstCircuit n 0))

theorem size_substLastZeroArith {K : Type u} [Zero K] {n m : ℕ}
    (c : Circuit (arithSignature K) (n + 1) m) :
    (substLastZeroArith c).size = c.size + 1 := by
  simp [substLastZeroArith, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Nat.add_comm]

theorem polynomial_substLastZeroArith {K : Type u} [CommSemiring K] {n m : ℕ}
    (c : Circuit (arithSignature K) (n + 1) m) (j : Fin m) :
    (substLastZeroArith c).polynomial j = specializeLast 0 (c.polynomial j) := by
  rw [specializeLast_apply, eval_lastVariableEquiv, Circuit.aeval_polynomial_mvPolynomial]
  simp only [substLastZeroArith, Circuit.polynomial, Circuit.eval_comp, Circuit.eval_append]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Fin.lastCases_last]
    change (Fin.append ((Circuit.id (arithSignature K) n).eval _ _)
      ((arithConstCircuit n 0).eval _ _)) (Fin.natAdd n (0 : Fin 1)) = C 0
    rw [Fin.append_right]
    rfl
  · rw [Fin.lastCases_castSucc]
    change (Fin.append ((Circuit.id (arithSignature K) n).eval _ _)
      ((arithConstCircuit n 0).eval _ _)) (Fin.castAdd 1 k) = X k
    rw [Fin.append_left]
    simp [Circuit.eval_wiring]

/-- A single-output division circuit in `n` variables computing a constant `a`. -/
def divConstCircuit {K : Type u} (n : ℕ) (a : K) : ArithDivCircuit K n where
  size := 1
  program := .gate .empty ⟨.const a, Fin.elim0⟩
  outputs := fun _ => .gate 0

/-- Substitute `0` for the last variable `y` in an `(n + 1)`-variable division circuit. -/
def substLastZeroDiv {K : Type u} [Zero K] {n : ℕ}
    (c : ArithDivCircuit K (n + 1)) : ArithDivCircuit K n :=
  c.comp ((Circuit.id (arithDivSignature K) n).append (divConstCircuit n 0))

theorem size_substLastZeroDiv {K : Type u} [Zero K] {n : ℕ} (c : ArithDivCircuit K (n + 1)) :
    (substLastZeroDiv c).size = c.size + 1 := by
  simp [substLastZeroDiv, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    divConstCircuit, Nat.add_comm]

/-- Auxiliary builder for `shiftPrefixCircuit`. -/
def shiftPrefixGo {K : Type u} (n : ℕ) :
    ∀ k : ℕ, (Fin k → K) → Circuit (arithSignature K) (n + 1) k
  | 0, _ => Circuit.wiring (arithSignature K) Fin.elim0
  | k + 1, b =>
    let prev := shiftPrefixGo n k (fun i => b i.castSucc)
    let one : Circuit (arithSignature K) (n + 1) 1 :=
      if hk : k < n then
        { size := 2
          program := .gate (.gate .empty ⟨.const (b (Fin.last k)), Fin.elim0⟩)
            ⟨.add, ![.input ⟨k, Nat.lt_succ_of_lt hk⟩, .gate 0]⟩
          outputs := fun _ => .gate 1 }
      else
        Circuit.wiring (arithSignature K) (fun _ => Fin.last n)
    prev.append one

/-- A division-free circuit that shifts the first `n` inputs by `a : Fin n → K` and leaves the
last input unchanged: `x_i ↦ x_i + a i`, `y ↦ y`. -/
def shiftPrefixCircuit {K : Type u} {n : ℕ} (a : Fin n → K) :
    Circuit (arithSignature K) (n + 1) (n + 1) :=
  (shiftPrefixGo n n a).append (Circuit.wiring (arithSignature K) (fun _ => Fin.last n))

private theorem size_shiftPrefixGo {K : Type u} (n : ℕ) :
    ∀ (k : ℕ) (b : Fin k → K), (shiftPrefixGo n k b).size ≤ 2 * k
  | 0, _ => by simp [shiftPrefixGo, Circuit.size_wiring]
  | k + 1, b => by
    simp only [shiftPrefixGo, Circuit.size_append]
    have ih := size_shiftPrefixGo n k (fun i => b i.castSucc)
    split_ifs
    · dsimp; omega
    · simp only [Circuit.size_wiring]; omega

theorem size_shiftPrefixCircuit_le {K : Type u} {n : ℕ} (a : Fin n → K) :
    (shiftPrefixCircuit a).size ≤ 2 * n := by
  simp only [shiftPrefixCircuit, Circuit.size_append, Circuit.size_wiring, Nat.add_zero]
  exact size_shiftPrefixGo n n a

private theorem polynomial_shiftPrefixGo {K : Type u} [CommSemiring K] (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (b : Fin k → K) (i : Fin k),
      (shiftPrefixGo n k b).polynomial i =
        X ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 hk)⟩ + C (b i)
  | 0, _, _, i => Fin.elim0 i
  | k + 1, hk, b, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hkn : k < n := Nat.lt_of_succ_le hk
      simp only [shiftPrefixGo, Circuit.polynomial, Circuit.eval_append]
      change (Fin.append ((shiftPrefixGo n k _).eval _ _) _) (Fin.natAdd k (0 : Fin 1)) = _
      rw [Fin.append_right]
      simp only [dite_eq_left hkn]
      rfl
    · simp only [shiftPrefixGo, Circuit.polynomial, Circuit.eval_append]
      change (Fin.append ((shiftPrefixGo n k _).eval _ _) _) (Fin.castAdd 1 j) = _
      rw [Fin.append_left]
      exact polynomial_shiftPrefixGo n k (Nat.le_of_succ_le hk) (fun l => b l.castSucc) j

theorem polynomial_shiftPrefixCircuit {K : Type u} [CommSemiring K] {n : ℕ} (a : Fin n → K)
    (i : Fin (n + 1)) :
    (shiftPrefixCircuit a).polynomial i =
      Fin.lastCases (X (Fin.last n)) (fun k => X k.castSucc + C (a k)) i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [shiftPrefixCircuit, Circuit.polynomial, Circuit.eval_append, Fin.lastCases_last]
    change (Fin.append _ _) (Fin.natAdd n (0 : Fin 1)) = _
    rw [Fin.append_right]
    simp [Circuit.eval_wiring]
  · simp only [shiftPrefixCircuit, Circuit.polynomial, Circuit.eval_append, Fin.lastCases_castSucc]
    change (Fin.append _ _) (Fin.castAdd 1 k) = _
    rw [Fin.append_left]
    exact polynomial_shiftPrefixGo n n le_rfl a k

/-- Shift the first `n` inputs of a division-free circuit `c` by `a : Fin n → K`, leaving the
last variable `y` unchanged. -/
def shiftPrefixArith {K : Type u} {n m : ℕ} (a : Fin n → K)
    (c : Circuit (arithSignature K) (n + 1) m) : Circuit (arithSignature K) (n + 1) m :=
  c.comp (shiftPrefixCircuit a)

theorem size_shiftPrefixArith_le {K : Type u} {n m : ℕ} (a : Fin n → K)
    (c : Circuit (arithSignature K) (n + 1) m) :
    (shiftPrefixArith a c).size ≤ c.size + 2 * n := by
  have := size_shiftPrefixCircuit_le a
  simp only [shiftPrefixArith, Circuit.size_comp]
  omega

theorem polynomial_shiftPrefixArith {K : Type u} [CommSemiring K] {n m : ℕ} (a : Fin n → K)
    (c : Circuit (arithSignature K) (n + 1) m) (j : Fin m) :
    (shiftPrefixArith a c).polynomial j = shift (Fin.lastCases 0 a) (c.polynomial j) := by
  rw [shiftPrefixArith, Circuit.polynomial, Circuit.eval_comp]
  change c.eval (arithInterpretationWith K C)
      (fun i => (shiftPrefixCircuit a).polynomial i) j = _
  rw [← Circuit.aeval_polynomial_mvPolynomial c (fun i => (shiftPrefixCircuit a).polynomial i) j,
    shift]
  congr 2
  funext i
  rw [polynomial_shiftPrefixCircuit]
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp

/-- Setting `y = 0` on a division circuit `num / den` whose denominator depends only on the
prefix variables `x_1, …, x_n` preserves `ComputesPoly` under `specializeLast 0`. -/
theorem computesPoly_substLastZero_ofDivPair {K : Type u} [Field K] {n : ℕ}
    (num : Circuit (arithSignature K) (n + 1) 1)
    (den : Circuit (arithSignature K) n 1) {p : MvPolynomial (Fin (n + 1)) K}
    (h : ComputesPoly (ofDivPair num (den.mapInputs Fin.castSucc)) p) :
    ComputesPoly (ofDivPair (substLastZeroArith num) den) (specializeLast 0 p) := by
  rw [computesPoly_ofDivPair_iff] at h ⊢
  have hdenMap : (den.mapInputs Fin.castSucc).polynomial 0 =
      rename Fin.castSucc (den.polynomial 0) := by
    rw [Circuit.polynomial, Circuit.eval_mapInputs]
    have h1 := Circuit.aeval_polynomial_mvPolynomial den (X ∘ Fin.castSucc) 0
    rw [← rename_eq_aeval] at h1
    exact h1.symm
  have hspecDen : specializeLast 0 ((den.mapInputs Fin.castSucc).polynomial 0) =
      den.polynomial 0 := by
    rw [hdenMap, specializeLast_apply, eval_lastVariableEquiv, aeval_rename]
    have h2 : (Fin.lastCases (C (0 : K)) X ∘ Fin.castSucc : Fin n → MvPolynomial (Fin n) K) = X :=
      funext fun k => by simp
    rw [h2, aeval_X_left_apply]
  refine ⟨?_, ?_⟩
  · intro hd0
    apply h.1
    rw [hdenMap, hd0, map_zero]
  · rw [polynomial_substLastZeroArith, h.2, map_mul, hspecDen]

/-- General division elimination (footnote on L761 of `2023-KRSV-Sparse.tex`): every division
program of `g` gates over `K` can be simulated by a division-free program maintaining numerator
and denominator wires `(N_w, D_w)` for every wire `w`, using at most `4 * g + 1` gates. -/
private structure DivElimState (K : Type u) (n g : ℕ) where
  size : ℕ
  prog : Program (arithSignature K) n size
  numWire : Wire n g → Wire n size
  denWire : Wire n g → Wire n size

private def divElimProg {K : Type u} [One K] {n : ℕ} :
    ∀ {g : ℕ}, Program (arithDivSignature K) n g → DivElimState K n g
  | _, .empty =>
    { size := 1
      prog := .gate .empty ⟨.const 1, Fin.elim0⟩
      numWire := fun w => match w with
        | .input i => .input i
        | .gate k => Fin.elim0 k
      denWire := fun _ => .gate 0 }
  | g + 1, .gate p l =>
    let st := divElimProg p
    match l with
    | ⟨.const a, _⟩ =>
      -- Append 2 gates: `const a` (num), `const 1` (den)
      let p1 := st.prog.gate ⟨.const a, Fin.elim0⟩
      let p2 := p1.gate ⟨.const 1, Fin.elim0⟩
      { size := st.size + 2
        prog := p2
        numWire := fun w => match w with
          | .input i => (st.numWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size, by omega⟩)
              (fun j => (st.numWire (.gate j)).castAdd 2) k
        denWire := fun w => match w with
          | .input i => (st.denWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size + 1, by omega⟩)
              (fun j => (st.denWire (.gate j)).castAdd 2) k }
    | ⟨.add, ws⟩ =>
      -- (n0/d0) + (n1/d1) = (n0*d1 + n1*d0) / (d0*d1): 4 gates
      let n0 := st.numWire (ws 0)
      let d0 := st.denWire (ws 0)
      let n1 := st.numWire (ws 1)
      let d1 := st.denWire (ws 1)
      let p1 := st.prog.gate ⟨.mul, ![n0, d1]⟩
      let p2 := p1.gate ⟨.mul, ![n1.castAdd 1, d0.castAdd 1]⟩
      let p3 := p2.gate ⟨.add, ![.gate ⟨st.size, by omega⟩, .gate ⟨st.size + 1, by omega⟩]⟩
      let p4 := p3.gate ⟨.mul, ![d0.castAdd 3, d1.castAdd 3]⟩
      { size := st.size + 4
        prog := p4
        numWire := fun w => match w with
          | .input i => (st.numWire (.input i)).castAdd 4
          | .gate k => Fin.lastCases (.gate ⟨st.size + 2, by omega⟩)
              (fun j => (st.numWire (.gate j)).castAdd 4) k
        denWire := fun w => match w with
          | .input i => (st.denWire (.input i)).castAdd 4
          | .gate k => Fin.lastCases (.gate ⟨st.size + 3, by omega⟩)
              (fun j => (st.denWire (.gate j)).castAdd 4) k }
    | ⟨.mul, ws⟩ =>
      -- (n0/d0) * (n1/d1) = (n0*n1) / (d0*d1): 2 gates
      let n0 := st.numWire (ws 0)
      let d0 := st.denWire (ws 0)
      let n1 := st.numWire (ws 1)
      let d1 := st.denWire (ws 1)
      let p1 := st.prog.gate ⟨.mul, ![n0, n1]⟩
      let p2 := p1.gate ⟨.mul, ![d0.castAdd 1, d1.castAdd 1]⟩
      { size := st.size + 2
        prog := p2
        numWire := fun w => match w with
          | .input i => (st.numWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size, by omega⟩)
              (fun j => (st.numWire (.gate j)).castAdd 2) k
        denWire := fun w => match w with
          | .input i => (st.denWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size + 1, by omega⟩)
              (fun j => (st.denWire (.gate j)).castAdd 2) k }
    | ⟨.div, ws⟩ =>
      -- (n0/d0) / (n1/d1) = (n0*d1) / (d0*n1): 2 gates
      let n0 := st.numWire (ws 0)
      let d0 := st.denWire (ws 0)
      let n1 := st.numWire (ws 1)
      let d1 := st.denWire (ws 1)
      let p1 := st.prog.gate ⟨.mul, ![n0, d1]⟩
      let p2 := p1.gate ⟨.mul, ![d0.castAdd 1, n1.castAdd 1]⟩
      { size := st.size + 2
        prog := p2
        numWire := fun w => match w with
          | .input i => (st.numWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size, by omega⟩)
              (fun j => (st.numWire (.gate j)).castAdd 2) k
        denWire := fun w => match w with
          | .input i => (st.denWire (.input i)).castAdd 2
          | .gate k => Fin.lastCases (.gate ⟨st.size + 1, by omega⟩)
              (fun j => (st.denWire (.gate j)).castAdd 2) k }

private theorem divElimProg_size_le {K : Type u} [One K] {n : ℕ} :
    ∀ {g : ℕ} (p : Program (arithDivSignature K) n g), (divElimProg p).size ≤ 4 * g + 1
  | _, .empty => by simp [divElimProg]
  | g + 1, .gate p l => by
    have ih := divElimProg_size_le p
    rcases l with ⟨op, ws⟩
    cases op <;> simp only [divElimProg] <;> omega

private theorem trace_castAdd_step {σ : Signature} {U : Type*} {n s : ℕ} (p : Program σ n s)
    (l : Line σ n s) (I : Interpretation σ U) (x : Fin n → U) (w : Wire n s) :
    (p.gate l).trace I x (w.castAdd 1) = p.trace I x w := by
  exact Program.trace_gate_castSucc p l I x w

private theorem divElimProg_correct {K : Type u} [Field K] {n : ℕ} :
    ∀ {g : ℕ} (p : Program (arithDivSignature K) n g) (w : Wire n g)
      (r : FractionRing (MvPolynomial (Fin n) K)),
      p.trace (arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K))))
        (fun i => some (algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K)) (X i))) w = some r →
      let st := divElimProg p
      let N := st.prog.trace (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        X (st.numWire w)
      let D := st.prog.trace (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        X (st.denWire w)
      D ≠ 0 ∧ r = algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) N /
        algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) D
  | _, .empty, w, r, hr => by
    cases w with
    | input i =>
      simp only [Program.trace_input, Option.some.injEq] at hr
      subst hr
      dsimp only [divElimProg]
      have h1 : (Program.empty.gate
          (⟨ArithOp.const (1 : K), Fin.elim0⟩ : Line (arithSignature K) n 0)).trace
          (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X (.gate 0) = 1 := by
        change (Program.empty.gate
          (⟨ArithOp.const (1 : K), Fin.elim0⟩ : Line (arithSignature K) n 0)).trace
          (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X (.gate (Fin.last 0)) = 1
        rw [Program.trace_gate_last]
        simp [arithInterpretationWith]
      rw [Program.trace_input, h1]
      simp
    | gate k => exact Fin.elim0 k
  | g + 1, .gate p l, w, r, hr => by
    let φ := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
    have hinj : Function.Injective φ := IsFractionRing.injective _ _
    have hmap_ne : ∀ q : MvPolynomial (Fin n) K, q ≠ 0 → φ q ≠ 0 :=
      fun q hq h0 => hq (hinj (h0.trans (map_zero φ).symm))
    let I := arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)
    let J := arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K)))
    let xJ : Fin n → Option (FractionRing (MvPolynomial (Fin n) K)) :=
      fun i => some (φ (X i))
    let st := divElimProg p
    have hcast2 : ∀ (l₁ : Line (arithSignature K) n st.size)
        (l₂ : Line (arithSignature K) n (st.size + 1)) (u : Wire n st.size),
        ((st.prog.gate l₁).gate l₂).trace I X (u.castAdd 2) = st.prog.trace I X u := by
      intro l₁ l₂ u
      have hw : u.castAdd 2 = (u.castAdd 1).castAdd 1 := by
        cases u <;> simp [Wire.castAdd, Fin.ext_iff]
      rw [hw, trace_castAdd_step, trace_castAdd_step]
    have hcast4 : ∀ (l₁ : Line (arithSignature K) n st.size)
        (l₂ : Line (arithSignature K) n (st.size + 1))
        (l₃ : Line (arithSignature K) n (st.size + 2))
        (l₄ : Line (arithSignature K) n (st.size + 3)) (u : Wire n st.size),
        ((((st.prog.gate l₁).gate l₂).gate l₃).gate l₄).trace I X (u.castAdd 4) =
          st.prog.trace I X u := by
      intro l₁ l₂ l₃ l₄ u
      have hw : u.castAdd 4 = (((u.castAdd 1).castAdd 1).castAdd 1).castAdd 1 := by
        cases u <;> simp [Wire.castAdd, Fin.ext_iff]
      rw [hw, trace_castAdd_step, trace_castAdd_step, trace_castAdd_step, trace_castAdd_step]
    rcases l with ⟨op, ws⟩
    cases w with
    | input i =>
      rw [Program.trace_input] at hr
      have hr' : p.trace J xJ (.input i) = some r := by rw [Program.trace_input]; exact hr
      have ih := divElimProg_correct p (.input i) r hr'
      cases op <;> dsimp only [divElimProg]
      · rw [hcast4, hcast4]; exact ih
      · rw [hcast2, hcast2]; exact ih
      · rw [hcast2, hcast2]; exact ih
      · rw [hcast2, hcast2]; exact ih
    | gate k =>
      revert hr
      refine Fin.lastCases (fun hr => ?_) (fun j hr => ?_) k
      · rw [Program.trace_gate_last] at hr
        cases op with
        | const a =>
          simp only [arithDivOptionInterp, Option.some.injEq] at hr
          subst hr
          dsimp only [divElimProg]
          simp only [Fin.lastCases_last]
          have hN : ((st.prog.gate ⟨.const a, Fin.elim0⟩).gate ⟨.const 1, Fin.elim0⟩).trace I X
              (.gate ⟨st.size, by omega⟩) = C a := by
            change ((st.prog.gate _).gate _).trace I X (Wire.gate (Fin.last st.size)).castSucc = _
            rw [Program.trace_gate_castSucc, Program.trace_gate_last]
            rfl
          have hD : ((st.prog.gate ⟨.const a, Fin.elim0⟩).gate ⟨.const 1, Fin.elim0⟩).trace I X
              (.gate ⟨st.size + 1, by omega⟩) = C 1 := by
            change ((st.prog.gate _).gate _).trace I X (.gate (Fin.last (st.size + 1))) = _
            rw [Program.trace_gate_last]
            rfl
          rw [hN, hD]
          refine ⟨by simp, ?_⟩
          simp [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)]
        | add =>
          simp only [arithDivOptionInterp] at hr
          let J := arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K)))
          let xJ : Fin n → Option (FractionRing (MvPolynomial (Fin n) K)) :=
            fun i => some (φ (X i))
          cases h0 : p.trace J xJ (ws 0) with
          | none => change ((p.trace J xJ (ws 0)).bind _) = _ at hr; simp [h0] at hr
          | some r0 =>
            cases h1 : p.trace J xJ (ws 1) with
            | none =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                Option.map (a + ·) (p.trace J xJ (ws 1))) = _ at hr
              simp [h0, h1] at hr
            | some r1 =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                Option.map (a + ·) (p.trace J xJ (ws 1))) = some r at hr
              simp only [h0, h1, Option.bind_some, Option.map_some, Option.some.injEq] at hr
              subst hr
              obtain ⟨hd0, hr0⟩ := divElimProg_correct p (ws 0) r0 h0
              obtain ⟨hd1, hr1⟩ := divElimProg_correct p (ws 1) r1 h1
              dsimp only [divElimProg]
              simp only [Fin.lastCases_last]
              set n0 := st.prog.trace I X (st.numWire (ws 0))
              set d0 := st.prog.trace I X (st.denWire (ws 0))
              set n1 := st.prog.trace I X (st.numWire (ws 1))
              set d1 := st.prog.trace I X (st.denWire (ws 1))
              set p1 := st.prog.gate ⟨.mul, ![st.numWire (ws 0), st.denWire (ws 1)]⟩
              set p2 := p1.gate ⟨.mul, ![(st.numWire (ws 1)).castAdd 1,
                (st.denWire (ws 0)).castAdd 1]⟩
              set p3 := p2.gate ⟨.add, ![.gate ⟨st.size, by omega⟩,
                .gate ⟨st.size + 1, by omega⟩]⟩
              set p4 := p3.gate ⟨.mul, ![(st.denWire (ws 0)).castAdd 3,
                (st.denWire (ws 1)).castAdd 3]⟩
              have hg1 : p1.trace I X (.gate (Fin.last st.size)) = n0 * d1 := by
                rw [Program.trace_gate_last]; rfl
              have hg2 : p2.trace I X (.gate (Fin.last (st.size + 1))) = n1 * d0 := by
                rw [Program.trace_gate_last]
                change p1.trace I X ((st.numWire (ws 1)).castAdd 1) *
                  p1.trace I X ((st.denWire (ws 0)).castAdd 1) = n1 * d0
                rw [trace_castAdd_step, trace_castAdd_step]
              have hg3 : p3.trace I X (.gate (Fin.last (st.size + 2))) = n0 * d1 + n1 * d0 := by
                rw [Program.trace_gate_last]
                change p2.trace I X (Wire.gate (Fin.last st.size)).castSucc +
                  p2.trace I X (.gate (Fin.last (st.size + 1))) = _
                rw [Program.trace_gate_castSucc, hg1, hg2]
              have hN : p4.trace I X (.gate ⟨st.size + 2, by omega⟩) = n0 * d1 + n1 * d0 := by
                change p4.trace I X (Wire.gate (Fin.last (st.size + 2))).castSucc = _
                rw [Program.trace_gate_castSucc, hg3]
              have hD : p4.trace I X (.gate ⟨st.size + 3, by omega⟩) = d0 * d1 := by
                change p4.trace I X (.gate (Fin.last (st.size + 3))) = _
                rw [Program.trace_gate_last]
                have h3 : ∀ u : Wire n st.size,
                    p3.trace I X (u.castAdd 3) = st.prog.trace I X u := by
                  intro u
                  have hw : u.castAdd 3 = ((u.castAdd 1).castAdd 1).castAdd 1 := by
                    cases u <;> simp [Wire.castAdd, Fin.ext_iff]
                  rw [hw, trace_castAdd_step, trace_castAdd_step, trace_castAdd_step]
                change p3.trace I X ((st.denWire (ws 0)).castAdd 3) *
                  p3.trace I X ((st.denWire (ws 1)).castAdd 3) = _
                rw [h3, h3]
              rw [hN, hD]
              refine ⟨mul_ne_zero hd0 hd1, ?_⟩
              rw [hr0, hr1, div_add_div _ _ (hmap_ne d0 hd0) (hmap_ne d1 hd1)]
              simp only [map_add, map_mul, φ]
              ring
        | mul =>
          simp only [arithDivOptionInterp] at hr
          let J := arithDivOptionInterp (algebraMap K (FractionRing (MvPolynomial (Fin n) K)))
          let xJ : Fin n → Option (FractionRing (MvPolynomial (Fin n) K)) :=
            fun i => some (φ (X i))
          cases h0 : p.trace J xJ (ws 0) with
          | none => change ((p.trace J xJ (ws 0)).bind _) = _ at hr; simp [h0] at hr
          | some r0 =>
            cases h1 : p.trace J xJ (ws 1) with
            | none =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                Option.map (a * ·) (p.trace J xJ (ws 1))) = _ at hr
              simp [h0, h1] at hr
            | some r1 =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                Option.map (a * ·) (p.trace J xJ (ws 1))) = some r at hr
              simp only [h0, h1, Option.bind_some, Option.map_some, Option.some.injEq] at hr
              subst hr
              obtain ⟨hd0, hr0⟩ := divElimProg_correct p (ws 0) r0 h0
              obtain ⟨hd1, hr1⟩ := divElimProg_correct p (ws 1) r1 h1
              dsimp only [divElimProg]
              simp only [Fin.lastCases_last]
              set n0 := st.prog.trace I X (st.numWire (ws 0))
              set d0 := st.prog.trace I X (st.denWire (ws 0))
              set n1 := st.prog.trace I X (st.numWire (ws 1))
              set d1 := st.prog.trace I X (st.denWire (ws 1))
              set p1 := st.prog.gate ⟨.mul, ![st.numWire (ws 0), st.numWire (ws 1)]⟩
              set p2 := p1.gate ⟨.mul, ![(st.denWire (ws 0)).castAdd 1,
                (st.denWire (ws 1)).castAdd 1]⟩
              have hN : p2.trace I X (.gate ⟨st.size, by omega⟩) = n0 * n1 := by
                change p2.trace I X (Wire.gate (Fin.last st.size)).castSucc = _
                rw [Program.trace_gate_castSucc, Program.trace_gate_last]; rfl
              have hD : p2.trace I X (.gate ⟨st.size + 1, by omega⟩) = d0 * d1 := by
                change p2.trace I X (.gate (Fin.last (st.size + 1))) = _
                rw [Program.trace_gate_last]
                change p1.trace I X ((st.denWire (ws 0)).castAdd 1) *
                  p1.trace I X ((st.denWire (ws 1)).castAdd 1) = _
                rw [trace_castAdd_step, trace_castAdd_step]
              rw [hN, hD]
              refine ⟨mul_ne_zero hd0 hd1, ?_⟩
              rw [hr0, hr1, div_mul_div_comm]
              simp only [map_mul]
        | div =>
          simp only [arithDivOptionInterp] at hr
          cases h0 : p.trace J xJ (ws 0) with
          | none => change ((p.trace J xJ (ws 0)).bind _) = _ at hr; simp [h0] at hr
          | some r0 =>
            cases h1 : p.trace J xJ (ws 1) with
            | none =>
              change ((p.trace J xJ (ws 0)).bind fun a =>
                (p.trace J xJ (ws 1)).bind _) = _ at hr
              simp [h0, h1] at hr
            | some r1 =>
              dsimp only [J, xJ, φ] at h0 h1
              rw [h0, h1] at hr
              simp only [Option.bind_some] at hr
              by_cases hr1z : r1 = 0
              · simp [hr1z] at hr
              · simp only [hr1z, ↓reduceIte, Option.some.injEq] at hr
                subst hr
                obtain ⟨hd0, hr0⟩ := divElimProg_correct p (ws 0) r0 h0
                obtain ⟨hd1, hr1⟩ := divElimProg_correct p (ws 1) r1 h1
                have hn1 : st.prog.trace I X (st.numWire (ws 1)) ≠ 0 := by
                  intro hzero
                  apply hr1z
                  rw [hr1, hzero, map_zero, zero_div]
                dsimp only [divElimProg]
                simp only [Fin.lastCases_last]
                set n0 := st.prog.trace I X (st.numWire (ws 0))
                set d0 := st.prog.trace I X (st.denWire (ws 0))
                set n1 := st.prog.trace I X (st.numWire (ws 1))
                set d1 := st.prog.trace I X (st.denWire (ws 1))
                set p1 := st.prog.gate ⟨.mul, ![st.numWire (ws 0), st.denWire (ws 1)]⟩
                set p2 := p1.gate ⟨.mul, ![(st.denWire (ws 0)).castAdd 1,
                  (st.numWire (ws 1)).castAdd 1]⟩
                have hN : p2.trace I X (.gate ⟨st.size, by omega⟩) = n0 * d1 := by
                  change p2.trace I X (Wire.gate (Fin.last st.size)).castSucc = _
                  rw [Program.trace_gate_castSucc, Program.trace_gate_last]; rfl
                have hD : p2.trace I X (.gate ⟨st.size + 1, by omega⟩) = d0 * n1 := by
                  change p2.trace I X (.gate (Fin.last (st.size + 1))) = _
                  rw [Program.trace_gate_last]
                  change p1.trace I X ((st.denWire (ws 0)).castAdd 1) *
                    p1.trace I X ((st.numWire (ws 1)).castAdd 1) = _
                  rw [trace_castAdd_step, trace_castAdd_step]
                rw [hN, hD]
                refine ⟨mul_ne_zero hd0 hn1, ?_⟩
                rw [hr0, hr1, div_div_div_eq]
                simp only [map_mul]
      · change ((p.gate _).trace _ _ (Wire.gate j).castSucc) = some r at hr
        rw [Program.trace_gate_castSucc] at hr
        have ih := divElimProg_correct p (.gate j) r hr
        cases op <;> dsimp only [divElimProg] <;> simp only [Fin.lastCases_castSucc]
        · rw [hcast4, hcast4]; exact ih
        · rw [hcast2, hcast2]; exact ih
        · rw [hcast2, hcast2]; exact ih
        · rw [hcast2, hcast2]; exact ih

/-- Eliminate all internal division gates from `c : ArithDivCircuit K n`, returning a pair of
division-free circuits `(num, den)` of size at most `4 * c.size + 1` each. -/
def divElimPair {K : Type u} [One K] {n : ℕ} (c : ArithDivCircuit K n) :
    Circuit (arithSignature K) n 1 × Circuit (arithSignature K) n 1 :=
  let st := divElimProg c.program
  ({ size := st.size, program := st.prog, outputs := fun _ => st.numWire (c.outputs 0) },
   { size := st.size, program := st.prog, outputs := fun _ => st.denWire (c.outputs 0) })

theorem size_divElimPair_le {K : Type u} [One K] {n : ℕ} (c : ArithDivCircuit K n) :
    (divElimPair c).1.size ≤ 4 * c.size + 1 ∧ (divElimPair c).2.size ≤ 4 * c.size + 1 :=
  ⟨divElimProg_size_le c.program, divElimProg_size_le c.program⟩

/-- Correctness of general division elimination: if `c` computes `p`, then `(divElimPair c)`
gives division-free circuits `(num, den)` with `den ≠ 0` and `num = den * p`. -/
theorem divElimPair_correct {K : Type u} [Field K] {n : ℕ} {c : ArithDivCircuit K n}
    {p : MvPolynomial (Fin n) K} (hc : ComputesPoly c p) :
    (divElimPair c).2.polynomial 0 ≠ 0 ∧
      (divElimPair c).1.polynomial 0 = (divElimPair c).2.polynomial 0 * p := by
  obtain ⟨hd, hrat⟩ := divElimProg_correct c.program (c.outputs 0) _ hc
  refine ⟨hd, ?_⟩
  let φ := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hne : φ ((divElimPair c).2.polynomial 0) ≠ 0 :=
    fun h => hd (hinj (h.trans (map_zero φ).symm))
  have hmul : φ ((divElimPair c).1.polynomial 0) =
      φ ((divElimPair c).2.polynomial 0) * φ p :=
    ((eq_div_iff hne).mp hrat).symm.trans (mul_comm _ _)
  rw [← map_mul] at hmul
  exact hinj hmul

/-! ### Bit-complexity measures -/

/-- Bit-complexity of a rational number `q` in reduced form: bit-length of numerator plus
bit-length of denominator plus sign bit. -/
@[expose] def ratBitComplexity (q : ℚ) : ℕ :=
  (Nat.log 2 q.num.natAbs + 1) + (Nat.log 2 q.den + 1) + 1

theorem ratBitComplexity_eq_add (q : ℚ) :
    ratBitComplexity q = (Nat.log 2 q.num.natAbs + 1) + (Nat.log 2 q.den + 1) + 1 := rfl

theorem ratBitComplexity_zero : ratBitComplexity 0 = 3 := by simp [ratBitComplexity]

theorem ratBitComplexity_one : ratBitComplexity 1 = 3 := by simp [ratBitComplexity]

theorem ratBitComplexity_pos (q : ℚ) : 1 ≤ ratBitComplexity q := by
  unfold ratBitComplexity; omega

theorem ratBitComplexity_natCast (k : ℕ) : ratBitComplexity (k : ℚ) = Nat.log 2 k + 3 := by
  simp [ratBitComplexity]

theorem ratBitComplexity_neg (q : ℚ) : ratBitComplexity (-q) = ratBitComplexity q := by
  simp [ratBitComplexity]

/-- Bit-complexity of a univariate rational polynomial: the sum of bit-complexities of its
coefficients up to its degree. -/
@[expose] def polyBitComplexity (p : Polynomial ℚ) : ℕ :=
  ∑ i ∈ range (p.natDegree + 1), ratBitComplexity (p.coeff i)

theorem polyBitComplexity_eq_sum (p : Polynomial ℚ) :
    polyBitComplexity p = ∑ i ∈ range (p.natDegree + 1), ratBitComplexity (p.coeff i) := rfl

/-- Bit-complexity of an element of `ℚ[u] / ⟨A(u)⟩` represented by its unique remainder of degree
less than `deg A`. -/
@[expose] noncomputable def adjoinRootBitComplexity {A : Polynomial ℚ} (hA : A.Monic)
    (x : AdjoinRoot A) : ℕ :=
  polyBitComplexity (AdjoinRoot.modByMonicHom hA x)

theorem adjoinRootBitComplexity_eq_modByMonic {A : Polynomial ℚ} (hA : A.Monic)
    (x : AdjoinRoot A) :
    adjoinRootBitComplexity hA x = polyBitComplexity (AdjoinRoot.modByMonicHom hA x) := rfl

/-- Sum of bit-complexities of all constants appearing in an `SPFormula` over `ℚ`. -/
@[expose] def spFormulaConstBit {n : ℕ} : SPFormula ℚ n → ℕ
  | .input _ => 0
  | .gate (.add _ c) args => (∑ j, ratBitComplexity (c j)) + ∑ j, spFormulaConstBit (args j)
  | .gate (.mul _) args => ∑ j, spFormulaConstBit (args j)
  | .gate (.const a) _ => ratBitComplexity a

theorem spFormulaConstBit_input {n : ℕ} (i : Fin n) :
    spFormulaConstBit (.input i : SPFormula ℚ n) = 0 := rfl

theorem spFormulaConstBit_add {n m : ℕ} (c : Fin m → ℚ) (args : Fin m → SPFormula ℚ n) :
    spFormulaConstBit (SPFormula.add c args) =
      (∑ j, ratBitComplexity (c j)) + ∑ j, spFormulaConstBit (args j) := rfl

theorem spFormulaConstBit_mul {n m : ℕ} (args : Fin m → SPFormula ℚ n) :
    spFormulaConstBit (SPFormula.mul args) = ∑ j, spFormulaConstBit (args j) := rfl

theorem spFormulaConstBit_const {n : ℕ} (a : ℚ) :
    spFormulaConstBit (SPFormula.const a : SPFormula ℚ n) = ratBitComplexity a := rfl

theorem spFormulaConstBit_gate_const {n : ℕ} (a : ℚ) (args : Fin 0 → SPFormula ℚ n) :
    spFormulaConstBit (Formula.gate (.const a) args) = ratBitComplexity a := rfl

/-- Total bit-complexity of an `SPFormula` over `ℚ`: node count plus bit-complexities of all
constants. -/
@[expose] def spFormulaBitComplexity {n : ℕ} (F : SPFormula ℚ n) : ℕ :=
  F.nodeCount + spFormulaConstBit F

theorem spFormulaBitComplexity_eq_add {n : ℕ} (F : SPFormula ℚ n) :
    spFormulaBitComplexity F = F.nodeCount + spFormulaConstBit F := rfl

theorem nodeCount_le_spFormulaBitComplexity {n : ℕ} (F : SPFormula ℚ n) :
    F.nodeCount ≤ spFormulaBitComplexity F :=
  Nat.le_add_right _ _

/-- Bit-complexity of a single division-free arithmetic gate given a scalar cost function `bit`. -/
@[expose] def arithOpBit {K : Type u} (bit : K → ℕ) : ArithOp K → ℕ
  | .add | .mul => 1
  | .const a => bit a + 1

theorem arithOpBit_add {K : Type u} (bit : K → ℕ) : arithOpBit bit .add = 1 := rfl
theorem arithOpBit_mul {K : Type u} (bit : K → ℕ) : arithOpBit bit .mul = 1 := rfl
theorem arithOpBit_const {K : Type u} (bit : K → ℕ) (a : K) :
    arithOpBit bit (.const a) = bit a + 1 := rfl

/-- Bit-complexity of a division-free arithmetic circuit: sum of gate and constant costs across
all lines of its program. -/
@[expose] def arithCircuitBitComplexity {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (c : Circuit (arithSignature K) n m) : ℕ :=
  c.program.foldl (fun acc l => acc + arithOpBit bit l.op) 0

theorem arithCircuitBitComplexity_eq_foldl {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (c : Circuit (arithSignature K) n m) :
    arithCircuitBitComplexity bit c =
      c.program.foldl (fun acc l => acc + arithOpBit bit l.op) 0 := rfl

/-- Bit-complexity of a single arithmetic-with-division gate given a scalar cost function `bit`. -/
@[expose] def arithDivOpBit {K : Type u} (bit : K → ℕ) : ArithDivOp K → ℕ
  | .add | .mul | .div => 1
  | .const a => bit a + 1

/-- Bit-complexity of an arithmetic circuit with division gates. -/
@[expose] def arithDivCircuitBitComplexity {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (c : Circuit (arithDivSignature K) n m) : ℕ :=
  c.program.foldl (fun acc l => acc + arithDivOpBit bit l.op) 0

private theorem foldl_arithOpBit_append {K : Type u} (bit : K → ℕ) {n g₁ k g₂ : ℕ}
    (p : Program (arithSignature K) n g₁) (feed : Fin k → Wire n g₁)
    (q : Program (arithSignature K) k g₂) :
    (p.append feed q).foldl (fun acc l => acc + arithOpBit bit l.op) 0 =
      p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 +
        q.foldl (fun acc l => acc + arithOpBit bit l.op) 0 := by
  induction q with
  | empty =>
    change p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 =
      p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 + 0
    omega
  | gate q l ih =>
    change ((p.append feed q).gate _).foldl (fun acc l => acc + arithOpBit bit l.op) 0 = _
    rw [Program.foldl_gate, Program.foldl_gate, Line.mapWires_op, ih, Nat.add_assoc]

private theorem foldl_arithDivOpBit_append {K : Type u} (bit : K → ℕ) {n g₁ k g₂ : ℕ}
    (p : Program (arithDivSignature K) n g₁) (feed : Fin k → Wire n g₁)
    (q : Program (arithDivSignature K) k g₂) :
    (p.append feed q).foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 =
      p.foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 +
        q.foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 := by
  induction q with
  | empty =>
    change p.foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 =
      p.foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 + 0
    omega
  | gate q l ih =>
    change ((p.append feed q).gate _).foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 = _
    rw [Program.foldl_gate, Program.foldl_gate, Line.mapWires_op, ih, Nat.add_assoc]

private theorem foldl_arithDivOpBit_programToDiv {K : Type u} (bit : K → ℕ) {n g : ℕ}
    (p : Program (arithSignature K) n g) :
    (programToDiv p).foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 =
      p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    simp only [programToDiv, Program.foldl_gate, ih]
    rcases l with ⟨op, w⟩
    cases op <;> rfl

theorem arithDivCircuitBitComplexity_circuitToDiv {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (c : Circuit (arithSignature K) n m) :
    arithDivCircuitBitComplexity bit (circuitToDiv c) = arithCircuitBitComplexity bit c :=
  foldl_arithDivOpBit_programToDiv bit c.program

theorem arithCircuitBitComplexity_comp {K : Type u} (bit : K → ℕ) {n m p : ℕ}
    (d : Circuit (arithSignature K) m p) (c : Circuit (arithSignature K) n m) :
    arithCircuitBitComplexity bit (d.comp c) =
      arithCircuitBitComplexity bit c + arithCircuitBitComplexity bit d :=
  foldl_arithOpBit_append bit c.program c.outputs d.program

theorem arithCircuitBitComplexity_append {K : Type u} (bit : K → ℕ) {n m p : ℕ}
    (c : Circuit (arithSignature K) n m) (d : Circuit (arithSignature K) n p) :
    arithCircuitBitComplexity bit (c.append d) =
      arithCircuitBitComplexity bit c + arithCircuitBitComplexity bit d :=
  foldl_arithOpBit_append bit c.program Wire.input d.program

theorem arithDivCircuitBitComplexity_comp {K : Type u} (bit : K → ℕ) {n m p : ℕ}
    (d : Circuit (arithDivSignature K) m p) (c : Circuit (arithDivSignature K) n m) :
    arithDivCircuitBitComplexity bit (d.comp c) =
      arithDivCircuitBitComplexity bit c + arithDivCircuitBitComplexity bit d :=
  foldl_arithDivOpBit_append bit c.program c.outputs d.program

theorem arithDivCircuitBitComplexity_append {K : Type u} (bit : K → ℕ) {n m p : ℕ}
    (c : Circuit (arithDivSignature K) n m) (d : Circuit (arithDivSignature K) n p) :
    arithDivCircuitBitComplexity bit (c.append d) =
      arithDivCircuitBitComplexity bit c + arithDivCircuitBitComplexity bit d :=
  foldl_arithDivOpBit_append bit c.program Wire.input d.program

theorem arithDivCircuitBitComplexity_ofDivPair {K : Type u} (bit : K → ℕ) {n : ℕ}
    (num den : Circuit (arithSignature K) n 1) :
    arithDivCircuitBitComplexity bit (ofDivPair num den) =
      arithCircuitBitComplexity bit num + arithCircuitBitComplexity bit den + 1 := by
  rw [ofDivPair, arithDivCircuitBitComplexity_comp, arithDivCircuitBitComplexity_append,
    arithDivCircuitBitComplexity_circuitToDiv, arithDivCircuitBitComplexity_circuitToDiv]
  rfl

private theorem divElimProg_bit_le {K : Type u} [One K] (bit : K → ℕ) {n : ℕ} :
    ∀ {g : ℕ} (p : Program (arithDivSignature K) n g),
      (divElimProg p).prog.foldl (fun acc l => acc + arithOpBit bit l.op) 0 ≤
        (bit 1 + 4) * p.foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 + (bit 1 + 1)
  | _, .empty => by
    simp [divElimProg, Program.foldl, arithOpBit]
  | g + 1, .gate p l => by
    have ih := divElimProg_bit_le bit p
    rcases l with ⟨op, ws⟩
    cases op with
    | const a =>
      simp only [divElimProg, Program.foldl_gate]
      change _ + (bit a + 1) + (bit 1 + 1) ≤ (bit 1 + 4) * (_ + (bit a + 1)) + (bit 1 + 1)
      nlinarith
    | add =>
      simp only [divElimProg, Program.foldl_gate]
      change _ + 1 + 1 + 1 + 1 ≤ (bit 1 + 4) * (_ + 1) + (bit 1 + 1)
      nlinarith
    | mul =>
      simp only [divElimProg, Program.foldl_gate]
      change _ + 1 + 1 ≤ (bit 1 + 4) * (_ + 1) + (bit 1 + 1)
      nlinarith
    | div =>
      simp only [divElimProg, Program.foldl_gate]
      change _ + 1 + 1 ≤ (bit 1 + 4) * (_ + 1) + (bit 1 + 1)
      nlinarith

/-- Bit-complexity bound for general division elimination (`divElimPair`). -/
theorem bitComplexity_divElimPair_le {K : Type u} [One K] (bit : K → ℕ) {n : ℕ}
    (c : ArithDivCircuit K n) :
    arithCircuitBitComplexity bit (divElimPair c).1 ≤
        (bit 1 + 4) * arithDivCircuitBitComplexity bit c + (bit 1 + 1) ∧
      arithCircuitBitComplexity bit (divElimPair c).2 ≤
        (bit 1 + 4) * arithDivCircuitBitComplexity bit c + (bit 1 + 1) :=
  ⟨divElimProg_bit_le bit c.program, divElimProg_bit_le bit c.program⟩

private theorem size_le_foldl_arithOpBit {K : Type u} (bit : K → ℕ) {n g : ℕ}
    (p : Program (arithSignature K) n g) :
    g ≤ p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 := by
  induction p with
  | empty => exact le_rfl
  | gate p l ih =>
    simp only [Program.foldl_gate]
    have h1 : 1 ≤ arithOpBit bit l.op := by cases l.op <;> simp [arithOpBit]
    omega

theorem size_le_arithCircuitBitComplexity {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (c : Circuit (arithSignature K) n m) :
    c.size ≤ arithCircuitBitComplexity bit c :=
  size_le_foldl_arithOpBit bit c.program

private theorem size_le_foldl_arithDivOpBit {K : Type u} (bit : K → ℕ) {n g : ℕ}
    (p : Program (arithDivSignature K) n g) :
    g ≤ p.foldl (fun acc l => acc + arithDivOpBit bit l.op) 0 := by
  induction p with
  | empty => exact le_rfl
  | gate p l ih =>
    simp only [Program.foldl_gate]
    have h1 : 1 ≤ arithDivOpBit bit l.op := by cases l.op <;> simp [arithDivOpBit]
    omega

theorem size_le_arithDivCircuitBitComplexity {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (c : Circuit (arithDivSignature K) n m) :
    c.size ≤ arithDivCircuitBitComplexity bit c :=
  size_le_foldl_arithDivOpBit bit c.program

private theorem foldl_arithOpBit_le_of_const_le {K : Type u} {bit : K → ℕ} {n B : ℕ} :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g),
      (∀ (k : ℕ) (l : Line (arithSignature K) n k) (a : K),
        l.op = .const a → bit a ≤ B) →
      p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 ≤ g * (B + 1)
  | _, .empty, _ => by simp [Program.foldl]
  | g + 1, .gate p l, hB => by
    simp only [Program.foldl_gate]
    have hl : arithOpBit bit l.op ≤ B + 1 := by
      cases hop : l.op with
      | add | mul => simp [arithOpBit]
      | const a =>
        simp only [arithOpBit]
        have := hB _ l a hop
        omega
    have ih := foldl_arithOpBit_le_of_const_le p hB
    nlinarith

/-- Upper bound on the bit-complexity of a division-free circuit when every constant in the
circuit has bit-complexity at most `B`. -/
theorem arithCircuitBitComplexity_le_of_const_le {K : Type u} {bit : K → ℕ} {n m B : ℕ}
    {c : Circuit (arithSignature K) n m}
    (hB : ∀ (k : ℕ) (l : Line (arithSignature K) n k) (a : K),
      l.op = .const a → bit a ≤ B) :
    arithCircuitBitComplexity bit c ≤ c.size * (B + 1) :=
  foldl_arithOpBit_le_of_const_le c.program hB

/-- Predicate asserting that every constant appearing in a division-free program has bit-complexity
at most `B`. -/
@[expose] def ProgConstBitLe {K : Type u} (bit : K → ℕ) (B : ℕ) {n : ℕ} :
    ∀ {g : ℕ}, Program (arithSignature K) n g → Prop
  | _, .empty => True
  | _, .gate p l => ProgConstBitLe bit B p ∧ ∀ a, l.op = .const a → bit a ≤ B

private theorem foldl_arithOpBit_le_of_progConstBitLe {K : Type u} {bit : K → ℕ} {n B : ℕ} :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g),
      ProgConstBitLe bit B p →
      p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 ≤ g * (B + 1)
  | _, .empty, _ => by simp [Program.foldl]
  | g + 1, .gate p l, hB => by
    simp only [Program.foldl_gate]
    have hl : arithOpBit bit l.op ≤ B + 1 := by
      cases hop : l.op with
      | add | mul => simp [arithOpBit]
      | const a =>
        simp only [arithOpBit]
        have := hB.2 a hop
        omega
    have := foldl_arithOpBit_le_of_progConstBitLe p hB.1
    nlinarith

theorem arithCircuitBitComplexity_le_of_progConstBitLe {K : Type u} {bit : K → ℕ} {n m B : ℕ}
    {c : Circuit (arithSignature K) n m} (hB : ProgConstBitLe bit B c.program) :
    arithCircuitBitComplexity bit c ≤ c.size * (B + 1) :=
  foldl_arithOpBit_le_of_progConstBitLe c.program hB

/-! ### Univariate polynomial truncation, pseudo-quotient, and pseudo-resultant -/

/-- Truncate a univariate polynomial `p` to terms of degree at most `k`, matching
`\mathrm{Hom}_{\le k}(p)` for univariate polynomials. -/
@[expose] noncomputable def polyTrunc {R : Type*} [Semiring R] (k : ℕ) (p : Polynomial R) :
    Polynomial R :=
  ∑ i ∈ range (k + 1), Polynomial.monomial i (p.coeff i)

@[simp] theorem coeff_polyTrunc {R : Type*} [Semiring R] (k : ℕ) (p : Polynomial R) (i : ℕ) :
    (polyTrunc k p).coeff i = if i ≤ k then p.coeff i else 0 := by
  rw [polyTrunc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hi : i ≤ k
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_of_le hi)) h
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hlt : b < k + 1 := mem_range.1 hb
    have hne : b ≠ i := by omega
    simp [hne]

theorem polyTrunc_eq_self {R : Type*} [Semiring R] {k : ℕ} {p : Polynomial R}
    (hp : p.natDegree ≤ k) : polyTrunc k p = p := by
  ext i
  rw [coeff_polyTrunc]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem polyTrunc_add {R : Type*} [Semiring R] (k : ℕ) (p q : Polynomial R) :
    polyTrunc k (p + q) = polyTrunc k p + polyTrunc k q := by
  ext i; simp only [coeff_polyTrunc, Polynomial.coeff_add]; split_ifs <;> simp

theorem polyTrunc_sub {R : Type*} [Ring R] (k : ℕ) (p q : Polynomial R) :
    polyTrunc k (p - q) = polyTrunc k p - polyTrunc k q := by
  ext i; simp only [coeff_polyTrunc, Polynomial.coeff_sub]; split_ifs <;> simp

theorem polyTrunc_eq_sum {R : Type*} [Semiring R] (k : ℕ) (p : Polynomial R) :
    polyTrunc k p = ∑ i ∈ range (k + 1), Polynomial.monomial i (p.coeff i) := rfl

theorem polyTrunc_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (k : ℕ) (p : Polynomial R) :
    (polyTrunc k p).map φ = polyTrunc k (p.map φ) := by
  ext i; simp only [Polynomial.coeff_map, coeff_polyTrunc]; split_ifs <;> simp

theorem polyTrunc_zero {R : Type*} [Semiring R] (k : ℕ) :
    polyTrunc k (0 : Polynomial R) = 0 := by
  ext i; simp [coeff_polyTrunc]

/-- **Multivariate pseudo-quotient** (`defn:pseudo-quotient`, L281–290, Forbes 2015):
for `f, g ∈ F[x]` with `g(0) = β ≠ 0`, `D = deg f`, `d = deg g`, and `g̃ = 1 - g / β`,
computes `\mathrm{Hom}_{\le D - d}((f / β) · ∑_{i=0}^{D-d} g̃^i)` (and `0` if `D < d`). -/
@[expose] noncomputable def mvPseudoQuotient {σ F : Type*} [Field F]
    (f g : MvPolynomial σ F) : MvPolynomial σ F :=
  let D := f.totalDegree
  let d := g.totalDegree
  let β := constantCoeff g
  let gTilde := 1 - C β⁻¹ * g
  if d ≤ D then
    truncateTotalDegree (D - d) (C β⁻¹ * f * ∑ i ∈ range (D - d + 1), gTilde ^ i)
  else 0

theorem mvPseudoQuotient_eq_ite {σ F : Type*} [Field F] (f g : MvPolynomial σ F) :
    mvPseudoQuotient f g =
      if g.totalDegree ≤ f.totalDegree then
        truncateTotalDegree (f.totalDegree - g.totalDegree)
          (C (constantCoeff g)⁻¹ * f *
            ∑ i ∈ range (f.totalDegree - g.totalDegree + 1), (1 - C (constantCoeff g)⁻¹ * g) ^ i)
      else 0 := rfl

/-- **Multivariate pseudo-quotient around `α`** (`defn:pseudo-quotient`, L289):
`Q̃(x - α)` where `Q̃` is the pseudo-quotient of `f(x + α)` and `g(x + α)`. -/
@[expose] noncomputable def mvPseudoQuotientAt {σ F : Type*} [Field F]
    (α : σ → F) (f g : MvPolynomial σ F) : MvPolynomial σ F :=
  shift (-α) (mvPseudoQuotient (shift α f) (shift α g))

theorem mvPseudoQuotientAt_eq_shift {σ F : Type*} [Field F] (α : σ → F)
    (f g : MvPolynomial σ F) :
    mvPseudoQuotientAt α f g = shift (-α) (mvPseudoQuotient (shift α f) (shift α g)) := rfl

/-- **Univariate pseudo-quotient** (`defn:pseudo-quotient`, L281–290, univariate case):
for `f, g ∈ F[y]` with `g(0) = β ≠ 0`, `D = deg f`, `d = deg g`, and `g̃ = 1 - g / β`,
computes `polyTrunc (D - d) ((f / β) · ∑_{i=0}^{D-d} g̃^i)` (and `0` if `D < d`). -/
@[expose] noncomputable def uniPseudoQuotient {F : Type*} [Field F]
    (f g : Polynomial F) : Polynomial F :=
  let D := f.natDegree
  let d := g.natDegree
  let β := g.coeff 0
  let gTilde := 1 - Polynomial.C β⁻¹ * g
  if d ≤ D then
    polyTrunc (D - d) (Polynomial.C β⁻¹ * f * ∑ i ∈ range (D - d + 1), gTilde ^ i)
  else 0

theorem uniPseudoQuotient_eq_ite {F : Type*} [Field F] (f g : Polynomial F) :
    uniPseudoQuotient f g =
      if g.natDegree ≤ f.natDegree then
        polyTrunc (f.natDegree - g.natDegree)
          (Polynomial.C (g.coeff 0)⁻¹ * f *
            ∑ i ∈ range (f.natDegree - g.natDegree + 1), (1 - Polynomial.C (g.coeff 0)⁻¹ * g) ^ i)
      else 0 := rfl

/-- Formal partial derivative with respect to the distinguished last variable `y = x_n`. -/
@[expose] noncomputable def lastVarDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin (n + 1)) R :=
  pderiv (Fin.last n) f

theorem lastVarDeriv_eq_pderiv {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : lastVarDeriv f = pderiv (Fin.last n) f := rfl

theorem lastVariableEquiv_lastVarDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    lastVariableEquiv R n (lastVarDeriv f) = (lastVariableEquiv R n f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [lastVarDeriv, lastVariableEquiv_C, Polynomial.derivative_C]
  | add p q hp hq =>
    simp only [lastVarDeriv, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [lastVarDeriv, map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Polynomial.derivative_mul] at hp ⊢
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Pi.single_eq_same, mul_one, map_add, map_mul, lastVariableEquiv_X_last,
        Polynomial.derivative_X, hp]
      ring
    · have hne : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
      simp only [Pi.single_eq_of_ne hne, mul_zero, zero_add, map_mul,
        lastVariableEquiv_X_castSucc, Polynomial.derivative_C, add_zero, hp]
      ring

/-- The squared `y`-derivative `S_f(x, y) := (∂_y f(x, y))^2` (Section 4, L303). -/
@[expose] noncomputable def derivSq {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin (n + 1)) R :=
  lastVarDeriv f ^ 2

/-- The univariate squared derivative `S_p(y) := (∂_y p(y))^2` (Section 4, L303). -/
@[expose] noncomputable def uniDerivSq {R : Type*} [CommSemiring R] (f : Polynomial R) :
    Polynomial R :=
  f.derivative ^ 2

theorem lastVariableEquiv_derivSq {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    lastVariableEquiv R n (derivSq f) = uniDerivSq (lastVariableEquiv R n f) := by
  simp [derivSq, uniDerivSq, lastVariableEquiv_lastVarDeriv]

/-- Evaluate the prefix variables `x_1, …, x_n` of `p(x, y)` at `a : Fin n → R`, yielding a
univariate polynomial in `y`. -/
@[expose] noncomputable def evalPrefixPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) : Polynomial R :=
  (lastVariableEquiv R n p).map (eval a)

theorem eval_evalPrefixPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) (t : R) :
    (evalPrefixPoly a p).eval t = eval (Fin.snoc a t) p := by
  rw [evalPrefixPoly, Polynomial.eval_map, ← eval_specializeLast, specializeLast_apply,
    ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, eval_C]

theorem evalPrefixPoly_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (p q : MvPolynomial (Fin (n + 1)) R) :
    evalPrefixPoly a (p * q) = evalPrefixPoly a p * evalPrefixPoly a q := by
  simp [evalPrefixPoly, map_mul, Polynomial.map_mul]

theorem evalPrefixPoly_lastVarDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin (n + 1)) R) :
    evalPrefixPoly a (lastVarDeriv f) = (evalPrefixPoly a f).derivative := by
  rw [evalPrefixPoly, evalPrefixPoly, lastVariableEquiv_lastVarDeriv, Polynomial.derivative_map]

theorem evalPrefixPoly_derivSq {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin (n + 1)) R) :
    evalPrefixPoly a (derivSq f) = uniDerivSq (evalPrefixPoly a f) := by
  rw [evalPrefixPoly, lastVariableEquiv_derivSq, uniDerivSq, uniDerivSq, Polynomial.map_pow,
    ← Polynomial.derivative_map]
  rfl

/-- View `f ∈ F[x, y]` as a univariate polynomial in `y` over the rational function field `F(x)`. -/
@[expose] noncomputable def toRatFuncPoly {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) F) : Polynomial (FractionRing (MvPolynomial (Fin n) F)) :=
  (lastVariableEquiv F n f).map (algebraMap (MvPolynomial (Fin n) F) _)

theorem toRatFuncPoly_mul {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) :
    toRatFuncPoly (f * g) = toRatFuncPoly f * toRatFuncPoly g := by
  simp [toRatFuncPoly, map_mul, Polynomial.map_mul]

theorem natDegree_toRatFuncPoly {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) F) :
    (toRatFuncPoly f).natDegree = f.degreeOf (Fin.last n) := by
  rw [toRatFuncPoly, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    natDegree_lastVariableEquiv]

/-- **Univariate pseudo-resultant** (`def:pseudo-resultant`, L305–308, univariate specialization):
`R_{f,g}(y) := S_f(y) - Q'(y) · g(y)` where `Q'` is the pseudo-quotient of `S_f` and `g`. -/
@[expose] noncomputable def uniPseudoResultant {F : Type*} [Field F]
    (f g : Polynomial F) : Polynomial F :=
  uniDerivSq f - uniPseudoQuotient (uniDerivSq f) g * g

/-- **Pseudo-resultant** (`def:pseudo-resultant`, L305–308):
for `f, g ∈ F[x, y]`, let `Q ∈ F(x)[y]` be the pseudo-quotient of `S_f` and `g` as univariates
in `y` over `F(x)`. Then `R_{f,g} := S_f - Q · g ∈ F(x)[y]`. -/
@[expose] noncomputable def pseudoResultant {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) :
    Polynomial (FractionRing (MvPolynomial (Fin n) F)) :=
  let sf := toRatFuncPoly (derivSq f)
  let gf := toRatFuncPoly g
  sf - uniPseudoQuotient sf gf * gf

/-- Truncate a multivariate polynomial `p(x, y)` to `y`-degree at most `k` (keeping all `x` terms
intact). -/
@[expose] noncomputable def truncLastVar {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ)
    (p : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin (n + 1)) R :=
  (lastVariableEquiv R n).symm (polyTrunc k (lastVariableEquiv R n p))

theorem lastVariableEquiv_truncLastVar {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ)
    (p : MvPolynomial (Fin (n + 1)) R) :
    lastVariableEquiv R n (truncLastVar k p) = polyTrunc k (lastVariableEquiv R n p) := by
  simp [truncLastVar]

/-- The cleared denominator polynomial `P_den(x) = g_0(x)^{K + 1}` of the pseudo-resultant
`R_{f,g}` (proof of Lemma `lem:starting-point-for-newton-iteration`, L387), where
`K = deg_y(S_f) - deg_y(g)` (using truncated subtraction in `ℕ`, so `P_den(x) = g_0(x)` when
`deg_y(S_f) < deg_y(g)`). -/
@[expose] noncomputable def pseudoResultantDen {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) : MvPolynomial (Fin n) F :=
  (specializeLast 0 g) ^ ((derivSq f).degreeOf (Fin.last n) - g.degreeOf (Fin.last n) + 1)

/-- The cleared numerator `Q_num(x, y)` of the pseudo-quotient `Q(x, y)` of `S_f` and `g` in `y`
(proof of Lemma `lem:starting-point-for-newton-iteration`, L393). -/
@[expose] noncomputable def pseudoQuotientNum {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) : MvPolynomial (Fin (n + 1)) F :=
  let ds := (derivSq f).degreeOf (Fin.last n)
  let dg := g.degreeOf (Fin.last n)
  let g0 : MvPolynomial (Fin (n + 1)) F := rename Fin.castSucc (specializeLast 0 g)
  if dg ≤ ds then
    let K := ds - dg
    truncLastVar K (derivSq f * ∑ i ∈ range (K + 1), g0 ^ (K - i) * (g0 - g) ^ i)
  else 0

/-- The cleared numerator `P_num(x, y) := P_den(x) · S_f(x, y) - Q_num(x, y) · g(x, y)` of the
pseudo-resultant `R_{f,g}` (proof of Lemma `lem:starting-point-for-newton-iteration`, L395). -/
@[expose] noncomputable def pseudoResultantNum {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) : MvPolynomial (Fin (n + 1)) F :=
  rename Fin.castSucc (pseudoResultantDen f g) * derivSq f - pseudoQuotientNum f g * g

theorem derivSq_eq_sq {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : derivSq f = lastVarDeriv f ^ 2 := rfl

theorem uniDerivSq_eq_sq {R : Type*} [CommSemiring R] (f : Polynomial R) :
    uniDerivSq f = f.derivative ^ 2 := rfl

theorem evalPrefixPoly_eq_map {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R)
    (p : MvPolynomial (Fin (n + 1)) R) :
    evalPrefixPoly a p = (lastVariableEquiv R n p).map (eval a) := rfl

theorem toRatFuncPoly_eq_map {F : Type*} [Field F] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) F) :
    toRatFuncPoly f = (lastVariableEquiv F n f).map (algebraMap (MvPolynomial (Fin n) F) _) := rfl

theorem uniPseudoResultant_eq_sub {F : Type*} [Field F] (f g : Polynomial F) :
    uniPseudoResultant f g = uniDerivSq f - uniPseudoQuotient (uniDerivSq f) g * g := rfl

theorem pseudoResultant_eq_sub {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) :
    pseudoResultant f g = toRatFuncPoly (derivSq f) -
      uniPseudoQuotient (toRatFuncPoly (derivSq f)) (toRatFuncPoly g) * toRatFuncPoly g := rfl

theorem pseudoResultantDen_eq_pow {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) :
    pseudoResultantDen f g =
      (specializeLast 0 g) ^ ((derivSq f).degreeOf (Fin.last n) - g.degreeOf (Fin.last n) + 1) :=
  rfl

theorem pseudoQuotientNum_eq_ite {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) :
    pseudoQuotientNum f g =
      let ds := (derivSq f).degreeOf (Fin.last n)
      let dg := g.degreeOf (Fin.last n)
      let g0 : MvPolynomial (Fin (n + 1)) F := rename Fin.castSucc (specializeLast 0 g)
      if dg ≤ ds then
        let K := ds - dg
        truncLastVar K (derivSq f * ∑ i ∈ range (K + 1), g0 ^ (K - i) * (g0 - g) ^ i)
      else 0 := rfl

theorem pseudoResultantNum_eq_sub {F : Type*} [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) F) :
    pseudoResultantNum f g =
      rename Fin.castSucc (pseudoResultantDen f g) * derivSq f - pseudoQuotientNum f g * g := rfl

end Papers.arxiv_2403_01965

end
