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
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.Defs
public import Papers.arxiv_2403_01965.PseudoResultant
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Newton Iteration, Strassen Homogenization, and Minimal Polynomials (`arXiv:2403.01965`,
Sections 3.1 & B.4)

This module formalizes:

- Conversion of constant-depth `SPFormula` trees to division-free arithmetic `Circuit`s with
  explicit size and bit-complexity bounds (`spFormulaToCircuit`), coefficient ring base change
  (`mapCircuit`), and prefix translation (`shiftPrefixArithCircuit`).
- **Newton iteration for approximate roots** (`newtonApproxRoot`, `newtonApproxRootCircuit`,
  `newtonApproxRoot_spec`, `lem:newton-iteration-approx-root`, L249 & L645–671) with wire sharing
  so that `Φ_k` has circuit size `1 + k * (cF.size + 3)` and linear bit-complexity growth.
- **Strassen homogenization** (`homogenizeCircuit`) extracting `Hom_0, …, Hom_k` of any
  division-free arithmetic circuit in `O(k^2 * s)` gates with no new nontrivial constants.
- **Uniqueness of minimal polynomials of approximate roots** (`approx_roots_minimal_poly_unique`
  and `eq_zero_of_lt_degY_of_vanishes_approxRoot`, `lem:approx-roots-and-minimal-poly`, L673–692).
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

universe u

/-! ### Converting `SPFormula` to `Circuit (arithSignature K)`, base change, and shifts -/

private def constCircuit {K : Type u} (n : ℕ) (a : K) : Circuit (arithSignature K) n 1 where
  size := 1
  program := Program.empty.gate ⟨.const a, Fin.elim0⟩
  outputs := fun _ => Wire.gate 0

private theorem polynomial_constCircuit {K : Type u} [CommSemiring K] (n : ℕ) (a : K) :
    (constCircuit n a).polynomial 0 = C a := by
  change (Program.empty.gate (σ := arithSignature K) ⟨.const a, Fin.elim0⟩).trace
    (arithInterpretationWith K C) X (Wire.gate (Fin.last 0)) = C a
  rw [Program.trace_gate_last]
  rfl

private theorem arithCircuitBitComplexity_constCircuit {K : Type u} (bit : K → ℕ) (n : ℕ) (a : K) :
    arithCircuitBitComplexity bit (constCircuit n a) = bit a + 1 := by
  simp [arithCircuitBitComplexity_eq_foldl, constCircuit, Program.foldl, arithOpBit_const]

private def inputCircuit {K : Type u} {n : ℕ} (i : Fin n) : Circuit (arithSignature K) n 1 where
  size := 0
  program := Program.empty
  outputs := fun _ => Wire.input i

private theorem polynomial_inputCircuit {K : Type u} [CommSemiring K] {n : ℕ} (i : Fin n) :
    (inputCircuit (K := K) i).polynomial 0 = X i := rfl

private theorem arithCircuitBitComplexity_inputCircuit {K : Type u} (bit : K → ℕ) {n : ℕ}
    (i : Fin n) : arithCircuitBitComplexity bit (inputCircuit i) = 0 := rfl

private def binOpCircuit {K : Type u} (op : ArithOp K) (har : (arithSignature K).Arity op = 2) :
    Circuit (arithSignature K) 2 1 where
  size := 1
  program := Program.empty.gate ⟨op, fun i => Wire.input (i.cast har)⟩
  outputs := fun _ => Wire.gate 0

private def addCircuits {K : Type u} {n : ℕ} (c₁ c₂ : Circuit (arithSignature K) n 1) :
    Circuit (arithSignature K) n 1 := (binOpCircuit (K := K) .add rfl).comp (c₁.append c₂)

private def mulCircuits {K : Type u} {n : ℕ} (c₁ c₂ : Circuit (arithSignature K) n 1) :
    Circuit (arithSignature K) n 1 := (binOpCircuit (K := K) .mul rfl).comp (c₁.append c₂)

private theorem polynomial_addCircuits {K : Type u} [CommSemiring K] {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (addCircuits c₁ c₂).polynomial 0 = c₁.polynomial 0 + c₂.polynomial 0 := by
  change ((binOpCircuit (K := K) .add rfl).comp (c₁.append c₂)).eval
    (arithInterpretationWith K C) X 0 = _
  rw [Circuit.eval_comp, Circuit.eval_append]; rfl

private theorem polynomial_mulCircuits {K : Type u} [CommSemiring K] {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (mulCircuits c₁ c₂).polynomial 0 = c₁.polynomial 0 * c₂.polynomial 0 := by
  change ((binOpCircuit (K := K) .mul rfl).comp (c₁.append c₂)).eval
    (arithInterpretationWith K C) X 0 = _
  rw [Circuit.eval_comp, Circuit.eval_append]; rfl

private theorem size_addCircuits {K : Type u} {n : ℕ} (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (addCircuits c₁ c₂).size = c₁.size + c₂.size + 1 := rfl

private theorem size_mulCircuits {K : Type u} {n : ℕ} (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (mulCircuits c₁ c₂).size = c₁.size + c₂.size + 1 := rfl

private theorem arithCircuitBitComplexity_addCircuits {K : Type u} (bit : K → ℕ) {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (addCircuits c₁ c₂) =
      arithCircuitBitComplexity bit c₁ + arithCircuitBitComplexity bit c₂ + 1 := by
  rw [addCircuits, arithCircuitBitComplexity_comp, arithCircuitBitComplexity_append]; rfl

private theorem arithCircuitBitComplexity_mulCircuits {K : Type u} (bit : K → ℕ) {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (mulCircuits c₁ c₂) =
      arithCircuitBitComplexity bit c₁ + arithCircuitBitComplexity bit c₂ + 1 := by
  rw [mulCircuits, arithCircuitBitComplexity_comp, arithCircuitBitComplexity_append]; rfl

private def sumFinCircuits {K : Type u} [Zero K] {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → Circuit (arithSignature K) n 1) → Circuit (arithSignature K) n 1
  | 0, _ => constCircuit n 0
  | _ + 1, cs => addCircuits (sumFinCircuits (fun j => cs j.castSucc)) (cs (Fin.last _))

private def prodFinCircuits {K : Type u} [One K] {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → Circuit (arithSignature K) n 1) → Circuit (arithSignature K) n 1
  | 0, _ => constCircuit n 1
  | _ + 1, cs => mulCircuits (prodFinCircuits (fun j => cs j.castSucc)) (cs (Fin.last _))

private theorem polynomial_sumFinCircuits {K : Type u} [CommSemiring K] {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    (sumFinCircuits cs).polynomial 0 = ∑ j : Fin m, (cs j).polynomial 0 := by
  induction m with
  | zero => simp [sumFinCircuits, polynomial_constCircuit]
  | succ m ih => rw [sumFinCircuits, polynomial_addCircuits, ih, Fin.sum_univ_castSucc]

private theorem polynomial_prodFinCircuits {K : Type u} [CommSemiring K] {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    (prodFinCircuits cs).polynomial 0 = ∏ j : Fin m, (cs j).polynomial 0 := by
  induction m with
  | zero => simp [prodFinCircuits, polynomial_constCircuit]
  | succ m ih => rw [prodFinCircuits, polynomial_mulCircuits, ih, Fin.prod_univ_castSucc]

private theorem size_sumFinCircuits {K : Type u} [Zero K] {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    (sumFinCircuits cs).size = 1 + ∑ j : Fin m, ((cs j).size + 1) := by
  induction m with
  | zero => simp [sumFinCircuits, constCircuit]
  | succ m ih => rw [sumFinCircuits, size_addCircuits, ih, Fin.sum_univ_castSucc]; omega

private theorem size_prodFinCircuits {K : Type u} [One K] {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    (prodFinCircuits cs).size = 1 + ∑ j : Fin m, ((cs j).size + 1) := by
  induction m with
  | zero => simp [prodFinCircuits, constCircuit]
  | succ m ih => rw [prodFinCircuits, size_mulCircuits, ih, Fin.sum_univ_castSucc]; omega

private theorem bit_sumFinCircuits {K : Type u} [Zero K] (bit : K → ℕ) {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (sumFinCircuits cs) =
      (bit 0 + 1) + ∑ j : Fin m, (arithCircuitBitComplexity bit (cs j) + 1) := by
  induction m with
  | zero => simp [sumFinCircuits, arithCircuitBitComplexity_constCircuit]
  | succ m ih =>
    rw [sumFinCircuits, arithCircuitBitComplexity_addCircuits, ih, Fin.sum_univ_castSucc]; omega

private theorem bit_prodFinCircuits {K : Type u} [One K] (bit : K → ℕ) {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (prodFinCircuits cs) =
      (bit 1 + 1) + ∑ j : Fin m, (arithCircuitBitComplexity bit (cs j) + 1) := by
  induction m with
  | zero => simp [prodFinCircuits, arithCircuitBitComplexity_constCircuit]
  | succ m ih =>
    rw [prodFinCircuits, arithCircuitBitComplexity_mulCircuits, ih, Fin.sum_univ_castSucc]; omega

/-- Convert any unbounded-fan-in `SPFormula K n` into an equivalent fan-in-2 division-free
arithmetic circuit `Circuit (arithSignature K) n 1`. -/
def spFormulaToCircuit {K : Type u} [Zero K] [One K] {n : ℕ} :
    SPFormula K n → Circuit (arithSignature K) n 1
  | .input i => inputCircuit i
  | .gate (.const a) _ => constCircuit n a
  | .gate (.add _ c) args =>
      sumFinCircuits fun j => mulCircuits (constCircuit n (c j)) (spFormulaToCircuit (args j))
  | .gate (.mul _) args =>
      prodFinCircuits fun j => spFormulaToCircuit (args j)

theorem polynomial_spFormulaToCircuit {K : Type u} [CommSemiring K] {n : ℕ} (F : SPFormula K n) :
    (spFormulaToCircuit F).polynomial 0 = F.polynomial := by
  induction F with
  | input i => simp [spFormulaToCircuit, polynomial_inputCircuit]
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := Subsingleton.elim _ _
      subst hargs
      rw [spFormulaToCircuit, polynomial_constCircuit]
      exact (SPFormula.polynomial_const a).symm
    | add m c =>
      rw [spFormulaToCircuit, polynomial_sumFinCircuits, SPFormula.polynomial_add]
      refine sum_congr rfl fun j _ => ?_
      rw [polynomial_mulCircuits, polynomial_constCircuit, ih j]
    | mul m =>
      rw [spFormulaToCircuit, polynomial_prodFinCircuits, SPFormula.polynomial_mul]
      exact prod_congr rfl fun j _ => ih j

private theorem size_spFormulaToCircuit_add_three_le {K : Type u} [Zero K] [One K] {n : ℕ}
    (F : SPFormula K n) : (spFormulaToCircuit F).size + 3 ≤ 4 * F.nodeCount := by
  induction F with
  | input i => simp [spFormulaToCircuit, inputCircuit]
  | gate op args ih =>
    rw [Formula.nodeCount_gate]
    cases op with
    | const a => simp [spFormulaToCircuit, constCircuit]
    | add m c =>
      rw [spFormulaToCircuit, size_sumFinCircuits]
      change 1 + ∑ j : Fin m, ((mulCircuits (constCircuit n (c j))
          (spFormulaToCircuit (args j))).size + 1) + 3 ≤ 4 * (∑ j : Fin m, (args j).nodeCount + 1)
      have hsum : ∑ j : Fin m, ((mulCircuits (constCircuit n (c j))
          (spFormulaToCircuit (args j))).size + 1) ≤ 4 * ∑ j : Fin m, (args j).nodeCount := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun j _ => ?_
        have h1 := ih j
        simp only [size_mulCircuits, constCircuit]
        omega
      omega
    | mul m =>
      rw [spFormulaToCircuit, size_prodFinCircuits]
      change 1 + ∑ j : Fin m, ((spFormulaToCircuit (args j)).size + 1) + 3 ≤
        4 * (∑ j : Fin m, (args j).nodeCount + 1)
      have hsum : ∑ j : Fin m, ((spFormulaToCircuit (args j)).size + 1) ≤
          4 * ∑ j : Fin m, (args j).nodeCount := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun j _ => ?_
        have h1 := ih j
        omega
      omega

theorem size_spFormulaToCircuit_le {K : Type u} [Zero K] [One K] {n : ℕ} (F : SPFormula K n) :
    (spFormulaToCircuit F).size ≤ 4 * F.nodeCount :=
  (Nat.le_add_right _ 3).trans (size_spFormulaToCircuit_add_three_le F)

private theorem bitComplexity_spFormulaToCircuit_add_four_le {n : ℕ} (F : SPFormula ℚ n) :
    arithCircuitBitComplexity ratBitComplexity (spFormulaToCircuit F) + 4 ≤
      8 * spFormulaBitComplexity F := by
  induction F with
  | input i => simp [spFormulaToCircuit, arithCircuitBitComplexity_inputCircuit,
      spFormulaBitComplexity_eq_add, spFormulaConstBit_input]
  | gate op args ih =>
    simp only [spFormulaBitComplexity_eq_add] at ih ⊢
    rw [Formula.nodeCount_gate]
    cases op with
    | const a =>
      simp only [spFormulaToCircuit, arithCircuitBitComplexity_constCircuit,
        spFormulaConstBit_gate_const, Fin.sum_univ_zero, zero_add]
      omega
    | add m c =>
      rw [spFormulaToCircuit, bit_sumFinCircuits]
      simp only [spFormulaConstBit_add, arithCircuitBitComplexity_mulCircuits,
        arithCircuitBitComplexity_constCircuit]
      change ratBitComplexity 0 + 1 + ∑ j : Fin m, (ratBitComplexity (c j) + 1 +
          arithCircuitBitComplexity ratBitComplexity (spFormulaToCircuit (args j)) + 1 + 1) + 4 ≤
        8 * (∑ j : Fin m, (args j).nodeCount + 1 +
          (∑ j : Fin m, ratBitComplexity (c j) + ∑ j : Fin m, spFormulaConstBit (args j)))
      have h0 : ratBitComplexity 0 = 3 := ratBitComplexity_zero
      have hsum : ∑ j : Fin m, (ratBitComplexity (c j) + 1 +
            arithCircuitBitComplexity ratBitComplexity (spFormulaToCircuit (args j)) + 1 + 1) ≤
          ∑ j : Fin m, (8 * ((args j).nodeCount + spFormulaConstBit (args j)) +
            8 * ratBitComplexity (c j)) := by
        refine sum_le_sum fun j _ => ?_
        have h1 := ih j
        omega
      have hrhs : ∑ j : Fin m, (8 * ((args j).nodeCount + spFormulaConstBit (args j)) +
            8 * ratBitComplexity (c j)) =
          8 * (∑ j : Fin m, (args j).nodeCount +
            (∑ j : Fin m, ratBitComplexity (c j) + ∑ j : Fin m, spFormulaConstBit (args j))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
        ring
      rw [hrhs] at hsum
      omega
    | mul m =>
      rw [spFormulaToCircuit, bit_prodFinCircuits]
      simp only [spFormulaConstBit_mul]
      change ratBitComplexity 1 + 1 + ∑ j : Fin m,
          (arithCircuitBitComplexity ratBitComplexity (spFormulaToCircuit (args j)) + 1) + 4 ≤
        8 * (∑ j : Fin m, (args j).nodeCount + 1 + ∑ j : Fin m, spFormulaConstBit (args j))
      have h1 : ratBitComplexity 1 = 3 := ratBitComplexity_one
      have hsum : ∑ j : Fin m,
            (arithCircuitBitComplexity ratBitComplexity (spFormulaToCircuit (args j)) + 1) ≤
          ∑ j : Fin m, 8 * ((args j).nodeCount + spFormulaConstBit (args j)) := by
        refine sum_le_sum fun j _ => ?_
        have hj := ih j
        omega
      have hrhs : ∑ j : Fin m, 8 * ((args j).nodeCount + spFormulaConstBit (args j)) =
          8 * (∑ j : Fin m, (args j).nodeCount + ∑ j : Fin m, spFormulaConstBit (args j)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hrhs] at hsum
      omega

theorem bitComplexity_spFormulaToCircuit_le {n : ℕ} (F : SPFormula ℚ n) :
    arithCircuitBitComplexity ratBitComplexity (spFormulaToCircuit F) ≤
      8 * spFormulaBitComplexity F :=
  (Nat.le_add_right _ 4).trans (bitComplexity_spFormulaToCircuit_add_four_le F)

/-- Map constants of a division-free arithmetic circuit along a function `φ : K → L`. -/
def mapArithOp {K L : Type u} (φ : K → L) : ArithOp K → ArithOp L
  | .add => .add
  | .mul => .mul
  | .const a => .const (φ a)

private def mapProgram {K L : Type u} (φ : K → L) {n : ℕ} :
    ∀ {g : ℕ}, Program (arithSignature K) n g → Program (arithSignature L) n g
  | _, .empty => .empty
  | _, .gate p ⟨.add, w⟩ => .gate (mapProgram φ p) ⟨.add, w⟩
  | _, .gate p ⟨.mul, w⟩ => .gate (mapProgram φ p) ⟨.mul, w⟩
  | _, .gate p ⟨.const a, w⟩ => .gate (mapProgram φ p) ⟨.const (φ a), w⟩

/-- Base-change a division-free circuit along `φ : K → L` with identical size. -/
def mapCircuit {K L : Type u} (φ : K → L) {n m : ℕ} (c : Circuit (arithSignature K) n m) :
    Circuit (arithSignature L) n m where
  size := c.size
  program := mapProgram φ c.program
  outputs := c.outputs

@[simp] theorem size_mapCircuit {K L : Type u} (φ : K → L) {n m : ℕ}
    (c : Circuit (arithSignature K) n m) : (mapCircuit φ c).size = c.size := by
  rfl

private theorem trace_mapProgram {K L : Type u} [CommSemiring K] [CommSemiring L] (φ : K →+* L)
    {n g : ℕ} (p : Program (arithSignature K) n g) (w : Wire n g) :
    (mapProgram φ p).trace (arithInterpretationWith L C) X w =
      MvPolynomial.map φ (p.trace (arithInterpretationWith K C) X w) := by
  induction p with
  | empty =>
    cases w with
    | input i => simp [Program.trace]
    | gate k => exact Fin.elim0 k
  | gate p l ih =>
    cases w with
    | input i => simp [Program.trace]
    | gate k =>
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rcases l with ⟨op, wires⟩
        cases op with
        | add =>
          rw [mapProgram, Program.trace_gate_last, Program.trace_gate_last]
          simp only [arithInterpretationWith, map_add, ih]
        | mul =>
          rw [mapProgram, Program.trace_gate_last, Program.trace_gate_last]
          simp only [arithInterpretationWith, map_mul, ih]
        | const a =>
          rw [mapProgram, Program.trace_gate_last, Program.trace_gate_last]
          simp only [arithInterpretationWith, map_C]
      · rcases l with ⟨op, wires⟩
        cases op <;>
          exact (Program.trace_gate_castSucc _ _ _ _ (.gate j)).trans
            ((ih (.gate j)).trans (congrArg (MvPolynomial.map φ)
              (Program.trace_gate_castSucc p _ _ _ (.gate j)).symm))

theorem polynomial_mapCircuit {K L : Type u} [CommSemiring K] [CommSemiring L] (φ : K →+* L)
    {n m : ℕ} (c : Circuit (arithSignature K) n m) (j : Fin m) :
    (mapCircuit φ c).polynomial j = MvPolynomial.map φ (c.polynomial j) :=
  trace_mapProgram φ c.program (c.outputs j)

theorem adjoinRootBitComplexity_of {A : Polynomial ℚ} (hA : A.Monic) (hdeg : 1 ≤ A.natDegree)
    (q : ℚ) : adjoinRootBitComplexity hA (AdjoinRoot.of A q) = ratBitComplexity q := by
  rw [adjoinRootBitComplexity_eq_modByMonic, polyBitComplexity_eq_sum]
  have hmod : AdjoinRoot.modByMonicHom hA (AdjoinRoot.of A q) = Polynomial.C q := by
    rw [AdjoinRoot.of, RingHom.comp_apply, AdjoinRoot.modByMonicHom_mk,
      Polynomial.modByMonic_eq_self_iff hA]
    exact (Polynomial.degree_C_le).trans_lt
      (by rw [Polynomial.degree_eq_natDegree hA.ne_zero]; exact WithBot.coe_lt_coe.2 hdeg)
  rw [hmod, Polynomial.natDegree_C]
  simp

private theorem foldl_arithOpBit_mapProgram {K L : Type u} (φ : K → L)
    (bitK : K → ℕ) (bitL : L → ℕ) (hbit : ∀ a, bitL (φ a) = bitK a) {n g : ℕ}
    (p : Program (arithSignature K) n g) :
    (mapProgram φ p).foldl (fun acc l => acc + arithOpBit bitL l.op) 0 =
      p.foldl (fun acc l => acc + arithOpBit bitK l.op) 0 := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, wires⟩
    cases op with
    | add => rw [mapProgram, Program.foldl_gate, Program.foldl_gate, ih]; rfl
    | mul => rw [mapProgram, Program.foldl_gate, Program.foldl_gate, ih]; rfl
    | const a =>
      rw [mapProgram, Program.foldl_gate, Program.foldl_gate, ih]
      simp only [arithOpBit_const, hbit]

theorem arithCircuitBitComplexity_mapCircuit_adjoinRoot {A : Polynomial ℚ} (hA : A.Monic)
    (hdeg : 1 ≤ A.natDegree) {n m : ℕ} (c : Circuit (arithSignature ℚ) n m) :
    arithCircuitBitComplexity (adjoinRootBitComplexity hA) (mapCircuit (AdjoinRoot.of A) c) =
      arithCircuitBitComplexity ratBitComplexity c :=
  foldl_arithOpBit_mapProgram (AdjoinRoot.of A) ratBitComplexity (adjoinRootBitComplexity hA)
    (adjoinRootBitComplexity_of hA hdeg) c.program

/-- Build an `(n + 1)`-output division-free circuit computing `(x_0 + a_0, …, x_{n-1} + a_{n-1}, y)`
with explicit size `2 * n` and bit-complexity `∑ i, (bit (a i) + 2)`. -/
private def shiftPrefixVecCircuit {K : Type u} {n : ℕ} (a : Fin n → K) :
    Circuit (arithSignature K) (n + 1) (n + 1) :=
  let rec go : ∀ m : ℕ, (Fin m → K) → (Fin m → Fin (n + 1)) →
      Circuit (arithSignature K) (n + 1) m
    | 0, _, _ => { size := 0, program := .empty, outputs := Fin.elim0 }
    | m + 1, v, idx =>
        let prev := go m (fun i => v i.castSucc) (fun i => idx i.castSucc)
        let last := addCircuits (inputCircuit (idx (Fin.last m)))
          (constCircuit (n + 1) (v (Fin.last m)))
        prev.append last
  (go n a Fin.castSucc).append (inputCircuit (Fin.last n))

private theorem shiftPrefixVecCircuit_spec {K : Type u} [CommSemiring K] {n : ℕ} (a : Fin n → K) :
    (shiftPrefixVecCircuit a).size = 2 * n ∧
    (∀ bit : K → ℕ, arithCircuitBitComplexity bit (shiftPrefixVecCircuit a) =
      ∑ i : Fin n, (bit (a i) + 2)) ∧
    (∀ i : Fin (n + 1), (shiftPrefixVecCircuit a).polynomial i =
      Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) K)
        (fun k : Fin n => X k.castSucc + C (a k)) (X (Fin.last n)) i) := by
  have hgo : ∀ (m : ℕ) (v : Fin m → K) (idx : Fin m → Fin (n + 1)),
      let c := shiftPrefixVecCircuit.go m v idx
      c.size = 2 * m ∧
      (∀ bit : K → ℕ, arithCircuitBitComplexity bit c = ∑ i : Fin m, (bit (v i) + 2)) ∧
      (∀ i : Fin m, c.polynomial i = X (idx i) + C (v i)) := by
    intro m
    induction m with
    | zero =>
      intro v idx
      refine ⟨rfl, fun _ => rfl, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro v idx
      obtain ⟨hsz, hbit, hpoly⟩ := ih (fun i => v i.castSucc) (fun i => idx i.castSucc)
      refine ⟨?_, ?_, ?_⟩
      · change (shiftPrefixVecCircuit.go m (fun i => v i.castSucc)
          (fun i => idx i.castSucc)).size + (0 + 1 + 1) = _
        omega
      · intro bit
        change arithCircuitBitComplexity bit
          ((shiftPrefixVecCircuit.go m (fun i => v i.castSucc)
            (fun i => idx i.castSucc)).append
            (addCircuits (inputCircuit (idx (Fin.last m)))
              (constCircuit (n + 1) (v (Fin.last m))))) = _
        rw [arithCircuitBitComplexity_append, arithCircuitBitComplexity_addCircuits,
          arithCircuitBitComplexity_inputCircuit, arithCircuitBitComplexity_constCircuit,
          hbit bit, Fin.sum_univ_castSucc]
        omega
      · intro i
        change ((shiftPrefixVecCircuit.go m (fun i => v i.castSucc)
          (fun i => idx i.castSucc)).append
          (addCircuits (inputCircuit (idx (Fin.last m)))
            (constCircuit (n + 1) (v (Fin.last m))))).polynomial i = _
        refine Fin.lastCases ?_ (fun k => ?_) i
        · have := congrFun (Circuit.eval_append (I := arithInterpretationWith K C)
            (shiftPrefixVecCircuit.go m (fun i => v i.castSucc) (fun i => idx i.castSucc))
            (addCircuits (inputCircuit (idx (Fin.last m)))
              (constCircuit (n + 1) (v (Fin.last m)))) X) (Fin.last m)
          simpa [Circuit.polynomial, Fin.append_right, polynomial_addCircuits,
            polynomial_inputCircuit, polynomial_constCircuit] using this.trans
            (by rw [show (Fin.last m : Fin (m + 1)) = Fin.natAdd m 0 from rfl,
              Fin.append_right]; exact (polynomial_addCircuits _ _).trans (by
                rw [polynomial_inputCircuit, polynomial_constCircuit]))
        · have := congrFun (Circuit.eval_append (I := arithInterpretationWith K C)
            (shiftPrefixVecCircuit.go m (fun i => v i.castSucc) (fun i => idx i.castSucc))
            (addCircuits (inputCircuit (idx (Fin.last m)))
              (constCircuit (n + 1) (v (Fin.last m)))) X) k.castSucc
          rw [Circuit.polynomial, this, show k.castSucc = Fin.castAdd 1 k from rfl, Fin.append_left]
          exact hpoly k
  obtain ⟨hsz, hbit, hpoly⟩ := hgo n a Fin.castSucc
  refine ⟨by rw [shiftPrefixVecCircuit, Circuit.size_append, hsz]; rfl, fun bit => ?_, fun i => ?_⟩
  · rw [shiftPrefixVecCircuit, arithCircuitBitComplexity_append, hbit bit,
      arithCircuitBitComplexity_inputCircuit, add_zero]
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · have := congrFun (Circuit.eval_append (I := arithInterpretationWith K C)
        (shiftPrefixVecCircuit.go n a Fin.castSucc) (inputCircuit (Fin.last n)) X) (Fin.last n)
      simpa [shiftPrefixVecCircuit, Circuit.polynomial, Fin.snoc_last] using this.trans (by
        rw [show (Fin.last n : Fin (n + 1)) = Fin.natAdd n 0 from rfl, Fin.append_right]
        exact polynomial_inputCircuit (Fin.last n))
    · have := congrFun (Circuit.eval_append (I := arithInterpretationWith K C)
        (shiftPrefixVecCircuit.go n a Fin.castSucc) (inputCircuit (Fin.last n)) X) k.castSucc
      rw [shiftPrefixVecCircuit, Circuit.polynomial, this, Fin.snoc_castSucc,
        show k.castSucc = Fin.castAdd 1 k from rfl, Fin.append_left]
      exact hpoly k

/-- Translate the prefix variables `x_i ↦ x_i + a_i` (keeping `y = x_n` fixed) in a division-free
circuit `c : Circuit (arithSignature K) (n + 1) 1`. -/
def shiftPrefixArithCircuit {K : Type u} {n : ℕ} (a : Fin n → K)
    (c : Circuit (arithSignature K) (n + 1) 1) : Circuit (arithSignature K) (n + 1) 1 :=
  c.comp (shiftPrefixVecCircuit a)

theorem size_shiftPrefixArithCircuit {K : Type u} [CommSemiring K] {n : ℕ} (a : Fin n → K)
    (c : Circuit (arithSignature K) (n + 1) 1) :
    (shiftPrefixArithCircuit a c).size = 2 * n + c.size := by
  rw [shiftPrefixArithCircuit, Circuit.size_comp, (shiftPrefixVecCircuit_spec a).1]

theorem polynomial_shiftPrefixArithCircuit {K : Type u} [CommSemiring K] {n : ℕ} (a : Fin n → K)
    (c : Circuit (arithSignature K) (n + 1) 1) :
    (shiftPrefixArithCircuit a c).polynomial 0 =
      aeval (Fin.snoc (fun i => X i.castSucc + C (a i)) (X (Fin.last n))) (c.polynomial 0) := by
  rw [shiftPrefixArithCircuit, Circuit.polynomial, Circuit.eval_comp,
    Circuit.aeval_polynomial_mvPolynomial]
  congr 1
  funext i
  exact (shiftPrefixVecCircuit_spec a).2.2 i

theorem arithCircuitBitComplexity_shiftPrefixArithCircuit {K : Type u} [CommSemiring K]
    (bit : K → ℕ) {n : ℕ} (a : Fin n → K) (c : Circuit (arithSignature K) (n + 1) 1) :
    arithCircuitBitComplexity bit (shiftPrefixArithCircuit a c) =
      (∑ i : Fin n, (bit (a i) + 2)) + arithCircuitBitComplexity bit c := by
  rw [shiftPrefixArithCircuit, arithCircuitBitComplexity_comp,
    (shiftPrefixVecCircuit_spec a).2.1 bit]

/-! ### Newton iteration for approximate roots (`lem:newton-iteration-approx-root`, L249 & L645) -/

private theorem mem_idealOfVars_iff_constantCoeff_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    p ∈ idealOfVars (Fin n) R ↔ constantCoeff p = 0 := by
  classical
  constructor
  · intro hp
    have hle : idealOfVars (Fin n) R ≤ RingHom.ker (constantCoeff (σ := Fin n) (R := R)) := by
      rw [idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
    exact hle hp
  · intro hp0
    rw [← p.support_sum_monomial_coeff]
    refine Ideal.sum_mem _ fun s hs => ?_
    have hs_ne : s ≠ 0 := fun h0 => by
      subst h0
      rw [mem_support_iff, ← constantCoeff_eq] at hs
      exact hs hp0
    obtain ⟨i, hi⟩ : ∃ i : Fin n, s i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs_ne (Finsupp.ext h)
    have hXi : X i ∈ idealOfVars (Fin n) R := Ideal.subset_span ⟨i, rfl⟩
    have hpow : (X i : MvPolynomial (Fin n) R) ^ s i ∈ idealOfVars (Fin n) R := by
      rw [show s i = (s i - 1) + 1 by omega, pow_succ]
      exact Ideal.mul_mem_left _ _ hXi
    rw [monomial_eq, Finsupp.prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.2 hi)]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hpow)

/-- Exact characterization of powers of the maximal ideal `⟨x_1, …, x_n⟩` in `R[x_1, …, x_n]`. -/
theorem mem_idealOfVars_pow_iff {R : Type*} [CommRing R] {n : ℕ} (m : ℕ)
    (p : MvPolynomial (Fin n) R) :
    p ∈ (idealOfVars (Fin n) R) ^ m ↔ ∀ s : Fin n →₀ ℕ, s.degree < m → p.coeff s = 0 := by
  classical
  constructor
  · intro hp
    induction m generalizing p with
    | zero => intro s hs; omega
    | succ m ih =>
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro a ha b hb s hs
        rw [coeff_mul]
        refine sum_eq_zero fun x hx => ?_
        have hsum : x.1.degree + x.2.degree = s.degree := by
          rw [← map_add, Finset.mem_antidiagonal.1 hx]
        by_cases h2 : x.2.degree = 0
        · have hx20 : x.2 = 0 := by
            ext i
            change x.2 i = 0
            by_contra hi
            have hpos : 0 < x.2 i := Nat.pos_of_ne_zero hi
            have hle : x.2 i ≤ x.2.degree := by
              rw [Finsupp.degree_apply]
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.2 hi)
            omega
          have hb0 : constantCoeff b = 0 :=
            (mem_idealOfVars_iff_constantCoeff_eq_zero b).1 hb
          rw [hx20, ← constantCoeff_eq, hb0, mul_zero]
        · rw [ih a ha x.1 (by omega), zero_mul]
      · intro a b ha hb s hs
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha s hs, hb s hs, add_zero]
  · intro hcoeff
    rw [← p.support_sum_monomial_coeff]
    refine Ideal.sum_mem _ fun s hs => ?_
    have hdeg : m ≤ s.degree := by
      by_contra hlt
      exact (mem_support_iff.1 hs) (hcoeff s (by omega))
    have hmon_mem : monomial s (p.coeff s) ∈ (idealOfVars (Fin n) R) ^ s.degree := by
      rw [monomial_eq, Finsupp.prod]
      have hX_mem : ∀ i : Fin n, X i ∈ idealOfVars (Fin n) R := fun i =>
        Ideal.subset_span ⟨i, rfl⟩
      have hprod_mem : (∏ i ∈ s.support, (X i : MvPolynomial (Fin n) R) ^ s i) ∈
          (idealOfVars (Fin n) R) ^ (∑ i ∈ s.support, s i) := by
        induction s.support using Finset.induction_on with
        | empty => simp
        | insert i t hi ih =>
          rw [prod_insert hi, sum_insert hi, pow_add]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hX_mem i) (s i)) ih
      rw [Finsupp.degree_apply]
      exact Ideal.mul_mem_left _ _ hprod_mem
    exact Ideal.pow_le_pow_right hdeg hmon_mem

/-- Recursive Newton-iteration approximate root sequence (`lem:newton-iteration-approx-root`, L650):
`Φ_0 = u`, `Φ_{k+1} = Φ_k - F(x, Φ_k) / ∂_y F(0, u)`. -/
noncomputable def newtonApproxRoot {K : Type*} [Field K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) K) (u : K) : ℕ → MvPolynomial (Fin n) K
  | 0 => C u
  | k + 1 =>
      let prev := newtonApproxRoot F u k
      let α := eval (Fin.snoc 0 u) (lastVarDeriv F)
      prev - C α⁻¹ * aeval (Fin.snoc X prev) F

theorem eval_zero_newtonApproxRoot {K : Type*} [Field K] {n : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} {u : K} (hroot : eval (Fin.snoc 0 u) F = 0) :
    ∀ k : ℕ, eval 0 (newtonApproxRoot F u k) = u
  | 0 => by simp [newtonApproxRoot]
  | k + 1 => by
    have ih := eval_zero_newtonApproxRoot hroot k
    simp only [newtonApproxRoot, map_sub, map_mul, eval_C, ih]
    have hev : eval 0 (aeval (Fin.snoc X (newtonApproxRoot F u k)) F) =
        eval (Fin.snoc 0 u) F := by
      have hcomp : (aeval (0 : Fin n → K)).comp (aeval (Fin.snoc X (newtonApproxRoot F u k))) =
          aeval (Fin.snoc (0 : Fin n → K) u) := by
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.lastCases ?_ (fun m => ?_) i
        · simp only [AlgHom.comp_apply, aeval_X, Fin.snoc_last]
          rw [aeval_eq_eval]
          exact ih
        · simp [aeval_eq_eval]
      simpa [aeval_eq_eval] using AlgHom.congr_fun hcomp F
    rw [hev, hroot, mul_zero, sub_zero]

private theorem aeval_snoc_eq_poly_eval {R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) R) (q : MvPolynomial (Fin n) R) :
    aeval (Fin.snoc X q) F = (lastVariableEquiv R n F).eval q := by
  have heq : (aeval (Fin.snoc X q) :
      MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R).toRingHom =
      (Polynomial.evalRingHom q).comp (lastVariableEquiv R n).toRingHom := by
    refine ringHom_ext (fun a => by simp) (fun i => ?_)
    refine Fin.lastCases ?_ (fun m => ?_) i
    · simp [lastVariableEquiv_X_last]
    · simp [lastVariableEquiv_X_castSucc]
  exact RingHom.congr_fun heq F

/-- **Newton iteration correctness** (`lem:newton-iteration-approx-root`, L249 & L645–671):
if `F(0, u) = 0` and `∂_y F(0, u) ≠ 0`, then for every `k : ℕ`,
`Φ_k(0) = u` and `F(x, Φ_k(x)) ∈ ⟨x_1, …, x_n⟩^{k + 1}`. -/
theorem newtonApproxRoot_spec {K : Type*} [Field K] {n : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} {u : K}
    (hroot : eval (Fin.snoc 0 u) F = 0)
    (hderiv : eval (Fin.snoc 0 u) (lastVarDeriv F) ≠ 0) :
    ∀ k : ℕ, aeval (Fin.snoc X (newtonApproxRoot F u k)) F ∈ (idealOfVars (Fin n) K) ^ (k + 1)
  | 0 => by
    rw [pow_one, mem_idealOfVars_iff_constantCoeff_eq_zero, ← eval_zero]
    have hev : eval 0 (aeval (Fin.snoc X (newtonApproxRoot F u 0)) F) = eval (Fin.snoc 0 u) F := by
      have hcomp : (aeval (0 : Fin n → K)).comp (aeval (Fin.snoc X (C u))) =
          aeval (Fin.snoc (0 : Fin n → K) u) := by
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.lastCases ?_ (fun m => ?_) i <;> simp [aeval_eq_eval]
      simpa [newtonApproxRoot, aeval_eq_eval] using AlgHom.congr_fun hcomp F
    rw [hev, hroot]
  | k + 1 => by
    have ih := newtonApproxRoot_spec hroot hderiv k
    set Φ := newtonApproxRoot F u k
    set α := eval (Fin.snoc 0 u) (lastVarDeriv F)
    set z : MvPolynomial (Fin n) K := -(C α⁻¹ * aeval (Fin.snoc X Φ) F)
    have hz_mem : z ∈ (idealOfVars (Fin n) K) ^ (k + 1) :=
      Submodule.neg_mem _ (Ideal.mul_mem_left _ _ ih)
    have hΦ1 : newtonApproxRoot F u (k + 1) = Φ + z := by
      simp only [newtonApproxRoot, Φ, α, z, sub_eq_add_neg]
    rw [hΦ1, aeval_snoc_eq_poly_eval]
    set P := lastVariableEquiv K n F
    -- Taylor expansion `P.eval (Φ + z) = (Polynomial.taylor Φ P).eval z`.
    have htaylor : P.eval (Φ + z) = (Polynomial.taylor Φ P).eval z := by
      rw [Polynomial.taylor_eval, add_comm]
    rw [htaylor, Polynomial.eval_eq_sum_range]
    -- Split off `j = 0`, `j = 1`, and `j ≥ 2`.
    set Q := Polynomial.taylor Φ P
    have hQ0 : Q.coeff 0 = aeval (Fin.snoc X Φ) F := by
      dsimp only [Q]
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero, LinearMap.id_apply,
        aeval_snoc_eq_poly_eval]
    have hQ1 : Q.coeff 1 = aeval (Fin.snoc X Φ) (lastVarDeriv F) := by
      dsimp only [Q]
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_one, aeval_snoc_eq_poly_eval,
        lastVariableEquiv_lastVarDeriv]
    have htail : ∀ j : ℕ, 2 ≤ j → Q.coeff j * z ^ j ∈ (idealOfVars (Fin n) K) ^ (k + 2) := by
      intro j hj
      have hz2 : z ^ 2 ∈ (idealOfVars (Fin n) K) ^ (k + 2) := by
        have h1 : z ^ 2 ∈ ((idealOfVars (Fin n) K) ^ (k + 1)) ^ 2 :=
          Ideal.pow_mem_pow hz_mem 2
        rw [← pow_mul] at h1
        exact Ideal.pow_le_pow_right (by omega : k + 2 ≤ (k + 1) * 2) h1
      have hzj : z ^ j ∈ (idealOfVars (Fin n) K) ^ (k + 2) := by
        have hzj_eq : z ^ j = z ^ 2 * z ^ (j - 2) := by rw [← pow_add, Nat.add_sub_of_le hj]
        rw [hzj_eq]
        exact Ideal.mul_mem_right _ _ hz2
      exact Ideal.mul_mem_left _ _ hzj
    have hdiff_d : Q.coeff 1 - C α ∈ idealOfVars (Fin n) K := by
      rw [mem_idealOfVars_iff_constantCoeff_eq_zero, ← eval_zero, map_sub, eval_C, hQ1]
      have hΦ0 : eval 0 Φ = u := eval_zero_newtonApproxRoot hroot k
      have hev : eval 0 (aeval (Fin.snoc X Φ) (lastVarDeriv F)) = α := by
        have hcomp : (aeval (0 : Fin n → K)).comp (aeval (Fin.snoc X Φ)) =
            aeval (Fin.snoc (0 : Fin n → K) u) := by
          apply MvPolynomial.algHom_ext
          intro i
          refine Fin.lastCases ?_ (fun m => ?_) i
          · simp only [AlgHom.comp_apply, aeval_X, Fin.snoc_last]
            rw [aeval_eq_eval]
            exact hΦ0
          · simp [aeval_eq_eval]
        simpa [α, aeval_eq_eval] using AlgHom.congr_fun hcomp (lastVarDeriv F)
      rw [hev, sub_self]
    have hlin : Q.coeff 0 + Q.coeff 1 * z ∈ (idealOfVars (Fin n) K) ^ (k + 2) := by
      have hcancel : Q.coeff 0 + C α * z = 0 := by
        rw [hQ0]
        simp only [z, mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hderiv, map_one, one_mul,
          add_neg_cancel]
      have heq : Q.coeff 0 + Q.coeff 1 * z = (Q.coeff 1 - C α) * z := by
        linear_combination hcancel
      rw [heq, show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]
      exact Ideal.mul_mem_mul hdiff_d hz_mem
    rcases lt_or_ge Q.natDegree 1 with hdeg0 | hdeg1
    · have hQdeg0 : Q.natDegree = 0 := by omega
      have hQ1_0 : Q.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQdeg0, sum_range_one, pow_zero, mul_one]
      have : Q.coeff 0 = Q.coeff 0 + Q.coeff 1 * z := by rw [hQ1_0, zero_mul, add_zero]
      rwa [this]
    · have hsplit : ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * z ^ i =
          (Q.coeff 0 + Q.coeff 1 * z) +
            ∑ i ∈ (range (Q.natDegree + 1)).filter (fun j => 2 ≤ j), Q.coeff i * z ^ i := by
        have h01 : ∑ i ∈ (range (Q.natDegree + 1)).filter (fun j => ¬ 2 ≤ j), Q.coeff i * z ^ i =
            Q.coeff 0 + Q.coeff 1 * z := by
          have hf : (range (Q.natDegree + 1)).filter (fun j => ¬ 2 ≤ j) = {0, 1} := by
            ext j; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; omega
          rw [hf, sum_pair (by norm_num)]
          simp
        rw [← sum_filter_add_sum_filter_not (range (Q.natDegree + 1)) (fun j => 2 ≤ j), add_comm,
          h01]
      rw [hsplit]
      exact Ideal.add_mem _ hlin (Ideal.sum_mem _ fun j hj => htail j (mem_filter.1 hj).2)

/-- Wire-sharing circuit construction for Newton iteration (`lem:newton-iteration-approx-root`,
L650–653): appends `cF.program` once per step plus 3 gates, yielding size `1 + k * (cF.size + 3)`.
-/
def newtonApproxRootCircuit {K : Type u} [Field K] {n : ℕ}
    (cF : Circuit (arithSignature K) (n + 1) 1) (u invDeriv : K) :
    ℕ → Circuit (arithSignature K) n 1
  | 0 => constCircuit n u
  | k + 1 =>
      let prev := newtonApproxRootCircuit cF u invDeriv k
      let feed : Fin (n + 1) → Wire n prev.size :=
        Fin.snoc Wire.input (prev.outputs 0)
      let p1 := prev.program.append feed cF.program
      let wPrev : Wire n (prev.size + cF.size) := (prev.outputs 0).castAdd cF.size
      let wF : Wire n (prev.size + cF.size) := Program.appendedWire feed (cF.outputs 0)
      let p2 := p1.gate ⟨.const (-invDeriv), Fin.elim0⟩
      let wNeg : Wire n (prev.size + cF.size + 1) := Wire.gate (Fin.last _)
      let p3 := p2.gate ⟨.mul, ![wNeg, wF.castSucc]⟩
      let wProd : Wire n (prev.size + cF.size + 2) := Wire.gate (Fin.last _)
      let p4 := p3.gate ⟨.add, ![wPrev.castSucc.castSucc, wProd]⟩
      { size := prev.size + cF.size + 3
        program := p4
        outputs := fun _ => Wire.gate (Fin.last _) }

theorem size_newtonApproxRootCircuit {K : Type u} [Field K] {n : ℕ}
    (cF : Circuit (arithSignature K) (n + 1) 1) (u invDeriv : K) (k : ℕ) :
    (newtonApproxRootCircuit cF u invDeriv k).size = 1 + k * (cF.size + 3) := by
  induction k with
  | zero => simp [newtonApproxRootCircuit, constCircuit]
  | succ k ih =>
    change (newtonApproxRootCircuit cF u invDeriv k).size + cF.size + 3 = _
    rw [ih]; ring

theorem polynomial_newtonApproxRootCircuit {K : Type u} [Field K] {n : ℕ}
    (cF : Circuit (arithSignature K) (n + 1) 1) (u : K) (k : ℕ) :
    let α := eval (Fin.snoc 0 u) (lastVarDeriv (cF.polynomial 0))
    (newtonApproxRootCircuit cF u α⁻¹ k).polynomial 0 = newtonApproxRoot (cF.polynomial 0) u k := by
  intro α
  induction k with
  | zero => exact polynomial_constCircuit n u
  | succ k ih =>
    set prev := newtonApproxRootCircuit cF u α⁻¹ k
    set feed : Fin (n + 1) → Wire n prev.size := Fin.snoc Wire.input (prev.outputs 0)
    change ((((prev.program.append feed cF.program).gate ⟨.const (-α⁻¹), Fin.elim0⟩).gate
        ⟨.mul, ![Wire.gate (Fin.last _), (Program.appendedWire feed (cF.outputs 0)).castSucc]⟩).gate
        ⟨.add, ![((prev.outputs 0).castAdd cF.size).castSucc.castSucc,
          Wire.gate (Fin.last _)]⟩).trace (arithInterpretationWith K C) X
        (Wire.gate (Fin.last _)) =
      newtonApproxRoot (cF.polynomial 0) u k -
        C α⁻¹ * aeval (Fin.snoc X (newtonApproxRoot (cF.polynomial 0) u k)) (cF.polynomial 0)
    rw [Program.trace_gate_last]
    simp only [arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one,
      Program.trace_gate_castSucc, Program.trace_gate_last]
    rw [Program.trace_append_castAdd, Program.trace_append_appendedWire]
    have hprev : prev.program.trace (arithInterpretationWith K C) X (prev.outputs 0) =
        newtonApproxRoot (cF.polynomial 0) u k := ih
    have hfeed : (fun i => prev.program.trace (arithInterpretationWith K C) X (feed i)) =
        Fin.snoc X (newtonApproxRoot (cF.polynomial 0) u k) := by
      funext i
      refine Fin.lastCases ?_ (fun m => ?_) i
      · simpa [feed] using hprev
      · simp [feed, Program.trace]
    rw [hprev, hfeed]
    have hcf : cF.program.trace (arithInterpretationWith K C)
        (Fin.snoc X (newtonApproxRoot (cF.polynomial 0) u k)) (cF.outputs 0) =
        aeval (Fin.snoc X (newtonApproxRoot (cF.polynomial 0) u k)) (cF.polynomial 0) :=
      Circuit.aeval_polynomial_mvPolynomial cF _ 0 |>.symm
    rw [hcf, map_neg]
    ring

theorem bitComplexity_newtonApproxRootCircuit {K : Type u} [Field K] (bit : K → ℕ) {n : ℕ}
    (cF : Circuit (arithSignature K) (n + 1) 1) (u invDeriv : K) (k : ℕ) :
    arithCircuitBitComplexity bit (newtonApproxRootCircuit cF u invDeriv k) =
      (bit u + 1) + k * (arithCircuitBitComplexity bit cF + bit (-invDeriv) + 3) := by
  induction k with
  | zero => simp [newtonApproxRootCircuit, arithCircuitBitComplexity_constCircuit]
  | succ k ih =>
    simp only [arithCircuitBitComplexity_eq_foldl]
    rw [newtonApproxRootCircuit]
    dsimp only
    rw [Program.foldl_gate, Program.foldl_gate, Program.foldl_gate]
    have h1op : arithOpBit bit (.add : ArithOp K) = 1 := rfl
    have h2op : arithOpBit bit (.mul : ArithOp K) = 1 := rfl
    have h3op : arithOpBit bit (.const (-invDeriv)) = bit (-invDeriv) + 1 := rfl
    rw [h1op, h2op, h3op]
    have happ : ((newtonApproxRootCircuit cF u invDeriv k).program.append
        (Fin.snoc Wire.input ((newtonApproxRootCircuit cF u invDeriv k).outputs 0))
        cF.program).foldl (fun acc l => acc + arithOpBit bit l.op) 0 =
        arithCircuitBitComplexity bit (newtonApproxRootCircuit cF u invDeriv k) +
          arithCircuitBitComplexity bit cF := by
      have h1 : ∀ {g₁ m g₂ : ℕ} (p : Program (arithSignature K) n g₁) (f : Fin m → Wire n g₁)
          (q : Program (arithSignature K) m g₂),
          (p.append f q).foldl (fun acc l => acc + arithOpBit bit l.op) 0 =
            p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 +
              q.foldl (fun acc l => acc + arithOpBit bit l.op) 0 := by
        intro g₁ m g₂ p f q
        induction q with
        | empty =>
          change p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 =
            p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 + 0
          omega
        | gate q l ihq =>
          change ((p.append f q).gate _).foldl (fun acc l => acc + arithOpBit bit l.op) 0 = _
          rw [Program.foldl_gate, Program.foldl_gate, Line.mapWires_op, ihq]
          omega
      exact h1 _ _ _
    rw [happ, ih]
    simp only [arithCircuitBitComplexity_eq_foldl]
    ring

/-! ### Strassen homogenization on division-free circuits -/

/-- State of Strassen homogenization for a prefix program of size `g`: a compiled program of size
`g'` together with a table mapping every wire `w : Wire n g` and degree `d : Fin (k + 1)` to a
wire in the compiled program computing `Hom_d(trace p w)`, plus a dedicated zero wire. -/
private structure HomState (K : Type u) (n g k : ℕ) where
  g' : ℕ
  prog : Program (arithSignature K) n g'
  zeroWire : Wire n g'
  compWire : Wire n g → Fin (k + 1) → Wire n g'

private def homStateInit {K : Type u} [Zero K] (n k : ℕ) : HomState K n 0 k where
  g' := 1
  prog := Program.empty.gate ⟨.const 0, Fin.elim0⟩
  zeroWire := Wire.gate 0
  compWire := fun w d =>
    match w with
    | .input i => if d.val = 1 then Wire.input i else Wire.gate 0
    | .gate j => Fin.elim0 j

private def appendHomAdd {K : Type u} {n g' : ℕ} (p : Program (arithSignature K) n g')
    (u v : ℕ → Wire n g') :
    ∀ m : ℕ, (g2 : ℕ) × Program (arithSignature K) n g2 ×
      (Fin m → Wire n g2) × (Wire n g' → Wire n g2)
  | 0 => ⟨g', p, Fin.elim0, id⟩
  | m + 1 =>
      let ⟨g2, p2, outs, lift⟩ := appendHomAdd p u v m
      let p3 := p2.gate ⟨.add, ![lift (u m), lift (v m)]⟩
      ⟨g2 + 1, p3, Fin.snoc (fun i => (outs i).castSucc) (Wire.gate (Fin.last g2)),
        fun w => (lift w).castSucc⟩

private def appendConvolve {K : Type u} {n g' : ℕ} (p : Program (arithSignature K) n g')
    (zeroW : Wire n g') (u v : ℕ → Wire n g') (d : ℕ) :
    ℕ → (g2 : ℕ) × Program (arithSignature K) n g2 × Wire n g2 × (Wire n g' → Wire n g2)
  | 0 => ⟨g', p, zeroW, id⟩
  | len + 1 =>
      let ⟨g2, p2, acc, lift⟩ := appendConvolve p zeroW u v d len
      let p3 := p2.gate ⟨.mul, ![lift (u len), lift (v (d - len))]⟩
      let p4 := p3.gate ⟨.add, ![acc.castSucc, Wire.gate (Fin.last g2)]⟩
      ⟨g2 + 2, p4, Wire.gate (Fin.last (g2 + 1)), fun w => (lift w).castSucc.castSucc⟩

private def appendHomMul {K : Type u} {n g' : ℕ} (p : Program (arithSignature K) n g')
    (zeroW : Wire n g') (u v : ℕ → Wire n g') :
    ∀ m : ℕ, (g2 : ℕ) × Program (arithSignature K) n g2 ×
      (Fin m → Wire n g2) × (Wire n g' → Wire n g2)
  | 0 => ⟨g', p, Fin.elim0, id⟩
  | m + 1 =>
      let ⟨_, p2, outs, lift⟩ := appendHomMul p zeroW u v m
      let ⟨g3, p3, wDeg, lift2⟩ :=
        appendConvolve p2 (lift zeroW) (fun j => lift (u j)) (fun j => lift (v j)) m (m + 1)
      ⟨g3, p3, Fin.snoc (fun i => lift2 (outs i)) wDeg, fun w => lift2 (lift w)⟩

private def homStateStep {K : Type u} {n g k : ℕ} (st : HomState K n g k)
    (l : Line (arithSignature K) n g) : HomState K n (g + 1) k :=
  match l with
  | ⟨.const a, _⟩ =>
      let p1 := st.prog.gate ⟨.const a, Fin.elim0⟩
      { g' := st.g' + 1
        prog := p1
        zeroWire := st.zeroWire.castSucc
        compWire := fun w d =>
          match w with
          | .input i => (st.compWire (.input i) d).castSucc
          | .gate j =>
              Fin.lastCases
                (if d.val = 0 then Wire.gate (Fin.last st.g') else st.zeroWire.castSucc)
                (fun m => (st.compWire (.gate m) d).castSucc) j }
  | ⟨.add, wires⟩ =>
      let u : ℕ → Wire n st.g' := fun j =>
        if hj : j < k + 1 then st.compWire (wires 0) ⟨j, hj⟩ else st.zeroWire
      let v : ℕ → Wire n st.g' := fun j =>
        if hj : j < k + 1 then st.compWire (wires 1) ⟨j, hj⟩ else st.zeroWire
      let ⟨g2, p2, outs, lift⟩ := appendHomAdd st.prog u v (k + 1)
      { g' := g2
        prog := p2
        zeroWire := lift st.zeroWire
        compWire := fun w d =>
          match w with
          | .input i => lift (st.compWire (.input i) d)
          | .gate j => Fin.lastCases (outs d) (fun m => lift (st.compWire (.gate m) d)) j }
  | ⟨.mul, wires⟩ =>
      let u : ℕ → Wire n st.g' := fun j =>
        if hj : j < k + 1 then st.compWire (wires 0) ⟨j, hj⟩ else st.zeroWire
      let v : ℕ → Wire n st.g' := fun j =>
        if hj : j < k + 1 then st.compWire (wires 1) ⟨j, hj⟩ else st.zeroWire
      let ⟨g2, p2, outs, lift⟩ := appendHomMul st.prog st.zeroWire u v (k + 1)
      { g' := g2
        prog := p2
        zeroWire := lift st.zeroWire
        compWire := fun w d =>
          match w with
          | .input i => lift (st.compWire (.input i) d)
          | .gate j => Fin.lastCases (outs d) (fun m => lift (st.compWire (.gate m) d)) j }

private def homStateProgram {K : Type u} [Zero K] {n : ℕ} (k : ℕ) :
    ∀ {g : ℕ}, Program (arithSignature K) n g → HomState K n g k
  | _, .empty => homStateInit n k
  | _, .gate p l => homStateStep (homStateProgram k p) l

/-- **Strassen homogenization** of any division-free circuit `c : Circuit (arithSignature K) n 1`:
outputs `Hom_0(c), …, Hom_k(c)` simultaneously in `O(k ^ 2 * c.size)` gates using only `0` as an
additional constant. -/
def homogenizeCircuit {K : Type u} [Zero K] {n : ℕ} (k : ℕ)
    (c : Circuit (arithSignature K) n 1) : Circuit (arithSignature K) n (k + 1) :=
  let st := homStateProgram k c.program
  { size := st.g'
    program := st.prog
    outputs := fun d => st.compWire (c.outputs 0) d }

private theorem appendHomAdd_spec {K : Type u} [CommSemiring K] {n g' : ℕ}
    (p : Program (arithSignature K) n g') (u v : ℕ → Wire n g') (m : ℕ) :
    let res := appendHomAdd p u v m
    res.1 = g' + m ∧
    (∀ w, res.2.1.trace (arithInterpretationWith K C) X (res.2.2.2 w) =
      p.trace (arithInterpretationWith K C) X w) ∧
    (∀ d : Fin m, res.2.1.trace (arithInterpretationWith K C) X (res.2.2.1 d) =
      p.trace (arithInterpretationWith K C) X (u d.val) +
        p.trace (arithInterpretationWith K C) X (v d.val)) ∧
    (∀ bit : K → ℕ, res.2.1.foldl (fun acc l => acc + arithOpBit bit l.op) 0 =
      p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 + m) := by
  induction m with
  | zero =>
    dsimp only [appendHomAdd]
    refine ⟨rfl, fun _ => rfl, fun d => Fin.elim0 d, fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨hsz, hlift, houts, hbit⟩ := ih
    dsimp only [appendHomAdd]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro w
      rw [Program.trace_gate_castSucc, hlift w]
    · intro d
      refine Fin.lastCases ?_ (fun i => ?_) d
      · rw [Fin.snoc_last, Program.trace_gate_last]
        simp only [arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one, hlift,
          Fin.val_last]
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc, Program.trace_gate_castSucc]
        exact houts i
    · intro bit
      rw [Program.foldl_gate, hbit bit]
      have h1 : arithOpBit bit (.add : ArithOp K) = 1 := rfl
      rw [h1]
      omega

private theorem appendConvolve_spec {K : Type u} [CommSemiring K] {n g' : ℕ}
    (p : Program (arithSignature K) n g') (zeroW : Wire n g')
    (hzero : p.trace (arithInterpretationWith K C) X zeroW = 0)
    (u v : ℕ → Wire n g') (d len : ℕ) :
    let res := appendConvolve p zeroW u v d len
    res.1 = g' + 2 * len ∧
    (∀ w, res.2.1.trace (arithInterpretationWith K C) X (res.2.2.2 w) =
      p.trace (arithInterpretationWith K C) X w) ∧
    res.2.1.trace (arithInterpretationWith K C) X res.2.2.1 =
      ∑ j ∈ range len, p.trace (arithInterpretationWith K C) X (u j) *
        p.trace (arithInterpretationWith K C) X (v (d - j)) ∧
    (∀ bit : K → ℕ, res.2.1.foldl (fun acc l => acc + arithOpBit bit l.op) 0 =
      p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 + 2 * len) := by
  induction len with
  | zero =>
    dsimp only [appendConvolve]
    refine ⟨by omega, fun _ => rfl, by simpa using hzero, fun _ => by simp⟩
  | succ len ih =>
    obtain ⟨hsz, hlift, hacc, hbit⟩ := ih
    dsimp only [appendConvolve]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro w
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc, hlift w]
    · rw [Program.trace_gate_last]
      simp only [arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one,
        Program.trace_gate_castSucc, Program.trace_gate_last, hacc, hlift, sum_range_succ]
    · intro bit
      rw [Program.foldl_gate, Program.foldl_gate, hbit bit]
      have h1 : arithOpBit bit (.add : ArithOp K) = 1 := rfl
      have h2 : arithOpBit bit (.mul : ArithOp K) = 1 := rfl
      rw [h1, h2]
      omega

private theorem appendHomMul_spec {K : Type u} [CommSemiring K] {n g' : ℕ}
    (p : Program (arithSignature K) n g') (zeroW : Wire n g')
    (hzero : p.trace (arithInterpretationWith K C) X zeroW = 0)
    (u v : ℕ → Wire n g') (m : ℕ) :
    let res := appendHomMul p zeroW u v m
    res.1 ≤ g' + 2 * m * m ∧
    (∀ w, res.2.1.trace (arithInterpretationWith K C) X (res.2.2.2 w) =
      p.trace (arithInterpretationWith K C) X w) ∧
    (∀ d : Fin m, res.2.1.trace (arithInterpretationWith K C) X (res.2.2.1 d) =
      ∑ j ∈ range (d.val + 1), p.trace (arithInterpretationWith K C) X (u j) *
        p.trace (arithInterpretationWith K C) X (v (d.val - j))) ∧
    (∀ bit : K → ℕ, res.2.1.foldl (fun acc l => acc + arithOpBit bit l.op) 0 ≤
      p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 + 2 * m * m) := by
  induction m with
  | zero =>
    dsimp only [appendHomMul]
    refine ⟨by omega, fun _ => rfl, fun d => Fin.elim0 d, fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨hsz, hlift, houts, hbit⟩ := ih
    dsimp only [appendHomMul]
    set r1 := appendHomMul p zeroW u v m
    have hzero1 : r1.2.1.trace (arithInterpretationWith K C) X (r1.2.2.2 zeroW) = 0 := by
      rw [hlift zeroW, hzero]
    obtain ⟨hsz2, hlift2, hconv, hbit2⟩ :=
      appendConvolve_spec r1.2.1 (r1.2.2.2 zeroW) hzero1 (fun j => r1.2.2.2 (u j))
        (fun j => r1.2.2.2 (v j)) m (m + 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · intro w
      rw [hlift2, hlift w]
    · intro d
      refine Fin.lastCases ?_ (fun i => ?_) d
      · simp only [Fin.snoc_last, Fin.val_last, hconv]
        refine sum_congr rfl fun j _ => by rw [hlift, hlift]
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc, hlift2, houts i]
    · intro bit
      have hb1 := hbit bit
      have hb2 := hbit2 bit
      nlinarith

private theorem homogeneousComponent_mul {K : Type*} [CommSemiring K] {σ : Type*} (d : ℕ)
    (p q : MvPolynomial σ K) :
    homogeneousComponent d (p * q) =
      ∑ j ∈ range (d + 1), homogeneousComponent j p * homogeneousComponent (d - j) q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases hm : m.degree = d
  · rw [ite_eq_left hm, coeff_mul]
    have hsum : ∑ j ∈ range (d + 1),
        (homogeneousComponent j p * homogeneousComponent (d - j) q).coeff m =
        ∑ x ∈ Finset.antidiagonal m, ∑ j ∈ range (d + 1),
          (homogeneousComponent j p).coeff x.1 * (homogeneousComponent (d - j) q).coeff x.2 := by
      simp_rw [coeff_mul]
      exact sum_comm
    rw [hsum]
    refine sum_congr rfl fun x hx => ?_
    have hdeg_sum : x.1.degree + x.2.degree = d := by
      rw [← map_add, Finset.mem_antidiagonal.1 hx, hm]
    rw [Finset.sum_eq_single x.1.degree]
    · rw [coeff_homogeneousComponent, coeff_homogeneousComponent, ite_eq_left rfl,
        ite_eq_left (by omega)]
    · intro j _ hne
      rw [coeff_homogeneousComponent, ite_eq_right (Ne.symm hne), zero_mul]
    · intro hnot
      exact absurd (mem_range.2 (by omega)) hnot
  · rw [ite_eq_right hm]
    refine (sum_eq_zero fun j hj => ?_).symm
    have hjd : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hdeg_sum : x.1.degree + x.2.degree = m.degree := by
      rw [← map_add, Finset.mem_antidiagonal.1 hx]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso; omega
    · simp
    · simp
    · simp

private theorem homStateProgram_spec {K : Type u} [CommSemiring K] {n k : ℕ} :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g),
      let st := homStateProgram k p
      st.prog.trace (arithInterpretationWith K C) X st.zeroWire = 0 ∧
      (∀ (w : Wire n g) (d : Fin (k + 1)),
        st.prog.trace (arithInterpretationWith K C) X (st.compWire w d) =
          homogeneousComponent d.val (p.trace (arithInterpretationWith K C) X w)) ∧
      st.g' ≤ 1 + 2 * (k + 1) ^ 2 * g ∧
      (∀ bit : K → ℕ, st.prog.foldl (fun acc l => acc + arithOpBit bit l.op) 0 ≤
        (bit 0 + 1) + 2 * (k + 1) ^ 2 * p.foldl (fun acc l => acc + arithOpBit bit l.op) 0)
  | _, .empty => by
    refine ⟨?_, ?_, by simp [homStateProgram, homStateInit], ?_⟩
    · change (Program.empty.gate (σ := arithSignature K) ⟨.const 0, Fin.elim0⟩).trace
        (arithInterpretationWith K C) X (Wire.gate (Fin.last 0)) = 0
      rw [Program.trace_gate_last]
      simp [arithInterpretationWith]
    · intro w d
      cases w with
      | input i =>
        dsimp only [homStateProgram, homStateInit]
        rw [Program.trace_input]
        split_ifs with h1
        · rw [h1, Program.trace_input]
          ext m
          rw [coeff_homogeneousComponent, coeff_X]
          split_ifs with hsingle hm
          · rfl
          · exfalso; subst hsingle; simp [Finsupp.degree_single] at hm
          · rfl
          · rfl
        · change (Program.empty.gate (σ := arithSignature K) ⟨.const 0, Fin.elim0⟩).trace
            (arithInterpretationWith K C) X (Wire.gate (Fin.last 0)) = _
          rw [Program.trace_gate_last]
          simp only [arithInterpretationWith, map_zero]
          ext m
          change (0 : MvPolynomial (Fin n) K).coeff m = _
          rw [coeff_homogeneousComponent, coeff_X]
          split_ifs with hm hsingle
          · exfalso; subst hsingle; rw [Finsupp.degree_single] at hm; exact h1 hm.symm
          · rfl
          · rfl
      | gate j => exact Fin.elim0 j
    · intro bit
      simp [homStateProgram, homStateInit, Program.foldl, arithOpBit_const]
  | g + 1, .gate p l => by
    obtain ⟨hzero, hcomp, hsz, hbit⟩ := homStateProgram_spec p
    set st := homStateProgram k p
    rcases l with ⟨op, wires⟩
    cases op with
    | const a =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [homStateProgram, homStateStep, Program.trace_gate_castSucc]; exact hzero
      · intro w d
        cases w with
        | input i =>
          simp only [homStateProgram, homStateStep, Program.trace_gate_castSucc]
          exact hcomp (.input i) d
        | gate j =>
          refine Fin.lastCases ?_ (fun m => ?_) j
          · simp only [homStateProgram, homStateStep, Fin.lastCases_last, Program.trace_gate_last,
              arithInterpretationWith]
            split_ifs with h0
            · rw [h0, Program.trace_gate_last]
              simp only [arithInterpretationWith]
              ext m
              rw [coeff_homogeneousComponent, coeff_C]
              split_ifs with h0m hm
              · rfl
              · exfalso; subst h0m; simp at hm
              · rfl
              · rfl
            · rw [Program.trace_gate_castSucc, hzero]
              ext m
              change (0 : MvPolynomial (Fin n) K).coeff m = _
              rw [coeff_homogeneousComponent, coeff_C]
              split_ifs with hm h0m
              · exfalso; subst h0m; simp at hm; exact h0 hm.symm
              · rfl
              · rfl
          · simp only [homStateProgram, homStateStep, Fin.lastCases_castSucc,
              Program.trace_gate_castSucc]
            rw [show Wire.gate m.castSucc = (Wire.gate m).castSucc from rfl,
              Program.trace_gate_castSucc]
            exact hcomp (.gate m) d
      · change st.g' + 1 ≤ _
        have hpos : 1 ≤ 2 * (k + 1) ^ 2 := by
          have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos k)
          omega
        nlinarith
      · intro bit
        change (st.prog.gate ⟨.const a, Fin.elim0⟩).foldl
          (fun acc l => acc + arithOpBit bit l.op) 0 ≤ _
        rw [Program.foldl_gate, Program.foldl_gate]
        have hop : arithOpBit bit (.const a) = bit a + 1 := rfl
        rw [hop]
        have hb := hbit bit
        have hpos : 1 ≤ 2 * (k + 1) ^ 2 := by
          have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos k)
          omega
        nlinarith
    | add =>
      set u : ℕ → Wire n st.g' := fun j =>
        if hj : j < k + 1 then st.compWire (wires 0) ⟨j, hj⟩ else st.zeroWire
      set v : ℕ → Wire n st.g' := fun j =>
        if hj : j < k + 1 then st.compWire (wires 1) ⟨j, hj⟩ else st.zeroWire
      obtain ⟨hszA, hliftA, houtsA, hbitA⟩ := appendHomAdd_spec st.prog u v (k + 1)
      refine ⟨by simp only [homStateProgram, homStateStep]; rw [hliftA, hzero], ?_, ?_, ?_⟩
      · intro w d
        cases w with
        | input i => simp only [homStateProgram, homStateStep]; rw [hliftA, hcomp (.input i) d]; rfl
        | gate j =>
          refine Fin.lastCases ?_ (fun m => ?_) j
          · simp only [homStateProgram, homStateStep, Fin.lastCases_last]
            rw [houtsA d, Program.trace_gate_last]
            simp only [u, v, d.isLt, ↓reduceDIte, hcomp, arithInterpretationWith, map_add]
          · simp only [homStateProgram, homStateStep, Fin.lastCases_castSucc]
            rw [hliftA, hcomp (.gate m) d,
              show Wire.gate m.castSucc = (Wire.gate m).castSucc from rfl,
              Program.trace_gate_castSucc]
      · change (appendHomAdd st.prog u v (k + 1)).1 ≤ _; rw [hszA]; nlinarith
      · intro bit
        change (appendHomAdd st.prog u v (k + 1)).2.1.foldl _ 0 ≤ _
        rw [hbitA bit, Program.foldl_gate]
        have hop : arithOpBit bit (.add : ArithOp K) = 1 := rfl
        rw [hop]; have hb := hbit bit; nlinarith
    | mul =>
      set u : ℕ → Wire n st.g' := fun j =>
        if hj : j < k + 1 then st.compWire (wires 0) ⟨j, hj⟩ else st.zeroWire
      set v : ℕ → Wire n st.g' := fun j =>
        if hj : j < k + 1 then st.compWire (wires 1) ⟨j, hj⟩ else st.zeroWire
      obtain ⟨hszM, hliftM, houtsM, hbitM⟩ :=
        appendHomMul_spec st.prog st.zeroWire hzero u v (k + 1)
      refine ⟨by simp only [homStateProgram, homStateStep]; rw [hliftM, hzero], ?_, ?_, ?_⟩
      · intro w d
        cases w with
        | input i => simp only [homStateProgram, homStateStep]; rw [hliftM, hcomp (.input i) d]; rfl
        | gate j =>
          refine Fin.lastCases ?_ (fun m => ?_) j
          · simp only [homStateProgram, homStateStep, Fin.lastCases_last]
            rw [houtsM d, Program.trace_gate_last]
            simp only [arithInterpretationWith, homogeneousComponent_mul]
            refine sum_congr rfl fun j hj => ?_
            have hjd : j ≤ d.val := Nat.lt_succ_iff.1 (mem_range.1 hj)
            have hjlt : j < k + 1 := lt_of_le_of_lt hjd d.isLt
            have hsublt : d.val - j < k + 1 := lt_of_le_of_lt (Nat.sub_le _ _) d.isLt
            simp only [u, v, hjlt, hsublt, ↓reduceDIte, hcomp]
          · simp only [homStateProgram, homStateStep, Fin.lastCases_castSucc]
            rw [hliftM, hcomp (.gate m) d,
              show Wire.gate m.castSucc = (Wire.gate m).castSucc from rfl,
              Program.trace_gate_castSucc]
      · change (appendHomMul st.prog st.zeroWire u v (k + 1)).1 ≤ _
        have : 2 * (k + 1) * (k + 1) = 2 * (k + 1) ^ 2 := by ring
        nlinarith
      · intro bit
        change (appendHomMul st.prog st.zeroWire u v (k + 1)).2.1.foldl _ 0 ≤ _
        rw [Program.foldl_gate]
        have hop : arithOpBit bit (.mul : ArithOp K) = 1 := rfl
        rw [hop]; have hb := hbit bit; have hbm := hbitM bit
        have : 2 * (k + 1) * (k + 1) = 2 * (k + 1) ^ 2 := by ring
        nlinarith

theorem polynomial_homogenizeCircuit {K : Type u} [CommSemiring K] {n : ℕ} (k : ℕ)
    (c : Circuit (arithSignature K) n 1) (d : Fin (k + 1)) :
    (homogenizeCircuit k c).polynomial d = homogeneousComponent d.val (c.polynomial 0) :=
  (homStateProgram_spec c.program).2.1 (c.outputs 0) d

theorem size_homogenizeCircuit_le {K : Type u} [CommSemiring K] {n : ℕ} (k : ℕ)
    (c : Circuit (arithSignature K) n 1) :
    (homogenizeCircuit k c).size ≤ 1 + 2 * (k + 1) ^ 2 * c.size :=
  (homStateProgram_spec c.program).2.2.1

theorem bitComplexity_homogenizeCircuit_le {K : Type u} [CommSemiring K] (bit : K → ℕ) {n : ℕ}
    (k : ℕ) (c : Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (homogenizeCircuit k c) ≤
      (bit 0 + 1) + 2 * (k + 1) ^ 2 * arithCircuitBitComplexity bit c :=
  (homStateProgram_spec c.program).2.2.2 bit

/-! ### Uniqueness of minimal polynomials of approximate roots
(`lem:approx-roots-and-minimal-poly`, L673–692) -/

/-- Total-degree bound on the resultant `Res_y(G, H) ∈ F[x]` of two polynomials `G, H ∈ F[x][y]`. -/
theorem totalDegree_resultant_le {F : Type*} [Field F] {n bG bH : ℕ}
    {G H : Polynomial (MvPolynomial (Fin n) F)}
    (hGb : ∀ i, (G.coeff i).totalDegree ≤ bG) (hHb : ∀ i, (H.coeff i).totalDegree ≤ bH) :
    (Polynomial.resultant G H).totalDegree ≤ H.natDegree * bG + G.natDegree * bH := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  have hunit_deg : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) F)).totalDegree = 0 := by
    rw [← map_intCast (C : F →+* MvPolynomial (Fin n) F), totalDegree_C]
  rw [hunit_deg, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hcol : ∀ j : Fin (G.natDegree + H.natDegree),
      (Polynomial.sylvester G H G.natDegree H.natDegree (σ j) j).totalDegree ≤
        Fin.addCases (fun _ => bH) (fun _ => bG) j := by
    intro j
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> simp [hHb]
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> simp [hGb]
  calc ∑ j : Fin (G.natDegree + H.natDegree),
          (Polynomial.sylvester G H G.natDegree H.natDegree (σ j) j).totalDegree
      ≤ ∑ j : Fin (G.natDegree + H.natDegree),
          Fin.addCases (fun _ => bH) (fun _ => bG) j := sum_le_sum fun j _ => hcol j
    _ = H.natDegree * bG + G.natDegree * bH := by
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
        omega

/-- Core divisibility lemma for approximate roots: if `G ∈ F[x, y]` is monic irreducible in `y` of
`y`-degree `d_y ≥ 1` and `x`-degree `≤ d`, `G(x, φ) ∈ ⟨x⟩^k` with `k > 2 * d_y * d`, and
`H ∈ F[x, y]` has `y`-degree `≤ d_y`, `x`-degree `≤ d`, and `H(x, φ) ∈ ⟨x⟩^k`, then `G ∣ H`. -/
theorem dvd_of_approx_root_vanishes {F : Type*} [Field F] {n d_y d k : ℕ}
    {φ : MvPolynomial (Fin n) F} {G H : MvPolynomial (Fin (n + 1)) F}
    (hGmon : (lastVariableEquiv F n G).Monic) (hGirr : Irreducible G)
    (hGdy : G.degreeOf (Fin.last n) = d_y)
    (hGx : ∀ i, ((lastVariableEquiv F n G).coeff i).totalDegree ≤ d)
    (hGvan : aeval (Fin.snoc X φ) G ∈ (idealOfVars (Fin n) F) ^ k)
    (hHdy : H.degreeOf (Fin.last n) ≤ d_y)
    (hHx : ∀ i, ((lastVariableEquiv F n H).coeff i).totalDegree ≤ d)
    (hHvan : aeval (Fin.snoc X φ) H ∈ (idealOfVars (Fin n) F) ^ k)
    (hk : 2 * d_y * d < k) :
    G ∣ H := by
  classical
  by_cases hH0 : H = 0
  · rw [hH0]; exact dvd_zero G
  let e := lastVariableEquiv F n
  set GP := e G
  set HP := e H
  have hGP_deg : GP.natDegree = d_y := by rwa [natDegree_lastVariableEquiv]
  have hHP_deg : HP.natDegree ≤ d_y := by rwa [natDegree_lastVariableEquiv]
  have hdy_pos : 1 ≤ d_y := by
    by_contra hlt
    have h0 : GP.natDegree = 0 := by omega
    have hGP1 : GP = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      have := hGmon.coeff_natDegree
      rw [h0] at this
      rw [this, map_one]
    have hG1 : G = 1 := e.injective (hGP1.trans (map_one e).symm)
    exact hGirr.not_isUnit (hG1 ▸ isUnit_one)
  have hres0 : Polynomial.resultant GP HP = 0 := by
    obtain ⟨A, B, hAB⟩ := resultant_bezout GP HP (Or.inl (by omega))
    have hev := congrArg (Polynomial.eval φ) hAB
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      ← aeval_snoc_eq_poly_eval, ← aeval_snoc_eq_poly_eval] at hev
    have hmem : Polynomial.resultant GP HP ∈ (idealOfVars (Fin n) F) ^ k := by
      rw [← hev]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hGvan) (Ideal.mul_mem_left _ _ hHvan)
    have hdeg_res : (Polynomial.resultant GP HP).totalDegree ≤ 2 * d_y * d := by
      have h1 := totalDegree_resultant_le (bG := d) (bH := d) hGx hHx
      have h2 : HP.natDegree * d + GP.natDegree * d ≤ 2 * d_y * d := by nlinarith
      exact h1.trans h2
    ext s
    change (Polynomial.resultant GP HP).coeff s = 0
    by_cases hs : s.degree < k
    · exact (mem_idealOfVars_pow_iff k _).1 hmem s hs
    · exact coeff_eq_zero_of_totalDegree_lt (by
        rw [← Finsupp.degree_apply]
        exact hdeg_res.trans_lt (by omega))
  have hGP_ne : GP ≠ 0 := hGmon.ne_zero
  have hHP_ne : HP ≠ 0 := fun h0 => hH0 (e.injective (h0.trans (map_zero e).symm))
  -- Since `Res(GP, HP) = 0`, `GP` and `HP` share a nonconstant factor in `F(x)[y]`.
  let K := FractionRing (MvPolynomial (Fin n) F)
  let ψ : MvPolynomial (Fin n) F →+* K := algebraMap _ _
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hresK : Polynomial.resultant (GP.map ψ) (HP.map ψ) = 0 := by
    have h1 := Polynomial.resultant_map_map (f := GP) (g := HP)
      (m := GP.natDegree) (n := HP.natDegree) ψ
    have hdegG : (GP.map ψ).natDegree = GP.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hψ GP
    have hdegH : (HP.map ψ).natDegree = HP.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hψ HP
    change Polynomial.resultant (GP.map ψ) (HP.map ψ)
      (GP.map ψ).natDegree (HP.map ψ).natDegree = 0
    rw [hdegG, hdegH, h1, hres0, map_zero]
  have hGP_irr : Irreducible GP := (MulEquiv.irreducible_iff (f := e.toMulEquiv)).2 hGirr
  have hGPK_irr : Irreducible (GP.map ψ) :=
    (hGmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map).1 hGP_irr
  have hncop : ¬ IsCoprime (GP.map ψ) (HP.map ψ) := by
    have hiff := Polynomial.resultant_eq_zero_iff (f := GP.map ψ) (g := HP.map ψ)
    exact (hiff.1 hresK).2
  have hGPK_dvd : GP.map ψ ∣ HP.map ψ := by
    by_contra hndvd
    apply hncop
    set g0 := EuclideanDomain.gcd (GP.map ψ) (HP.map ψ)
    have hg0_unit : IsUnit g0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (GP.map ψ) (HP.map ψ)
      rcases hGPK_irr.isUnit_or_isUnit hq with hu | hqu
      · exact hu
      · exfalso
        apply hndvd
        obtain ⟨u, rfl⟩ := hqu
        have hgdvd : GP.map ψ ∣ g0 :=
          ⟨↑u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
        exact hgdvd.trans (EuclideanDomain.gcd_dvd_right (GP.map ψ) (HP.map ψ))
    refine ⟨↑hg0_unit.unit⁻¹ * EuclideanDomain.gcdA (GP.map ψ) (HP.map ψ),
      ↑hg0_unit.unit⁻¹ * EuclideanDomain.gcdB (GP.map ψ) (HP.map ψ), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (GP.map ψ) (HP.map ψ)
    calc ↑hg0_unit.unit⁻¹ * EuclideanDomain.gcdA (GP.map ψ) (HP.map ψ) * GP.map ψ +
          ↑hg0_unit.unit⁻¹ * EuclideanDomain.gcdB (GP.map ψ) (HP.map ψ) * HP.map ψ
        = ↑hg0_unit.unit⁻¹ * (GP.map ψ * EuclideanDomain.gcdA (GP.map ψ) (HP.map ψ) +
            HP.map ψ * EuclideanDomain.gcdB (GP.map ψ) (HP.map ψ)) := by ring
      _ = ↑hg0_unit.unit⁻¹ * ↑hg0_unit.unit := by rw [← hbez, IsUnit.unit_spec]
      _ = 1 := Units.inv_mul hg0_unit.unit
  have hGP_dvd : GP ∣ HP := hGmon.isPrimitive.dvd_of_fraction_map_dvd_fraction_map hGPK_dvd
  obtain ⟨q, hq⟩ := hGP_dvd
  exact ⟨e.symm q, by apply e.injective; rw [map_mul, e.apply_symm_apply]; exact hq⟩

/-- **Uniqueness of minimal polynomial of an approximate root**
(`lem:approx-roots-and-minimal-poly`, L673–692):
if `G` is irreducible, monic in `y` of `y`-degree `d_y` and `x`-degree `≤ d`, and `H` is monic in
`y` of `y`-degree `≤ d_y` and `x`-degree `≤ d`, and both vanish at `y = φ(x)` modulo `⟨x⟩^k` with
`2 * d_y * d < k`, then `H = G`. -/
theorem approx_roots_minimal_poly_unique {F : Type*} [Field F] {n d_y d k : ℕ}
    {φ : MvPolynomial (Fin n) F} {G H : MvPolynomial (Fin (n + 1)) F}
    (hGmon : (lastVariableEquiv F n G).Monic) (hGirr : Irreducible G)
    (hGdy : G.degreeOf (Fin.last n) = d_y)
    (hGx : ∀ i, ((lastVariableEquiv F n G).coeff i).totalDegree ≤ d)
    (hGvan : aeval (Fin.snoc X φ) G ∈ (idealOfVars (Fin n) F) ^ k)
    (hHmon : (lastVariableEquiv F n H).Monic)
    (hHdy : H.degreeOf (Fin.last n) ≤ d_y)
    (hHx : ∀ i, ((lastVariableEquiv F n H).coeff i).totalDegree ≤ d)
    (hHvan : aeval (Fin.snoc X φ) H ∈ (idealOfVars (Fin n) F) ^ k)
    (hk : 2 * d_y * d < k) :
    H = G := by
  obtain ⟨q, hq⟩ := dvd_of_approx_root_vanishes hGmon hGirr hGdy hGx hGvan hHdy hHx hHvan hk
  let e := lastVariableEquiv F n
  have hmul := congrArg e hq
  rw [map_mul] at hmul
  have hq0 : e q ≠ 0 := fun h0 => hHmon.ne_zero (by rw [hmul, h0, mul_zero])
  have hdeg_sum := congrArg Polynomial.natDegree hmul
  rw [Polynomial.natDegree_mul hGmon.ne_zero hq0, natDegree_lastVariableEquiv,
    natDegree_lastVariableEquiv] at hdeg_sum
  have hqdeg0 : (e q).natDegree = 0 := by omega
  have hqlc : (e q).leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hmul
    rw [Polynomial.leadingCoeff_mul, hGmon.leadingCoeff, one_mul, hHmon.leadingCoeff] at hlc
    exact hlc.symm
  have hq1 : e q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg0]; rw [Polynomial.leadingCoeff, hqdeg0] at hqlc
    rw [hqlc, map_one]
  rw [hq1, mul_one] at hmul; exact e.injective hmul

/-- Any polynomial `H ∈ F[x, y]` of strictly smaller `y`-degree `< d_y` and `x`-degree `≤ d`
vanishing at `y = φ(x)` modulo `⟨x⟩^k` (`2 * d_y * d < k`) is identically zero. -/
theorem eq_zero_of_lt_degY_of_vanishes_approxRoot {F : Type*} [Field F] {n d_y d k : ℕ}
    {φ : MvPolynomial (Fin n) F} {G H : MvPolynomial (Fin (n + 1)) F}
    (hGmon : (lastVariableEquiv F n G).Monic) (hGirr : Irreducible G)
    (hGdy : G.degreeOf (Fin.last n) = d_y)
    (hGx : ∀ i, ((lastVariableEquiv F n G).coeff i).totalDegree ≤ d)
    (hGvan : aeval (Fin.snoc X φ) G ∈ (idealOfVars (Fin n) F) ^ k)
    (hHdy : H.degreeOf (Fin.last n) < d_y)
    (hHx : ∀ i, ((lastVariableEquiv F n H).coeff i).totalDegree ≤ d)
    (hHvan : aeval (Fin.snoc X φ) H ∈ (idealOfVars (Fin n) F) ^ k)
    (hk : 2 * d_y * d < k) :
    H = 0 := by
  by_contra hH0
  obtain ⟨q, hq⟩ := dvd_of_approx_root_vanishes hGmon hGirr hGdy hGx hGvan hHdy.le hHx hHvan hk
  let e := lastVariableEquiv F n
  have hHP0 : e H ≠ 0 := fun h0 => hH0 (e.injective (h0.trans (map_zero e).symm))
  have hle := Polynomial.natDegree_le_of_dvd (show e G ∣ e H from ⟨e q, by rw [← map_mul, ← hq]⟩)
    hHP0
  rw [natDegree_lastVariableEquiv, natDegree_lastVariableEquiv] at hle
  omega

end Papers.arxiv_2403_01965

end
