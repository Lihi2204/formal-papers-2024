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
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.Adjugate
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Gradient
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Circuit.Simulation
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.Defs
public import Papers.arxiv_2403_01965.NewtonIteration
import CslibFrontier.Computability.Circuit.Bird
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared-Denominator Cramer Circuits and Base-Field Conversion (`arXiv:2403.01965`, Section B.7)

This module formalizes:

- Bit-complexity–controlled Bird determinant circuits (`detCircuitRat`) and Baur–Strassen
  determinant + adjugate circuits (`detAndAdjugateCircuitRat`) over `ℚ`, together with a
  shared-denominator Cramer linear-system circuit (`cramerSystemCircuit`) returning
  `(det(A), (adj(A) *ᵥ b)_0, …, (adj(A) *ᵥ b)_{m-1})` with explicit polynomial size and
  bit-complexity bounds.
- Coordinatewise expansion of division-free arithmetic circuits over an algebraic number field
  `AdjoinRoot A` into `r`-output division-free circuits over `ℚ` (`expandAdjoinRootCircuit`),
  together with polynomial bit-complexity bounds on the multiplication structure constants
  `mulStructConst A i j k = ((X ^ (i + j)) %ₘ A).coeff k`.
- **Constructing a circuit over the base field `ℚ`** (`circuit_over_base_field`,
  `lem:circuit-over-base-field`, L751–785): any division circuit over `ℚ[u] / ⟨A(u)⟩` computing a
  polynomial `g ∈ ℚ[x]` converts syntactically to a division circuit `ofDivPair num den` over `ℚ`
  computing `g` of polynomial size and bit-complexity.
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset Matrix MvPolynomial

universe u

/-! ### Program cost and circuit combinators -/

private theorem foldl_arithOpBit_eq_cost {K : Type u} (bit : K → ℕ) {n g : ℕ}
    (p : Program (arithSignature K) n g) :
    p.foldl (fun acc l => acc + arithOpBit bit l.op) 0 = p.cost (arithOpBit bit) := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    rw [Program.foldl_gate, Program.cost_gate, ih]

/-- `arithCircuitBitComplexity` agrees with `Program.cost (arithOpBit bit)`. -/
theorem arithCircuitBitComplexity_eq_program_cost {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (c : Circuit (arithSignature K) n m) :
    arithCircuitBitComplexity bit c = c.program.cost (arithOpBit bit) :=
  foldl_arithOpBit_eq_cost bit c.program

theorem arithCircuitBitComplexity_wiring {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (select : Fin m → Fin n) :
    arithCircuitBitComplexity bit (Circuit.wiring (arithSignature K) select) = 0 := rfl

theorem arithCircuitBitComplexity_pi {K : Type u} (bit : K → ℕ) {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (Circuit.pi cs) =
      ∑ j, arithCircuitBitComplexity bit (cs j) := by
  rw [arithCircuitBitComplexity_eq_program_cost, Circuit.cost_program_pi]
  exact sum_congr rfl fun j _ => (arithCircuitBitComplexity_eq_program_cost bit (cs j)).symm

/-- Constant single-output division-free arithmetic circuit. -/
def mkConstCircuit {K : Type u} (n : ℕ) (a : K) : Circuit (arithSignature K) n 1 where
  size := 1
  program := Program.empty.gate ⟨.const a, Fin.elim0⟩
  outputs := fun _ => Wire.gate 0

theorem polynomial_mkConstCircuit {K : Type u} [CommSemiring K] (n : ℕ) (a : K) :
    (mkConstCircuit n a).polynomial 0 = C a := by
  change (Program.empty.gate (σ := arithSignature K) ⟨.const a, Fin.elim0⟩).trace
    (arithInterpretationWith K C) X (Wire.gate (Fin.last 0)) = C a
  rw [Program.trace_gate_last]
  rfl

@[simp] theorem size_mkConstCircuit {K : Type u} (n : ℕ) (a : K) :
    (mkConstCircuit n a).size = 1 := by simp [mkConstCircuit]

theorem bit_mkConstCircuit {K : Type u} (bit : K → ℕ) (n : ℕ) (a : K) :
    arithCircuitBitComplexity bit (mkConstCircuit n a) = bit a + 1 := by
  simp [arithCircuitBitComplexity_eq_foldl, mkConstCircuit, Program.foldl, arithOpBit_const]

/-- Input projection single-output arithmetic circuit. -/
def mkInputCircuit {K : Type u} {n : ℕ} (i : Fin n) : Circuit (arithSignature K) n 1 where
  size := 0
  program := Program.empty
  outputs := fun _ => Wire.input i

theorem polynomial_mkInputCircuit {K : Type u} [CommSemiring K] {n : ℕ} (i : Fin n) :
    (mkInputCircuit (K := K) i).polynomial 0 = X i := by
  rfl

@[simp] theorem size_mkInputCircuit {K : Type u} {n : ℕ} (i : Fin n) :
    (mkInputCircuit (K := K) i).size = 0 := by simp [mkInputCircuit]

theorem bit_mkInputCircuit {K : Type u} (bit : K → ℕ) {n : ℕ} (i : Fin n) :
    arithCircuitBitComplexity bit (mkInputCircuit i) = 0 := by
  rfl

private def mkBinOpCircuit {K : Type u} (op : ArithOp K) (har : (arithSignature K).Arity op = 2) :
    Circuit (arithSignature K) 2 1 where
  size := 1
  program := Program.empty.gate ⟨op, fun i => Wire.input (i.cast har)⟩
  outputs := fun _ => Wire.gate 0

/-- Sum of two single-output arithmetic circuits. -/
def mkAddCircuit {K : Type u} {n : ℕ} (c₁ c₂ : Circuit (arithSignature K) n 1) :
    Circuit (arithSignature K) n 1 :=
  (mkBinOpCircuit (K := K) .add rfl).comp (c₁.append c₂)

/-- Product of two single-output arithmetic circuits. -/
def mkMulCircuit {K : Type u} {n : ℕ} (c₁ c₂ : Circuit (arithSignature K) n 1) :
    Circuit (arithSignature K) n 1 :=
  (mkBinOpCircuit (K := K) .mul rfl).comp (c₁.append c₂)

theorem polynomial_mkAddCircuit {K : Type u} [CommSemiring K] {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (mkAddCircuit c₁ c₂).polynomial 0 = c₁.polynomial 0 + c₂.polynomial 0 := by
  change ((mkBinOpCircuit (K := K) .add rfl).comp (c₁.append c₂)).eval
    (arithInterpretationWith K C) X 0 = _
  rw [Circuit.eval_comp, Circuit.eval_append]; rfl

theorem polynomial_mkMulCircuit {K : Type u} [CommSemiring K] {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (mkMulCircuit c₁ c₂).polynomial 0 = c₁.polynomial 0 * c₂.polynomial 0 := by
  change ((mkBinOpCircuit (K := K) .mul rfl).comp (c₁.append c₂)).eval
    (arithInterpretationWith K C) X 0 = _
  rw [Circuit.eval_comp, Circuit.eval_append]; rfl

theorem size_mkAddCircuit {K : Type u} {n : ℕ} (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (mkAddCircuit c₁ c₂).size = c₁.size + c₂.size + 1 := by
  simp [mkAddCircuit, mkBinOpCircuit, Circuit.size_comp, Circuit.size_append]

theorem size_mkMulCircuit {K : Type u} {n : ℕ} (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (mkMulCircuit c₁ c₂).size = c₁.size + c₂.size + 1 := by
  simp [mkMulCircuit, mkBinOpCircuit, Circuit.size_comp, Circuit.size_append]

theorem bit_mkAddCircuit {K : Type u} (bit : K → ℕ) {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (mkAddCircuit c₁ c₂) =
      arithCircuitBitComplexity bit c₁ + arithCircuitBitComplexity bit c₂ + 1 := by
  rw [mkAddCircuit, arithCircuitBitComplexity_comp, arithCircuitBitComplexity_append]; rfl

theorem bit_mkMulCircuit {K : Type u} (bit : K → ℕ) {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (mkMulCircuit c₁ c₂) =
      arithCircuitBitComplexity bit c₁ + arithCircuitBitComplexity bit c₂ + 1 := by
  rw [mkMulCircuit, arithCircuitBitComplexity_comp, arithCircuitBitComplexity_append]; rfl

/-- Finite sum of single-output arithmetic circuits. -/
def mkSumCircuit {K : Type u} [Zero K] {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → Circuit (arithSignature K) n 1) → Circuit (arithSignature K) n 1
  | 0, _ => mkConstCircuit n 0
  | _ + 1, cs => mkAddCircuit (mkSumCircuit fun j => cs j.castSucc) (cs (Fin.last _))

theorem polynomial_mkSumCircuit {K : Type u} [CommSemiring K] {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    (mkSumCircuit cs).polynomial 0 = ∑ j : Fin m, (cs j).polynomial 0 := by
  induction m with
  | zero => simp [mkSumCircuit, polynomial_mkConstCircuit]
  | succ m ih => rw [mkSumCircuit, polynomial_mkAddCircuit, ih, Fin.sum_univ_castSucc]

theorem size_mkSumCircuit {K : Type u} [Zero K] {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    (mkSumCircuit cs).size = 1 + ∑ j : Fin m, ((cs j).size + 1) := by
  induction m with
  | zero => simp [mkSumCircuit]
  | succ m ih =>
    rw [mkSumCircuit, size_mkAddCircuit, ih, Fin.sum_univ_castSucc]; omega

theorem bit_mkSumCircuit {K : Type u} [Zero K] (bit : K → ℕ) {n m : ℕ}
    (cs : Fin m → Circuit (arithSignature K) n 1) :
    arithCircuitBitComplexity bit (mkSumCircuit cs) =
      (bit 0 + 1) + ∑ j : Fin m, (arithCircuitBitComplexity bit (cs j) + 1) := by
  induction m with
  | zero => simp [mkSumCircuit, bit_mkConstCircuit]
  | succ m ih =>
    rw [mkSumCircuit, bit_mkAddCircuit, ih, Fin.sum_univ_castSucc]; omega

/-! ### Bit-complexity–controlled Bird determinant and Baur–Strassen adjugate over `ℚ` -/

private def smallConstVal : Fin 3 → ℚ := ![0, 1, -1]

private theorem ratBitComplexity_smallConstVal_le (i : Fin 3) :
    ratBitComplexity (smallConstVal i) ≤ 3 := by
  fin_cases i <;> simp [smallConstVal, ratBitComplexity_zero, ratBitComplexity_one,
    ratBitComplexity_neg]

private def mapProgFn {α β : Type u} (φ : α → β) {n : ℕ} :
    ∀ {g : ℕ}, Program (arithSignature α) n g → Program (arithSignature β) n g
  | _, .empty => .empty
  | _, .gate p ⟨.add, w⟩ => .gate (mapProgFn φ p) ⟨.add, w⟩
  | _, .gate p ⟨.mul, w⟩ => .gate (mapProgFn φ p) ⟨.mul, w⟩
  | _, .gate p ⟨.const a, w⟩ => .gate (mapProgFn φ p) ⟨.const (φ a), w⟩

private def mapCircFn {α β : Type u} (φ : α → β) {n m : ℕ}
    (c : Circuit (arithSignature α) n m) : Circuit (arithSignature β) n m where
  size := c.size
  program := mapProgFn φ c.program
  outputs := c.outputs

private theorem trace_mapProgFn {α : Type u} {K : Type u} [CommSemiring K] (φ : α → K)
    {n g : ℕ} (p : Program (arithSignature α) n g) (w : Wire n g) :
    (mapProgFn φ p).trace (arithInterpretationWith K C) X w =
      p.trace (arithInterpretationWith α fun i => (C (φ i) : MvPolynomial (Fin n) K)) X w := by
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
      · rcases l with ⟨op, ws⟩
        cases op with
        | add =>
          rw [mapProgFn, Program.trace_gate_last, Program.trace_gate_last]
          simp only [arithInterpretationWith, ih]
        | mul =>
          rw [mapProgFn, Program.trace_gate_last, Program.trace_gate_last]
          simp only [arithInterpretationWith, ih]
        | const a =>
          rw [mapProgFn, Program.trace_gate_last, Program.trace_gate_last]
          rfl
      · rcases l with ⟨op, ws⟩
        cases op <;>
          exact (Program.trace_gate_castSucc _ _ _ _ (.gate j)).trans
            ((ih (.gate j)).trans (Program.trace_gate_castSucc p _ _ _ (.gate j)).symm)

private theorem bit_mapProgFn_le {α β : Type u} (φ : α → β) (bit : β → ℕ) (B : ℕ)
    (hB : ∀ a, bit (φ a) ≤ B) {n g : ℕ} (p : Program (arithSignature α) n g) :
    (mapProgFn φ p).foldl (fun acc l => acc + arithOpBit bit l.op) 0 ≤ (B + 1) * g := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, ws⟩
    cases op with
    | add =>
      rw [mapProgFn, Program.foldl_gate]
      change _ + 1 ≤ _
      nlinarith
    | mul =>
      rw [mapProgFn, Program.foldl_gate]
      change _ + 1 ≤ _
      nlinarith
    | const a =>
      rw [mapProgFn, Program.foldl_gate]
      change _ + (bit (φ a) + 1) ≤ _
      have ha := hB a
      nlinarith

section BirdRat

private abbrev birdEntries (m : ℕ) (x : Fin (m * m) → MvPolynomial (Fin (m * m)) ℚ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m * m)) ℚ) :=
  Matrix.of fun i j => x (finProdFinEquiv (i, j))

private noncomputable abbrev birdStage (m t : ℕ)
    (x : Fin (m * m) → MvPolynomial (Fin (m * m)) ℚ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m * m)) ℚ) :=
  (BirdDet.Spec.stepEntry (birdEntries m x))^[t] (birdEntries m x)

private noncomputable abbrev birdStageSet (m t : ℕ) :
    Set ((Fin (m * m) → MvPolynomial (Fin (m * m)) ℚ) → MvPolynomial (Fin (m * m)) ℚ) :=
  Set.range fun p : Fin m × Fin m => fun x => birdStage m t x p.1 p.2

private noncomputable abbrev birdConsts (m : ℕ) :
    Set ((Fin (m * m) → MvPolynomial (Fin (m * m)) ℚ) → MvPolynomial (Fin (m * m)) ℚ) :=
  {fun _ => 0, fun _ => -1}

private noncomputable abbrev birdInterp3 (m : ℕ) :=
  arithInterpretationWith (Fin 3) fun i => (C (smallConstVal i) : MvPolynomial (Fin (m * m)) ℚ)

private theorem bird_synthesis_stage_succ (m t : ℕ) :
    Synthesis (birdInterp3 m) (inputs (m * m) ∪ (birdConsts m ∪ birdStageSet m t))
      (birdStageSet m (t + 1)) (m * m * (3 * m + 3)) := by
  set s := inputs (m * m) ∪ (birdConsts m ∪ birdStageSet m t)
  have hentry (p : Fin m × Fin m) :
      Synthesis (birdInterp3 m) s {fun x => birdStage m (t + 1) x p.1 p.2} (3 * m + 3) := by
    obtain ⟨i, j⟩ := p
    have h0 : (fun _ => (0 : MvPolynomial (Fin (m * m)) ℚ)) ∈ s := Or.inr (Or.inl (Or.inl rfl))
    have hD := Synthesis.arith_sum (K := Fin 3)
      (constant := fun a => (C (smallConstVal a) : MvPolynomial (Fin (m * m)) ℚ))
      (Finset.Ioi i) (fun k x => birdStage m t x k k)
      (fun _ => 0) h0 fun k _ => Synthesis.of_mem (Or.inr (Or.inr ⟨(k, k), rfl⟩))
    have hnegD := Synthesis.combine
      (Synthesis.of_mem (I := birdInterp3 m) (Or.inr (Or.inl (Or.inr rfl)))) hD
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    have hP := Synthesis.combine hnegD
      (Synthesis.of_mem (I := birdInterp3 m) (Or.inl ⟨finProdFinEquiv (i, j), rfl⟩))
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    have hT := Synthesis.arith_sum (K := Fin 3)
      (constant := fun a => (C (smallConstVal a) : MvPolynomial (Fin (m * m)) ℚ))
      (Finset.Ioi i)
      (fun k x => birdStage m t x i k * birdEntries m x k j) (fun _ => 1) h0 fun k _ =>
        Synthesis.arith_mul (Or.inr (Or.inr ⟨(i, k), rfl⟩))
          (Or.inl ⟨finProdFinEquiv (k, j), rfl⟩)
    refine (Synthesis.combine hP hT
      (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono
      Set.Subset.rfl (Set.singleton_subset_iff.mpr (funext fun x => ?_)) ?_
    · simp only [Function.iterate_succ_apply', BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
      ring
    · have : (Finset.Ioi i).card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      simp only [Finset.sum_const, smul_eq_mul]
      omega
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] using Synthesis.family _ _ hentry

private theorem bird_synthesis_stages (m t : ℕ) :
    Synthesis (birdInterp3 m) (inputs (m * m)) (birdConsts m ∪ birdStageSet m t)
      (2 + t * (m * m * (3 * m + 3))) := by
  induction t with
  | zero =>
    have h0 : Synthesis (birdInterp3 m) (inputs (m * m)) {fun _ => 0} 1 :=
      (Synthesis.arith_const (K := Fin 3)
        (constant := fun i => (C (smallConstVal i) : MvPolynomial (Fin (m * m)) ℚ))
        (s := inputs (m * m)) (0 : Fin 3)).mono Set.Subset.rfl
        (by simp [smallConstVal]) le_rfl
    have hm1 : Synthesis (birdInterp3 m) (inputs (m * m)) {fun _ => -1} 1 :=
      (Synthesis.arith_const (K := Fin 3)
        (constant := fun i => (C (smallConstVal i) : MvPolynomial (Fin (m * m)) ℚ))
        (s := inputs (m * m)) (2 : Fin 3)).mono Set.Subset.rfl
        (by simp [smallConstVal]) le_rfl
    have hA : Synthesis (birdInterp3 m) (inputs (m * m)) (birdStageSet m 0) 0 :=
      Synthesis.of_subset (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact ⟨finProdFinEquiv (i, j), rfl⟩)
    exact ((h0.union hm1).union hA).mono Set.Subset.rfl
      (by rw [birdConsts, Set.insert_eq]) (by simp)
  | succ t ih =>
    refine (ih.comp (bird_synthesis_stage_succ m t)).mono Set.Subset.rfl
      (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        Set.subset_union_right)
      (le_of_eq (by ring))

private theorem bird_synthesis_det_fin3 (m : ℕ) :
    Synthesis (birdInterp3 m) (inputs (m * m)) {fun x => (birdEntries m x).det}
      (3 * m ^ 4 + 4) := by
  cases m with
  | zero =>
    have h1 : Synthesis (birdInterp3 0) (inputs 0) {fun _ => 1} 1 :=
      (Synthesis.arith_const (K := Fin 3)
        (constant := fun i => (C (smallConstVal i) : MvPolynomial (Fin (0 * 0)) ℚ))
        (s := inputs 0) (1 : Fin 3)).mono Set.Subset.rfl
        (by simp [smallConstVal]) le_rfl
    refine h1.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr (funext fun x => ?_)) (by simp)
    simp
  | succ k =>
    let idx : Fin 3 := if Even k then 1 else 2
    have hidx : smallConstVal idx = (-1 : ℚ) ^ k := by
      by_cases hk : Even k
      · simp [idx, hk, smallConstVal, hk.neg_one_pow]
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        simp [idx, hk, smallConstVal, hodd.neg_one_pow]
    have hconst : Synthesis (birdInterp3 (k + 1))
        (inputs ((k + 1) * (k + 1)) ∪ (birdConsts (k + 1) ∪ birdStageSet (k + 1) k))
        {fun _ => C ((-1 : ℚ) ^ k)} 1 := by
      simpa only [hidx] using Synthesis.arith_const
        (K := Fin 3) (constant := fun i => (C (smallConstVal i) : MvPolynomial _ ℚ))
        (s := inputs ((k + 1) * (k + 1)) ∪ (birdConsts (k + 1) ∪ birdStageSet (k + 1) k)) idx
    have hlast : Synthesis (birdInterp3 (k + 1))
        (inputs ((k + 1) * (k + 1)) ∪ (birdConsts (k + 1) ∪ birdStageSet (k + 1) k))
        {fun x => C ((-1 : ℚ) ^ k) * birdStage (k + 1) k x 0 0} 2 :=
      Synthesis.combine hconst (Synthesis.of_mem (Or.inr (Or.inr ⟨(0, 0), rfl⟩)))
        (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    refine ((bird_synthesis_stages (k + 1) k).trans hlast).mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr (funext fun x => ?_)) ?_
    · rw [← Bird.spec_eq_det, BirdDet.Spec.birdDetSpec_succ]
      simp
    · have : k * (k + 2) ≤ (k + 1) ^ 2 := by nlinarith
      nlinarith

end BirdRat

/-- Bird's division-free determinant circuit over `ℚ` using only constants in `{0, 1, -1}`,
hence with explicit size `≤ 3 * m ^ 4 + 4` and bit-complexity `≤ 4 * (3 * m ^ 4 + 4)`. -/
noncomputable def detCircuitRat (m : ℕ) : Circuit (arithSignature ℚ) (m * m) 1 :=
  mapCircFn smallConstVal (Classical.choose (bird_synthesis_det_fin3 m).exists_circuit)

theorem detCircuitRat_spec (m : ℕ) :
    (detCircuitRat m).polynomial 0 = (genericMatrix ℚ m).det ∧
      (detCircuitRat m).size ≤ 3 * m ^ 4 + 4 ∧
      arithCircuitBitComplexity ratBitComplexity (detCircuitRat m) ≤ 4 * (3 * m ^ 4 + 4) := by
  let c3 := Classical.choose (bird_synthesis_det_fin3 m).exists_circuit
  have hc3 := Classical.choose_spec (bird_synthesis_det_fin3 m).exists_circuit
  refine ⟨?_, hc3.2, ?_⟩
  · change (mapProgFn smallConstVal c3.program).trace (arithInterpretationWith ℚ C) X
      (c3.outputs 0) = (genericMatrix ℚ m).det
    rw [trace_mapProgFn]
    exact congrFun (hc3.1 X) 0
  · have hle := bit_mapProgFn_le smallConstVal ratBitComplexity 3
      ratBitComplexity_smallConstVal_le c3.program
    change (mapProgFn smallConstVal c3.program).foldl _ 0 ≤ _
    exact hle.trans (Nat.mul_le_mul_left 4 hc3.2)

/-- Combined determinant and adjugate circuit over `ℚ` obtained by Baur–Strassen reverse-mode
differentiation of `detCircuitRat m`. Output `0` computes `det`, and output
`(finProdFinEquiv (a, b)).succ` computes `(adjugate (genericMatrix ℚ m)) a b`. -/
noncomputable def detAndAdjugateCircuitRat (m : ℕ) :
    Circuit (arithSignature ℚ) (m * m) (m * m + 1) :=
  let g := (detCircuitRat m).withGradient 0 1 0
  ⟨g.program, Fin.cons (g.outputs ((0 : Fin 1).castAdd (m * m))) fun k =>
    g.outputs (Fin.natAdd 1 (finProdFinEquiv
      ((finProdFinEquiv.symm k).2, (finProdFinEquiv.symm k).1)))⟩

theorem detAndAdjugateCircuitRat_spec (m : ℕ) :
    (detAndAdjugateCircuitRat m).polynomial 0 = (genericMatrix ℚ m).det ∧
      (∀ a b : Fin m, (detAndAdjugateCircuitRat m).polynomial (finProdFinEquiv (a, b)).succ =
        Matrix.adjugate (genericMatrix ℚ m) a b) ∧
      (detAndAdjugateCircuitRat m).size ≤ 15 * m ^ 4 + 22 ∧
      arithCircuitBitComplexity ratBitComplexity (detAndAdjugateCircuitRat m) ≤
        24 * m ^ 4 + 40 := by
  obtain ⟨hdet, hsz, hbit⟩ := detCircuitRat_spec m
  set c := detCircuitRat m
  set g := c.withGradient 0 1 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · change g.polynomial ((0 : Fin 1).castAdd (m * m)) = _
    rw [c.polynomial_withGradient_castAdd 0 1 0 0, hdet]
  · intro a b
    change g.polynomial (Fin.natAdd 1 (finProdFinEquiv
      ((finProdFinEquiv.symm (finProdFinEquiv (a, b))).2,
       (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1))) = _
    rw [Equiv.symm_apply_apply, c.polynomial_withGradient_natAdd 0 1, hdet, map_one, one_mul,
      pderiv_det_genericMatrix]
  · exact (c.size_withGradient_le 0 1 0).trans (by omega)
  · rw [arithCircuitBitComplexity_eq_program_cost]
    change g.program.cost (arithOpBit ratBitComplexity) ≤ _
    rw [c.cost_program_withGradient 0 1 0 (arithOpBit ratBitComplexity)]
    have hcbit : c.program.cost (arithOpBit ratBitComplexity) ≤ 4 * (3 * m ^ 4 + 4) := by
      rwa [← arithCircuitBitComplexity_eq_program_cost]
    have ham := Program.cost_addCost_add_cost_mulCost_le c.program
    have h1 : arithOpBit ratBitComplexity (.const 1) = 4 := by
      rw [arithOpBit_const, ratBitComplexity_one]
    have h0 : arithOpBit ratBitComplexity (.const 0) = 4 := by
      rw [arithOpBit_const, ratBitComplexity_zero]
    have hadd : arithOpBit ratBitComplexity .add = 1 := rfl
    have hmul : arithOpBit ratBitComplexity .mul = 1 := rfl
    rw [h1, h0, hadd, hmul]
    omega

/-! ### Shared-denominator Cramer linear-system circuit over `ℚ` -/

private def matVecCircuit (m : ℕ) :
    Circuit (arithSignature ℚ) ((m * m + 1) + m) (m + 1) :=
  Circuit.pi (Fin.cons
    (mkInputCircuit (Fin.castAdd m 0))
    fun i => mkSumCircuit fun j : Fin m =>
      mkMulCircuit
        (mkInputCircuit (Fin.castAdd m (finProdFinEquiv (i, j)).succ))
        (mkInputCircuit (Fin.natAdd (m * m + 1) j)))

private noncomputable def cramerGenericCircuit (m : ℕ) :
    Circuit (arithSignature ℚ) (m * m + m) (m + 1) :=
  let detAdj := (detAndAdjugateCircuitRat m).comp
    (Circuit.wiring (arithSignature ℚ) (Fin.castAdd m))
  let mid := detAdj.append (Circuit.wiring (arithSignature ℚ) (Fin.natAdd (m * m)))
  (matVecCircuit m).comp mid

/-- Shared-denominator Cramer circuit for an `m × m` polynomial matrix `A` and `m`-vector `b`
given as division-free `ℚ`-circuits: output `0` computes `det A` and output `i.succ` computes
`(adjugate A *ᵥ b) i`, computing `det` and `adjugate` only once. -/
noncomputable def cramerSystemCircuit {n m : ℕ}
    (A : Fin m → Fin m → Circuit (arithSignature ℚ) n 1)
    (b : Fin m → Circuit (arithSignature ℚ) n 1) :
    Circuit (arithSignature ℚ) n (m + 1) :=
  let flatA := Circuit.pi fun k : Fin (m * m) =>
    A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  (cramerGenericCircuit m).comp (flatA.append (Circuit.pi b))

private theorem cramerGenericCircuit_size_bit (m : ℕ) :
    (cramerGenericCircuit m).size ≤ 17 * m ^ 4 + 25 ∧
      arithCircuitBitComplexity ratBitComplexity (cramerGenericCircuit m) ≤
        30 * m ^ 4 + 45 := by
  obtain ⟨_, _, hszDA, hbitDA⟩ := detAndAdjugateCircuitRat_spec m
  have hmvSz : (matVecCircuit m).size = m * (2 * m + 1) := by
    rw [matVecCircuit, Circuit.size_pi, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, size_mkInputCircuit, zero_add, size_mkSumCircuit,
      size_mkMulCircuit, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hmvBit : arithCircuitBitComplexity ratBitComplexity (matVecCircuit m) = m * (2 * m + 4) := by
    rw [matVecCircuit, arithCircuitBitComplexity_pi, Fin.sum_univ_succ]
    have h0 : ratBitComplexity 0 = 3 := ratBitComplexity_zero
    simp only [Fin.cons_zero, Fin.cons_succ, bit_mkInputCircuit, zero_add, bit_mkSumCircuit,
      bit_mkMulCircuit, h0, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hm2 : m * m ≤ m ^ 4 := by
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ (k + 1) ^ 2 := by nlinarith
      nlinarith
  have hm1 : m ≤ m ^ 4 := by
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ (k + 1) ^ 3 := by nlinarith
      nlinarith
  refine ⟨?_, ?_⟩
  · rw [cramerGenericCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_comp,
      Circuit.size_wiring, Circuit.size_wiring, hmvSz]
    nlinarith
  · rw [cramerGenericCircuit, arithCircuitBitComplexity_comp, arithCircuitBitComplexity_append,
      arithCircuitBitComplexity_comp, arithCircuitBitComplexity_wiring,
      arithCircuitBitComplexity_wiring, hmvBit]
    nlinarith

theorem cramerSystemCircuit_spec {n m : ℕ}
    (A : Fin m → Fin m → Circuit (arithSignature ℚ) n 1)
    (b : Fin m → Circuit (arithSignature ℚ) n 1) :
    let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℚ) :=
      Matrix.of fun i j => (A i j).polynomial 0
    let v : Fin m → MvPolynomial (Fin n) ℚ := fun i => (b i).polynomial 0
    (cramerSystemCircuit A b).polynomial 0 = M.det ∧
      (∀ i : Fin m, (cramerSystemCircuit A b).polynomial i.succ = (M.adjugate *ᵥ v) i) ∧
      (cramerSystemCircuit A b).size ≤
        (∑ i : Fin m, ∑ j : Fin m, (A i j).size) + (∑ i : Fin m, (b i).size) +
          (17 * m ^ 4 + 25) ∧
      arithCircuitBitComplexity ratBitComplexity (cramerSystemCircuit A b) ≤
        (∑ i : Fin m, ∑ j : Fin m, arithCircuitBitComplexity ratBitComplexity (A i j)) +
          (∑ i : Fin m, arithCircuitBitComplexity ratBitComplexity (b i)) +
          (30 * m ^ 4 + 45) := by
  intro M v
  obtain ⟨hdet, hadj, _, _⟩ := detAndAdjugateCircuitRat_spec m
  obtain ⟨hcgSz, hcgBit⟩ := cramerGenericCircuit_size_bit m
  let I := arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin n) ℚ)
  let flatA := Circuit.pi fun k : Fin (m * m) =>
    A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let inp : Fin (m * m + m) → MvPolynomial (Fin n) ℚ :=
    (flatA.append (Circuit.pi b)).eval I X
  have hinpL (k : Fin (m * m)) :
      inp (Fin.castAdd m k) = M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
    simp only [inp, Circuit.eval_append, Fin.append_left, Circuit.eval_pi, flatA, M,
      Matrix.of_apply, Circuit.polynomial, I]
  have hinpR (j : Fin m) : inp (Fin.natAdd (m * m) j) = v j := by
    simp only [inp, Circuit.eval_append, Fin.append_right, Circuit.eval_pi, v,
      Circuit.polynomial, I]
  let φ : MvPolynomial (Fin (m * m)) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
    aeval fun k => inp (Fin.castAdd m k)
  have hφM : φ.mapMatrix (genericMatrix ℚ m) = M := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply, φ,
      aeval_X, hinpL, Equiv.symm_apply_apply]
  let detAdj := (detAndAdjugateCircuitRat m).comp
    (Circuit.wiring (arithSignature ℚ) (Fin.castAdd m))
  let mid := detAdj.append (Circuit.wiring (arithSignature ℚ) (Fin.natAdd (m * m)))
  have hmid0 : mid.eval I inp (Fin.castAdd m 0) = M.det := by
    simp only [mid, detAdj, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
      Circuit.eval_wiring]
    change (detAndAdjugateCircuitRat m).eval I (fun k => inp (Fin.castAdd m k)) 0 = M.det
    rw [← Circuit.aeval_polynomial_mvPolynomial, hdet]
    change φ (genericMatrix ℚ m).det = M.det
    rw [AlgHom.map_det, hφM]
  have hmidAdj (i j : Fin m) :
      mid.eval I inp (Fin.castAdd m (finProdFinEquiv (i, j)).succ) = M.adjugate i j := by
    simp only [mid, detAdj, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
      Circuit.eval_wiring]
    change (detAndAdjugateCircuitRat m).eval I (fun k => inp (Fin.castAdd m k))
      (finProdFinEquiv (i, j)).succ = M.adjugate i j
    rw [← Circuit.aeval_polynomial_mvPolynomial, hadj]
    change φ (Matrix.adjugate (genericMatrix ℚ m) i j) = M.adjugate i j
    have hmap := congrFun (congrFun (AlgHom.map_adjugate φ (genericMatrix ℚ m)) i) j
    simpa [hφM] using hmap
  have hmidR (j : Fin m) : mid.eval I inp (Fin.natAdd (m * m + 1) j) = v j := by
    simp only [mid, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring]
    exact hinpR j
  have hsumA_sz : flatA.size = ∑ i : Fin m, ∑ j : Fin m, (A i j).size := by
    dsimp only [flatA]
    rw [Circuit.size_pi, ← Fintype.sum_prod_type',
      ← finProdFinEquiv.symm.sum_comp (fun p : Fin m × Fin m => (A p.1 p.2).size)]
  have hsumA_bit : arithCircuitBitComplexity ratBitComplexity flatA =
      ∑ i : Fin m, ∑ j : Fin m, arithCircuitBitComplexity ratBitComplexity (A i j) := by
    dsimp only [flatA]
    rw [arithCircuitBitComplexity_pi, ← Fintype.sum_prod_type',
      ← finProdFinEquiv.symm.sum_comp
        (fun p : Fin m × Fin m => arithCircuitBitComplexity ratBitComplexity (A p.1 p.2))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Circuit.polynomial, cramerSystemCircuit, Circuit.eval_comp, cramerGenericCircuit,
      Circuit.eval_comp, matVecCircuit, Circuit.eval_pi]
    dsimp only
    rw [Fin.cons_zero, ← Circuit.aeval_polynomial_mvPolynomial, polynomial_mkInputCircuit, aeval_X]
    exact hmid0
  · intro i
    rw [Circuit.polynomial, cramerSystemCircuit, Circuit.eval_comp, cramerGenericCircuit,
      Circuit.eval_comp, matVecCircuit, Circuit.eval_pi]
    dsimp only
    rw [Fin.cons_succ, ← Circuit.aeval_polynomial_mvPolynomial, polynomial_mkSumCircuit, map_sum]
    simp only [Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    rw [polynomial_mkMulCircuit, map_mul, polynomial_mkInputCircuit, polynomial_mkInputCircuit,
      aeval_X, aeval_X, hmidAdj, hmidR]
  · change ((cramerGenericCircuit m).comp (flatA.append (Circuit.pi b))).size ≤ _
    rw [Circuit.size_comp, Circuit.size_append, hsumA_sz, Circuit.size_pi]
    omega
  · change arithCircuitBitComplexity ratBitComplexity
        ((cramerGenericCircuit m).comp (flatA.append (Circuit.pi b))) ≤ _
    rw [arithCircuitBitComplexity_comp, arithCircuitBitComplexity_append,
      hsumA_bit, arithCircuitBitComplexity_pi]
    omega

/-! ### Structure constants and bit-complexity in `AdjoinRoot A` -/

/-- Multiplication structure constants of the power basis `1, u, …, u^{r-1}` in `ℚ[u] / ⟨A(u)⟩`:
`u^i * u^j = ∑ k, mulStructConst A i j k * u^k`. -/
noncomputable def mulStructConst (A : Polynomial ℚ) {r : ℕ} (i j k : Fin r) : ℚ :=
  ((Polynomial.X ^ (i.val + j.val)) %ₘ A).coeff k.val

theorem mulStructConst_spec {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ} (hr : A.natDegree = r)
    (i j : Fin r) :
    AdjoinRoot.root A ^ i.val * AdjoinRoot.root A ^ j.val =
      ∑ k : Fin r, AdjoinRoot.of A (mulStructConst A i j k) * AdjoinRoot.root A ^ k.val := by
  have hmk : AdjoinRoot.mk A (Polynomial.X ^ (i.val + j.val)) =
      AdjoinRoot.mk A ((Polynomial.X ^ (i.val + j.val)) %ₘ A) := by
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ (i.val + j.val)) A
    have h0 := congrArg (AdjoinRoot.mk A) hdiv
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h0
    exact h0.symm
  rw [← pow_add, ← AdjoinRoot.mk_X, ← map_pow, hmk]
  set P := (Polynomial.X ^ (i.val + j.val)) %ₘ A
  have hdeg : P.natDegree < r := by
    by_cases hP : P = 0
    · rw [hP, Polynomial.natDegree_zero]; exact Nat.zero_lt_of_lt i.isLt
    · have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ (i.val + j.val)) hA
      rw [Polynomial.degree_eq_natDegree hP, Polynomial.degree_eq_natDegree hA.ne_zero, hr] at hlt
      exact Nat.cast_lt.mp hlt
  conv_lhs => rw [Polynomial.as_sum_range' P r hdeg]
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

private theorem modByMonic_X_pow_succ {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (m : ℕ) :
    (Polynomial.X ^ (m + 1)) %ₘ A =
      Polynomial.X * ((Polynomial.X ^ m) %ₘ A) -
        Polynomial.C (((Polynomial.X ^ m) %ₘ A).coeff (r - 1)) * A := by
  set P := (Polynomial.X ^ m) %ₘ A
  set R := Polynomial.X * P - Polynomial.C (P.coeff (r - 1)) * A
  have hPdeg : ∀ k, r ≤ k → P.coeff k = 0 := by
    intro k hk
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ m) hA
      rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_eq_natDegree hA.ne_zero, hr] at hlt
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Nat.cast_lt.mp hlt).trans_le hk)
  have hRcoeff : ∀ k, r ≤ k → R.coeff k = 0 := by
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk with heq | hgt
      · have hk' : k' = r - 1 := by omega
        have hAr : A.coeff (r - 1 + 1) = 1 := by
          rw [show r - 1 + 1 = r by omega, ← hr]; exact hA.coeff_natDegree
        rw [hk', hAr, mul_one, sub_self]
      · have hP0 : P.coeff k' = 0 := hPdeg k' (by omega)
        have hA0 : A.coeff (k' + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hP0, hA0, mul_zero, sub_zero]
  have hRdeg : R.degree < A.degree := by
    rw [Polynomial.degree_eq_natDegree hA.ne_zero, hr]
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe r
    · rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt]
      by_contra hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hR0 (hRcoeff R.natDegree (by omega))
  have hdiv : A ∣ (Polynomial.X ^ (m + 1) - R) := by
    have hstep := Polynomial.modByMonic_add_div (Polynomial.X ^ m) A
    refine ⟨Polynomial.X * ((Polynomial.X ^ m) /ₘ A) + Polynomial.C (P.coeff (r - 1)), ?_⟩
    have hmulX : Polynomial.X ^ (m + 1) =
        Polynomial.X * P + A * (Polynomial.X * ((Polynomial.X ^ m) /ₘ A)) := by
      calc Polynomial.X ^ (m + 1) = Polynomial.X * Polynomial.X ^ m := by ring
        _ = Polynomial.X * (P + A * ((Polynomial.X ^ m) /ₘ A)) := by rw [hstep]
        _ = Polynomial.X * P + A * (Polynomial.X * ((Polynomial.X ^ m) /ₘ A)) := by ring
    dsimp only [R]
    rw [hmulX]
    ring
  obtain ⟨Q, hQ⟩ := hdiv
  have heq : Polynomial.X ^ (m + 1) = R + A * Q := by linear_combination hQ
  have hAQ0 : (A * Q) %ₘ A = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hA).2 ⟨Q, rfl⟩
  rw [heq, Polynomial.add_modByMonic, hAQ0, add_zero, Polynomial.modByMonic_eq_self_iff hA]
  exact hRdeg

theorem ratBitComplexity_mulStructConst_le {A : Polynomial ℚ} (hA : A.Monic) {r B_A : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB : polyBitComplexity A ≤ B_A) (i j k : Fin r) :
    ratBitComplexity (mulStructConst A i j k) ≤ 2 * r * (3 * B_A + 1) + 3 := by
  let D_A : ℕ := ∏ t ∈ range (r + 1), (A.coeff t).den
  have hDA_pos : 0 < D_A := Finset.prod_pos fun t _ => (A.coeff t).pos
  have hDA_le : D_A ≤ 2 ^ B_A := by
    have h1 : ∀ t ∈ range (r + 1), (A.coeff t).den ≤ 2 ^ (Nat.log 2 (A.coeff t).den + 1) :=
      fun t _ => (Nat.lt_pow_succ_log_self one_lt_two _).le
    have hsum : ∑ t ∈ range (r + 1), (Nat.log 2 (A.coeff t).den + 1) ≤ B_A := by
      have hle : ∑ t ∈ range (r + 1), (Nat.log 2 (A.coeff t).den + 1) ≤ polyBitComplexity A := by
        simp only [polyBitComplexity_eq_sum]
        rw [hr]
        refine sum_le_sum fun t _ => ?_
        rw [ratBitComplexity_eq_add]; omega
      exact hle.trans hB
    calc D_A ≤ ∏ t ∈ range (r + 1), 2 ^ (Nat.log 2 (A.coeff t).den + 1) :=
          Finset.prod_le_prod h1
      _ = 2 ^ ∑ t ∈ range (r + 1), (Nat.log 2 (A.coeff t).den + 1) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ B_A := Nat.pow_le_pow_right two_pos hsum
  let Az : Polynomial ℤ := ∑ t ∈ range (r + 1),
    Polynomial.monomial t ((A.coeff t).num * ((D_A / (A.coeff t).den : ℕ) : ℤ))
  have hAz_coeff : ∀ t, Az.coeff t =
      if t ∈ range (r + 1) then (A.coeff t).num * ((D_A / (A.coeff t).den : ℕ) : ℤ) else 0 := by
    intro t
    dsimp only [Az]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hAz_map : Az.map (Int.castRingHom ℚ) = Polynomial.C (D_A : ℚ) * A := by
    ext t
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases ht : t ≤ r
    · have hmem : t ∈ range (r + 1) := mem_range_succ_iff.2 ht
      have hdvd : (A.coeff t).den ∣ D_A := Finset.dvd_prod_of_mem _ hmem
      have hAz_t : Az.coeff t = (A.coeff t).num * ((D_A / (A.coeff t).den : ℕ) : ℤ) := by
        rw [hAz_coeff t]; simp only [hmem, ↓reduceIte]
      rw [hAz_t, eq_intCast, Int.cast_mul, Int.cast_natCast,
        Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (A.coeff t).pos.ne')]
      calc ((A.coeff t).num : ℚ) * ((D_A : ℚ) / ((A.coeff t).den : ℚ))
          = (D_A : ℚ) * (((A.coeff t).num : ℚ) / ((A.coeff t).den : ℚ)) := by ring
        _ = (D_A : ℚ) * A.coeff t := by rw [Rat.num_div_den]
    · have hnot : t ∉ range (r + 1) := by simp; omega
      have hAz_t : Az.coeff t = 0 := by
        rw [hAz_coeff t]; simp only [hnot, ↓reduceIte]
      have hA_t : A.coeff t = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hAz_t, hA_t, map_zero, mul_zero]
  have hAz_bound : ∀ t, (Az.coeff t).natAbs ≤ 2 ^ (2 * B_A) := by
    intro t
    by_cases ht : t ∈ range (r + 1)
    · have hAz_t : Az.coeff t = (A.coeff t).num * ((D_A / (A.coeff t).den : ℕ) : ℤ) := by
        rw [hAz_coeff t]; simp only [ht, ↓reduceIte]
      rw [hAz_t, Int.natAbs_mul, Int.natAbs_natCast]
      have hnum_le : (A.coeff t).num.natAbs ≤ 2 ^ B_A := by
        have hlt : (A.coeff t).num.natAbs ≤ 2 ^ (Nat.log 2 (A.coeff t).num.natAbs + 1) :=
          (Nat.lt_pow_succ_log_self one_lt_two _).le
        have hlog : Nat.log 2 (A.coeff t).num.natAbs + 1 ≤ B_A := by
          have hmem' : t ∈ range (A.natDegree + 1) := by rwa [hr]
          have h1 : ratBitComplexity (A.coeff t) ≤ polyBitComplexity A := by
            simp only [polyBitComplexity_eq_sum]
            exact Finset.single_le_sum (f := fun i => ratBitComplexity (A.coeff i))
              (fun _ _ => Nat.zero_le _) hmem'
          rw [ratBitComplexity_eq_add] at h1; omega
        exact hlt.trans (Nat.pow_le_pow_right two_pos hlog)
      have hdiv_le : D_A / (A.coeff t).den ≤ 2 ^ B_A := (Nat.div_le_self _ _).trans hDA_le
      calc (A.coeff t).num.natAbs * (D_A / (A.coeff t).den)
          ≤ 2 ^ B_A * 2 ^ B_A := Nat.mul_le_mul hnum_le hdiv_le
        _ = 2 ^ (2 * B_A) := by rw [← pow_add, two_mul]
    · have hAz_t : Az.coeff t = 0 := by
        rw [hAz_coeff t]; simp only [ht, ↓reduceIte]
      rw [hAz_t]; simp
  have hind : ∀ m : ℕ, ∃ Q : Polynomial ℤ,
      Q.map (Int.castRingHom ℚ) = Polynomial.C ((D_A : ℚ) ^ m) * ((Polynomial.X ^ m) %ₘ A) ∧
      ∀ t, (Q.coeff t).natAbs ≤ (2 ^ (2 * B_A + 1)) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, ?_, fun t => ?_⟩
      · have h1 : (1 : Polynomial ℚ) %ₘ A = 1 := by
          rw [Polynomial.modByMonic_eq_self_iff hA, Polynomial.degree_one,
            Polynomial.degree_eq_natDegree hA.ne_zero, hr]
          exact Nat.cast_lt.2 hpos
        simp [h1]
      · simp [Polynomial.coeff_one]; split_ifs <;> simp
    | succ m ih =>
      obtain ⟨Q, hQmap, hQbd⟩ := ih
      let Q' : Polynomial ℤ :=
        Polynomial.C (D_A : ℤ) * (Polynomial.X * Q) - Polynomial.C (Q.coeff (r - 1)) * Az
      refine ⟨Q', ?_, fun t => ?_⟩
      · rw [modByMonic_X_pow_succ hA hr hpos m]
        have hcoeffQ : (Q.coeff (r - 1) : ℚ) =
            (D_A : ℚ) ^ m * (((Polynomial.X ^ m) %ₘ A).coeff (r - 1)) := by
          have := congrArg (fun p : Polynomial ℚ => p.coeff (r - 1)) hQmap
          rw [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul] at this
          exact this
        dsimp only [Q']
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, eq_intCast, eq_intCast,
          Int.cast_natCast, hQmap, hAz_map, hcoeffQ, pow_succ, Polynomial.C_mul, Polynomial.C_mul]
        ring
      · have h1 : (Q'.coeff t).natAbs ≤
            D_A * ((Polynomial.X * Q).coeff t).natAbs +
              (Q.coeff (r - 1)).natAbs * (Az.coeff t).natAbs := by
          have hsub := Int.natAbs_sub_le ((Polynomial.C (D_A : ℤ) * (Polynomial.X * Q)).coeff t)
            ((Polynomial.C (Q.coeff (r - 1)) * Az).coeff t)
          simpa only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Int.natAbs_mul,
            Int.natAbs_natCast] using hsub
        have hXbd : ((Polynomial.X * Q).coeff t).natAbs ≤ (2 ^ (2 * B_A + 1)) ^ m := by
          cases t with
          | zero => simp
          | succ t => simpa [Polynomial.coeff_X_mul] using hQbd t
        have hDA2 : D_A ≤ 2 ^ (2 * B_A) := hDA_le.trans (Nat.pow_le_pow_right two_pos (by omega))
        calc (Q'.coeff t).natAbs
            ≤ D_A * ((Polynomial.X * Q).coeff t).natAbs +
                (Q.coeff (r - 1)).natAbs * (Az.coeff t).natAbs := h1
          _ ≤ 2 ^ (2 * B_A) * (2 ^ (2 * B_A + 1)) ^ m +
                (2 ^ (2 * B_A + 1)) ^ m * 2 ^ (2 * B_A) :=
              Nat.add_le_add (Nat.mul_le_mul hDA2 hXbd) (Nat.mul_le_mul (hQbd _) (hAz_bound t))
          _ = (2 ^ (2 * B_A + 1)) ^ (m + 1) := by rw [pow_succ', pow_succ]; ring
  obtain ⟨Q, hQmap, hQbd⟩ := hind (i.val + j.val)
  have hDm_ne : ((D_A ^ (i.val + j.val) : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (pow_ne_zero _ hDA_pos.ne')
  have hval : mulStructConst A i j k =
      ((Q.coeff k.val : ℚ) / (((D_A ^ (i.val + j.val) : ℕ) : ℤ) : ℚ)) := by
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff k.val) hQmap
    simp only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul] at hcoeff
    have hneQ : ((D_A : ℚ) ^ (i.val + j.val)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hDA_pos.ne')
    rw [mulStructConst, Int.cast_natCast, Nat.cast_pow, hcoeff, mul_div_cancel_left₀ _ hneQ]
  rw [hval]
  obtain ⟨hnum, hden⟩ := rat_num_den_le_of_div (Q.coeff k.val) ((D_A ^ (i.val + j.val) : ℕ) : ℤ)
    hDm_ne
  have hnum_le : (Q.coeff k.val).natAbs ≤ 2 ^ ((i.val + j.val) * (2 * B_A + 1)) := by
    simpa [← pow_mul, mul_comm] using hQbd k.val
  have hden_le : (((D_A ^ (i.val + j.val) : ℕ) : ℤ)).natAbs ≤ 2 ^ ((i.val + j.val) * B_A) := by
    rw [Int.natAbs_natCast, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hDA_le _
  have hlogN : Nat.log 2 ((Q.coeff k.val : ℚ) /
      (((D_A ^ (i.val + j.val) : ℕ) : ℤ) : ℚ)).num.natAbs ≤ (i.val + j.val) * (2 * B_A + 1) := by
    exact (Nat.log_mono_right (hnum.trans hnum_le)).trans_eq (Nat.log_pow one_lt_two _)
  have hlogD : Nat.log 2 ((Q.coeff k.val : ℚ) /
      (((D_A ^ (i.val + j.val) : ℕ) : ℤ) : ℚ)).den ≤ (i.val + j.val) * B_A := by
    exact (Nat.log_mono_right (hden.trans hden_le)).trans_eq (Nat.log_pow one_lt_two _)
  have hij : i.val + j.val ≤ 2 * r := by omega
  rw [ratBitComplexity_eq_add]
  nlinarith

/-! ### Coordinatewise expansion of `AdjoinRoot A`-circuits over `ℚ` -/

private noncomputable def constCoordCircuit {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (c : AdjoinRoot A) : Circuit (arithSignature ℚ) 0 r :=
  Circuit.pi fun k : Fin r => mkConstCircuit 0 ((AdjoinRoot.modByMonicHom hA c).coeff k.val)

private def addCoordCircuit (r : ℕ) : Circuit (arithSignature ℚ) (r + r) r :=
  Circuit.pi fun k : Fin r =>
    mkAddCircuit (mkInputCircuit (Fin.castAdd r k)) (mkInputCircuit (Fin.natAdd r k))

private noncomputable def mulCoordCircuit (A : Polynomial ℚ) (r : ℕ) :
    Circuit (arithSignature ℚ) (r + r) r :=
  Circuit.pi fun k : Fin r =>
    mkSumCircuit fun p : Fin (r * r) =>
      let ij := finProdFinEquiv.symm p
      mkMulCircuit
        (mkConstCircuit (r + r) (mulStructConst A ij.1 ij.2 k))
        (mkMulCircuit (mkInputCircuit (Fin.castAdd r ij.1))
          (mkInputCircuit (Fin.natAdd r ij.2)))

private structure ExpandState (n r g : ℕ) where
  size : ℕ
  prog : Program (arithSignature ℚ) n size
  coordWire : Wire n g → Fin r → Wire n size

private noncomputable def expandAdjoinRootProg {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (hpos : 1 ≤ r) {n : ℕ} :
    ∀ {g : ℕ}, Program (arithSignature (AdjoinRoot A)) n g → ExpandState n r g
  | _, .empty =>
    { size := 1
      prog := Program.empty.gate ⟨.const 0, Fin.elim0⟩
      coordWire := fun w k => match w with
        | .input i => if k.val = 0 then .input i else .gate 0
        | .gate j => Fin.elim0 j }
  | _ + 1, .gate p l =>
    let st := expandAdjoinRootProg hA hpos p
    match l with
    | ⟨.const c, _⟩ =>
      let gad := constCoordCircuit hA (r := r) c
      { size := st.size + gad.size
        prog := st.prog.append Fin.elim0 gad.program
        coordWire := fun w k => match w with
          | .input i => (st.coordWire (.input i) k).castAdd gad.size
          | .gate j => Fin.lastCases (Program.appendedWire Fin.elim0 (gad.outputs k))
              (fun j' => (st.coordWire (.gate j') k).castAdd gad.size) j }
    | ⟨.add, ws⟩ =>
      let gad := addCoordCircuit r
      let feed : Fin (r + r) → Wire n st.size :=
        Fin.append (st.coordWire (ws 0)) (st.coordWire (ws 1))
      { size := st.size + gad.size
        prog := st.prog.append feed gad.program
        coordWire := fun w k => match w with
          | .input i => (st.coordWire (.input i) k).castAdd gad.size
          | .gate j => Fin.lastCases (Program.appendedWire feed (gad.outputs k))
              (fun j' => (st.coordWire (.gate j') k).castAdd gad.size) j }
    | ⟨.mul, ws⟩ =>
      let gad := mulCoordCircuit A r
      let feed : Fin (r + r) → Wire n st.size :=
        Fin.append (st.coordWire (ws 0)) (st.coordWire (ws 1))
      { size := st.size + gad.size
        prog := st.prog.append feed gad.program
        coordWire := fun w k => match w with
          | .input i => (st.coordWire (.input i) k).castAdd gad.size
          | .gate j => Fin.lastCases (Program.appendedWire feed (gad.outputs k))
              (fun j' => (st.coordWire (.gate j') k).castAdd gad.size) j }

private theorem constCoordCircuit_size_bit {A : Polynomial ℚ} (hA : A.Monic) (r : ℕ)
    (c : AdjoinRoot A) :
    (constCoordCircuit hA (r := r) c).size = r ∧
      arithCircuitBitComplexity ratBitComplexity (constCoordCircuit hA (r := r) c) ≤
        adjoinRootBitComplexity hA c + 4 * r := by
  refine ⟨?_, ?_⟩
  · simp [constCoordCircuit]
  · rw [constCoordCircuit, arithCircuitBitComplexity_pi]
    simp_rw [bit_mkConstCircuit]
    set P := AdjoinRoot.modByMonicHom hA c
    have hsplit : ∑ k : Fin r, (ratBitComplexity (P.coeff k.val) + 1) ≤
        (∑ k ∈ range (P.natDegree + 1), ratBitComplexity (P.coeff k)) + 4 * r := by
      have hterm : ∀ k : Fin r, ratBitComplexity (P.coeff k.val) + 1 ≤
          (if k.val < P.natDegree + 1 then ratBitComplexity (P.coeff k.val) else 0) + 4 := by
        intro k
        split_ifs with hk
        · omega
        · have h0 : P.coeff k.val = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [h0, ratBitComplexity_zero]
      calc ∑ k : Fin r, (ratBitComplexity (P.coeff k.val) + 1)
          ≤ ∑ k : Fin r, ((if k.val < P.natDegree + 1 then ratBitComplexity (P.coeff k.val)
              else 0) + 4) := sum_le_sum fun k _ => hterm k
        _ = (∑ k ∈ range r, if k < P.natDegree + 1 then ratBitComplexity (P.coeff k) else 0) +
              4 * r := by
            rw [Finset.sum_add_distrib,
              Fin.sum_univ_eq_sum_range (fun k =>
                if k < P.natDegree + 1 then ratBitComplexity (P.coeff k) else 0) r,
              sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ (∑ k ∈ range (P.natDegree + 1), ratBitComplexity (P.coeff k)) + 4 * r := by
            refine Nat.add_le_add_right ?_ _
            rw [← sum_filter]
            refine sum_le_sum_of_subset (fun k hk => ?_)
            exact mem_range.2 (mem_filter.1 hk).2
    simpa [adjoinRootBitComplexity_eq_modByMonic, polyBitComplexity_eq_sum] using hsplit

private theorem addCoordCircuit_size_bit (r : ℕ) :
    (addCoordCircuit r).size = r ∧
      arithCircuitBitComplexity ratBitComplexity (addCoordCircuit r) = r := by
  refine ⟨?_, ?_⟩
  · simp [addCoordCircuit, size_mkAddCircuit]
  · rw [addCoordCircuit, arithCircuitBitComplexity_pi]
    simp [bit_mkAddCircuit, bit_mkInputCircuit]

private theorem mulCoordCircuit_size_bit {A : Polynomial ℚ} (hA : A.Monic) {r B_A : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB : polyBitComplexity A ≤ B_A) :
    (mulCoordCircuit A r).size = r * (4 * r ^ 2 + 1) ∧
      arithCircuitBitComplexity ratBitComplexity (mulCoordCircuit A r) ≤
        r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) := by
  refine ⟨?_, ?_⟩
  · rw [mulCoordCircuit, Circuit.size_pi]
    simp only [size_mkSumCircuit, size_mkMulCircuit, size_mkConstCircuit, size_mkInputCircuit,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · rw [mulCoordCircuit, arithCircuitBitComplexity_pi]
    have h0 : ratBitComplexity 0 = 3 := ratBitComplexity_zero
    have hinner : ∀ k : Fin r,
        arithCircuitBitComplexity ratBitComplexity
          (mkSumCircuit fun p : Fin (r * r) =>
            let ij := finProdFinEquiv.symm p
            mkMulCircuit
              (mkConstCircuit (r + r) (mulStructConst A ij.1 ij.2 k))
              (mkMulCircuit (mkInputCircuit (Fin.castAdd r ij.1))
                (mkInputCircuit (Fin.natAdd r ij.2)))) ≤
        4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7) := by
      intro k
      rw [bit_mkSumCircuit, h0]
      simp only [bit_mkMulCircuit, bit_mkConstCircuit, bit_mkInputCircuit]
      have hsum : ∑ p : Fin (r * r),
            (ratBitComplexity (mulStructConst A (finProdFinEquiv.symm p).1
              (finProdFinEquiv.symm p).2 k) + 1 + (0 + 0 + 1) + 1 + 1) ≤
          ∑ _p : Fin (r * r), (2 * r * (3 * B_A + 1) + 7) :=
        sum_le_sum fun p _ => by
          have := ratBitComplexity_mulStructConst_le hA hr hpos hB
            (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 k
          omega
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      have hrr : r * r * (2 * r * (3 * B_A + 1) + 7) = r ^ 2 * (2 * r * (3 * B_A + 1) + 7) := by
        ring
      omega
    calc ∑ k : Fin r, _ ≤ ∑ _k : Fin r, (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) :=
          sum_le_sum fun k _ => hinner k
      _ = r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) := by
          simp [sum_const, smul_eq_mul]

private theorem expandAdjoinRootProg_size_bit {A : Polynomial ℚ} (hA : A.Monic) {r B_A : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB : polyBitComplexity A ≤ B_A) {n : ℕ} :
    ∀ {g : ℕ} (p : Program (arithSignature (AdjoinRoot A)) n g),
      (expandAdjoinRootProg hA hpos p).size ≤ 1 + r * (4 * r ^ 2 + 1) * g ∧
      (expandAdjoinRootProg hA hpos p).prog.cost (arithOpBit ratBitComplexity) ≤
        4 + r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) *
          p.foldl (fun acc l => acc + arithOpBit (adjoinRootBitComplexity hA) l.op) 0
  | _, .empty => by
    refine ⟨by simp [expandAdjoinRootProg], ?_⟩
    simp [expandAdjoinRootProg, Program.foldl, Program.cost_gate, Program.cost_empty,
      arithOpBit, ratBitComplexity]
  | g + 1, .gate p l => by
    obtain ⟨ihSz, ihBit⟩ := expandAdjoinRootProg_size_bit hA hr hpos hB p
    have hM := mulCoordCircuit_size_bit hA hr hpos hB
    have hA' := addCoordCircuit_size_bit r
    let M := r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7))
    have hM_ge : 4 * r ≤ M :=
      (mul_comm 4 r).le.trans (Nat.mul_le_mul_left r (Nat.le_add_right 4 _))
    have hM_ge_r : r ≤ M := (Nat.le_mul_of_pos_left r (by omega : 0 < 4)).trans hM_ge
    have hM_pos : 1 ≤ M := hpos.trans hM_ge_r
    have hr_le : r ≤ r * (4 * r ^ 2 + 1) := Nat.le_mul_of_pos_right r (by omega)
    let S := r * (4 * r ^ 2 + 1)
    let acc := p.foldl (fun a l => a + arithOpBit (adjoinRootBitComplexity hA) l.op) 0
    have ihSz' : (expandAdjoinRootProg hA hpos p).size ≤ 1 + S * g := ihSz
    have ihBit' : (expandAdjoinRootProg hA hpos p).prog.cost (arithOpBit ratBitComplexity) ≤
        4 + M * acc := ihBit
    rcases l with ⟨op, ws⟩
    cases op with
    | const c =>
      have hC := constCoordCircuit_size_bit hA r c
      have hCcost : (constCoordCircuit hA (r := r) c).program.cost (arithOpBit ratBitComplexity) ≤
          adjoinRootBitComplexity hA c + 4 * r := by
        simpa [arithCircuitBitComplexity_eq_program_cost] using hC.2
      refine ⟨?_, ?_⟩
      · change (expandAdjoinRootProg hA hpos p).size + (constCoordCircuit hA (r := r) c).size ≤
            1 + S * (g + 1)
        rw [hC.1, Nat.mul_succ]; omega
      · change ((expandAdjoinRootProg hA hpos p).prog.append Fin.elim0
            (constCoordCircuit hA (r := r) c).program).cost (arithOpBit ratBitComplexity) ≤
          4 + M * (acc + (adjoinRootBitComplexity hA c + 1))
        rw [Program.cost_append, Nat.mul_add]
        have h1 : adjoinRootBitComplexity hA c + 4 * r ≤
            M * (adjoinRootBitComplexity hA c + 1) := by
          rw [Nat.mul_succ]
          exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hM_pos) hM_ge
        omega
    | add =>
      have hAcost : (addCoordCircuit r).program.cost (arithOpBit ratBitComplexity) = r := by
        simpa [arithCircuitBitComplexity_eq_program_cost] using hA'.2
      refine ⟨?_, ?_⟩
      · change (expandAdjoinRootProg hA hpos p).size + (addCoordCircuit r).size ≤ 1 + S * (g + 1)
        rw [hA'.1, Nat.mul_succ]; omega
      · change ((expandAdjoinRootProg hA hpos p).prog.append _
            (addCoordCircuit r).program).cost (arithOpBit ratBitComplexity) ≤ 4 + M * (acc + 1)
        rw [Program.cost_append, hAcost, Nat.mul_succ]; omega
    | mul =>
      have hMcost : (mulCoordCircuit A r).program.cost (arithOpBit ratBitComplexity) ≤ M := by
        simpa [arithCircuitBitComplexity_eq_program_cost, M] using hM.2
      refine ⟨?_, ?_⟩
      · change (expandAdjoinRootProg hA hpos p).size + (mulCoordCircuit A r).size ≤ 1 + S * (g + 1)
        have hMsz : (mulCoordCircuit A r).size = S := hM.1
        rw [hMsz, Nat.mul_succ]; omega
      · change ((expandAdjoinRootProg hA hpos p).prog.append _
            (mulCoordCircuit A r).program).cost (arithOpBit ratBitComplexity) ≤ 4 + M * (acc + 1)
        rw [Program.cost_append, Nat.mul_succ]; omega

private theorem expandAdjoinRootProg_correct {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) {n : ℕ} :
    ∀ {g : ℕ} (p : Program (arithSignature (AdjoinRoot A)) n g) (w : Wire n g),
      let st := expandAdjoinRootProg hA hpos p
      p.trace (arithInterpretationWith (AdjoinRoot A) C) X w =
        ∑ k : Fin r, C (AdjoinRoot.root A ^ k.val) *
          MvPolynomial.map (AdjoinRoot.of A)
            (st.prog.trace (arithInterpretationWith ℚ C) X (st.coordWire w k))
  | _, .empty, w => by
    cases w with
    | input i =>
      dsimp only [expandAdjoinRootProg]
      rw [Program.trace_input]
      have hzero : (Program.empty.gate
          (⟨ArithOp.const (0 : ℚ), Fin.elim0⟩ : Line (arithSignature ℚ) n 0)).trace
          (arithInterpretationWith ℚ C) X (.gate 0) = 0 := by
        change (Program.empty.gate _).trace _ _ (.gate (Fin.last 0)) = 0
        rw [Program.trace_gate_last]; simp [arithInterpretationWith]
      let k0 : Fin r := ⟨0, hpos⟩
      rw [Finset.sum_eq_single k0]
      · simp [k0, Program.trace_input]
      · intro k _ hkne
        have hk0 : k.val ≠ 0 := fun h => hkne (Fin.ext h)
        simp [hk0, hzero]
      · intro h; exact absurd (mem_univ k0) h
    | gate j => exact Fin.elim0 j
  | _ + 1, .gate p l, w => by
    let IQ := arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin n) ℚ)
    let IK := arithInterpretationWith (AdjoinRoot A)
      (C : AdjoinRoot A → MvPolynomial (Fin n) (AdjoinRoot A))
    let st := expandAdjoinRootProg hA hpos p
    cases w with
    | input i =>
      have ih := expandAdjoinRootProg_correct hA hr hpos p (.input i)
      rcases l with ⟨op, ws⟩
      cases op <;>
        (dsimp only [expandAdjoinRootProg]
         rw [Program.trace_input] at ih ⊢
         simp_rw [Program.trace_append_castAdd]
         exact ih)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rcases l with ⟨op, ws⟩
        cases op with
        | const c =>
          dsimp only [expandAdjoinRootProg]
          simp only [Fin.lastCases_last]
          rw [Program.trace_gate_last]
          change C c = ∑ k : Fin r, C (AdjoinRoot.root A ^ k.val) *
            MvPolynomial.map (AdjoinRoot.of A)
              ((st.prog.append Fin.elim0 (constCoordCircuit hA (r := r) c).program).trace IQ X
                (Program.appendedWire Fin.elim0 ((constCoordCircuit hA (r := r) c).outputs k)))
          have hval : ∀ k : Fin r,
              (st.prog.append Fin.elim0 (constCoordCircuit hA (r := r) c).program).trace IQ X
                (Program.appendedWire Fin.elim0 ((constCoordCircuit hA (r := r) c).outputs k)) =
              C ((AdjoinRoot.modByMonicHom hA c).coeff k.val) := by
            intro k
            rw [Program.trace_append_appendedWire]
            change (constCoordCircuit hA (r := r) c).eval IQ _ k = _
            rw [constCoordCircuit, Circuit.eval_pi]
            dsimp only
            rw [← Circuit.aeval_polynomial_mvPolynomial, polynomial_mkConstCircuit, aeval_C,
              algebraMap_eq]
          simp_rw [hval, map_C, ← map_mul, ← map_sum]
          congr 1
          obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective c
          rw [AdjoinRoot.modByMonicHom_mk]
          set P := q %ₘ A
          have hPdeg : P.natDegree < r := by
            by_cases hP0 : P = 0
            · rw [hP0, Polynomial.natDegree_zero]; exact hpos
            · have hlt := Polynomial.degree_modByMonic_lt q hA
              rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_eq_natDegree hA.ne_zero,
                hr] at hlt
              exact Nat.cast_lt.mp hlt
          have hmk : AdjoinRoot.mk A q = AdjoinRoot.mk A P := by
            have h0 := congrArg (AdjoinRoot.mk A) (Polynomial.modByMonic_add_div q A)
            simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h0
            exact h0.symm
          conv_lhs => rw [hmk, Polynomial.as_sum_range' P r hPdeg]
          rw [map_sum, ← Fin.sum_univ_eq_sum_range]
          refine sum_congr rfl fun k _ => ?_
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
            AdjoinRoot.mk_X, mul_comm]
        | add =>
          dsimp only [expandAdjoinRootProg]
          simp only [Fin.lastCases_last]
          rw [Program.trace_gate_last]
          have ih0 := expandAdjoinRootProg_correct hA hr hpos p (ws 0)
          have ih1 := expandAdjoinRootProg_correct hA hr hpos p (ws 1)
          let feed : Fin (r + r) → Wire n st.size :=
            Fin.append (st.coordWire (ws 0)) (st.coordWire (ws 1))
          have hval : ∀ k : Fin r,
              (st.prog.append feed (addCoordCircuit r).program).trace IQ X
                (Program.appendedWire feed ((addCoordCircuit r).outputs k)) =
              st.prog.trace IQ X (st.coordWire (ws 0) k) +
                st.prog.trace IQ X (st.coordWire (ws 1) k) := by
            intro k
            rw [Program.trace_append_appendedWire]
            change (addCoordCircuit r).eval IQ (st.prog.trace IQ X ∘ feed) k = _
            rw [addCoordCircuit, Circuit.eval_pi]
            dsimp only
            rw [← Circuit.aeval_polynomial_mvPolynomial, polynomial_mkAddCircuit, map_add,
              polynomial_mkInputCircuit, polynomial_mkInputCircuit, aeval_X, aeval_X]
            dsimp only [Function.comp_apply, feed]
            rw [Fin.append_left, Fin.append_right]
          change p.trace IK X (ws 0) + p.trace IK X (ws 1) = _
          rw [ih0, ih1, ← Finset.sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          rw [hval k, map_add, mul_add]
        | mul =>
          dsimp only [expandAdjoinRootProg]
          simp only [Fin.lastCases_last]
          rw [Program.trace_gate_last]
          have ih0 := expandAdjoinRootProg_correct hA hr hpos p (ws 0)
          have ih1 := expandAdjoinRootProg_correct hA hr hpos p (ws 1)
          let feed : Fin (r + r) → Wire n st.size :=
            Fin.append (st.coordWire (ws 0)) (st.coordWire (ws 1))
          let u : Fin r → MvPolynomial (Fin n) ℚ :=
            fun i => st.prog.trace IQ X (st.coordWire (ws 0) i)
          let v : Fin r → MvPolynomial (Fin n) ℚ :=
            fun j => st.prog.trace IQ X (st.coordWire (ws 1) j)
          have hval : ∀ k : Fin r,
              (st.prog.append feed (mulCoordCircuit A r).program).trace IQ X
                (Program.appendedWire feed ((mulCoordCircuit A r).outputs k)) =
              ∑ i : Fin r, ∑ j : Fin r, C (mulStructConst A i j k) * (u i * v j) := by
            intro k
            rw [Program.trace_append_appendedWire]
            change (mulCoordCircuit A r).eval IQ (st.prog.trace IQ X ∘ feed) k = _
            rw [mulCoordCircuit, Circuit.eval_pi]
            dsimp only
            rw [← Circuit.aeval_polynomial_mvPolynomial, polynomial_mkSumCircuit, map_sum,
              ← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
            refine sum_congr rfl fun q _ => ?_
            rw [polynomial_mkMulCircuit, polynomial_mkMulCircuit, polynomial_mkConstCircuit,
              polynomial_mkInputCircuit, polynomial_mkInputCircuit, map_mul, map_mul,
              aeval_C, algebraMap_eq, aeval_X, aeval_X]
            dsimp only [Function.comp_apply, feed, u, v]
            rw [Fin.append_left, Fin.append_right]
          change p.trace IK X (ws 0) * p.trace IK X (ws 1) = _
          rw [ih0, ih1]
          refine Eq.trans ?_ (sum_congr rfl fun k _ =>
            congrArg (fun z => C (AdjoinRoot.root A ^ k.val) * MvPolynomial.map (AdjoinRoot.of A) z)
              (hval k).symm)
          change (∑ i : Fin r, C (AdjoinRoot.root A ^ i.val) *
              MvPolynomial.map (AdjoinRoot.of A) (u i)) *
            (∑ j : Fin r, C (AdjoinRoot.root A ^ j.val) *
              MvPolynomial.map (AdjoinRoot.of A) (v j)) = _
          have hRHS : ∑ k : Fin r, C (AdjoinRoot.root A ^ k.val) *
                MvPolynomial.map (AdjoinRoot.of A)
                  (∑ i : Fin r, ∑ j : Fin r, C (mulStructConst A i j k) * (u i * v j)) =
              ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
                C (AdjoinRoot.root A ^ k.val) *
                  (C (AdjoinRoot.of A (mulStructConst A i j k)) *
                    (MvPolynomial.map (AdjoinRoot.of A) (u i) *
                      MvPolynomial.map (AdjoinRoot.of A) (v j))) := by
            simp_rw [map_sum, map_mul, map_C, Finset.mul_sum]
          rw [hRHS, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          have hswap :
              ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
                  C (AdjoinRoot.root A ^ k.val) *
                    (C (AdjoinRoot.of A (mulStructConst A i j k)) *
                      (MvPolynomial.map (AdjoinRoot.of A) (u i) *
                        MvPolynomial.map (AdjoinRoot.of A) (v j))) =
              ∑ i : Fin r, ∑ j : Fin r,
                  (∑ k : Fin r, C (AdjoinRoot.of A (mulStructConst A i j k) *
                    AdjoinRoot.root A ^ k.val)) *
                    (MvPolynomial.map (AdjoinRoot.of A) (u i) *
                      MvPolynomial.map (AdjoinRoot.of A) (v j)) := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine sum_congr rfl fun k _ => ?_
            rw [map_mul]; ring
          rw [hswap]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [← map_sum, ← mulStructConst_spec hA hr i j, map_mul]
          ring
      · have ih := expandAdjoinRootProg_correct hA hr hpos p (.gate j')
        rcases l with ⟨op, ws⟩
        cases op <;>
          (dsimp only [expandAdjoinRootProg]
           simp only [Fin.lastCases_castSucc]
           change (p.gate _).trace IK X (Wire.gate j').castSucc = _
           rw [Program.trace_gate_castSucc]
           simp_rw [Program.trace_append_castAdd]
           exact ih)

/-- Coordinatewise expansion of a single-output division-free circuit over `AdjoinRoot A` into
an `r`-output division-free circuit over `ℚ` giving its coordinates in the power basis
`1, u, …, u^{r-1}`. -/
noncomputable def expandAdjoinRootCircuit {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (hpos : 1 ≤ r) {n : ℕ} (c : Circuit (arithSignature (AdjoinRoot A)) n 1) :
    Circuit (arithSignature ℚ) n r :=
  let st := expandAdjoinRootProg hA hpos c.program
  ⟨st.prog, st.coordWire (c.outputs 0)⟩

theorem expandAdjoinRootCircuit_spec {A : Polynomial ℚ} (hA : A.Monic) {r B_A : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB : polyBitComplexity A ≤ B_A) {n : ℕ}
    (c : Circuit (arithSignature (AdjoinRoot A)) n 1) :
    c.polynomial 0 =
        ∑ k : Fin r, C (AdjoinRoot.root A ^ k.val) *
          MvPolynomial.map (AdjoinRoot.of A) ((expandAdjoinRootCircuit hA hpos c).polynomial k) ∧
      (expandAdjoinRootCircuit hA hpos c).size ≤ 1 + r * (4 * r ^ 2 + 1) * c.size ∧
      arithCircuitBitComplexity ratBitComplexity (expandAdjoinRootCircuit hA hpos c) ≤
        4 + r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) *
          arithCircuitBitComplexity (adjoinRootBitComplexity hA) c := by
  obtain ⟨hsz, hbit⟩ := expandAdjoinRootProg_size_bit hA hr hpos hB c.program
  refine ⟨expandAdjoinRootProg_correct hA hr hpos c.program (c.outputs 0), hsz, ?_⟩
  rwa [arithCircuitBitComplexity_eq_program_cost]

/-! ### Converting a division circuit over `ℚ[u] / ⟨A(u)⟩` to a circuit over `ℚ` -/

/-- Over `ℚ[x]`, a sum of squares of polynomials is nonzero whenever at least one summand is
nonzero. -/
theorem sum_sq_mvPoly_rat_ne_zero {n r : ℕ} (D : Fin r → MvPolynomial (Fin n) ℚ)
    (hD : ∃ k : Fin r, D k ≠ 0) : ∑ k : Fin r, D k ^ 2 ≠ 0 := by
  obtain ⟨k₀, hk₀⟩ := hD
  intro hsum
  apply hk₀
  apply MvPolynomial.funext
  intro x
  have hev : ∑ k : Fin r, (MvPolynomial.eval x (D k)) ^ 2 = 0 := by
    have := congrArg (MvPolynomial.eval x) hsum
    simpa [map_sum, map_pow] using this
  have hk0sq : (MvPolynomial.eval x (D k₀)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hev k₀ (mem_univ k₀)
  exact sq_eq_zero_iff.mp hk0sq

/-- Coordinates of a polynomial in `MvPolynomial (Fin n) (AdjoinRoot A)` with respect to the
`ℚ`-power basis `1, u, …, u^{r-1}` are uniquely determined. -/
theorem eq_of_sum_root_pow_mul_map_eq {A : Polynomial ℚ} (hA : A.Monic) {r : ℕ}
    (hr : A.natDegree = r) {n : ℕ} (P Q : Fin r → MvPolynomial (Fin n) ℚ)
    (heq : ∑ k : Fin r, C (AdjoinRoot.root A ^ k.val) * MvPolynomial.map (AdjoinRoot.of A) (P k) =
      ∑ k : Fin r, C (AdjoinRoot.root A ^ k.val) * MvPolynomial.map (AdjoinRoot.of A) (Q k)) :
    P = Q := by
  subst hr
  funext k
  ext m
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) (AdjoinRoot A) => p.coeff m) heq
  simp only [coeff_sum, coeff_C_mul, coeff_map] at hcoeff
  have hli := Fintype.linearIndependent_iff.1 (AdjoinRoot.powerBasisAux' hA).linearIndependent
  have hzero : ∑ j : Fin A.natDegree,
      ((P j).coeff m - (Q j).coeff m) • (AdjoinRoot.powerBasisAux' hA) j = 0 := by
    have hpow : ∀ j : Fin A.natDegree,
        (AdjoinRoot.powerBasisAux' hA) j = AdjoinRoot.root A ^ j.val :=
      (AdjoinRoot.powerBasis' hA).basis_eq_pow
    have hrewrite : ∀ j : Fin A.natDegree,
        ((P j).coeff m - (Q j).coeff m) • (AdjoinRoot.powerBasisAux' hA) j =
          AdjoinRoot.root A ^ j.val * AdjoinRoot.of A ((P j).coeff m) -
            AdjoinRoot.root A ^ j.val * AdjoinRoot.of A ((Q j).coeff m) := fun j => by
      rw [hpow j, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_sub]
      ring
    simp_rw [hrewrite, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 hcoeff
  exact sub_eq_zero.1 (hli _ hzero k)

/-- **Constructing a circuit over the base field `ℚ`** (`lem:circuit-over-base-field`,
L751–785): given an irreducible monic polynomial `A ∈ ℚ[u]` of degree `r ≥ 1` and bit-complexity
at most `B_A`, and a division circuit `C_ext` over `ℚ[u] / ⟨A(u)⟩` computing a rational polynomial
`g ∈ ℚ[x]`, there is an explicit division circuit `C' = ofDivPair num den` over `ℚ` computing `g`
whose size is `poly(C_ext.size, r)` and whose bit-complexity is
`poly(C_ext.size, r, B_A, bit(C_ext))`. -/
theorem circuit_over_base_field {A : Polynomial ℚ} (hA : A.Monic) [Fact (Irreducible A)]
    {r B_A : ℕ} (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB_A : polyBitComplexity A ≤ B_A)
    {n : ℕ} (C_ext : ArithDivCircuit (AdjoinRoot A) n) {g : MvPolynomial (Fin n) ℚ}
    (hC : ComputesPoly C_ext (MvPolynomial.map (AdjoinRoot.of A) g)) :
    ∃ (num den : Circuit (arithSignature ℚ) n 1),
      ComputesPoly (ofDivPair num den) g ∧
      (ofDivPair num den).size ≤
        3 * (1 + r * (4 * r ^ 2 + 1) * (4 * C_ext.size + 1)) + 4 * r + 3 ∧
      arithDivCircuitBitComplexity ratBitComplexity (ofDivPair num den) ≤
        3 * (4 + r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) *
          (7 * arithDivCircuitBitComplexity (adjoinRootBitComplexity hA) C_ext + 4)) +
          4 * r + 9 := by
  let cNum := (divElimPair C_ext).1
  let cDen := (divElimPair C_ext).2
  obtain ⟨hDen_ne, hNum_eq⟩ := divElimPair_correct hC
  obtain ⟨hNumSz, hDenSz⟩ := size_divElimPair_le C_ext
  obtain ⟨hNumBit, hDenBit⟩ := bitComplexity_divElimPair_le (adjoinRootBitComplexity hA) C_ext
  have hbit1 : adjoinRootBitComplexity hA 1 = 3 := by
    have h1 : (1 : AdjoinRoot A) = AdjoinRoot.of A 1 := (map_one (AdjoinRoot.of A)).symm
    rw [h1, adjoinRootBitComplexity_of hA (by omega), ratBitComplexity_one]
  rw [hbit1] at hNumBit hDenBit
  let eNum := expandAdjoinRootCircuit hA hpos cNum
  let eDen := expandAdjoinRootCircuit hA hpos cDen
  obtain ⟨heNumEq, heNumSz, heNumBit⟩ := expandAdjoinRootCircuit_spec hA hr hpos hB_A cNum
  obtain ⟨heDenEq, heDenSz, heDenBit⟩ := expandAdjoinRootCircuit_spec hA hr hpos hB_A cDen
  let numCoord : Circuit (arithSignature ℚ) (r + r) 1 :=
    mkSumCircuit fun k : Fin r =>
      mkMulCircuit (mkInputCircuit (Fin.castAdd r k)) (mkInputCircuit (Fin.natAdd r k))
  let denCoord : Circuit (arithSignature ℚ) r 1 :=
    mkSumCircuit fun k : Fin r =>
      mkMulCircuit (mkInputCircuit k) (mkInputCircuit k)
  let num : Circuit (arithSignature ℚ) n 1 := numCoord.comp (eNum.append eDen)
  let den : Circuit (arithSignature ℚ) n 1 := denCoord.comp eDen
  refine ⟨num, den, ?_, ?_, ?_⟩
  · rw [computesPoly_ofDivPair_iff]
    have hnumPoly : num.polynomial 0 =
        ∑ k : Fin r, eNum.polynomial k * eDen.polynomial k := by
      change (numCoord.comp (eNum.append eDen)).eval (arithInterpretationWith ℚ C) X 0 = _
      rw [Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial]
      dsimp only [numCoord]
      rw [polynomial_mkSumCircuit, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [polynomial_mkMulCircuit, map_mul, polynomial_mkInputCircuit, polynomial_mkInputCircuit,
        aeval_X, aeval_X, Circuit.eval_append, Fin.append_left, Fin.append_right]
      rfl
    have hdenPoly : den.polynomial 0 = ∑ k : Fin r, eDen.polynomial k ^ 2 := by
      change (denCoord.comp eDen).eval (arithInterpretationWith ℚ C) X 0 = _
      rw [Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial]
      dsimp only [denCoord]
      rw [polynomial_mkSumCircuit, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [polynomial_mkMulCircuit, map_mul, polynomial_mkInputCircuit, aeval_X, sq]
      rfl
    have hcoordEq : (fun k => eNum.polynomial k) = (fun k => eDen.polynomial k * g) := by
      apply eq_of_sum_root_pow_mul_map_eq hA hr
      rw [← heNumEq, hNum_eq, heDenEq, Finset.sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul]; ring
    have hDne : ∃ k : Fin r, eDen.polynomial k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hDen_ne
      rw [heDenEq]
      exact Finset.sum_eq_zero fun k _ => by
        change C (AdjoinRoot.root A ^ k.val) * MvPolynomial.map (AdjoinRoot.of A)
          (eDen.polynomial k) = 0
        rw [hall k, map_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · rw [hdenPoly]
      exact sum_sq_mvPoly_rat_ne_zero (fun k => eDen.polynomial k) hDne
    · rw [hnumPoly, hdenPoly, Finset.sum_mul]
      refine sum_congr rfl fun k _ => ?_
      have hk := congrFun hcoordEq k
      rw [hk]; ring
  · have hncSz : numCoord.size = 2 * r + 1 := by
      dsimp only [numCoord]
      rw [size_mkSumCircuit]
      simp [size_mkMulCircuit, sum_const, smul_eq_mul]; omega
    have hdcSz : denCoord.size = 2 * r + 1 := by
      dsimp only [denCoord]
      rw [size_mkSumCircuit]
      simp [size_mkMulCircuit, sum_const, smul_eq_mul]; omega
    rw [size_ofDivPair, Circuit.size_comp, Circuit.size_append, Circuit.size_comp, hncSz, hdcSz]
    have h1 : eNum.size ≤ 1 + r * (4 * r ^ 2 + 1) * (4 * C_ext.size + 1) :=
      heNumSz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hNumSz) 1)
    have h2 : eDen.size ≤ 1 + r * (4 * r ^ 2 + 1) * (4 * C_ext.size + 1) :=
      heDenSz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDenSz) 1)
    omega
  · have h0 : ratBitComplexity 0 = 3 := ratBitComplexity_zero
    have hncBit : arithCircuitBitComplexity ratBitComplexity numCoord = 2 * r + 4 := by
      dsimp only [numCoord]
      rw [bit_mkSumCircuit, h0]
      simp [bit_mkMulCircuit, bit_mkInputCircuit, sum_const, smul_eq_mul]; omega
    have hdcBit : arithCircuitBitComplexity ratBitComplexity denCoord = 2 * r + 4 := by
      dsimp only [denCoord]
      rw [bit_mkSumCircuit, h0]
      simp [bit_mkMulCircuit, bit_mkInputCircuit, sum_const, smul_eq_mul]; omega
    rw [arithDivCircuitBitComplexity_ofDivPair, arithCircuitBitComplexity_comp,
      arithCircuitBitComplexity_append, arithCircuitBitComplexity_comp, hncBit, hdcBit]
    have h1 : arithCircuitBitComplexity ratBitComplexity eNum ≤
        4 + r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) *
          (7 * arithDivCircuitBitComplexity (adjoinRootBitComplexity hA) C_ext + 4) :=
      heNumBit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hNumBit) 4)
    have h2 : arithCircuitBitComplexity ratBitComplexity eDen ≤
        4 + r * (4 + r ^ 2 * (2 * r * (3 * B_A + 1) + 7)) *
          (7 * arithDivCircuitBitComplexity (adjoinRootBitComplexity hA) C_ext + 4) :=
      heDenBit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDenBit) 4)
    omega

end Papers.arxiv_2403_01965

end
