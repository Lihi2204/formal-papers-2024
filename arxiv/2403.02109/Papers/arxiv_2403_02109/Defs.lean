module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Tułowiecki, Łukasz Czerwiński, Konrad
   Deka, Jan Gwinner, Witold Jarnicki, Adam Szady, "Diagonal operator decomposition on
   restricted topologies via enumeration of quantum state subsets", arXiv:2403.02109v1,
   https://arxiv.org/abs/2403.02109v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Diagonal Operator Decomposition on Restricted Topologies

This module defines the fundamental objects from arXiv:2403.02109 ("Diagonal operator
decomposition on restricted topologies via enumeration of quantum state subsets" by Jan
Tułowiecki, Łukasz Czerwiński, Konrad Deka, Jan Gwinner, Witold Jarnicki, and Adam Szady):

- Phase gates `P(θ) = diag(1, exp(iθ))` and `CX` gates embedded into `Cslib.Quantum.Circuit`;
- `{Phase, CX}` circuits, parameterized generic circuits, and `CX`-only circuits;
- Wire signatures `v_k(t) ∈ 𝔽₂ⁿ` (Definition 1, `main.tex:136-146`), their matrix representation
  over `ZMod 2`, and their linear independence / basis property
  (Lemma `lem:vkt-linear-independence`, `main.tex:230-240`);
- Hardware coupling topologies (`⊤`, `linearGraph`, `circularGraph`) as `SimpleGraph (Fin n)`;
- The three problem variants SPA, WPA, and NPA (`main.tex:244-303`) and the basic inequalities
  `SPA(n) ≤ WPA(n) ≤ NPA(n)` (Corollary `cor:variants-inequalities`, `main.tex:298-303`).
-/

public section

namespace Papers.arxiv_2403_02109

open Cslib.Quantum Matrix

/-! ### Bit Vectors and `𝔽₂ⁿ` -/

/-- The `k`-th standard basis vector `e_k ∈ 𝔽₂ⁿ`. -/
def stdBasis (n : ℕ) (k : Fin n) : Fin n → ZMod 2 :=
  Pi.single k (1 : ZMod 2)

@[simp]
theorem stdBasis_apply (n : ℕ) (k i : Fin n) :
    stdBasis n k i = if i = k then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

theorem stdBasis_ne_zero {n : ℕ} (k : Fin n) : stdBasis n k ≠ 0 := by
  intro h
  have hk := congrFun h k
  simp [stdBasis] at hk

theorem stdBasis_injective (n : ℕ) : Function.Injective (stdBasis n) := by
  intro i j h
  by_contra hne
  have hi := congrFun h i
  simp [stdBasis, hne] at hi

theorem dotProduct_stdBasis {n : ℕ} (v : Fin n → ZMod 2) (k : Fin n) :
    v ⬝ᵥ stdBasis n k = v k := by
  simp [dotProduct, stdBasis, Pi.single_apply]

theorem stdBasis_dotProduct {n : ℕ} (k : Fin n) (v : Fin n → ZMod 2) :
    stdBasis n k ⬝ᵥ v = v k := by
  simp [dotProduct, stdBasis, Pi.single_apply]

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Equivalence between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl

@[simp]
theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by rfl

@[simp]
theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by rfl

@[simp]
theorem boolEquivZMod2_symm_zero : boolEquivZMod2.symm 0 = false := by rfl

@[simp]
theorem boolEquivZMod2_symm_one : boolEquivZMod2.symm 1 = true := by rfl

theorem boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (a ^^ b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Coordinatewise equivalence between computational basis bitstrings `Fin n → Bool`
and vectors in `𝔽₂ⁿ = Fin n → ZMod 2`. -/
def bitVecEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ => boolEquivZMod2

@[simp]
theorem bitVecEquiv_apply {n : ℕ} (b : Fin n → Bool) (k : Fin n) :
    bitVecEquiv n b k = boolEquivZMod2 (b k) := by rfl

@[simp]
theorem bitVecEquiv_symm_apply {n : ℕ} (v : Fin n → ZMod 2) (k : Fin n) :
    (bitVecEquiv n).symm v k = boolEquivZMod2.symm (v k) := by rfl

/-! ### Phase and `CX` Gates in `Cslib.Quantum` -/

/-- The single-qubit phase gate `P(θ) = diag(1, exp(iθ))` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x : Fin 1 → Bool => if x 0 then Complex.exp (Complex.I * θ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases h : y = x
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      cases y 0 with
      | false => simp
      | true =>
        simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj]
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
        simp
    · simp [Matrix.diagonal_apply_ne, h]⟩

theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  by_cases h : y = x
  · subst h
    simp [phaseGate]
  · simp [phaseGate, h]

/-- Embedding of a single wire `k : Fin n` as `Fin 1 ↪ Fin n`. -/
def wireEmb1 {n : ℕ} (k : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => k, fun a b _ => Subsingleton.elim a b⟩

@[simp]
theorem wireEmb1_apply {n : ℕ} (k : Fin n) (i : Fin 1) : wireEmb1 k i = k := by rfl

/-- A phase gate `P(θ)` placed on wire `k` of an `n`-qubit circuit. -/
noncomputable def placedPhase {n : ℕ} (k : Fin n) (θ : ℝ) : PlacedGate n :=
  ⟨1, phaseGate θ, wireEmb1 k⟩

theorem placedPhase_eval_ket {n : ℕ} (k : Fin n) (θ : ℝ) (x : Fin n → Bool) :
    (placedPhase k θ).eval (ket x) =
      (if x k then Complex.exp (Complex.I * θ) else 1) • ket x := by
  ext y
  dsimp only [placedPhase]
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have heq : ((∀ j : Fin n, (¬∃ _ : Fin 1, k = j) → y j = x j) ∧
      y ∘ wireEmb1 k = x ∘ wireEmb1 k) ↔ y = x := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hkj : k = j
      · subst hkj
        exact congrFun hon 0
      · exact hoff j fun ⟨_, h⟩ => hkj h
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, phaseGate_apply,
    ← ite_and, Function.comp_apply, mul_ite, mul_one, mul_zero, heq, wireEmb1_apply]

/-- A single `CX(ctrl, targ)` gate on `n` wires with distinct control and target wires. -/
@[ext]
structure CXGate (n : ℕ) where
  /-- Control wire index. -/
  ctrl : Fin n
  /-- Target wire index. -/
  targ : Fin n
  /-- Control and target wires are distinct. -/
  ne : ctrl ≠ targ
  deriving DecidableEq

/-- Embedding of the two wires `(g.ctrl, g.targ)` as `Fin 2 ↪ Fin n`. -/
def CXGate.wiresEmb {n : ℕ} (g : CXGate n) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then g.ctrl else g.targ, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab g.ne
    · exact absurd hab.symm g.ne
    · rfl⟩

@[simp]
theorem CXGate.wiresEmb_zero {n : ℕ} (g : CXGate n) : g.wiresEmb 0 = g.ctrl := by rfl

@[simp]
theorem CXGate.wiresEmb_one {n : ℕ} (g : CXGate n) : g.wiresEmb 1 = g.targ := by rfl

/-- A `CX` gate placed on wires `(g.ctrl, g.targ)` as a `Cslib.Quantum.PlacedGate n`. -/
noncomputable def placedCX {n : ℕ} (g : CXGate n) : PlacedGate n :=
  ⟨2, Gate.cnot, g.wiresEmb⟩

theorem placedCX_eval_ket {n : ℕ} (g : CXGate n) (x : Fin n → Bool) :
    (placedCX g).eval (ket x) = ket (Function.update x g.targ (x g.targ ^^ x g.ctrl)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  simp only [placedCX, Gate.cnot_apply]
  have heq : y = Function.update x g.targ (x g.targ ^^ x g.ctrl) ↔
      (∀ j : Fin n, (¬∃ i : Fin 2, g.wiresEmb i = j) → y j = x j) ∧
        y ∘ g.wiresEmb = Function.update (x ∘ g.wiresEmb) 1
          ((x ∘ g.wiresEmb) 1 ^^ (x ∘ g.wiresEmb) 0) := by
    constructor
    · intro hy
      subst hy
      refine ⟨?_, ?_⟩
      · intro j hj
        have hjt : j ≠ g.targ := fun h => hj ⟨1, by simp [h]⟩
        simp [Function.update_of_ne hjt]
      · funext i
        fin_cases i
        · simp [Function.update_of_ne g.ne]
        · simp
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjt : j = g.targ
      · subst hjt
        have h1 := congrFun hon 1
        simpa using h1
      · rw [Function.update_of_ne hjt]
        by_cases hjc : j = g.ctrl
        · subst hjc
          have h0 := congrFun hon 0
          simpa using h0
        · refine hoff j ?_
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hjc hi.symm
          · exact hjt hi.symm
  change (if ∀ j : Fin n, (¬∃ i : Fin 2, g.wiresEmb i = j) → y j = x j then
      if y ∘ g.wiresEmb = Function.update (x ∘ g.wiresEmb) 1
          ((x ∘ g.wiresEmb) 1 ^^ (x ∘ g.wiresEmb) 0) then 1 else 0
    else 0) = if y = Function.update x g.targ (x g.targ ^^ x g.ctrl) then 1 else 0
  rw [← ite_and]
  simp only [← heq]

/-! ### `CX`-Only Circuits, `{Phase, CX}` Circuits, and Generic Circuits -/

/-- A `CX`-only circuit on `n` wires: a finite sequence of `CX` gates applied left-to-right. -/
abbrev CXCircuit (n : ℕ) := List (CXGate n)

/-- Embed a `CX`-only circuit as a `Cslib.Quantum.Circuit n`. -/
noncomputable def cxCircuitToQuantum {n : ℕ} (Q : CXCircuit n) : Circuit n :=
  Q.map placedCX

/-- A gate from the `{CX, P(θ)}` gateset on `n` qubits. -/
inductive PhaseCXGate (n : ℕ) where
  /-- A controlled-NOT gate `CX(c, t)`. -/
  | cx (g : CXGate n)
  /-- A parameterized phase gate `P(θ)` on wire `wire`. -/
  | phase (wire : Fin n) (angle : ℝ)

/-- A circuit consisting solely of `CX` and phase gates on `n` qubits. -/
abbrev PhaseCXCircuit (n : ℕ) := List (PhaseCXGate n)

/-- Realize a `{Phase, CX}` gate as a `Cslib.Quantum.PlacedGate n`. -/
noncomputable def PhaseCXGate.toPlacedGate {n : ℕ} : PhaseCXGate n → PlacedGate n
  | .cx g => placedCX g
  | .phase k θ => placedPhase k θ

@[simp]
theorem PhaseCXGate.toPlacedGate_cx {n : ℕ} (g : CXGate n) :
    (PhaseCXGate.cx g).toPlacedGate = placedCX g := by rfl

@[simp]
theorem PhaseCXGate.toPlacedGate_phase {n : ℕ} (k : Fin n) (θ : ℝ) :
    (PhaseCXGate.phase k θ).toPlacedGate = placedPhase k θ := by rfl

/-- Realize a `{Phase, CX}` circuit as a `Cslib.Quantum.Circuit n`. -/
noncomputable def phaseCXToQuantum {n : ℕ} (Q : PhaseCXCircuit n) : Circuit n :=
  Q.map PhaseCXGate.toPlacedGate

/-- The number of `CX` gates in a `{Phase, CX}` circuit. -/
def phaseCXCount {n : ℕ} : PhaseCXCircuit n → ℕ
  | [] => 0
  | .cx _ :: rest => phaseCXCount rest + 1
  | .phase _ _ :: rest => phaseCXCount rest

/-- The number of phase gates in a `{Phase, CX}` circuit. -/
def phaseGateCount {n : ℕ} : PhaseCXCircuit n → ℕ
  | [] => 0
  | .cx _ :: rest => phaseGateCount rest
  | .phase _ _ :: rest => phaseGateCount rest + 1

/-- Extract the underlying sequence of `CX` gates from a `{Phase, CX}` circuit. -/
def phaseCXToCX {n : ℕ} : PhaseCXCircuit n → CXCircuit n
  | [] => []
  | .cx g :: rest => g :: phaseCXToCX rest
  | .phase _ _ :: rest => phaseCXToCX rest

@[simp]
theorem phaseCXToCX_nil {n : ℕ} : phaseCXToCX ([] : PhaseCXCircuit n) = [] := by rfl

@[simp]
theorem phaseCXToCX_cons_cx {n : ℕ} (g : CXGate n) (Q : PhaseCXCircuit n) :
    phaseCXToCX (.cx g :: Q) = g :: phaseCXToCX Q := by rfl

@[simp]
theorem phaseCXToCX_cons_phase {n : ℕ} (k : Fin n) (θ : ℝ) (Q : PhaseCXCircuit n) :
    phaseCXToCX (.phase k θ :: Q) = phaseCXToCX Q := by rfl

@[simp]
theorem phaseCXCount_nil {n : ℕ} : phaseCXCount ([] : PhaseCXCircuit n) = 0 := by rfl

@[simp]
theorem phaseCXCount_cons_cx {n : ℕ} (g : CXGate n) (Q : PhaseCXCircuit n) :
    phaseCXCount (.cx g :: Q) = phaseCXCount Q + 1 := by rfl

@[simp]
theorem phaseCXCount_cons_phase {n : ℕ} (k : Fin n) (θ : ℝ) (Q : PhaseCXCircuit n) :
    phaseCXCount (.phase k θ :: Q) = phaseCXCount Q := by rfl

@[simp]
theorem phaseGateCount_nil {n : ℕ} : phaseGateCount ([] : PhaseCXCircuit n) = 0 := by rfl

@[simp]
theorem phaseGateCount_cons_cx {n : ℕ} (g : CXGate n) (Q : PhaseCXCircuit n) :
    phaseGateCount (.cx g :: Q) = phaseGateCount Q := by rfl

@[simp]
theorem phaseGateCount_cons_phase {n : ℕ} (k : Fin n) (θ : ℝ) (Q : PhaseCXCircuit n) :
    phaseGateCount (.phase k θ :: Q) = phaseGateCount Q + 1 := by rfl

@[simp]
theorem phaseCXToCX_length {n : ℕ} (Q : PhaseCXCircuit n) :
    (phaseCXToCX Q).length = phaseCXCount Q := by
  induction Q with
  | nil => rfl
  | cons g rest ih =>
    cases g <;> simp [ih]

@[simp]
theorem phaseCXToQuantum_nil {n : ℕ} :
    phaseCXToQuantum ([] : PhaseCXCircuit n) = [] := by rfl

@[simp]
theorem phaseCXToQuantum_cons {n : ℕ} (g : PhaseCXGate n) (Q : PhaseCXCircuit n) :
    phaseCXToQuantum (g :: Q) = g.toPlacedGate :: phaseCXToQuantum Q := by rfl

@[simp]
theorem phaseCXToQuantum_append {n : ℕ} (Q₁ Q₂ : PhaseCXCircuit n) :
    phaseCXToQuantum (Q₁ ++ Q₂) = phaseCXToQuantum Q₁ ++ phaseCXToQuantum Q₂ :=
  List.map_append

@[simp]
theorem phaseCXCount_append {n : ℕ} (Q₁ Q₂ : PhaseCXCircuit n) :
    phaseCXCount (Q₁ ++ Q₂) = phaseCXCount Q₁ + phaseCXCount Q₂ := by
  induction Q₁ with
  | nil => simp
  | cons g rest ih =>
    cases g with
    | cx _ => simp [ih]; omega
    | phase _ _ => simp [ih]

@[simp]
theorem phaseGateCount_append {n : ℕ} (Q₁ Q₂ : PhaseCXCircuit n) :
    phaseGateCount (Q₁ ++ Q₂) = phaseGateCount Q₁ + phaseGateCount Q₂ := by
  induction Q₁ with
  | nil => simp
  | cons g rest ih =>
    cases g with
    | cx _ => simp [ih]
    | phase _ _ => simp [ih]; omega

/-- A gate slot in a parameterized generic circuit (fixed gate placement, free phase angles). -/
inductive GenericGate (n : ℕ) where
  /-- A fixed `CX` gate. -/
  | cx (g : CXGate n)
  /-- A parameterized phase gate slot on `wire`. -/
  | phase (wire : Fin n)
  deriving DecidableEq

/-- A generic circuit skeleton on `n` qubits with fixed `CX` and phase gate placements. -/
abbrev GenericCircuit (n : ℕ) := List (GenericGate n)

/-- Number of `CX` gates in a generic circuit skeleton. -/
def genericCXCount {n : ℕ} : GenericCircuit n → ℕ
  | [] => 0
  | .cx _ :: rest => genericCXCount rest + 1
  | .phase _ :: rest => genericCXCount rest

/-- Number of parameterized phase gates in a generic circuit skeleton. -/
@[expose]
def genericPhaseCount {n : ℕ} : GenericCircuit n → ℕ
  | [] => 0
  | .cx _ :: rest => genericPhaseCount rest
  | .phase _ :: rest => genericPhaseCount rest + 1

/-- Extract the underlying `CX`-only circuit of a generic circuit skeleton. -/
def genericToCX {n : ℕ} : GenericCircuit n → CXCircuit n
  | [] => []
  | .cx g :: rest => g :: genericToCX rest
  | .phase _ :: rest => genericToCX rest

@[simp]
theorem genericCXCount_nil {n : ℕ} : genericCXCount ([] : GenericCircuit n) = 0 := by rfl

@[simp]
theorem genericCXCount_cons_cx {n : ℕ} (g : CXGate n) (Q : GenericCircuit n) :
    genericCXCount (.cx g :: Q) = genericCXCount Q + 1 := by rfl

@[simp]
theorem genericCXCount_cons_phase {n : ℕ} (k : Fin n) (Q : GenericCircuit n) :
    genericCXCount (.phase k :: Q) = genericCXCount Q := by rfl

@[simp]
theorem genericPhaseCount_nil {n : ℕ} : genericPhaseCount ([] : GenericCircuit n) = 0 := by rfl

@[simp]
theorem genericPhaseCount_cons_cx {n : ℕ} (g : CXGate n) (Q : GenericCircuit n) :
    genericPhaseCount (.cx g :: Q) = genericPhaseCount Q := by rfl

@[simp]
theorem genericPhaseCount_cons_phase {n : ℕ} (k : Fin n) (Q : GenericCircuit n) :
    genericPhaseCount (.phase k :: Q) = genericPhaseCount Q + 1 := by rfl

@[simp]
theorem genericToCX_nil {n : ℕ} : genericToCX ([] : GenericCircuit n) = [] := by rfl

@[simp]
theorem genericToCX_cons_cx {n : ℕ} (g : CXGate n) (Q : GenericCircuit n) :
    genericToCX (.cx g :: Q) = g :: genericToCX Q := by rfl

@[simp]
theorem genericToCX_cons_phase {n : ℕ} (k : Fin n) (Q : GenericCircuit n) :
    genericToCX (.phase k :: Q) = genericToCX Q := by rfl

@[simp]
theorem genericToCX_length {n : ℕ} (Q : GenericCircuit n) :
    (genericToCX Q).length = genericCXCount Q := by
  induction Q with
  | nil => rfl
  | cons g rest ih =>
    cases g <;> simp [ih]

/-- Instantiate a generic circuit skeleton `Q` with phase angles
`θ : Fin (genericPhaseCount Q) → ℝ`. -/
def instantiateGeneric {n : ℕ} :
    (Q : GenericCircuit n) → (Fin (genericPhaseCount Q) → ℝ) → PhaseCXCircuit n
  | [], _ => []
  | .cx g :: rest, θ => .cx g :: instantiateGeneric rest θ
  | .phase k :: rest, θ =>
    .phase k (θ ⟨0, Nat.succ_pos _⟩) ::
      instantiateGeneric rest (fun i => θ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

@[simp]
theorem instantiateGeneric_nil {n : ℕ} (θ : Fin (genericPhaseCount ([] : GenericCircuit n)) → ℝ) :
    instantiateGeneric ([] : GenericCircuit n) θ = [] := by rfl

@[simp]
theorem instantiateGeneric_cons_cx {n : ℕ} (g : CXGate n) (Q : GenericCircuit n)
    (θ : Fin (genericPhaseCount (.cx g :: Q)) → ℝ) :
    instantiateGeneric (.cx g :: Q) θ = .cx g :: instantiateGeneric Q θ := by rfl

@[simp]
theorem instantiateGeneric_cons_phase {n : ℕ} (k : Fin n) (Q : GenericCircuit n)
    (θ : Fin (genericPhaseCount (.phase k :: Q)) → ℝ) :
    instantiateGeneric (.phase k :: Q) θ =
      .phase k (θ ⟨0, Nat.succ_pos _⟩) ::
        instantiateGeneric Q (fun i => θ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by rfl

@[simp]
theorem instantiateGeneric_cxCount {n : ℕ} (Q : GenericCircuit n)
    (θ : Fin (genericPhaseCount Q) → ℝ) :
    phaseCXCount (instantiateGeneric Q θ) = genericCXCount Q := by
  induction Q with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | cx c =>
      simp only [instantiateGeneric, phaseCXCount_cons_cx, genericCXCount_cons_cx]
      exact congrArg (· + 1) (ih θ)
    | phase w =>
      simp only [instantiateGeneric, phaseCXCount_cons_phase, genericCXCount_cons_phase]
      exact ih _

@[simp]
theorem instantiateGeneric_phaseCount {n : ℕ} (Q : GenericCircuit n)
    (θ : Fin (genericPhaseCount Q) → ℝ) :
    phaseGateCount (instantiateGeneric Q θ) = genericPhaseCount Q := by
  induction Q with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | cx c =>
      simp only [instantiateGeneric, phaseGateCount_cons_cx, genericPhaseCount_cons_cx]
      exact ih θ
    | phase w =>
      simp only [instantiateGeneric, phaseGateCount_cons_phase, genericPhaseCount_cons_phase]
      exact congrArg (· + 1) (ih _)

@[simp]
theorem instantiateGeneric_toCX {n : ℕ} (Q : GenericCircuit n)
    (θ : Fin (genericPhaseCount Q) → ℝ) :
    phaseCXToCX (instantiateGeneric Q θ) = genericToCX Q := by
  induction Q with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | cx c =>
      simp only [instantiateGeneric, phaseCXToCX_cons_cx, genericToCX_cons_cx]
      exact congrArg (c :: ·) (ih θ)
    | phase w =>
      simp only [instantiateGeneric, phaseCXToCX_cons_phase, genericToCX_cons_phase]
      exact ih _

/-- A generic circuit `Q` is an (exact) *generic diagonal circuit* if every `n`-qubit diagonal
unitary `diag(exp(i α_b))` is realized by `Q(θ)` up to a global phase `exp(i φ)`
(Section 1.1, `main.tex:115-116`). -/
def IsGenericDiagonalCircuit {n : ℕ} (Q : GenericCircuit n) : Prop :=
  ∀ α : (Fin n → Bool) → ℝ, ∃ (θ : Fin (genericPhaseCount Q) → ℝ) (φ : ℝ),
    ((phaseCXToQuantum (instantiateGeneric Q θ)).matrix :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Complex.exp (Complex.I * φ) •
        Matrix.diagonal (fun b => Complex.exp (Complex.I * α b))

/-- A generic circuit `Q` implements arbitrary diagonal phases up to a fixed computational-basis
permutation `f` (corresponding to the SPA / WPA relaxation of diagonal operator decomposition). -/
def IsGenericDiagonalUpToPerm {n : ℕ} (Q : GenericCircuit n) : Prop :=
  ∃ f : Equiv.Perm (Fin n → Bool), ∀ α : (Fin n → Bool) → ℝ,
    ∃ (θ : Fin (genericPhaseCount Q) → ℝ) (φ : ℝ), ∀ b : Fin n → Bool,
      (phaseCXToQuantum (instantiateGeneric Q θ)).run b =
        Complex.exp (Complex.I * (φ + α b)) • ket (f b)

theorem IsGenericDiagonalCircuit.upToPerm {n : ℕ} {Q : GenericCircuit n}
    (hQ : IsGenericDiagonalCircuit Q) : IsGenericDiagonalUpToPerm Q := by
  refine ⟨Equiv.refl _, fun α => ?_⟩
  rcases hQ α with ⟨θ, φ, hM⟩
  refine ⟨θ, φ, fun b => ?_⟩
  ext y
  change (((phaseCXToQuantum (instantiateGeneric Q θ)).matrix : Matrix _ _ ℂ) *ᵥ
      (ket b).ofLp) y = _
  rw [hM]
  simp only [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul,
    PiLp.smul_apply, ket_apply, Equiv.refl_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hy
  · subst hy
    rw [← Complex.exp_add]
    congr 1
    ring
  · rfl

/-! ### Wire Signatures and Matrix Action over `𝔽₂` -/

/-- Action of a single `CX` gate on a state of `n` wire signatures in `𝔽₂ⁿ`. -/
def applyCXGate {n : ℕ} (g : CXGate n) (state : Fin n → Fin n → ZMod 2) :
    Fin n → Fin n → ZMod 2 :=
  Function.update state g.targ (state g.targ + state g.ctrl)

@[simp]
theorem applyCXGate_targ {n : ℕ} (g : CXGate n) (state : Fin n → Fin n → ZMod 2) :
    applyCXGate g state g.targ = state g.targ + state g.ctrl := by
  simp [applyCXGate]

@[simp]
theorem applyCXGate_of_ne {n : ℕ} (g : CXGate n) (state : Fin n → Fin n → ZMod 2)
    {k : Fin n} (hk : k ≠ g.targ) :
    applyCXGate g state k = state k := by
  simp [applyCXGate, hk]

theorem applyCXGate_involutive {n : ℕ} (g : CXGate n) (state : Fin n → Fin n → ZMod 2) :
    applyCXGate g (applyCXGate g state) = state := by
  funext k
  by_cases hk : k = g.targ
  · subst hk
    simp only [applyCXGate_targ, applyCXGate_of_ne g state g.ne]
    funext i
    simp [add_assoc, zmod2_add_self]
  · simp [applyCXGate_of_ne g _ hk]

/-- Final wire signature configuration after executing a `CX` circuit `Q`
from initial state `init`. -/
def applyCXCircuitFinal {n : ℕ} (init : Fin n → Fin n → ZMod 2) :
    CXCircuit n → (Fin n → Fin n → ZMod 2)
  | [] => init
  | g :: rest => applyCXCircuitFinal (applyCXGate g init) rest

@[simp]
theorem applyCXCircuitFinal_nil {n : ℕ} (init : Fin n → Fin n → ZMod 2) :
    applyCXCircuitFinal init [] = init := by rfl

@[simp]
theorem applyCXCircuitFinal_cons {n : ℕ} (init : Fin n → Fin n → ZMod 2)
    (g : CXGate n) (Q : CXCircuit n) :
    applyCXCircuitFinal init (g :: Q) = applyCXCircuitFinal (applyCXGate g init) Q := by rfl

@[simp]
theorem applyCXCircuitFinal_append {n : ℕ} (init : Fin n → Fin n → ZMod 2)
    (Q₁ Q₂ : CXCircuit n) :
    applyCXCircuitFinal init (Q₁ ++ Q₂) =
      applyCXCircuitFinal (applyCXCircuitFinal init Q₁) Q₂ := by
  induction Q₁ generalizing init with
  | nil => rfl
  | cons g rest ih => simp [ih]

/-- Wire signatures after the first `t` gates of `Q`, starting from initial signatures `init`. -/
def applyCXCircuit {n : ℕ} (Q : CXCircuit n) (init : Fin n → Fin n → ZMod 2) (t : ℕ) :
    Fin n → Fin n → ZMod 2 :=
  applyCXCircuitFinal init (Q.take t)

@[simp]
theorem applyCXCircuit_zero {n : ℕ} (Q : CXCircuit n) (init : Fin n → Fin n → ZMod 2) :
    applyCXCircuit Q init 0 = init := by
  simp [applyCXCircuit]

theorem applyCXCircuit_of_ge {n : ℕ} (Q : CXCircuit n) (init : Fin n → Fin n → ZMod 2)
    {t : ℕ} (ht : Q.length ≤ t) :
    applyCXCircuit Q init t = applyCXCircuitFinal init Q := by
  simp [applyCXCircuit, List.take_of_length_le ht]

@[simp]
theorem applyCXCircuit_length {n : ℕ} (Q : CXCircuit n) (init : Fin n → Fin n → ZMod 2) :
    applyCXCircuit Q init Q.length = applyCXCircuitFinal init Q :=
  applyCXCircuit_of_ge Q init le_rfl

theorem applyCXCircuit_succ {n : ℕ} (Q : CXCircuit n) (init : Fin n → Fin n → ZMod 2) (t : ℕ) :
    applyCXCircuit Q init (t + 1) =
      if h : t < Q.length then
        applyCXGate Q[t] (applyCXCircuit Q init t)
      else
        applyCXCircuit Q init t := by
  by_cases h : t < Q.length
  · simp only [h, ↓reduceDIte]
    rw [applyCXCircuit, List.take_succ_eq_append_getElem h, applyCXCircuitFinal_append]
    rfl
  · simp only [h, ↓reduceDIte]
    have hle : Q.length ≤ t := Nat.le_of_not_lt h
    rw [applyCXCircuit_of_ge Q init (Nat.le_succ_of_le hle), applyCXCircuit_of_ge Q init hle]

theorem applyCXCircuit_append_left {n : ℕ} (Q₁ Q₂ : CXCircuit n)
    (init : Fin n → Fin n → ZMod 2) {t : ℕ} (ht : t ≤ Q₁.length) :
    applyCXCircuit (Q₁ ++ Q₂) init t = applyCXCircuit Q₁ init t := by
  simp [applyCXCircuit, List.take_append_of_le_length ht]

theorem applyCXCircuit_append_right {n : ℕ} (Q₁ Q₂ : CXCircuit n)
    (init : Fin n → Fin n → ZMod 2) (t : ℕ) :
    applyCXCircuit (Q₁ ++ Q₂) init (Q₁.length + t) =
      applyCXCircuit Q₂ (applyCXCircuitFinal init Q₁) t := by
  simp [applyCXCircuit, List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]

/-- **Definition 1 (Wire signature, `main.tex:136-146`)**: the signature `v_k(t) ∈ 𝔽₂ⁿ` of wire `k`
at time `t` in a `CX`-only circuit `Q`, starting from the standard basis `v_k(0) = e_k`. -/
def wireSignature {n : ℕ} (Q : CXCircuit n) (t : ℕ) (k : Fin n) : Fin n → ZMod 2 :=
  applyCXCircuit Q (stdBasis n) t k

theorem wireSignature_eq_applyCXCircuit {n : ℕ} (Q : CXCircuit n) (t : ℕ) :
    wireSignature Q t = applyCXCircuit Q (stdBasis n) t := by
  rfl

theorem wireSignature_length {n : ℕ} (Q : CXCircuit n) :
    wireSignature Q Q.length = applyCXCircuitFinal (stdBasis n) Q := by
  simp [wireSignature_eq_applyCXCircuit]

theorem wireSignature_append_left {n : ℕ} (Q₁ Q₂ : CXCircuit n) {t : ℕ} (ht : t ≤ Q₁.length) :
    wireSignature (Q₁ ++ Q₂) t = wireSignature Q₁ t := by
  simp [wireSignature_eq_applyCXCircuit, applyCXCircuit_append_left Q₁ Q₂ (stdBasis n) ht]

theorem wireSignature_append_right {n : ℕ} (Q₁ Q₂ : CXCircuit n) (t : ℕ) :
    wireSignature (Q₁ ++ Q₂) (Q₁.length + t) =
      applyCXCircuit Q₂ (wireSignature Q₁ Q₁.length) t := by
  simp [wireSignature_eq_applyCXCircuit, applyCXCircuit_append_right]

theorem wireSignature_append_singleton {n : ℕ} (Q : CXCircuit n) (g : CXGate n) :
    wireSignature (Q ++ [g]) (Q.length + 1) = applyCXGate g (wireSignature Q Q.length) := by
  rw [wireSignature_append_right]
  rfl

theorem applyCXCircuit_cons_succ {n : ℕ} (g : CXGate n) (Q : CXCircuit n)
    (init : Fin n → Fin n → ZMod 2) (t : ℕ) :
    applyCXCircuit (g :: Q) init (t + 1) = applyCXCircuit Q (applyCXGate g init) t := by
  simp [applyCXCircuit]

@[simp]
theorem wireSignature_zero {n : ℕ} (Q : CXCircuit n) (k : Fin n) :
    wireSignature Q 0 k = stdBasis n k := by
  simp [wireSignature]

theorem wireSignature_zero_fun {n : ℕ} (Q : CXCircuit n) :
    wireSignature Q 0 = stdBasis n := by
  funext k; simp

theorem wireSignature_succ {n : ℕ} (Q : CXCircuit n) (t : ℕ) (k : Fin n) :
    wireSignature Q (t + 1) k =
      if h : t < Q.length then
        if k = Q[t].targ then wireSignature Q t k + wireSignature Q t Q[t].ctrl
        else wireSignature Q t k
      else wireSignature Q t k := by
  simp only [wireSignature, applyCXCircuit_succ]
  split_ifs with h hk
  · subst hk; simp
  · simp [hk]
  · rfl

/-- Wire signatures in a `{Phase, CX}` circuit (phase gates leave wire signatures unchanged). -/
def phaseCXWireSignature {n : ℕ} (Q : PhaseCXCircuit n) (t : ℕ) (k : Fin n) : Fin n → ZMod 2 :=
  wireSignature (phaseCXToCX (Q.take t)) (phaseCXCount (Q.take t)) k

/-- Wire signatures in a generic parameterized circuit skeleton. -/
def genericWireSignature {n : ℕ} (Q : GenericCircuit n) (t : ℕ) (k : Fin n) : Fin n → ZMod 2 :=
  wireSignature (genericToCX (Q.take t)) (genericCXCount (Q.take t)) k

@[simp]
theorem phaseCXWireSignature_zero {n : ℕ} (Q : PhaseCXCircuit n) (k : Fin n) :
    phaseCXWireSignature Q 0 k = stdBasis n k := by
  simp [phaseCXWireSignature]

theorem phaseCXWireSignature_instantiate {n : ℕ} (Q : GenericCircuit n)
    (θ : Fin (genericPhaseCount Q) → ℝ) (t : ℕ) (k : Fin n) :
    phaseCXWireSignature (instantiateGeneric Q θ) t k = genericWireSignature Q t k := by
  have htake : ∀ (L : GenericCircuit n) (φ : Fin (genericPhaseCount L) → ℝ) (m : ℕ),
      phaseCXToCX ((instantiateGeneric L φ).take m) = genericToCX (L.take m) := by
    intro L
    induction L with
    | nil => intro _ m; simp [instantiateGeneric]
    | cons g rest ih =>
      intro φ m
      cases m with
      | zero => simp
      | succ m =>
        cases g with
        | cx c =>
          simp only [instantiateGeneric, List.take_succ_cons, phaseCXToCX_cons_cx,
            genericToCX_cons_cx]
          exact congrArg (c :: ·) (ih φ m)
        | phase w =>
          simp only [instantiateGeneric, List.take_succ_cons, phaseCXToCX_cons_phase,
            genericToCX_cons_phase]
          exact ih _ m
  have hlen : phaseCXCount ((instantiateGeneric Q θ).take t) = genericCXCount (Q.take t) := by
    rw [← phaseCXToCX_length, ← genericToCX_length, htake]
  simp only [phaseCXWireSignature, genericWireSignature, htake, hlen]

/-- The set of all wire signatures `{v_k(t) : 0 ≤ k < n, 0 ≤ t ≤ len(Q)}` achieved in `Q`. -/
def achievedSignatures {n : ℕ} (Q : CXCircuit n) : Finset (Fin n → ZMod 2) :=
  (Finset.range (Q.length + 1) ×ˢ (Finset.univ : Finset (Fin n))).image
    fun p => wireSignature Q p.1 p.2

theorem mem_achievedSignatures_iff {n : ℕ} {Q : CXCircuit n} {v : Fin n → ZMod 2} :
    v ∈ achievedSignatures Q ↔ ∃ t ≤ Q.length, ∃ k : Fin n, wireSignature Q t k = v := by
  simp only [achievedSignatures, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, Prod.exists, Nat.lt_succ_iff]
  constructor
  · rintro ⟨t, k, ht, h⟩; exact ⟨t, ht, k, h⟩
  · rintro ⟨t, ht, k, h⟩; exact ⟨t, k, ht, h⟩

/-- The set of wire signatures achieved in a `{Phase, CX}` circuit. -/
def phaseCXAchievedSignatures {n : ℕ} (Q : PhaseCXCircuit n) : Finset (Fin n → ZMod 2) :=
  (Finset.range (Q.length + 1) ×ˢ (Finset.univ : Finset (Fin n))).image
    fun p => phaseCXWireSignature Q p.1 p.2

theorem phaseCXAchievedSignatures_eq_toCX {n : ℕ} (Q : PhaseCXCircuit n) :
    phaseCXAchievedSignatures Q = achievedSignatures (phaseCXToCX Q) := by
  ext v
  simp only [phaseCXAchievedSignatures, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, Prod.exists, Nat.lt_succ_iff, mem_achievedSignatures_iff]
  constructor
  · rintro ⟨t, k, ht, rfl⟩
    have hpref : phaseCXToCX (Q.take t) = (phaseCXToCX Q).take (phaseCXCount (Q.take t)) := by
      clear ht k
      induction Q generalizing t with
      | nil => simp
      | cons g rest ih =>
        cases t with
        | zero => simp
        | succ t =>
          cases g with
          | cx c => simp [ih t]
          | phase _ _ => simp [ih t]
    have hle : phaseCXCount (Q.take t) ≤ (phaseCXToCX Q).length := by
      rw [← phaseCXToCX_length, hpref, List.length_take]
      exact Nat.min_le_right _ _
    refine ⟨phaseCXCount (Q.take t), hle, k, ?_⟩
    simp only [phaseCXWireSignature, wireSignature, applyCXCircuit]
    have hlen : (phaseCXToCX (Q.take t)).length ≤ phaseCXCount (Q.take t) := by
      rw [phaseCXToCX_length]
    rw [List.take_of_length_le hlen, hpref]
  · rintro ⟨s, hs, k, rfl⟩
    have hex : ∀ (L : PhaseCXCircuit n) (m : ℕ), m ≤ phaseCXCount L →
        ∃ t ≤ L.length, phaseCXToCX (L.take t) = (phaseCXToCX L).take m := by
      intro L
      induction L with
      | nil =>
        intro m hm
        exact ⟨0, le_rfl, by simp⟩
      | cons g rest ih =>
        intro m hm
        cases g with
        | cx c =>
          cases m with
          | zero => exact ⟨0, Nat.zero_le _, by simp⟩
          | succ m =>
            simp only [phaseCXCount_cons_cx] at hm
            rcases ih m (Nat.le_of_succ_le_succ hm) with ⟨t, ht, heq⟩
            exact ⟨t + 1, Nat.succ_le_succ ht, by simp [heq]⟩
        | phase _ _ =>
          simp only [phaseCXCount_cons_phase] at hm
          rcases ih m hm with ⟨t, ht, heq⟩
          exact ⟨t + 1, Nat.succ_le_succ ht, by simp [heq]⟩
    rw [phaseCXToCX_length] at hs
    rcases hex Q s hs with ⟨t, ht, hpref⟩
    refine ⟨t, k, ht, ?_⟩
    have hcnt : phaseCXCount (Q.take t) = s := by
      rw [← phaseCXToCX_length, hpref, List.length_take, phaseCXToCX_length, Nat.min_eq_left hs]
    simp only [phaseCXWireSignature, wireSignature, applyCXCircuit, hpref, hcnt,
      List.take_take, Nat.min_self]

/-! ### Elementary `𝔽₂`-Matrix Representation of `CX` Circuits -/

/-- The elementary transvection matrix `E_{targ, ctrl} = I + e_{targ, ctrl}` over `𝔽₂`. -/
def cxElemMatrix {n : ℕ} (g : CXGate n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (if i = g.targ ∧ j = g.ctrl then 1 else 0)

theorem cxElemMatrix_mul_apply {n : ℕ} (g : CXGate n)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    (cxElemMatrix g * M) i j = applyCXGate g M i j := by
  simp only [Matrix.mul_apply, cxElemMatrix, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hi : i = g.targ
  · subst hi
    simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (congrFun (applyCXGate_targ g (fun r c => M r c)) j).symm
  · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
    exact (congrFun (applyCXGate_of_ne g (fun r c => M r c) hi) j).symm

theorem cxElemMatrix_mul_eq {n : ℕ} (g : CXGate n) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    cxElemMatrix g * M = Matrix.of (applyCXGate g M) := by
  ext i j
  exact cxElemMatrix_mul_apply g M i j

theorem cxElemMatrix_mul_self {n : ℕ} (g : CXGate n) :
    cxElemMatrix g * cxElemMatrix g = 1 := by
  ext i j
  have h1 : (cxElemMatrix g * (1 : Matrix (Fin n) (Fin n) (ZMod 2))) =
      Matrix.of (applyCXGate g (1 : Matrix (Fin n) (Fin n) (ZMod 2))) :=
    cxElemMatrix_mul_eq g 1
  rw [mul_one] at h1
  rw [cxElemMatrix_mul_apply, h1]
  exact congrFun (congrFun (applyCXGate_involutive g (1 : Matrix (Fin n) (Fin n) (ZMod 2))) i) j

/-- The invertible `n × n` matrix over `𝔽₂` representing a `CX` circuit `Q` acting on rows. -/
def cxCircuitMatrix {n : ℕ} : CXCircuit n → Matrix (Fin n) (Fin n) (ZMod 2)
  | [] => 1
  | g :: rest => cxCircuitMatrix rest * cxElemMatrix g

@[simp]
theorem cxCircuitMatrix_nil {n : ℕ} : cxCircuitMatrix ([] : CXCircuit n) = 1 := by rfl

@[simp]
theorem cxCircuitMatrix_cons {n : ℕ} (g : CXGate n) (Q : CXCircuit n) :
    cxCircuitMatrix (g :: Q) = cxCircuitMatrix Q * cxElemMatrix g := by rfl

@[simp]
theorem cxCircuitMatrix_append {n : ℕ} (Q₁ Q₂ : CXCircuit n) :
    cxCircuitMatrix (Q₁ ++ Q₂) = cxCircuitMatrix Q₂ * cxCircuitMatrix Q₁ := by
  induction Q₁ with
  | nil => simp
  | cons g rest ih => simp [ih, Matrix.mul_assoc]

theorem cxCircuitMatrix_mul_reverse {n : ℕ} (Q : CXCircuit n) :
    cxCircuitMatrix Q * cxCircuitMatrix Q.reverse = 1 := by
  induction Q with
  | nil => simp
  | cons g rest ih =>
    simp only [List.reverse_cons, cxCircuitMatrix_cons, cxCircuitMatrix_append,
      cxCircuitMatrix_nil, one_mul]
    calc cxCircuitMatrix rest * cxElemMatrix g *
            (cxElemMatrix g * cxCircuitMatrix rest.reverse)
        = cxCircuitMatrix rest * (cxElemMatrix g * cxElemMatrix g) *
            cxCircuitMatrix rest.reverse := by simp [Matrix.mul_assoc]
      _ = cxCircuitMatrix rest * cxCircuitMatrix rest.reverse := by
            rw [cxElemMatrix_mul_self, mul_one]
      _ = 1 := ih

theorem cxCircuitMatrix_reverse_mul {n : ℕ} (Q : CXCircuit n) :
    cxCircuitMatrix Q.reverse * cxCircuitMatrix Q = 1 := by
  simpa using cxCircuitMatrix_mul_reverse Q.reverse

theorem applyCXCircuitFinal_eq_mul {n : ℕ} (init : Fin n → Fin n → ZMod 2) (Q : CXCircuit n) :
    Matrix.of (applyCXCircuitFinal init Q) = cxCircuitMatrix Q * Matrix.of init := by
  induction Q generalizing init with
  | nil => simp
  | cons g rest ih =>
    simp only [applyCXCircuitFinal_cons, ih, cxCircuitMatrix_cons, Matrix.mul_assoc,
      cxElemMatrix_mul_eq]
    rfl

theorem applyCXCircuitFinal_reverse_cancel {n : ℕ} (init : Fin n → Fin n → ZMod 2)
    (Q : CXCircuit n) :
    applyCXCircuitFinal (applyCXCircuitFinal init Q) Q.reverse = init := by
  have h : Matrix.of (applyCXCircuitFinal (applyCXCircuitFinal init Q) Q.reverse) =
      Matrix.of init := by
    rw [← applyCXCircuitFinal_append, applyCXCircuitFinal_eq_mul, cxCircuitMatrix_append,
      cxCircuitMatrix_reverse_mul, one_mul]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod 2) => (M : Fin n → Fin n → ZMod 2)) h

theorem stdBasis_eq_one_matrix (n : ℕ) :
    Matrix.of (stdBasis n) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [stdBasis]
  · simp [stdBasis, h, Ne.symm h]

theorem wireSignature_eq_cxCircuitMatrix {n : ℕ} (Q : CXCircuit n) (t : ℕ) :
    Matrix.of (wireSignature Q t) = cxCircuitMatrix (Q.take t) := by
  change Matrix.of (applyCXCircuitFinal (stdBasis n) (Q.take t)) = cxCircuitMatrix (Q.take t)
  rw [applyCXCircuitFinal_eq_mul, stdBasis_eq_one_matrix, mul_one]

/-- **Lemma `lem:vkt-linear-independence` (`main.tex:230-240`)**:
For any `CX` circuit `Q` on `n` wires and any time `t`, the wire signatures
`v_0(t), …, v_{n-1}(t)` are linearly independent over `𝔽₂`. -/
theorem wireSignature_linearIndependent {n : ℕ} (Q : CXCircuit n) (t : ℕ) :
    LinearIndependent (ZMod 2) (wireSignature Q t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : c ᵥ* cxCircuitMatrix (Q.take t) = 0 := by
    ext j
    have hj := congrFun hc j
    have hmat : ∀ i, wireSignature Q t i j = cxCircuitMatrix (Q.take t) i j := fun i =>
      congrFun (congrFun (wireSignature_eq_cxCircuitMatrix Q t) i) j
    simpa [Matrix.vecMul, dotProduct, hmat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hc0 : c = 0 := by
    calc c = c ᵥ* (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp
      _ = c ᵥ* (cxCircuitMatrix (Q.take t) * cxCircuitMatrix (Q.take t).reverse) := by
            rw [cxCircuitMatrix_mul_reverse]
      _ = (c ᵥ* cxCircuitMatrix (Q.take t)) ᵥ* cxCircuitMatrix (Q.take t).reverse := by
            rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hmul, Matrix.zero_vecMul]
  intro i
  exact congrFun hc0 i

/-- **Lemma `lem:vkt-linear-independence` (spanning form, `main.tex:230-240`)**:
For any `CX` circuit `Q` and any time `t`, the wire signatures `v_0(t), …, v_{n-1}(t)`
span `𝔽₂ⁿ`. -/
theorem wireSignature_span {n : ℕ} (Q : CXCircuit n) (t : ℕ) :
    Submodule.span (ZMod 2) (Set.range (wireSignature Q t)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hmat : ∀ i j, wireSignature Q t i j = cxCircuitMatrix (Q.take t) i j := fun i j =>
    congrFun (congrFun (wireSignature_eq_cxCircuitMatrix Q t) i) j
  have hv : v = ∑ k : Fin n, (v ᵥ* cxCircuitMatrix (Q.take t).reverse) k •
      wireSignature Q t k := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hmat]
    change v j = ((v ᵥ* cxCircuitMatrix (Q.take t).reverse) ᵥ* cxCircuitMatrix (Q.take t)) j
    rw [Matrix.vecMul_vecMul, cxCircuitMatrix_reverse_mul, Matrix.vecMul_one]
  rw [hv]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The wire signatures at any time `t` form an explicit `Module.Basis` of `𝔽₂ⁿ`
(Lemma `lem:vkt-linear-independence`, `main.tex:230-240`). -/
noncomputable def wireSignatureBasis {n : ℕ} (Q : CXCircuit n) (t : ℕ) :
    Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2) :=
  Module.Basis.mk (wireSignature_linearIndependent Q t) (wireSignature_span Q t).ge

theorem wireSignature_ne_zero {n : ℕ} (Q : CXCircuit n) (t : ℕ) (k : Fin n) :
    wireSignature Q t k ≠ 0 :=
  (wireSignature_linearIndependent Q t).ne_zero k

/-! ### Device Coupling Topologies and Problem Variants (Section 3, `main.tex:244-303`) -/

/-- The linear (path) topology on `n` qubits: wires `a` and `b` are adjacent iff `|a - b| = 1`
(Section 4.2, `main.tex:387`). -/
def linearGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by omega⟩

theorem linearGraph_adj_iff {n : ℕ} {a b : Fin n} :
    (linearGraph n).Adj a b ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  rfl

/-- The circular (cycle) topology on `n` qubits: wires `a` and `b` are adjacent iff `a ≠ b`
and `b ≡ a ± 1 (mod n)` (Section 4.3, `main.tex:699-701`). -/
def circularGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.1 + 1) % n = b.1 ∨ (b.1 + 1) % n = a.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem circularGraph_adj_iff {n : ℕ} {a b : Fin n} :
    (circularGraph n).Adj a b ↔ a ≠ b ∧ ((a.1 + 1) % n = b.1 ∨ (b.1 + 1) % n = a.1) := by
  rfl

theorem linearGraph_le_circularGraph (n : ℕ) : linearGraph n ≤ circularGraph n := by
  intro a b h
  refine ⟨by intro heq; subst heq; exact (linearGraph n).loopless.irrefl a h, ?_⟩
  rcases h with h | h
  · left; rw [h, Nat.mod_eq_of_lt b.2]
  · right; rw [h, Nat.mod_eq_of_lt a.2]

/-- A `CX` circuit respects hardware coupling topology `G` iff every gate acts on adjacent wires. -/
def RespectsTopology {n : ℕ} (G : SimpleGraph (Fin n)) (Q : CXCircuit n) : Prop :=
  ∀ g ∈ Q, G.Adj g.ctrl g.targ

theorem RespectsTopology.nil {n : ℕ} {G : SimpleGraph (Fin n)} :
    RespectsTopology G [] := fun _ h => nomatch h

theorem RespectsTopology.cons {n : ℕ} {G : SimpleGraph (Fin n)} {g : CXGate n}
    {Q : CXCircuit n} (hg : G.Adj g.ctrl g.targ) (hQ : RespectsTopology G Q) :
    RespectsTopology G (g :: Q) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hg
  · exact hQ x hx

theorem RespectsTopology.append {n : ℕ} {G : SimpleGraph (Fin n)} {Q₁ Q₂ : CXCircuit n}
    (h₁ : RespectsTopology G Q₁) (h₂ : RespectsTopology G Q₂) :
    RespectsTopology G (Q₁ ++ Q₂) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem RespectsTopology.reverse {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (hQ : RespectsTopology G Q) : RespectsTopology G Q.reverse := by
  intro g hg
  exact hQ g (List.mem_reverse.mp hg)

theorem RespectsTopology.mono {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    {Q : CXCircuit n} (hQ : RespectsTopology G₁ Q) : RespectsTopology G₂ Q :=
  fun g hg => hle (hQ g hg)

theorem respectsTopology_top {n : ℕ} (Q : CXCircuit n) :
    RespectsTopology (⊤ : SimpleGraph (Fin n)) Q :=
  fun g _ => g.ne

/-- A `CX` circuit enumerates all nonzero vectors of `𝔽₂ⁿ` via its wire signatures. -/
def EnumeratesNonzero {n : ℕ} (Q : CXCircuit n) : Prop :=
  ∀ v : Fin n → ZMod 2, v ≠ 0 → v ∈ achievedSignatures Q

/-- **SPA (State Permutation Allowed)** solution on topology `G` (`main.tex:269-272`). -/
def IsSPASolution {n : ℕ} (G : SimpleGraph (Fin n)) (Q : CXCircuit n) : Prop :=
  RespectsTopology G Q ∧ EnumeratesNonzero Q

/-- **WPA (Wire Permutation Allowed)** solution on topology `G` (`main.tex:257-258`). -/
def IsWPASolution {n : ℕ} (G : SimpleGraph (Fin n)) (Q : CXCircuit n) : Prop :=
  IsSPASolution G Q ∧ ∃ σ : Equiv.Perm (Fin n),
    ∀ k : Fin n, wireSignature Q Q.length k = stdBasis n (σ k)

/-- **NPA (No Permutation Allowed)** solution on topology `G` (`main.tex:245-246`). -/
def IsNPASolution {n : ℕ} (G : SimpleGraph (Fin n)) (Q : CXCircuit n) : Prop :=
  IsSPASolution G Q ∧ ∀ k : Fin n, wireSignature Q Q.length k = stdBasis n k

theorem IsNPASolution.isWPASolution {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (h : IsNPASolution G Q) : IsWPASolution G Q :=
  ⟨h.1, Equiv.refl _, h.2⟩

theorem IsWPASolution.isSPASolution {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (h : IsWPASolution G Q) : IsSPASolution G Q :=
  h.1

/-- Minimal number of `CX` gates in an SPA solution on topology `G`. -/
noncomputable def minSPA {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf { m : ℕ | ∃ Q : CXCircuit n, IsSPASolution G Q ∧ Q.length = m }

/-- Minimal number of `CX` gates in a WPA solution on topology `G`. -/
noncomputable def minWPA {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf { m : ℕ | ∃ Q : CXCircuit n, IsWPASolution G Q ∧ Q.length = m }

/-- Minimal number of `CX` gates in an NPA solution on topology `G`. -/
noncomputable def minNPA {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf { m : ℕ | ∃ Q : CXCircuit n, IsNPASolution G Q ∧ Q.length = m }

theorem minSPA_eq_sInf {n : ℕ} (G : SimpleGraph (Fin n)) :
    minSPA G = sInf { m : ℕ | ∃ Q : CXCircuit n, IsSPASolution G Q ∧ Q.length = m } := by
  rfl

theorem minWPA_eq_sInf {n : ℕ} (G : SimpleGraph (Fin n)) :
    minWPA G = sInf { m : ℕ | ∃ Q : CXCircuit n, IsWPASolution G Q ∧ Q.length = m } := by
  rfl

theorem minNPA_eq_sInf {n : ℕ} (G : SimpleGraph (Fin n)) :
    minNPA G = sInf { m : ℕ | ∃ Q : CXCircuit n, IsNPASolution G Q ∧ Q.length = m } := by
  rfl

theorem isGenericDiagonalCircuit_iff {n : ℕ} {Q : GenericCircuit n} :
    IsGenericDiagonalCircuit Q ↔
      ∀ α : (Fin n → Bool) → ℝ, ∃ (θ : Fin (genericPhaseCount Q) → ℝ) (φ : ℝ),
        ((phaseCXToQuantum (instantiateGeneric Q θ)).matrix :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          Complex.exp (Complex.I * φ) •
            Matrix.diagonal (fun b => Complex.exp (Complex.I * α b)) := by
  rfl

theorem isGenericDiagonalUpToPerm_iff {n : ℕ} {Q : GenericCircuit n} :
    IsGenericDiagonalUpToPerm Q ↔
      ∃ f : Equiv.Perm (Fin n → Bool), ∀ α : (Fin n → Bool) → ℝ,
        ∃ (θ : Fin (genericPhaseCount Q) → ℝ) (φ : ℝ), ∀ b : Fin n → Bool,
          (phaseCXToQuantum (instantiateGeneric Q θ)).run b =
            Complex.exp (Complex.I * (φ + α b)) • ket (f b) := by
  rfl

theorem respectsTopology_iff {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n} :
    RespectsTopology G Q ↔ ∀ g ∈ Q, G.Adj g.ctrl g.targ := by
  rfl

theorem enumeratesNonzero_iff {n : ℕ} {Q : CXCircuit n} :
    EnumeratesNonzero Q ↔ ∀ v : Fin n → ZMod 2, v ≠ 0 → v ∈ achievedSignatures Q := by
  rfl

theorem isSPASolution_iff {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n} :
    IsSPASolution G Q ↔ RespectsTopology G Q ∧ EnumeratesNonzero Q := by
  rfl

theorem isWPASolution_iff {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n} :
    IsWPASolution G Q ↔ IsSPASolution G Q ∧ ∃ σ : Equiv.Perm (Fin n),
      ∀ k : Fin n, wireSignature Q Q.length k = stdBasis n (σ k) := by
  rfl

theorem isNPASolution_iff {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n} :
    IsNPASolution G Q ↔ IsSPASolution G Q ∧
      ∀ k : Fin n, wireSignature Q Q.length k = stdBasis n k := by
  rfl

theorem minSPA_le_of_isSPASolution {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (h : IsSPASolution G Q) : minSPA G ≤ Q.length :=
  Nat.sInf_le ⟨Q, h, rfl⟩

theorem minWPA_le_of_isWPASolution {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (h : IsWPASolution G Q) : minWPA G ≤ Q.length :=
  Nat.sInf_le ⟨Q, h, rfl⟩

theorem minNPA_le_of_isNPASolution {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (h : IsNPASolution G Q) : minNPA G ≤ Q.length :=
  Nat.sInf_le ⟨Q, h, rfl⟩

theorem le_minSPA_of_forall {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ}
    (hne : ∃ Q : CXCircuit n, IsSPASolution G Q)
    (h : ∀ Q : CXCircuit n, IsSPASolution G Q → m ≤ Q.length) : m ≤ minSPA G := by
  apply le_csInf
  · rcases hne with ⟨Q, hQ⟩; exact ⟨Q.length, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩; exact h Q hQ

theorem le_minWPA_of_forall {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ}
    (hne : ∃ Q : CXCircuit n, IsWPASolution G Q)
    (h : ∀ Q : CXCircuit n, IsWPASolution G Q → m ≤ Q.length) : m ≤ minWPA G := by
  apply le_csInf
  · rcases hne with ⟨Q, hQ⟩; exact ⟨Q.length, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩; exact h Q hQ

theorem le_minNPA_of_forall {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ}
    (hne : ∃ Q : CXCircuit n, IsNPASolution G Q)
    (h : ∀ Q : CXCircuit n, IsNPASolution G Q → m ≤ Q.length) : m ≤ minNPA G := by
  apply le_csInf
  · rcases hne with ⟨Q, hQ⟩; exact ⟨Q.length, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩; exact h Q hQ

/-- **Corollary `cor:variants-inequalities` (`main.tex:298-303`)**:
Whenever the topology `G` admits an NPA solution (in particular for complete, linear, and
circular topologies), the shortest solution lengths satisfy `SPA ≤ WPA ≤ NPA`. -/
theorem variants_inequalities {n : ℕ} {G : SimpleGraph (Fin n)}
    (hNPA : ∃ Q : CXCircuit n, IsNPASolution G Q) :
    minSPA G ≤ minWPA G ∧ minWPA G ≤ minNPA G := by
  have hWPA : ∃ Q : CXCircuit n, IsWPASolution G Q :=
    let ⟨Q, hQ⟩ := hNPA; ⟨Q, hQ.isWPASolution⟩
  constructor
  · apply csInf_le_csInf (OrderBot.bddBelow _)
    · rcases hWPA with ⟨Q, hQ⟩; exact ⟨Q.length, Q, hQ, rfl⟩
    · rintro m ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ.isSPASolution, rfl⟩
  · apply csInf_le_csInf (OrderBot.bddBelow _)
    · rcases hNPA with ⟨Q, hQ⟩; exact ⟨Q.length, Q, hQ, rfl⟩
    · rintro m ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ.isWPASolution, rfl⟩

end Papers.arxiv_2403_02109
