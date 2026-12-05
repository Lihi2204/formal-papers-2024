module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases

/-!
# Universal Quantum Gate Codes and Circuit Combinators

This module defines a finite complex universal gate code representation `QGateCode` extending the
`Cslib.Quantum` Hadamard-Toffoli gate set with the `T` / `T†` phase gates and single-qubit
controlled `H` / `T` / `T†` gates. Every gate in this universal basis admits an exact single-gate
inverse (`QGateCode.inv`) and an exact single-qubit controlled implementation using one clean
ancilla qubit (`QGateCode.control`), while remaining polynomial-time encodable via `encQGateCode`
under `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2404_13699.QGateCode`: gate instructions `(tag, target, controls)` over the
  universal basis `{H, CH, T, T†, CT, CT†, X, CNOT, Toffoli}`.
* `Papers.arxiv_2404_13699.QGateCode.WellFormed`: well-formedness on an `m`-qubit register.
* `Papers.arxiv_2404_13699.QGateCode.toCircuit`, `.unitary`, `.eval`: denotation into
  `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2404_13699.QGateCode.reverseInv`: exact inverse circuit.
* `Papers.arxiv_2404_13699.QGateCode.controlList`: exact controlled circuit with one clean
  ancilla.
* `Papers.arxiv_2404_13699.QGateCode.mapWires`: wire renumbering into a larger register.

## Main results

* `Papers.arxiv_2404_13699.QGateCode.eval_reverseInv`: exact circuit inversion.
* `Papers.arxiv_2404_13699.QGateCode.eval_controlList_ket`: exact controlled execution.
* `Papers.arxiv_2404_13699.QGateCode.eval_mapWires_ket`: wire-embedding semantics.
* `Papers.arxiv_2404_13699.eval_hadamardLayer_ket`, `eval_copyLayer_ket`,
  `eval_swapLayer_ket`, `eval_pauliZGate_ket`, `eval_affineHashCircuit_ket`,
  `eval_eqCheckCircuit_ket`: exact gadget semantics and polynomial-time uniformity.
-/

public section

namespace Papers.arxiv_2404_13699

open Cslib.Quantum Matrix Finset Turing.MultiTapeTM
open scoped BigOperators

/-! ### Universal Gate Codes -/

/-- A quantum gate instruction `(tag, target, controls)` over the complex universal gate basis:
* `0`: Hadamard `H` on `target` (`controls = []`)
* `1`: controlled-`H` on `(c, target)` (`controls = [c]`)
* `2`: phase gate `T` on `target` (`controls = []`)
* `3`: inverse phase gate `T†` on `target` (`controls = []`)
* `4`: controlled-`T` on `(c, target)` (`controls = [c]`)
* `5`: controlled-`T†` on `(c, target)` (`controls = [c]`)
* `6`: Pauli-`X` (NOT) on `target` (`controls = []`)
* `7`: `CNOT` on `(c, target)` (`controls = [c]`)
* `8`: `Toffoli` on `(c₁, c₂, target)` (`controls = [c₁, c₂]`). -/
abbrev QGateCode := ℕ × ℕ × List ℕ

/-- Polynomial-time binary encoding of `QGateCode` via unary wire indices. -/
abbrev encQGateCode : QGateCode ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encUnary))

namespace QGateCode

/-- Hadamard gate on qubit `t`. -/
@[expose] def hadamard (t : ℕ) : QGateCode := (0, t, [])

/-- Controlled-Hadamard gate with control `c` and target `t`. -/
@[expose] def cHadamard (c t : ℕ) : QGateCode := (1, t, [c])

/-- Phase gate `T` on qubit `t`. -/
@[expose] def phaseT (t : ℕ) : QGateCode := (2, t, [])

/-- Inverse phase gate `T†` on qubit `t`. -/
@[expose] def phaseTDag (t : ℕ) : QGateCode := (3, t, [])

/-- Controlled-`T` gate with control `c` and target `t`. -/
@[expose] def cPhaseT (c t : ℕ) : QGateCode := (4, t, [c])

/-- Controlled-`T†` gate with control `c` and target `t`. -/
@[expose] def cPhaseTDag (c t : ℕ) : QGateCode := (5, t, [c])

/-- Pauli-`X` (NOT) gate on qubit `t`. -/
@[expose] def not (t : ℕ) : QGateCode := (6, t, [])

/-- `CNOT` gate with control `c` and target `t`. -/
@[expose] def cnot (c t : ℕ) : QGateCode := (7, t, [c])

/-- `Toffoli` gate with controls `c₁, c₂` and target `t`. -/
@[expose] def toffoli (c₁ c₂ t : ℕ) : QGateCode := (8, t, [c₁, c₂])

/-- All wire indices touched by a gate instruction (target followed by controls). -/
@[expose] def wires (g : QGateCode) : List ℕ := g.2.1 :: g.2.2

/-- A gate instruction is well formed on `m` qubits when its tag is valid (`< 9`), its control
list has the exact arity for that tag, and all referenced wires are distinct and below `m`. -/
def WellFormed (m : ℕ) : QGateCode → Prop
  | (0, t, []) => t < m
  | (1, t, [c]) => c < m ∧ t < m ∧ c ≠ t
  | (2, t, []) => t < m
  | (3, t, []) => t < m
  | (4, t, [c]) => c < m ∧ t < m ∧ c ≠ t
  | (5, t, [c]) => c < m ∧ t < m ∧ c ≠ t
  | (6, t, []) => t < m
  | (7, t, [c]) => c < m ∧ t < m ∧ c ≠ t
  | (8, t, [c₁, c₂]) => c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | _ => False

theorem wellFormed_hadamard {m t : ℕ} (ht : t < m) : WellFormed m (hadamard t) := ht

theorem wellFormed_cHadamard {m c t : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t) :
    WellFormed m (cHadamard c t) := ⟨hc, ht, hct⟩

theorem wellFormed_phaseT {m t : ℕ} (ht : t < m) : WellFormed m (phaseT t) := ht

theorem wellFormed_phaseTDag {m t : ℕ} (ht : t < m) : WellFormed m (phaseTDag t) := ht

theorem wellFormed_cPhaseT {m c t : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t) :
    WellFormed m (cPhaseT c t) := ⟨hc, ht, hct⟩

theorem wellFormed_cPhaseTDag {m c t : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t) :
    WellFormed m (cPhaseTDag c t) := ⟨hc, ht, hct⟩

theorem wellFormed_not {m t : ℕ} (ht : t < m) : WellFormed m (not t) := ht

theorem wellFormed_cnot {m c t : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t) :
    WellFormed m (cnot c t) := ⟨hc, ht, hct⟩

theorem wellFormed_toffoli {m c₁ c₂ t : ℕ} (hc₁ : c₁ < m) (hc₂ : c₂ < m) (ht : t < m)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    WellFormed m (toffoli c₁ c₂ t) := ⟨hc₁, hc₂, ht, h12, h1t, h2t⟩

theorem wellFormed_mono {m n : ℕ} (hmn : m ≤ n) {g : QGateCode} (hg : WellFormed m g) :
    WellFormed n g := by
  match g with
  | (0, t, []) | (2, t, []) | (3, t, []) | (6, t, []) => exact lt_of_lt_of_le hg hmn
  | (1, t, [c]) | (4, t, [c]) | (5, t, [c]) | (7, t, [c]) =>
    exact ⟨lt_of_lt_of_le hg.1 hmn, lt_of_lt_of_le hg.2.1 hmn, hg.2.2⟩
  | (8, t, [c₁, c₂]) =>
    exact ⟨lt_of_lt_of_le hg.1 hmn, lt_of_lt_of_le hg.2.1 hmn, lt_of_lt_of_le hg.2.2.1 hmn,
      hg.2.2.2⟩
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

/-- Convert a well-formed gate instruction into a `Cslib.Quantum.PlacedGate m`. -/
noncomputable def toPlacedGate? (m : ℕ) : QGateCode → Option (PlacedGate m)
  | (0, t, []) =>
    if h : t < m then
      some ⟨1, Gate.hadamard, ⟨![⟨t, h⟩], fun i j _ => Subsingleton.elim i j⟩⟩
    else none
  | (1, t, [c]) =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      some ⟨2, Gate.controlled Gate.hadamard, ⟨![⟨c, h.1⟩, ⟨t, h.2.1⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩
    else none
  | (2, t, []) =>
    if h : t < m then
      some ⟨1, Gate.phaseT, ⟨![⟨t, h⟩], fun i j _ => Subsingleton.elim i j⟩⟩
    else none
  | (3, t, []) =>
    if h : t < m then
      some ⟨1, star Gate.phaseT, ⟨![⟨t, h⟩], fun i j _ => Subsingleton.elim i j⟩⟩
    else none
  | (4, t, [c]) =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      some ⟨2, Gate.controlled Gate.phaseT, ⟨![⟨c, h.1⟩, ⟨t, h.2.1⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩
    else none
  | (5, t, [c]) =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      some ⟨2, Gate.controlled (star Gate.phaseT), ⟨![⟨c, h.1⟩, ⟨t, h.2.1⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩
    else none
  | (6, t, []) =>
    if h : t < m then
      some ⟨1, Gate.not, ⟨![⟨t, h⟩], fun i j _ => Subsingleton.elim i j⟩⟩
    else none
  | (7, t, [c]) =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      some ⟨2, Gate.cnot, ⟨![⟨c, h.1⟩, ⟨t, h.2.1⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩
    else none
  | (8, t, [c₁, c₂]) =>
    if h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      some ⟨3, Gate.toffoli, ⟨![⟨c₁, h.1⟩, ⟨c₂, h.2.1⟩, ⟨t, h.2.2.1⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩
    else none
  | _ => none

/-- The `Cslib.Quantum.Circuit` denoted by a list of `QGateCode` instructions. -/
noncomputable def toCircuit (m : ℕ) (gs : List QGateCode) : Circuit m :=
  gs.filterMap (toPlacedGate? m)

/-- The unitary matrix of a list of `QGateCode` instructions on `m` qubits. -/
noncomputable def unitary (m : ℕ) (gs : List QGateCode) : unitaryGroup (Fin m → Bool) ℂ :=
  Circuit.matrix (toCircuit m gs)

/-- The linear isometric action of a list of `QGateCode` instructions on `m` qubits. -/
noncomputable def eval (m : ℕ) (gs : List QGateCode) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  Circuit.eval (toCircuit m gs)

@[simp] theorem toCircuit_nil (m : ℕ) : toCircuit m [] = [] := by
  simp [toCircuit]

@[simp] theorem toCircuit_append (m : ℕ) (gs₁ gs₂ : List QGateCode) :
    toCircuit m (gs₁ ++ gs₂) = toCircuit m gs₁ ++ toCircuit m gs₂ := by
  simp [toCircuit]

@[simp] theorem unitary_nil (m : ℕ) : unitary m [] = 1 := by
  simp [unitary]

@[simp] theorem unitary_append (m : ℕ) (gs₁ gs₂ : List QGateCode) :
    unitary m (gs₁ ++ gs₂) = unitary m gs₂ * unitary m gs₁ := by
  simp [unitary]

@[simp] theorem eval_nil (m : ℕ) (ψ : Qubits m) : eval m [] ψ = ψ := by
  simp [eval]

theorem eval_append (m : ℕ) (gs₁ gs₂ : List QGateCode) (ψ : Qubits m) :
    eval m (gs₁ ++ gs₂) ψ = eval m gs₂ (eval m gs₁ ψ) := by
  simp [eval, Circuit.eval_append]

theorem eval_eq_unitaryEquiv (m : ℕ) (gs : List QGateCode) (ψ : Qubits m) :
    eval m gs ψ = unitaryEquiv (unitary m gs) ψ := by
  rfl

theorem isSome_toPlacedGate?_iff {m : ℕ} {g : QGateCode} :
    (toPlacedGate? m g).isSome ↔ WellFormed m g := by
  match g with
  | (0, t, []) => simp [toPlacedGate?, WellFormed]
  | (1, t, [c]) => simp [toPlacedGate?, WellFormed]
  | (2, t, []) => simp [toPlacedGate?, WellFormed]
  | (3, t, []) => simp [toPlacedGate?, WellFormed]
  | (4, t, [c]) => simp [toPlacedGate?, WellFormed]
  | (5, t, [c]) => simp [toPlacedGate?, WellFormed]
  | (6, t, []) => simp [toPlacedGate?, WellFormed]
  | (7, t, [c]) => simp [toPlacedGate?, WellFormed]
  | (8, t, [c₁, c₂]) => simp [toPlacedGate?, WellFormed]
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => simp [toPlacedGate?, WellFormed]

theorem wires_lt_of_wellFormed {m : ℕ} {g : QGateCode} (hg : WellFormed m g) :
    ∀ w ∈ g.wires, w < m := by
  match g with
  | (0, t, []) | (2, t, []) | (3, t, []) | (6, t, []) =>
    simp only [WellFormed] at hg; simp [wires, hg]
  | (1, t, [c]) | (4, t, [c]) | (5, t, [c]) | (7, t, [c]) =>
    simp only [WellFormed] at hg
    intro w hw; simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> [exact hg.2.1; exact hg.1]
  | (8, t, [c₁, c₂]) =>
    simp only [WellFormed] at hg
    intro w hw; simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> [exact hg.2.2.1; exact hg.1; exact hg.2.1]
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

theorem placedGate_wires_mem {m : ℕ} {g : QGateCode} {pg : PlacedGate m}
    (h : toPlacedGate? m g = some pg) (i : Fin pg.arity) :
    (pg.wires i : ℕ) ∈ g.wires := by
  match g with
  | (0, t, []) | (2, t, []) | (3, t, []) | (6, t, []) =>
    simp only [toPlacedGate?] at h; split_ifs at h; cases h; fin_cases i
    exact List.mem_cons_self ..
  | (1, t, [c]) | (4, t, [c]) | (5, t, [c]) | (7, t, [c]) =>
    simp only [toPlacedGate?] at h; split_ifs at h; cases h; fin_cases i
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_self ..
  | (8, t, [c₁, c₂]) =>
    simp only [toPlacedGate?] at h; split_ifs at h; cases h; fin_cases i
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact List.mem_cons_self ..
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => simp [toPlacedGate?] at h

/-- A circuit none of whose gates touch wire `j` leaves basis strings off `j` untouched:
matrix entries vanish whenever `y j ≠ x j`. -/
theorem unitary_eq_zero_of_not_mem_wires {m : ℕ} {gs : List QGateCode} {j : Fin m}
    (hgs : ∀ g ∈ gs, (j : ℕ) ∉ g.wires) {y x : Fin m → Bool} (h : y j ≠ x j) :
    (unitary m gs : Matrix _ _ ℂ) y x = 0 := by
  refine Circuit.matrix_eq_zero_of_ne ?_ h
  intro pg hpg i hi
  obtain ⟨g, hg, hto⟩ := List.mem_filterMap.mp hpg
  exact hgs g hg (hi ▸ placedGate_wires_mem hto i)

/-- Every wire index appearing in a well-formed gate instruction is strictly below `m`. -/
theorem mem_wires_lt_of_wellFormed {m : ℕ} {g : QGateCode} (hg : WellFormed m g)
    {w : ℕ} (hw : w ∈ g.wires) : w < m := by
  match g with
  | (0, t, []) | (2, t, []) | (3, t, []) | (6, t, []) =>
    simp only [wires, List.mem_singleton] at hw; subst hw; exact hg
  | (1, t, [c]) | (4, t, [c]) | (5, t, [c]) | (7, t, [c]) =>
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hg.2.1
    · exact hg.1
  | (8, t, [c₁, c₂]) =>
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hg.2.2.1
    · exact hg.1
    · exact hg.2.1
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

/-- Matrix entry of `unitary m gs` equals the basis amplitude of `eval m gs (ket x)`. -/
theorem unitary_apply (m : ℕ) (gs : List QGateCode) (y x : Fin m → Bool) :
    (unitary m gs : Matrix _ _ ℂ) y x = (eval m gs (ket x)).ofLp y := by
  simp [eval, unitary, Circuit.eval_ket_apply]

/-! ### Exact Gate Evaluation on Basis States -/

private theorem gate_ofInvolutive_mul_self {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) :
    Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
  apply Subtype.ext
  change (hf.toPerm f)⁻¹.permMatrix ℂ * (hf.toPerm f)⁻¹.permMatrix ℂ = 1
  rw [← permMatrix_mul]
  have hsq : (hf.toPerm f)⁻¹ * (hf.toPerm f)⁻¹ = 1 := by
    apply Equiv.ext
    intro x
    change f (f x) = x
    exact hf x
  rw [hsq, permMatrix_one]

private theorem gate_not_mul_self : Gate.not * Gate.not = 1 :=
  gate_ofInvolutive_mul_self _ _

private theorem gate_cnot_mul_self : Gate.cnot * Gate.cnot = 1 :=
  gate_ofInvolutive_mul_self _ _

private theorem gate_toffoli_mul_self : Gate.toffoli * Gate.toffoli = 1 :=
  gate_ofInvolutive_mul_self _ _

private theorem gate_controlled_mul (V W : Gate 1) :
    Gate.controlled V * Gate.controlled W = Gate.controlled (V * W) := by
  let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
  let wMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := W
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Gate.controlled_apply]
  let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  have hsum :
      (∑ z : Fin 2 → Bool,
        (if y 0 = z 0 then if z 0 then vMat (fun _ => y 1) (fun _ => z 1)
          else if y 1 = z 1 then 1 else 0 else 0) *
        (if z 0 = x 0 then if x 0 then wMat (fun _ => z 1) (fun _ => x 1)
          else if z 1 = x 1 then 1 else 0 else 0)) =
      ∑ p : Bool × Bool,
        (if y 0 = p.1 then if p.1 then vMat (fun _ => y 1) (fun _ => p.2)
          else if y 1 = p.2 then 1 else 0 else 0) *
        (if p.1 = x 0 then if x 0 then wMat (fun _ => p.2) (fun _ => x 1)
          else if p.2 = x 1 then 1 else 0 else 0) :=
    Fintype.sum_equiv eqv _ _ fun _ => rfl
  change (∑ z : Fin 2 → Bool,
        (if y 0 = z 0 then if z 0 then vMat (fun _ => y 1) (fun _ => z 1)
          else if y 1 = z 1 then 1 else 0 else 0) *
        (if z 0 = x 0 then if x 0 then wMat (fun _ => z 1) (fun _ => x 1)
          else if z 1 = x 1 then 1 else 0 else 0)) =
      if y 0 = x 0 then
        if x 0 then ∑ j : Fin 1 → Bool, vMat (fun _ => y 1) j * wMat j (fun _ => x 1)
        else if y 1 = x 1 then 1 else 0
      else 0
  rw [hsum, Fintype.sum_prod_type]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp only [Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul, add_zero, zero_add]
  · cases y 1 <;> cases x 1 <;> simp
  · have hsum1 :
        (∑ j : Fin 1 → Bool, vMat (fun _ => y 1) j * wMat j (fun _ => x 1)) =
        ∑ b : Bool, vMat (fun _ => y 1) (fun _ => b) * wMat (fun _ => b) (fun _ => x 1) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z => by
        have hz : z = fun _ => z 0 := funext fun i => by rw [Fin.eq_zero i]
        conv_lhs => rw [hz]
        rfl
    rw [hsum1, Fintype.sum_bool]

private theorem gate_controlled_one : Gate.controlled 1 = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_one, Gate.controlled_apply, Matrix.one_apply]
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp [funext_iff, Fin.forall_fin_two]
  have h1 : ((fun _ : Fin 1 => y 1) = (fun _ : Fin 1 => x 1)) ↔ y 1 = x 1 :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [if_congr hyx rfl rfl, if_congr h1 rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

private theorem gate_controlled_hadamard_mul_self :
    Gate.controlled Gate.hadamard * Gate.controlled Gate.hadamard = 1 := by
  rw [gate_controlled_mul, Gate.hadamard_mul_self, gate_controlled_one]

/-- Exact single-gate inverse of a `QGateCode` instruction. -/
def inv (g : QGateCode) : QGateCode :=
  if g.1 == 2 then (3, g.2.1, g.2.2)
  else if g.1 == 3 then (2, g.2.1, g.2.2)
  else if g.1 == 4 then (5, g.2.1, g.2.2)
  else if g.1 == 5 then (4, g.2.1, g.2.2)
  else g

/-- Exact inverse circuit obtained by reversing and inverting every gate. -/
def reverseInv (gs : List QGateCode) : List QGateCode :=
  (gs.map inv).reverse

theorem WellFormed.inv {m : ℕ} {g : QGateCode} (hg : WellFormed m g) :
    WellFormed m g.inv := by
  match g with
  | (0, t, []) | (1, t, [c]) | (2, t, []) | (3, t, [])
  | (4, t, [c]) | (5, t, [c]) | (6, t, []) | (7, t, [c]) | (8, t, [c₁, c₂]) =>
    simpa [QGateCode.inv, WellFormed] using hg
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

theorem wellFormed_reverseInv {m : ℕ} {gs : List QGateCode}
    (hgs : ∀ g ∈ gs, WellFormed m g) :
    ∀ g ∈ reverseInv gs, WellFormed m g := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  exact (hgs g' hg').inv

private theorem placedGate_inv_mul {m : ℕ} {g : QGateCode} {pg pgInv : PlacedGate m}
    (hg : WellFormed m g) (h1 : toPlacedGate? m g = some pg)
    (h2 : toPlacedGate? m g.inv = some pgInv) :
    pgInv.matrix * pg.matrix = 1 := by
  match g with
  | (0, t, []) =>
    have ht : t < m := hg
    rw [show QGateCode.inv (0, t, []) = (0, t, []) from rfl] at h2
    simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self, map_one]
  | (1, t, [c]) =>
    have hc : c < m ∧ t < m ∧ c ≠ t := hg
    rw [show QGateCode.inv (1, t, [c]) = (1, t, [c]) from rfl] at h2
    simp only [toPlacedGate?, dite_eq_left hc, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, gate_controlled_hadamard_mul_self, map_one]
  | (2, t, []) =>
    have ht : t < m := hg
    rw [show QGateCode.inv (2, t, []) = (3, t, []) from rfl] at h2
    simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, Unitary.star_mul_self, map_one]
  | (3, t, []) =>
    have ht : t < m := hg
    rw [show QGateCode.inv (3, t, []) = (2, t, []) from rfl] at h2
    simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, Unitary.mul_star_self, map_one]
  | (4, t, [c]) =>
    have hc : c < m ∧ t < m ∧ c ≠ t := hg
    rw [show QGateCode.inv (4, t, [c]) = (5, t, [c]) from rfl] at h2
    simp only [toPlacedGate?, dite_eq_left hc, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, gate_controlled_mul, Unitary.star_mul_self,
      gate_controlled_one, map_one]
  | (5, t, [c]) =>
    have hc : c < m ∧ t < m ∧ c ≠ t := hg
    rw [show QGateCode.inv (5, t, [c]) = (4, t, [c]) from rfl] at h2
    simp only [toPlacedGate?, dite_eq_left hc, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, gate_controlled_mul, Unitary.mul_star_self,
      gate_controlled_one, map_one]
  | (6, t, []) =>
    have ht : t < m := hg
    rw [show QGateCode.inv (6, t, []) = (6, t, []) from rfl] at h2
    simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, gate_not_mul_self, map_one]
  | (7, t, [c]) =>
    have hc : c < m ∧ t < m ∧ c ≠ t := hg
    rw [show QGateCode.inv (7, t, [c]) = (7, t, [c]) from rfl] at h2
    simp only [toPlacedGate?, dite_eq_left hc, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, gate_cnot_mul_self, map_one]
  | (8, t, [c₁, c₂]) =>
    have hc : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t := hg
    rw [show QGateCode.inv (8, t, [c₁, c₂]) = (8, t, [c₁, c₂]) from rfl] at h2
    simp only [toPlacedGate?, dite_eq_left hc, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp only [PlacedGate.matrix, ← map_mul, gate_toffoli_mul_self, map_one]
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

/-- The unitary of `reverseInv gs` is the left inverse of `unitary m gs`. -/
theorem unitary_reverseInv_mul {m : ℕ} {gs : List QGateCode}
    (hgs : ∀ g ∈ gs, WellFormed m g) :
    unitary m (reverseInv gs) * unitary m gs = 1 := by
  induction gs with
  | nil => simp [reverseInv]
  | cons g gs ih =>
    have hg : WellFormed m g := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, WellFormed m g' := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hg)
    obtain ⟨pgInv, hpgInv⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hg.inv)
    have hmul := placedGate_inv_mul hg hpg hpgInv
    have hrev : reverseInv (g :: gs) = reverseInv gs ++ [g.inv] := by
      simp [reverseInv]
    rw [hrev, unitary_append]
    have h1 : unitary m [g.inv] = pgInv.matrix := by
      simp [unitary, toCircuit, hpgInv]
    have h2 : unitary m (g :: gs) = unitary m gs * pg.matrix := by
      simp [unitary, toCircuit, hpg]
    rw [h1, h2]
    calc pgInv.matrix * unitary m (reverseInv gs) * (unitary m gs * pg.matrix)
        = pgInv.matrix * (unitary m (reverseInv gs) * unitary m gs) * pg.matrix := by
          simp only [mul_assoc]
      _ = pgInv.matrix * pg.matrix := by rw [ih hgs', mul_one]
      _ = 1 := hmul

/-- The unitary of `reverseInv gs` equals the conjugate transpose of `unitary m gs`. -/
theorem unitary_reverseInv_eq_star {m : ℕ} {gs : List QGateCode}
    (hgs : ∀ g ∈ gs, WellFormed m g) :
    unitary m (reverseInv gs) = star (unitary m gs) := by
  calc unitary m (reverseInv gs)
      = unitary m (reverseInv gs) * (unitary m gs * star (unitary m gs)) := by
        rw [Unitary.mul_star_self, mul_one]
    _ = (unitary m (reverseInv gs) * unitary m gs) * star (unitary m gs) := by rw [mul_assoc]
    _ = star (unitary m gs) := by rw [unitary_reverseInv_mul hgs, one_mul]

/-- Running `reverseInv gs` after `gs` recovers the original state. -/
theorem eval_reverseInv {m : ℕ} {gs : List QGateCode}
    (hgs : ∀ g ∈ gs, WellFormed m g) (ψ : Qubits m) :
    eval m (reverseInv gs) (eval m gs ψ) = ψ := by
  rw [eval_eq_unitaryEquiv, eval_eq_unitaryEquiv, ← unitaryEquiv_mul,
    unitary_reverseInv_mul hgs, unitaryEquiv_one]

/-- Running `gs` after `reverseInv gs` recovers the original state. -/
theorem eval_of_reverseInv {m : ℕ} {gs : List QGateCode}
    (hgs : ∀ g ∈ gs, WellFormed m g) (ψ : Qubits m) :
    eval m gs (eval m (reverseInv gs) ψ) = ψ := by
  rw [eval_eq_unitaryEquiv, eval_eq_unitaryEquiv, ← unitaryEquiv_mul,
    unitary_reverseInv_eq_star hgs, Unitary.mul_star_self, unitaryEquiv_one]

/-! ### Basis-State Evaluation of Individual Gates -/

theorem eval_not_ket {m t : ℕ} (ht : t < m) (x : Fin m → Bool) :
    eval m [not t] (ket x) = ket (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) := by
  have hpg : toPlacedGate? m (not t) =
      some ⟨1, Gate.not, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
    simp [not, toPlacedGate?, ht]
  have hC : toCircuit m [not t] =
      [⟨1, Gate.not, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩] := by
    simp [toCircuit, hpg]
  rw [eval, hC, Circuit.eval_cons, Circuit.eval_nil]
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.toPerm,
    Equiv.coe_fn_mk]
  have hiff : (y = Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) ↔
      (∀ j : Fin m, (¬∃ i : Fin 1, (![⟨t, ht⟩] : Fin 1 → Fin m) i = j) → y j = x j) ∧
      (y ∘ ![⟨t, ht⟩]) = fun _ => !(x ∘ ![⟨t, ht⟩]) 0 := by
    constructor
    · intro hy; subst hy
      refine ⟨fun j hj => ?_, funext fun i => by fin_cases i; simp⟩
      have hne : j ≠ ⟨t, ht⟩ := fun h => hj ⟨0, h.symm⟩
      simp [Function.update_of_ne hne]
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj : j = ⟨t, ht⟩
      · subst hj
        simpa [Function.update_self] using congrFun hon 0
      · rw [Function.update_of_ne hj]
        exact hoff j fun ⟨i, hi⟩ => hj (by fin_cases i; exact hi.symm)
  rw [if_congr hiff rfl rfl, ite_and]
  rfl

theorem eval_cnot_ket {m c t : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t) (x : Fin m → Bool) :
    eval m [cnot c t] (ket x) =
      ket (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ x ⟨c, hc⟩)) := by
  have hcond : c < m ∧ t < m ∧ c ≠ t := ⟨hc, ht, hct⟩
  let wires : Fin 2 ↪ Fin m := ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩
  have hw0 : wires 0 = ⟨c, hc⟩ := rfl
  have hw1 : wires 1 = ⟨t, ht⟩ := rfl
  have hC : toCircuit m [cnot c t] = [⟨2, Gate.cnot, wires⟩] := by
    simp [toCircuit, cnot, toPlacedGate?, hcond, wires]
  rw [eval, hC, Circuit.eval_cons, Circuit.eval_nil]
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  simp only [Gate.cnot, Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.toPerm,
    Equiv.coe_fn_mk]
  have hiff : (y = Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ x ⟨c, hc⟩)) ↔
      (∀ j : Fin m, (¬∃ i : Fin 2, wires i = j) → y j = x j) ∧
      (y ∘ wires) = Function.update (x ∘ wires) 1 ((x ∘ wires) 1 ^^ (x ∘ wires) 0) := by
    constructor
    · intro hy; subst hy
      refine ⟨fun j hj => ?_, ?_⟩
      · have hne : j ≠ ⟨t, ht⟩ := fun h => hj ⟨1, h.symm⟩
        simp [Function.update_of_ne hne]
      · funext i; fin_cases i
        · have hne : (⟨c, hc⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hct (congrArg Fin.val h)
          simp [hw0, Function.update_of_ne hne]
        · simp [hw0, hw1]
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj1 : j = ⟨t, ht⟩
      · subst hj1
        simpa [hw0, hw1, Function.update_self] using congrFun hon 1
      · rw [Function.update_of_ne hj1]
        by_cases hj0 : j = ⟨c, hc⟩
        · subst hj0
          simpa [hw0] using congrFun hon 0
        · exact hoff j fun ⟨i, hi⟩ => by
            fin_cases i <;> [exact hj0 (hw0 ▸ hi).symm; exact hj1 (hw1 ▸ hi).symm]
  rw [if_congr hiff rfl rfl, ite_and]

theorem eval_toffoli_ket {m c₁ c₂ t : ℕ} (hc₁ : c₁ < m) (hc₂ : c₂ < m) (ht : t < m)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin m → Bool) :
    eval m [toffoli c₁ c₂ t] (ket x) =
      ket (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, hc₁⟩ && x ⟨c₂, hc₂⟩))) := by
  have hcond : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t :=
    ⟨hc₁, hc₂, ht, h12, h1t, h2t⟩
  let wires : Fin 3 ↪ Fin m := ⟨![⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨t, ht⟩], by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩
  have hw0 : wires 0 = ⟨c₁, hc₁⟩ := rfl
  have hw1 : wires 1 = ⟨c₂, hc₂⟩ := rfl
  have hw2 : wires 2 = ⟨t, ht⟩ := rfl
  have hC : toCircuit m [toffoli c₁ c₂ t] = [⟨3, Gate.toffoli, wires⟩] := by
    simp [toCircuit, toffoli, toPlacedGate?, hcond, wires]
  rw [eval, hC, Circuit.eval_cons, Circuit.eval_nil]
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  simp only [Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.toPerm,
    Equiv.coe_fn_mk]
  have hiff : (y = Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, hc₁⟩ && x ⟨c₂, hc₂⟩))) ↔
      (∀ j : Fin m, (¬∃ i : Fin 3, wires i = j) → y j = x j) ∧
      (y ∘ wires) = Function.update (x ∘ wires) 2
        ((x ∘ wires) 2 ^^ ((x ∘ wires) 0 && (x ∘ wires) 1)) := by
    constructor
    · intro hy; subst hy
      refine ⟨fun j hj => ?_, ?_⟩
      · have hne : j ≠ ⟨t, ht⟩ := fun h => hj ⟨2, h.symm⟩
        simp [Function.update_of_ne hne]
      · funext i; fin_cases i
        · have hne : (⟨c₁, hc₁⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => h1t (congrArg Fin.val h)
          simp [hw0, Function.update_of_ne hne]
        · have hne : (⟨c₂, hc₂⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => h2t (congrArg Fin.val h)
          simp [hw1, Function.update_of_ne hne]
        · simp [hw0, hw1, hw2]
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj2 : j = ⟨t, ht⟩
      · subst hj2
        simpa [hw0, hw1, hw2, Function.update_self] using congrFun hon 2
      · rw [Function.update_of_ne hj2]
        by_cases hj0 : j = ⟨c₁, hc₁⟩
        · subst hj0; simpa [hw0] using congrFun hon 0
        · by_cases hj1 : j = ⟨c₂, hc₂⟩
          · subst hj1; simpa [hw1] using congrFun hon 1
          · exact hoff j fun ⟨i, hi⟩ => by
              fin_cases i <;>
                [exact hj0 (hw0 ▸ hi).symm; exact hj1 (hw1 ▸ hi).symm; exact hj2 (hw2 ▸ hi).symm]
  rw [if_congr hiff rfl rfl, ite_and]

theorem eval_hadamard_ket {m t : ℕ} (ht : t < m) (x : Fin m → Bool) :
    eval m [hadamard t] (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x ⟨t, ht⟩ false) +
          (if x ⟨t, ht⟩ then (-1 : ℂ) else 1) • ket (Function.update x ⟨t, ht⟩ true)) := by
  let wires : Fin 1 ↪ Fin m := ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩
  have hw0 : wires 0 = ⟨t, ht⟩ := rfl
  have hC : toCircuit m [hadamard t] = [⟨1, Gate.hadamard, wires⟩] := by
    simp [toCircuit, hadamard, toPlacedGate?, ht, wires]
  rw [eval, hC, Circuit.eval_cons, Circuit.eval_nil]
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
    smul_eq_mul, Gate.hadamard_apply]
  by_cases hoff : ∀ j : Fin m, (¬∃ i : Fin 1, wires i = j) → y j = x j
  · rw [ite_eq_left hoff]
    have hy : y = Function.update x ⟨t, ht⟩ (y ⟨t, ht⟩) := by
      funext j
      by_cases hj : j = ⟨t, ht⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        exact hoff j fun ⟨i, hi⟩ => hj (by fin_cases i; exact (hw0 ▸ hi).symm)
    have hne_ft : Function.update x ⟨t, ht⟩ false ≠ Function.update x ⟨t, ht⟩ true := fun h => by
      have := congrFun h ⟨t, ht⟩; simp at this
    cases hyt : y ⟨t, ht⟩
    · have hyf : y = Function.update x ⟨t, ht⟩ false := by rw [← hyt]; exact hy
      simp [hw0, hyf, hne_ft]
    · have hyt' : y = Function.update x ⟨t, ht⟩ true := by rw [← hyt]; exact hy
      cases hxt : x ⟨t, ht⟩ <;> simp [hw0, hyt', hne_ft.symm, hxt, mul_comm]
  · rw [ite_eq_right hoff]
    have hne (b : Bool) : y ≠ Function.update x ⟨t, ht⟩ b := by
      intro h; apply hoff; intro j hj
      have hjt : j ≠ ⟨t, ht⟩ := fun he => hj ⟨0, he.symm⟩
      rw [h, Function.update_of_ne hjt]
    simp [hne false, hne true]

/-- Helper for evaluating a 1-qubit gate `V` placed on qubit `t` vs its controlled version
`Gate.controlled V` on `(c, t)` on any basis state `|x⟩`. -/
private theorem eval_controlled_oneQubit_ket {m c t : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t)
    (V : Gate 1) (x : Fin m → Bool) :
    let w2 : Fin 2 ↪ Fin m := ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩
    let w1 : Fin 1 ↪ Fin m := ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩
    (PlacedGate.mk 2 (Gate.controlled V) w2).eval (ket x) =
      if x ⟨c, hc⟩ then (PlacedGate.mk 1 V w1).eval (ket x) else ket x := by
  intro w2 w1
  have hw2_0 : w2 0 = ⟨c, hc⟩ := rfl
  have hw2_1 : w2 1 = ⟨t, ht⟩ := rfl
  have hw1_0 : w1 0 = ⟨t, ht⟩ := rfl
  ext y
  cases hxc : x ⟨c, hc⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, PlacedGate.eval_ket_apply,
      PlacedGate.matrix_apply, Gate.controlled_apply, ket_apply, Function.comp_apply,
      hw2_0, hw2_1, hxc]
    have hiff : y = x ↔
        (∀ j : Fin m, (¬∃ i : Fin 2, w2 i = j) → y j = x j) ∧
        y ⟨c, hc⟩ = false ∧ y ⟨t, ht⟩ = x ⟨t, ht⟩ := by
      constructor
      · intro h; subst h; exact ⟨fun _ _ => rfl, hxc, rfl⟩
      · rintro ⟨hoff, h1, h2⟩
        funext j
        by_cases hjc : j = ⟨c, hc⟩
        · rw [hjc, h1, hxc]
        · by_cases hjt : j = ⟨t, ht⟩
          · exact hjt ▸ h2
          · exact hoff j fun ⟨i, hi⟩ => by
              fin_cases i
              · exact hjc (hw2_0 ▸ hi).symm
              · exact hjt (hw2_1 ▸ hi).symm
    rw [if_congr hiff rfl rfl]
    by_cases h1 : ∀ j : Fin m, (¬∃ i : Fin 2, w2 i = j) → y j = x j
    · rw [ite_eq_left h1]
      by_cases h2 : y ⟨c, hc⟩ = false
      · by_cases h3 : y ⟨t, ht⟩ = x ⟨t, ht⟩
        · rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left ⟨h1, h2, h3⟩]
        · rw [ite_eq_left h2, ite_eq_right h3, ite_eq_right (fun h => h3 h.2.2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2.1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
  · simp only [↓reduceIte, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply,
      Gate.controlled_apply, Function.comp_apply, hw2_0, hw2_1, hxc]
    have hiff : (∀ j : Fin m, (¬∃ i : Fin 1, w1 i = j) → y j = x j) ↔
        (∀ j : Fin m, (¬∃ i : Fin 2, w2 i = j) → y j = x j) ∧ y ⟨c, hc⟩ = true := by
      constructor
      · intro h
        refine ⟨fun j hj => h j fun ⟨i, hi⟩ =>
          hj ⟨1, by fin_cases i; exact hw2_1.trans (hw1_0 ▸ hi)⟩, ?_⟩
        rw [← hxc]
        exact h ⟨c, hc⟩ fun ⟨i, hi⟩ =>
          hct (by fin_cases i; exact (congrArg Fin.val (hw1_0 ▸ hi)).symm)
      · rintro ⟨h, hyc⟩ j hj
        by_cases hjc : j = ⟨c, hc⟩
        · rw [hjc, hyc, hxc]
        · exact h j fun ⟨i, hi⟩ => by
            fin_cases i
            · exact hjc (hw2_0 ▸ hi).symm
            · exact hj ⟨0, hw1_0.trans (hw2_1 ▸ hi)⟩
    by_cases h1 : ∀ j : Fin m, (¬∃ i : Fin 2, w2 i = j) → y j = x j
    · by_cases hyc : y ⟨c, hc⟩ = true
      · rw [ite_eq_left h1, ite_eq_left hyc, ite_eq_left (hiff.mpr ⟨h1, hyc⟩)]
        refine congrArg₂ (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ?_ ?_
        · funext i; fin_cases i; simp [hw1_0]
        · funext i; fin_cases i; simp [hw1_0]
      · rw [ite_eq_left h1, ite_eq_right hyc, ite_eq_right (fun h => hyc (hiff.mp h).2)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mp h).1)]

/-! ### Exact Single-Qubit Control Using One Clean Ancilla -/

/-- Exact single-qubit controlled implementation of one gate instruction `g`, controlled on `ctrl`
using one clean ancilla `anc` (which starts in `|0⟩` and is restored to `|0⟩`). -/
def control (ctrl anc : ℕ) (g : QGateCode) : List QGateCode :=
  let c0 := g.2.2.getD 0 0
  let c1 := g.2.2.getD 1 0
  if g.1 == 0 then [cHadamard ctrl g.2.1]
  else if g.1 == 1 then [toffoli ctrl c0 anc, cHadamard anc g.2.1, toffoli ctrl c0 anc]
  else if g.1 == 2 then [cPhaseT ctrl g.2.1]
  else if g.1 == 3 then [cPhaseTDag ctrl g.2.1]
  else if g.1 == 4 then [toffoli ctrl c0 anc, cPhaseT anc g.2.1, toffoli ctrl c0 anc]
  else if g.1 == 5 then [toffoli ctrl c0 anc, cPhaseTDag anc g.2.1, toffoli ctrl c0 anc]
  else if g.1 == 6 then [cnot ctrl g.2.1]
  else if g.1 == 7 then [toffoli ctrl c0 g.2.1]
  else if g.1 == 8 then [toffoli ctrl c0 anc, toffoli anc c1 g.2.1, toffoli ctrl c0 anc]
  else []

/-- Exact single-qubit controlled implementation of a circuit `gs` using one clean ancilla `anc`. -/
def controlList (ctrl anc : ℕ) (gs : List QGateCode) : List QGateCode :=
  gs.flatMap (control ctrl anc)

theorem wellFormed_control {m ctrl anc : ℕ} (hctrl : ctrl < m) (hanc : anc < m)
    (hne : ctrl ≠ anc) {g : QGateCode} (hg : WellFormed m g)
    (hctrl_not : ctrl ∉ g.wires) (hanc_not : anc ∉ g.wires) :
    ∀ g' ∈ control ctrl anc g, WellFormed m g' := by
  match g with
  | (0, t, []) =>
    have ht : t < m := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hctrl_not
    rw [show control ctrl anc (0, t, []) = [cHadamard ctrl t] from rfl]
    rintro g' hg'; rw [List.mem_singleton.mp hg']; exact ⟨hctrl, ht, hctrl_not⟩
  | (2, t, []) =>
    have ht : t < m := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hctrl_not
    rw [show control ctrl anc (2, t, []) = [cPhaseT ctrl t] from rfl]
    rintro g' hg'; rw [List.mem_singleton.mp hg']; exact ⟨hctrl, ht, hctrl_not⟩
  | (3, t, []) =>
    have ht : t < m := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hctrl_not
    rw [show control ctrl anc (3, t, []) = [cPhaseTDag ctrl t] from rfl]
    rintro g' hg'; rw [List.mem_singleton.mp hg']; exact ⟨hctrl, ht, hctrl_not⟩
  | (6, t, []) =>
    have ht : t < m := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hctrl_not
    rw [show control ctrl anc (6, t, []) = [cnot ctrl t] from rfl]
    rintro g' hg'; rw [List.mem_singleton.mp hg']; exact ⟨hctrl, ht, hctrl_not⟩
  | (1, t, [c]) =>
    obtain ⟨hc, ht, hct⟩ := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not hanc_not
    rw [show control ctrl anc (1, t, [c]) =
      [toffoli ctrl c anc, cHadamard anc t, toffoli ctrl c anc] from rfl]
    intro g' hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl
    · exact ⟨hctrl, hc, hanc, hctrl_not.2, hne, Ne.symm hanc_not.2⟩
    · exact ⟨hanc, ht, hanc_not.1⟩
    · exact ⟨hctrl, hc, hanc, hctrl_not.2, hne, Ne.symm hanc_not.2⟩
  | (4, t, [c]) =>
    obtain ⟨hc, ht, hct⟩ := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not hanc_not
    rw [show control ctrl anc (4, t, [c]) =
      [toffoli ctrl c anc, cPhaseT anc t, toffoli ctrl c anc] from rfl]
    intro g' hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl
    · exact ⟨hctrl, hc, hanc, hctrl_not.2, hne, Ne.symm hanc_not.2⟩
    · exact ⟨hanc, ht, hanc_not.1⟩
    · exact ⟨hctrl, hc, hanc, hctrl_not.2, hne, Ne.symm hanc_not.2⟩
  | (5, t, [c]) =>
    obtain ⟨hc, ht, hct⟩ := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not hanc_not
    rw [show control ctrl anc (5, t, [c]) =
      [toffoli ctrl c anc, cPhaseTDag anc t, toffoli ctrl c anc] from rfl]
    intro g' hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl
    · exact ⟨hctrl, hc, hanc, hctrl_not.2, hne, Ne.symm hanc_not.2⟩
    · exact ⟨hanc, ht, hanc_not.1⟩
    · exact ⟨hctrl, hc, hanc, hctrl_not.2, hne, Ne.symm hanc_not.2⟩
  | (7, t, [c]) =>
    obtain ⟨hc, ht, hct⟩ := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not
    rw [show control ctrl anc (7, t, [c]) = [toffoli ctrl c t] from rfl]
    intro g' hg'; rw [List.mem_singleton.mp hg']
    exact ⟨hctrl, hc, ht, hctrl_not.2, hctrl_not.1, hct⟩
  | (8, t, [c₁, c₂]) =>
    obtain ⟨hc₁, hc₂, ht, h12, h1t, h2t⟩ := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not hanc_not
    rw [show control ctrl anc (8, t, [c₁, c₂]) =
      [toffoli ctrl c₁ anc, toffoli anc c₂ t, toffoli ctrl c₁ anc] from rfl]
    intro g' hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl
    · exact ⟨hctrl, hc₁, hanc, hctrl_not.2.1, hne, Ne.symm hanc_not.2.1⟩
    · exact ⟨hanc, hc₂, ht, hanc_not.2.2, hanc_not.1, h2t⟩
    · exact ⟨hctrl, hc₁, hanc, hctrl_not.2.1, hne, Ne.symm hanc_not.2.1⟩
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

theorem wellFormed_controlList {m ctrl anc : ℕ} (hctrl : ctrl < m) (hanc : anc < m)
    (hne : ctrl ≠ anc) {gs : List QGateCode} (hgs : ∀ g ∈ gs, WellFormed m g)
    (hctrl_not : ∀ g ∈ gs, ctrl ∉ g.wires) (hanc_not : ∀ g ∈ gs, anc ∉ g.wires) :
    ∀ g' ∈ controlList ctrl anc gs, WellFormed m g' := by
  intro g' hg'
  obtain ⟨g, hg, hmem⟩ := List.mem_flatMap.mp hg'
  exact wellFormed_control hctrl hanc hne (hgs g hg) (hctrl_not g hg) (hanc_not g hg) g' hmem

private theorem eval_triple_ctrl_oneQubit_ket {m ctrl anc c t : ℕ}
    (hctrl : ctrl < m) (hanc : anc < m) (hc : c < m) (ht : t < m)
    (hne : ctrl ≠ anc) (hctrl_c : ctrl ≠ c) (hctrl_t : ctrl ≠ t)
    (hanc_c : anc ≠ c) (hanc_t : anc ≠ t) (hct : c ≠ t)
    (V : Gate 1) (gTag : QGateCode) (gTagAnc : QGateCode)
    (hTag : toPlacedGate? m gTag = some ⟨2, Gate.controlled V, ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩)
    (hTagAnc : toPlacedGate? m gTagAnc = some ⟨2, Gate.controlled V, ⟨![⟨anc, hanc⟩, ⟨t, ht⟩], by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩)
    (x : Fin m → Bool) (hanc0 : x ⟨anc, hanc⟩ = false) :
    eval m [toffoli ctrl c anc, gTagAnc, toffoli ctrl c anc] (ket x) =
      if x ⟨ctrl, hctrl⟩ then eval m [gTag] (ket x) else ket x := by
  have hstep1 : eval m [toffoli ctrl c anc] (ket x) =
      ket (Function.update x ⟨anc, hanc⟩ (x ⟨ctrl, hctrl⟩ && x ⟨c, hc⟩)) := by
    rw [eval_toffoli_ket hctrl hc hanc hctrl_c hne (Ne.symm hanc_c) x, hanc0, Bool.false_xor]
  have hsplit : [toffoli ctrl c anc, gTagAnc, toffoli ctrl c anc] =
      [toffoli ctrl c anc] ++ [gTagAnc] ++ [toffoli ctrl c anc] := rfl
  rw [hsplit, eval_append, eval_append, hstep1]
  let x' := Function.update x ⟨anc, hanc⟩ (x ⟨ctrl, hctrl⟩ && x ⟨c, hc⟩)
  have hx'anc : x' ⟨anc, hanc⟩ = (x ⟨ctrl, hctrl⟩ && x ⟨c, hc⟩) := by simp [x']
  have hx'c : x' ⟨c, hc⟩ = x ⟨c, hc⟩ := by
    simp [x', Function.update_of_ne (show (⟨c, hc⟩ : Fin m) ≠ ⟨anc, hanc⟩ from
      fun h => hanc_c (congrArg Fin.val h).symm)]
  have hx'ctrl : x' ⟨ctrl, hctrl⟩ = x ⟨ctrl, hctrl⟩ := by
    simp [x', Function.update_of_ne (show (⟨ctrl, hctrl⟩ : Fin m) ≠ ⟨anc, hanc⟩ from
      fun h => hne (congrArg Fin.val h))]
  have hmid : eval m [gTagAnc] (ket x') =
      if x' ⟨anc, hanc⟩ then
        (PlacedGate.mk 1 V ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩).eval (ket x')
      else ket x' := by
    simp only [eval, toCircuit, List.filterMap_cons, hTagAnc, List.filterMap_nil,
      Circuit.eval_cons, Circuit.eval_nil]
    exact eval_controlled_oneQubit_ket hanc ht hanc_t V x'
  have horig : eval m [gTag] (ket x) =
      if x ⟨c, hc⟩ then
        (PlacedGate.mk 1 V ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩).eval (ket x)
      else ket x := by
    simp only [eval, toCircuit, List.filterMap_cons, hTag, List.filterMap_nil,
      Circuit.eval_cons, Circuit.eval_nil]
    exact eval_controlled_oneQubit_ket hc ht hct V x
  rw [hmid, hx'anc, horig]
  cases hxc : x ⟨ctrl, hctrl⟩
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hx'eq : x' = x := by
      simp [x', hxc, hanc0]
    rw [hx'eq, eval_toffoli_ket hctrl hc hanc hctrl_c hne (Ne.symm hanc_c) x, hxc, hanc0]
    simp only [Bool.false_and, Bool.false_xor]
    rw [← hanc0, Function.update_eq_self]
  · simp only [Bool.true_and, ↓reduceIte]
    cases hxcc : x ⟨c, hc⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hx'eq : x' = x := by simp [x', hxcc, hanc0]
      rw [hx'eq, eval_toffoli_ket hctrl hc hanc hctrl_c hne (Ne.symm hanc_c) x, hxc, hxcc, hanc0]
      simp only [Bool.and_false, Bool.false_xor]
      rw [← hanc0, Function.update_eq_self]
    · simp only [↓reduceIte]
      let w1 : Fin 1 ↪ Fin m := ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩
      have hw1_0 : w1 0 = ⟨t, ht⟩ := rfl
      have hV_ket (z : Fin m → Bool) :
          (PlacedGate.mk 1 V w1).eval (ket z) =
            ∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b)
              (fun _ => z ⟨t, ht⟩) • ket (Function.update z ⟨t, ht⟩ b) := by
        ext y
        rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, Fintype.sum_bool]
        by_cases hoff : ∀ j : Fin m, (¬∃ i : Fin 1, w1 i = j) → y j = z j
        · rw [ite_eq_left hoff]
          have hy : y = Function.update z ⟨t, ht⟩ (y ⟨t, ht⟩) := by
            funext j
            by_cases hj : j = ⟨t, ht⟩
            · subst hj; simp
            · rw [Function.update_of_ne hj]
              exact hoff j fun ⟨i, hi⟩ => hj (by fin_cases i; exact (hw1_0 ▸ hi).symm)
          have hne_ft : Function.update z ⟨t, ht⟩ false ≠ Function.update z ⟨t, ht⟩ true :=
            fun h => by have := congrFun h ⟨t, ht⟩; simp at this
          cases hyt : y ⟨t, ht⟩
          · have hyf : y = Function.update z ⟨t, ht⟩ false := hyt ▸ hy
            simp only [hyf, hne_ft, ↓reduceIte, zero_add]
            refine congrArg₂ (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ?_ ?_
            · funext i; fin_cases i; simp [hw1_0]
            · funext i; fin_cases i; simp [hw1_0]
          · have hyt' : y = Function.update z ⟨t, ht⟩ true := hyt ▸ hy
            simp only [hyt', hne_ft.symm, ↓reduceIte, add_zero]
            refine congrArg₂ (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ?_ ?_
            · funext i; fin_cases i; simp [hw1_0]
            · funext i; fin_cases i; simp [hw1_0]
        · rw [ite_eq_right hoff]
          have hne' (b : Bool) : y ≠ Function.update z ⟨t, ht⟩ b := by
            intro h; apply hoff; intro j hj
            have hjt : j ≠ ⟨t, ht⟩ := fun he => hj ⟨0, (hw1_0.trans he.symm)⟩
            rw [h, Function.update_of_ne hjt]
          simp [hne' false, hne' true]
      change eval m [toffoli ctrl c anc] ((PlacedGate.mk 1 V w1).eval (ket x')) =
        (PlacedGate.mk 1 V w1).eval (ket x)
      rw [hV_ket x', hV_ket x, eval_eq_unitaryEquiv, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, ← eval_eq_unitaryEquiv,
        eval_toffoli_ket hctrl hc hanc hctrl_c hne (Ne.symm hanc_c)]
      have hxt : x' ⟨t, ht⟩ = x ⟨t, ht⟩ := by
        simp [x', Function.update_of_ne (show (⟨t, ht⟩ : Fin m) ≠ ⟨anc, hanc⟩ from
          fun h => hanc_t (congrArg Fin.val h).symm)]
      have hfinal :
          Function.update (Function.update x' ⟨t, ht⟩ b) ⟨anc, hanc⟩
            (Function.update x' ⟨t, ht⟩ b ⟨anc, hanc⟩ ^^
              (Function.update x' ⟨t, ht⟩ b ⟨ctrl, hctrl⟩ &&
                Function.update x' ⟨t, ht⟩ b ⟨c, hc⟩)) =
            Function.update x ⟨t, ht⟩ b := by
        funext j
        by_cases hj : j = ⟨anc, hanc⟩
        · subst hj
          have h1 : (⟨anc, hanc⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hanc_t (congrArg Fin.val h)
          have h2 : (⟨ctrl, hctrl⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hctrl_t (congrArg Fin.val h)
          have h3 : (⟨c, hc⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hct (congrArg Fin.val h)
          simp [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, hx'anc, hx'ctrl, hx'c, hxc, hxcc, hanc0]
        · rw [Function.update_of_ne hj]
          by_cases hjt : j = ⟨t, ht⟩
          · subst hjt; simp
          · simp [x', Function.update_of_ne hjt, Function.update_of_ne hj]
      rw [hxt, hfinal]

private theorem eval_control_ket {m ctrl anc : ℕ} (hctrl : ctrl < m) (hanc : anc < m)
    (hne : ctrl ≠ anc) {g : QGateCode} (hg : WellFormed m g)
    (hctrl_not : ctrl ∉ g.wires) (hanc_not : anc ∉ g.wires)
    (x : Fin m → Bool) (hanc0 : x ⟨anc, hanc⟩ = false) :
    eval m (control ctrl anc g) (ket x) =
      if x ⟨ctrl, hctrl⟩ then eval m [g] (ket x) else ket x := by
  match g with
  | (0, t, []) =>
    have ht : t < m := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hctrl_not
    have hcond : ctrl < m ∧ t < m ∧ ctrl ≠ t := ⟨hctrl, ht, hctrl_not⟩
    rw [show control ctrl anc (0, t, []) = [cHadamard ctrl t] from rfl]
    simp only [eval, toCircuit, cHadamard, List.filterMap_cons, toPlacedGate?, dite_eq_left hcond,
      dite_eq_left ht, List.filterMap_nil, Circuit.eval_cons, Circuit.eval_nil]
    exact eval_controlled_oneQubit_ket hctrl ht hctrl_not Gate.hadamard x
  | (2, t, []) =>
    have ht : t < m := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hctrl_not
    have hcond : ctrl < m ∧ t < m ∧ ctrl ≠ t := ⟨hctrl, ht, hctrl_not⟩
    rw [show control ctrl anc (2, t, []) = [cPhaseT ctrl t] from rfl]
    simp only [eval, toCircuit, cPhaseT, List.filterMap_cons, toPlacedGate?, dite_eq_left hcond,
      dite_eq_left ht, List.filterMap_nil, Circuit.eval_cons, Circuit.eval_nil]
    exact eval_controlled_oneQubit_ket hctrl ht hctrl_not Gate.phaseT x
  | (3, t, []) =>
    have ht : t < m := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hctrl_not
    have hcond : ctrl < m ∧ t < m ∧ ctrl ≠ t := ⟨hctrl, ht, hctrl_not⟩
    rw [show control ctrl anc (3, t, []) = [cPhaseTDag ctrl t] from rfl]
    simp only [eval, toCircuit, cPhaseTDag, List.filterMap_cons, toPlacedGate?, dite_eq_left hcond,
      dite_eq_left ht, List.filterMap_nil, Circuit.eval_cons, Circuit.eval_nil]
    exact eval_controlled_oneQubit_ket hctrl ht hctrl_not (star Gate.phaseT) x
  | (1, t, [c]) =>
    have hwf : c < m ∧ t < m ∧ c ≠ t := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not hanc_not
    rw [show control ctrl anc (1, t, [c]) =
      [toffoli ctrl c anc, cHadamard anc t, toffoli ctrl c anc] from rfl]
    have hcondA : anc < m ∧ t < m ∧ anc ≠ t := ⟨hanc, hwf.2.1, hanc_not.1⟩
    exact eval_triple_ctrl_oneQubit_ket hctrl hanc hwf.1 hwf.2.1 hne hctrl_not.2 hctrl_not.1
      hanc_not.2 hanc_not.1 hwf.2.2 Gate.hadamard (1, t, [c]) (cHadamard anc t)
      (by simp only [toPlacedGate?, dite_eq_left hwf])
      (by simp only [cHadamard, toPlacedGate?, dite_eq_left hcondA]) x hanc0
  | (4, t, [c]) =>
    have hwf : c < m ∧ t < m ∧ c ≠ t := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not hanc_not
    rw [show control ctrl anc (4, t, [c]) =
      [toffoli ctrl c anc, cPhaseT anc t, toffoli ctrl c anc] from rfl]
    have hcondA : anc < m ∧ t < m ∧ anc ≠ t := ⟨hanc, hwf.2.1, hanc_not.1⟩
    exact eval_triple_ctrl_oneQubit_ket hctrl hanc hwf.1 hwf.2.1 hne hctrl_not.2 hctrl_not.1
      hanc_not.2 hanc_not.1 hwf.2.2 Gate.phaseT (4, t, [c]) (cPhaseT anc t)
      (by simp only [toPlacedGate?, dite_eq_left hwf])
      (by simp only [cPhaseT, toPlacedGate?, dite_eq_left hcondA]) x hanc0
  | (5, t, [c]) =>
    have hwf : c < m ∧ t < m ∧ c ≠ t := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not hanc_not
    rw [show control ctrl anc (5, t, [c]) =
      [toffoli ctrl c anc, cPhaseTDag anc t, toffoli ctrl c anc] from rfl]
    have hcondA : anc < m ∧ t < m ∧ anc ≠ t := ⟨hanc, hwf.2.1, hanc_not.1⟩
    exact eval_triple_ctrl_oneQubit_ket hctrl hanc hwf.1 hwf.2.1 hne hctrl_not.2 hctrl_not.1
      hanc_not.2 hanc_not.1 hwf.2.2 (star Gate.phaseT) (5, t, [c]) (cPhaseTDag anc t)
      (by simp only [toPlacedGate?, dite_eq_left hwf])
      (by simp only [cPhaseTDag, toPlacedGate?, dite_eq_left hcondA]) x hanc0
  | (6, t, []) =>
    have ht : t < m := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hctrl_not
    rw [show control ctrl anc (6, t, []) = [cnot ctrl t] from rfl]
    change eval m [cnot ctrl t] (ket x) = if x ⟨ctrl, hctrl⟩ then eval m [not t] (ket x) else ket x
    rw [eval_cnot_ket hctrl ht hctrl_not x, eval_not_ket ht x]
    cases hxc : x ⟨ctrl, hctrl⟩ <;> simp
  | (7, t, [c]) =>
    obtain ⟨hc, ht, hct⟩ := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not
    rw [show control ctrl anc (7, t, [c]) = [toffoli ctrl c t] from rfl]
    change eval m [toffoli ctrl c t] (ket x) =
      if x ⟨ctrl, hctrl⟩ then eval m [cnot c t] (ket x) else ket x
    rw [eval_toffoli_ket hctrl hc ht hctrl_not.2 hctrl_not.1 hct x,
      eval_cnot_ket hc ht hct x]
    cases hxc : x ⟨ctrl, hctrl⟩ <;> simp
  | (8, t, [c₁, c₂]) =>
    obtain ⟨hc₁, hc₂, ht, h12, h1t, h2t⟩ := hg
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hctrl_not hanc_not
    rw [show control ctrl anc (8, t, [c₁, c₂]) =
      [toffoli ctrl c₁ anc] ++ [toffoli anc c₂ t] ++ [toffoli ctrl c₁ anc] from rfl]
    rw [eval_append, eval_append,
      eval_toffoli_ket hctrl hc₁ hanc hctrl_not.2.1 hne (Ne.symm hanc_not.2.1) x, hanc0,
      Bool.false_xor,
      eval_toffoli_ket hanc hc₂ ht hanc_not.2.2 hanc_not.1 h2t,
      eval_toffoli_ket hctrl hc₁ hanc hctrl_not.2.1 hne (Ne.symm hanc_not.2.1)]
    change ket _ = if x ⟨ctrl, hctrl⟩ then eval m [toffoli c₁ c₂ t] (ket x) else ket x
    rw [eval_toffoli_ket hc₁ hc₂ ht h12 h1t h2t x]
    have hne_c1_a : (⟨c₁, hc₁⟩ : Fin m) ≠ ⟨anc, hanc⟩ :=
      fun h => hanc_not.2.1 (congrArg Fin.val h).symm
    have hne_c2_a : (⟨c₂, hc₂⟩ : Fin m) ≠ ⟨anc, hanc⟩ :=
      fun h => hanc_not.2.2 (congrArg Fin.val h).symm
    have hne_t_a : (⟨t, ht⟩ : Fin m) ≠ ⟨anc, hanc⟩ := fun h => hanc_not.1 (congrArg Fin.val h).symm
    have hne_ctrl_a : (⟨ctrl, hctrl⟩ : Fin m) ≠ ⟨anc, hanc⟩ := fun h => hne (congrArg Fin.val h)
    have hne_ctrl_t : (⟨ctrl, hctrl⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hctrl_not.1 (congrArg Fin.val h)
    have hne_c1_t : (⟨c₁, hc₁⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => h1t (congrArg Fin.val h)
    cases hxc : x ⟨ctrl, hctrl⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext j
      by_cases hja : j = ⟨anc, hanc⟩
      · subst hja; simp [Function.update_self, Function.update_of_ne hne_t_a.symm,
          Function.update_of_ne hne_ctrl_t, Function.update_of_ne hne_ctrl_a, hxc, hanc0]
      · by_cases hjt : j = ⟨t, ht⟩
        · subst hjt; simp [Function.update_self, Function.update_of_ne hne_t_a]
        · simp [Function.update_of_ne hja]
    · simp only [Bool.true_and, ↓reduceIte]
      congr 1; funext j
      by_cases hja : j = ⟨anc, hanc⟩
      · subst hja
        simp [Function.update_self, Function.update_of_ne hne_t_a.symm,
          Function.update_of_ne hne_ctrl_t, Function.update_of_ne hne_ctrl_a,
          Function.update_of_ne hne_c1_t, Function.update_of_ne hne_c1_a, hxc, hanc0]
      · by_cases hjt : j = ⟨t, ht⟩
        · subst hjt
          simp [Function.update_self, Function.update_of_ne hne_t_a,
            Function.update_of_ne hne_c2_a]
        · simp [Function.update_of_ne hja, Function.update_of_ne hjt]
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

/-- Exact controlled circuit execution on a basis state `|x⟩` with clean ancilla `x anc = false`. -/
theorem eval_controlList_ket {m ctrl anc : ℕ} (hctrl : ctrl < m) (hanc : anc < m)
    (hne : ctrl ≠ anc) {gs : List QGateCode} (hgs : ∀ g ∈ gs, WellFormed m g)
    (hctrl_not : ∀ g ∈ gs, ctrl ∉ g.wires) (hanc_not : ∀ g ∈ gs, anc ∉ g.wires)
    (x : Fin m → Bool) (hanc0 : x ⟨anc, hanc⟩ = false) :
    eval m (controlList ctrl anc gs) (ket x) =
      if x ⟨ctrl, hctrl⟩ then eval m gs (ket x) else ket x := by
  induction gs generalizing x with
  | nil => simp [controlList]
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hgs' := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    have hc_g := hctrl_not g (List.mem_cons_self ..)
    have hc_gs := fun g' hg' => hctrl_not g' (List.mem_cons_of_mem _ hg')
    have ha_g := hanc_not g (List.mem_cons_self ..)
    have ha_gs := fun g' hg' => hanc_not g' (List.mem_cons_of_mem _ hg')
    rw [controlList, List.flatMap_cons, eval_append,
      eval_control_ket hctrl hanc hne hg hc_g ha_g x hanc0]
    cases hxc : x ⟨ctrl, hctrl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := ih hgs' hc_gs ha_gs x hanc0
      simpa [controlList, hxc] using hih
    · simp only [↓reduceIte]
      have hcons : g :: gs = [g] ++ gs := rfl
      rw [hcons, eval_append]
      let φ := eval m [g] (ket x)
      have hφ_sum : φ = ∑ y : Fin m → Bool, φ.ofLp y • ket y := (sum_smul_ket φ).symm
      change eval m (controlList ctrl anc gs) φ = eval m gs φ
      rw [hφ_sum, eval_eq_unitaryEquiv, eval_eq_unitaryEquiv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, map_smul, ← eval_eq_unitaryEquiv, ← eval_eq_unitaryEquiv]
      by_cases hy0 : φ.ofLp y = 0
      · simp [hy0]
      · have hyc : y ⟨ctrl, hctrl⟩ = true := by
          by_contra hne'
          have hzero := unitary_eq_zero_of_not_mem_wires (gs := [g]) (j := ⟨ctrl, hctrl⟩)
            (y := y) (x := x)
            (fun g' hg' => by rw [List.mem_singleton.mp hg']; exact hc_g) (by simp [hxc, hne'])
          have heq : φ.ofLp y = (unitary m [g] : Matrix _ _ ℂ) y x := by
            simp [φ, eval, unitary, Circuit.eval_ket_apply]
          exact hy0 (heq.trans hzero)
        have hya : y ⟨anc, hanc⟩ = false := by
          by_contra hne'
          have hzero := unitary_eq_zero_of_not_mem_wires (gs := [g]) (j := ⟨anc, hanc⟩)
            (y := y) (x := x)
            (fun g' hg' => by rw [List.mem_singleton.mp hg']; exact ha_g) (by simp [hanc0, hne'])
          have heq : φ.ofLp y = (unitary m [g] : Matrix _ _ ℂ) y x := by
            simp [φ, eval, unitary, Circuit.eval_ket_apply]
          exact hy0 (heq.trans hzero)
        have hih := ih hgs' hc_gs ha_gs y hya
        simp only [hyc, ↓reduceIte] at hih
        rw [hih]

/-! ### Wire Renumbering and Register Embedding -/

/-- Renumber every wire in a gate instruction by `f : ℕ → ℕ`. -/
def mapWires (f : ℕ → ℕ) (g : QGateCode) : QGateCode :=
  (g.1, f g.2.1, g.2.2.map f)

theorem wellFormed_mapWires {m N : ℕ} {f : ℕ → ℕ}
    (hbound : ∀ i < m, f i < N) (hinj : ∀ i < m, ∀ j < m, f i = f j → i = j)
    {g : QGateCode} (hg : WellFormed m g) :
    WellFormed N (mapWires f g) := by
  match g with
  | (0, t, []) | (2, t, []) | (3, t, []) | (6, t, []) =>
    exact hbound t hg
  | (1, t, [c]) | (4, t, [c]) | (5, t, [c]) | (7, t, [c]) =>
    exact ⟨hbound c hg.1, hbound t hg.2.1, fun h => hg.2.2 (hinj c hg.1 t hg.2.1 h)⟩
  | (8, t, [c₁, c₂]) =>
    exact ⟨hbound c₁ hg.1, hbound c₂ hg.2.1, hbound t hg.2.2.1,
      fun h => hg.2.2.2.1 (hinj c₁ hg.1 c₂ hg.2.1 h),
      fun h => hg.2.2.2.2.1 (hinj c₁ hg.1 t hg.2.2.1 h),
      fun h => hg.2.2.2.2.2 (hinj c₂ hg.2.1 t hg.2.2.1 h)⟩
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

private theorem toPlacedGate?_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (f : ℕ → ℕ)
    (hf : ∀ i : Fin m, f i.1 = (e i).1) {g : QGateCode} (hg : WellFormed m g) :
    toPlacedGate? N (mapWires f g) = (toPlacedGate? m g).map (PlacedGate.mapWires e) := by
  have hlt (i : ℕ) (hi : i < m) : f i < N := by
    rw [hf ⟨i, hi⟩]; exact (e ⟨i, hi⟩).2
  have hne (i j : ℕ) (hi : i < m) (hj : j < m) (h : i ≠ j) : f i ≠ f j := by
    intro heq
    rw [hf ⟨i, hi⟩, hf ⟨j, hj⟩] at heq
    exact h (congrArg Fin.val (e.injective (Fin.ext heq)))
  match g with
  | (0, t, []) =>
    have ht : t < m := hg
    simp only [mapWires, List.map_nil, toPlacedGate?, ht, hlt t ht, ↓reduceDIte, Option.map_some,
      PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i; exact hf ⟨t, ht⟩
  | (1, t, [c]) =>
    have horig : c < m ∧ t < m ∧ c ≠ t := hg
    obtain ⟨hc, ht, hct⟩ := hg
    have hcond : f c < N ∧ f t < N ∧ f c ≠ f t := ⟨hlt c hc, hlt t ht, hne c t hc ht hct⟩
    simp only [mapWires, List.map_cons, List.map_nil, toPlacedGate?, dite_eq_left horig,
      dite_eq_left hcond, Option.map_some, PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i <;> [exact hf ⟨c, hc⟩; exact hf ⟨t, ht⟩]
  | (2, t, []) =>
    have ht : t < m := hg
    simp only [mapWires, List.map_nil, toPlacedGate?, ht, hlt t ht, ↓reduceDIte, Option.map_some,
      PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i; exact hf ⟨t, ht⟩
  | (3, t, []) =>
    have ht : t < m := hg
    simp only [mapWires, List.map_nil, toPlacedGate?, ht, hlt t ht, ↓reduceDIte, Option.map_some,
      PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i; exact hf ⟨t, ht⟩
  | (4, t, [c]) =>
    have horig : c < m ∧ t < m ∧ c ≠ t := hg
    obtain ⟨hc, ht, hct⟩ := hg
    have hcond : f c < N ∧ f t < N ∧ f c ≠ f t := ⟨hlt c hc, hlt t ht, hne c t hc ht hct⟩
    simp only [mapWires, List.map_cons, List.map_nil, toPlacedGate?, dite_eq_left horig,
      dite_eq_left hcond, Option.map_some, PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i <;> [exact hf ⟨c, hc⟩; exact hf ⟨t, ht⟩]
  | (5, t, [c]) =>
    have horig : c < m ∧ t < m ∧ c ≠ t := hg
    obtain ⟨hc, ht, hct⟩ := hg
    have hcond : f c < N ∧ f t < N ∧ f c ≠ f t := ⟨hlt c hc, hlt t ht, hne c t hc ht hct⟩
    simp only [mapWires, List.map_cons, List.map_nil, toPlacedGate?, dite_eq_left horig,
      dite_eq_left hcond, Option.map_some, PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i <;> [exact hf ⟨c, hc⟩; exact hf ⟨t, ht⟩]
  | (6, t, []) =>
    have ht : t < m := hg
    simp only [mapWires, List.map_nil, toPlacedGate?, ht, hlt t ht, ↓reduceDIte, Option.map_some,
      PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i; exact hf ⟨t, ht⟩
  | (7, t, [c]) =>
    have horig : c < m ∧ t < m ∧ c ≠ t := hg
    obtain ⟨hc, ht, hct⟩ := hg
    have hcond : f c < N ∧ f t < N ∧ f c ≠ f t := ⟨hlt c hc, hlt t ht, hne c t hc ht hct⟩
    simp only [mapWires, List.map_cons, List.map_nil, toPlacedGate?, dite_eq_left horig,
      dite_eq_left hcond, Option.map_some, PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i <;> [exact hf ⟨c, hc⟩; exact hf ⟨t, ht⟩]
  | (8, t, [c₁, c₂]) =>
    have horig : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t := hg
    obtain ⟨hc₁, hc₂, ht, h12, h1t, h2t⟩ := hg
    have hcond : f c₁ < N ∧ f c₂ < N ∧ f t < N ∧ f c₁ ≠ f c₂ ∧ f c₁ ≠ f t ∧ f c₂ ≠ f t :=
      ⟨hlt c₁ hc₁, hlt c₂ hc₂, hlt t ht, hne c₁ c₂ hc₁ hc₂ h12, hne c₁ t hc₁ ht h1t,
        hne c₂ t hc₂ ht h2t⟩
    simp only [mapWires, List.map_cons, List.map_nil, toPlacedGate?, dite_eq_left horig,
      dite_eq_left hcond, Option.map_some, PlacedGate.mapWires, Option.some.injEq]
    congr 1; ext i; fin_cases i <;> [exact hf ⟨c₁, hc₁⟩; exact hf ⟨c₂, hc₂⟩; exact hf ⟨t, ht⟩]
  | (0, _, _ :: _) | (1, _, []) | (1, _, _ :: _ :: _)
  | (2, _, _ :: _) | (3, _, _ :: _)
  | (4, _, []) | (4, _, _ :: _ :: _) | (5, _, []) | (5, _, _ :: _ :: _)
  | (6, _, _ :: _) | (7, _, []) | (7, _, _ :: _ :: _)
  | (8, _, []) | (8, _, [_]) | (8, _, _ :: _ :: _ :: _)
  | (_ + 9, _, _) => exact False.elim hg

/-- Wire-renumbered gate codes denote `Circuit.mapWires e` on `toCircuit m gs`. -/
theorem toCircuit_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (f : ℕ → ℕ)
    (hf : ∀ i : Fin m, f i.1 = (e i).1) {gs : List QGateCode}
    (hgs : ∀ g ∈ gs, WellFormed m g) :
    toCircuit N (gs.map (mapWires f)) = Circuit.mapWires e (toCircuit m gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hgs' := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hg)
    have hmapped := toPlacedGate?_mapWires e f hf hg
    rw [hpg, Option.map_some] at hmapped
    simp only [toCircuit, List.map_cons, List.filterMap_cons, hmapped, hpg, Circuit.mapWires]
    exact congrArg _ (ih hgs')

/-- Evaluating a wire-renumbered circuit on a basis state `|x⟩` applies the small circuit on the
embedded wires `e` and leaves all other wires equal to `x`. -/
theorem eval_mapWires_ket {m N : ℕ} (e : Fin m ↪ Fin N) (f : ℕ → ℕ)
    (hf : ∀ i : Fin m, f i.1 = (e i).1) {gs : List QGateCode}
    (hgs : ∀ g ∈ gs, WellFormed m g) (x : Fin N → Bool) :
    eval N (gs.map (mapWires f)) (ket x) =
      ∑ z : Fin m → Bool, (eval m gs (ket (x ∘ e))).ofLp z • ket (glue e z x) := by
  rw [eval, toCircuit_mapWires e f hf hgs]
  ext y
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : AgreeOff e y x
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single (y ∘ e)
      (fun z _ hz => ite_eq_right fun hy => hz (by rw [hy, glue_comp]))
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    rw [ite_eq_left (glue_comp_of_agreeOff h).symm, eval, Circuit.eval_ket_apply]
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun z _ => ite_eq_right fun hy => h ?_).symm
    rw [hy]
    exact agreeOff_glue e z x

/-- `reverseInv` preserves gate-list length. -/
theorem length_reverseInv (gs : List QGateCode) : (reverseInv gs).length = gs.length := by
  simp [reverseInv]

/-- `mapWires f` maps every wire in `g.wires` by `f`. -/
theorem wires_mapWires (f : ℕ → ℕ) (g : QGateCode) : (mapWires f g).wires = g.wires.map f := by
  rfl

end QGateCode

/-! ### Polynomial-Time Uniformity of Gate Code Combinators -/

/-- `QGateCode.inv` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_inv :
    ComputableInPolyTime QGateCode.inv encQGateCode encQGateCode := by
  unfold QGateCode.inv
  fun_prop

/-- `QGateCode.reverseInv` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reverseInv :
    ComputableInPolyTime QGateCode.reverseInv (encList encQGateCode) (encList encQGateCode) := by
  unfold QGateCode.reverseInv
  fun_prop

/-- `QGateCode.control` is computable in polynomial time from `(ctrl, anc, g)`. -/
theorem computableInPolyTime_control :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × QGateCode => QGateCode.control p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encQGateCode) (encList encQGateCode) := by
  unfold QGateCode.control QGateCode.cHadamard QGateCode.cPhaseT QGateCode.cPhaseTDag
    QGateCode.cnot QGateCode.toffoli
  have hc0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × QGateCode => p.2.2.2.getD 0 0)
      (encPair (encPair encUnary encUnary) encQGateCode) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hc1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × QGateCode => p.2.2.2.getD 1 0)
      (encPair (encPair encUnary encUnary) encQGateCode) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  fun_prop

/-- `QGateCode.controlList` is computable in polynomial time. -/
theorem computableInPolyTime_controlList {γ : Type} {enc : γ ↪ List Bool}
    {ctrl anc : γ → ℕ} {gs : γ → List QGateCode}
    (hctrl : ComputableInPolyTime ctrl enc encUnary)
    (hanc : ComputableInPolyTime anc enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encQGateCode)) :
    ComputableInPolyTime (fun x => QGateCode.controlList (ctrl x) (anc x) (gs x))
      enc (encList encQGateCode) := by
  unfold QGateCode.controlList
  exact ComputableInPolyTime.flatMapWith (par := fun x => (ctrl x, anc x))
    computableInPolyTime_control (by fun_prop) hgs

/-- Mapping wires of a polynomial-time circuit family by a polynomial-time wire map is
computable in polynomial time. -/
theorem computableInPolyTime_mapWires {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → ℕ → ℕ} {gs : γ → List QGateCode}
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair enc encUnary) encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encQGateCode)) :
    ComputableInPolyTime (fun x => (gs x).map (QGateCode.mapWires (f x)))
      enc (encList encQGateCode) := by
  have hgate : ComputableInPolyTime
      (fun p : γ × QGateCode => QGateCode.mapWires (f p.1) p.2)
      (encPair enc encQGateCode) encQGateCode := by
    unfold QGateCode.mapWires
    have hcs : ComputableInPolyTime
        (fun p : γ × QGateCode => p.2.2.2.map (f p.1))
        (encPair enc encQGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith hf (by fun_prop) (by fun_prop)
    fun_prop
  exact ComputableInPolyTime.mapWithInput hgs hgate

/-- Building a Hadamard gate code on a polynomial-time wire index is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_hadamard {γ : Type} {enc : γ ↪ List Bool} {t : γ → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => QGateCode.hadamard (t x)) enc encQGateCode := by
  unfold QGateCode.hadamard; fun_prop

/-- Building a Pauli-X (`not`) gate code on a polynomial-time wire index is computable in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_not {γ : Type} {enc : γ ↪ List Bool} {t : γ → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => QGateCode.not (t x)) enc encQGateCode := by
  unfold QGateCode.not; fun_prop

/-- Building a CNOT gate code on polynomial-time control and target indices is computable in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cnot {γ : Type} {enc : γ ↪ List Bool} {c t : γ → ℕ}
    (hc : ComputableInPolyTime c enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => QGateCode.cnot (c x) (t x)) enc encQGateCode := by
  unfold QGateCode.cnot; fun_prop

/-- Building a Toffoli gate code on polynomial-time control and target indices is computable in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toffoli {γ : Type} {enc : γ ↪ List Bool} {c₁ c₂ t : γ → ℕ}
    (hc₁ : ComputableInPolyTime c₁ enc encUnary) (hc₂ : ComputableInPolyTime c₂ enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => QGateCode.toffoli (c₁ x) (c₂ x) (t x)) enc encQGateCode := by
  unfold QGateCode.toffoli; fun_prop

end Papers.arxiv_2404_13699
