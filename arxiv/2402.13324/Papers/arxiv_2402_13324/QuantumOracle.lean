module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantum Oracle Algorithms and State Generators

This module defines a uniform polynomial-time hybrid quantum oracle machine model over
`Cslib.Quantum.Qubits` and `Cslib.Quantum.PhaseGateCode`, parameterized by an arbitrary family
of unitary quantum oracles `QuantumOracle := (k : ℕ) → Cslib.Quantum.Gate k`, together with:

* `QOp` and `QUnitaryOp`: elementary quantum gate, unitary oracle call, computational-basis
  measurement, and no-op instructions with polynomial-time binary encodings.
* `QPTStateGenerator`: polynomial-time uniform pure-state quantum oracle circuit generators
  producing clean `n`-qubit states.
* `stateTensorPow`: `t`-fold tensor power of an `n`-qubit state, with exact norm and Lipschitz
  perturbation bounds.
* `QPTAlgorithm`: polynomial-time uniform transcript-driven hybrid quantum oracle algorithms
  with purified branch semantics (`evalBranch`), exact norm conservation, output `PMF`,
  acceptance probability, countability, and the telescoping query-disturbance bound.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Quantum oracles and elementary wire placement -/

/-- A quantum oracle supplies a `k`-qubit unitary operator for each arity `k : ℕ`. -/
abbrev QuantumOracle := (k : ℕ) → Gate k

/-- The trivial (identity) quantum oracle, recovering unrelativized quantum computation. -/
noncomputable def trivialOracle : QuantumOracle := fun _ => 1

@[simp]
theorem trivialOracle_apply (k : ℕ) : trivialOracle k = 1 := by
  rfl

/-- Convert a duplicate-free list of valid wire indices into an embedding
`Fin wires.length ↪ Fin w`. -/
def wiresEmb {w : ℕ} (wires : List ℕ) (hnd : wires.Nodup) (hlt : ∀ i ∈ wires, i < w) :
    Fin wires.length ↪ Fin w :=
  ⟨fun i => ⟨wires[i.val], hlt _ (List.getElem_mem i.isLt)⟩, by
    intro i j hij
    have hval : wires[i.val] = wires[j.val] := congrArg Fin.val hij
    exact (List.nodup_iff_injective_getElem.mp hnd) hval⟩

@[simp]
theorem wiresEmb_apply {w : ℕ} (wires : List ℕ) (hnd : wires.Nodup) (hlt : ∀ i ∈ wires, i < w)
    (i : Fin wires.length) :
    (wiresEmb wires hnd hlt i).val = wires[i.val] := by
  rfl

/-- Placed unitary oracle gate on `wires`, returning `none` when `wires` has duplicates or
out-of-range indices. -/
noncomputable def oraclePlacedGate? (O : QuantumOracle) (w : ℕ) (wires : List ℕ) :
    Option (PlacedGate w) :=
  if h : wires.Nodup ∧ ∀ i ∈ wires, i < w then
    some ⟨wires.length, O wires.length, wiresEmb wires h.1 h.2⟩
  else none

/-- Apply the quantum oracle `O` on `wires` as a linear isometric equivalence of `Qubits w`.
Malformed wire lists act as the identity. -/
noncomputable def applyOracle (O : QuantumOracle) (w : ℕ) (wires : List ℕ) :
    Qubits w ≃ₗᵢ[ℂ] Qubits w :=
  match oraclePlacedGate? O w wires with
  | some g => g.eval
  | none => LinearIsometryEquiv.refl ℂ (Qubits w)

theorem applyOracle_eq_of_nodup_lt (O : QuantumOracle) {w : ℕ} {wires : List ℕ}
    (hnd : wires.Nodup) (hlt : ∀ i ∈ wires, i < w) :
    applyOracle O w wires =
      (PlacedGate.mk wires.length (O wires.length) (wiresEmb wires hnd hlt)).eval := by
  unfold applyOracle oraclePlacedGate?
  split_ifs with h
  · rfl
  · exact absurd ⟨hnd, hlt⟩ h

theorem applyOracle_eq_refl_of_not (O : QuantumOracle) {w : ℕ} {wires : List ℕ}
    (h : ¬ (wires.Nodup ∧ ∀ i ∈ wires, i < w)) :
    applyOracle O w wires = LinearIsometryEquiv.refl ℂ (Qubits w) := by
  unfold applyOracle oraclePlacedGate?
  split_ifs
  rfl

theorem applyOracle_embedState (O : QuantumOracle) {w W : ℕ} (hw : w ≤ W) {wires : List ℕ}
    (hnd : wires.Nodup) (hlt : ∀ i ∈ wires, i < w) (z : Fin W → Bool) (v : Qubits w) :
    applyOracle O W wires (embedState (blockEmb 0 (by simpa using hw)) z v) =
      embedState (blockEmb 0 (by simpa using hw)) z (applyOracle O w wires v) := by
  have hltW : ∀ i ∈ wires, i < W := fun i hi => lt_of_lt_of_le (hlt i hi) hw
  rw [applyOracle_eq_of_nodup_lt O hnd hltW, applyOracle_eq_of_nodup_lt O hnd hlt]
  let g : PlacedGate w := ⟨wires.length, O wires.length, wiresEmb wires hnd hlt⟩
  have hmap : PlacedGate.mk wires.length (O wires.length) (wiresEmb wires hnd hltW) =
      g.mapWires (blockEmb 0 (by simpa using hw)) := by
    simp only [g, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    ext i
    rfl
  rw [hmap]
  have hcirc := Circuit.eval_mapWires_embedState [g] (blockEmb 0 (by simpa using hw)) z v
  simpa [Circuit.mapWires] using hcirc

/-- Apply an elementary phase-gate code on `w` qubits; malformed codes act as the identity. -/
noncomputable def applyPhaseGate (w : ℕ) (g : PhaseGateCode) : Qubits w ≃ₗᵢ[ℂ] Qubits w :=
  match g.toPlacedGate? w with
  | some p => p.eval
  | none => LinearIsometryEquiv.refl ℂ (Qubits w)

theorem applyPhaseGate_eq_of_some {w : ℕ} {g : PhaseGateCode} {p : PlacedGate w}
    (hp : g.toPlacedGate? w = some p) : applyPhaseGate w g = p.eval := by
  simp [applyPhaseGate, hp]

theorem applyPhaseGate_eq_refl_of_none {w : ℕ} {g : PhaseGateCode}
    (hp : g.toPlacedGate? w = none) :
    applyPhaseGate w g = LinearIsometryEquiv.refl ℂ (Qubits w) := by
  simp [applyPhaseGate, hp]

theorem applyPhaseGate_embedState {w W : ℕ} (hw : w ≤ W) {g : PhaseGateCode}
    (hg : g.WellFormed w) (z : Fin W → Bool) (v : Qubits w) :
    applyPhaseGate W g (embedState (blockEmb 0 (by simpa using hw)) z v) =
      embedState (blockEmb 0 (by simpa using hw)) z (applyPhaseGate w g v) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hg)
  have hpW : g.toPlacedGate? W = some (p.mapWires (blockEmb 0 (by simpa using hw))) := by
    rcases g with ⟨flag, hflag, t, cs⟩
    cases flag
    · simp only [PhaseGateCode.toPlacedGate?] at hp ⊢
      have hshift := GateCode.toPlacedGate?_shift (o := 0) (N := W) (by omega) hg
      rw [GateCode.shift_zero, hp, Option.map_some] at hshift
      convert hshift using 2
    · rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩
      · simp only [PhaseGateCode.toPlacedGate?] at hp ⊢
        obtain ⟨ht, heq⟩ := Option.dite_none_right_eq_some.mp hp
        cases heq
        have htW : t < W := lt_of_lt_of_le ht hw
        split_ifs
        simp only [Option.some.injEq, PlacedGate.mapWires_ctrlPhase]
        congr 1
        ext i
        fin_cases i
        rfl
      · simp only [PhaseGateCode.toPlacedGate?] at hp ⊢
        obtain ⟨hct, heq⟩ := Option.dite_none_right_eq_some.mp hp
        cases heq
        have hctW : c < W ∧ t < W ∧ c ≠ t :=
          ⟨lt_of_lt_of_le hct.1 hw, lt_of_lt_of_le hct.2.1 hw, hct.2.2⟩
        split_ifs
        simp only [Option.some.injEq, PlacedGate.mapWires_ctrlPhase]
        congr 1
        ext i
        fin_cases i <;> rfl
      · simp [PhaseGateCode.toPlacedGate?] at hp
  rw [applyPhaseGate_eq_of_some hpW, applyPhaseGate_eq_of_some hp]
  have hcirc := Circuit.eval_mapWires_embedState [p] (blockEmb 0 (by simpa using hw)) z v
  simpa [Circuit.mapWires] using hcirc

/-- Action of a Pauli-`X` (`NOT`) phase-gate code on a computational basis state. -/
theorem applyPhaseGate_not_ket {w i : ℕ} (hi : i < w) (x : Fin w → Bool) :
    applyPhaseGate w (false, false, i, []) (ket x) =
      ket (Function.update x ⟨i, hi⟩ !(x ⟨i, hi⟩)) := by
  have hp : GateCode.toPlacedGate? w (false, i, []) =
      some ⟨1, Gate.not, ⟨![⟨i, hi⟩], fun a b _ => Subsingleton.elim a b⟩⟩ := by
    simp [GateCode.toPlacedGate?, hi]
  have hp' : PhaseGateCode.toPlacedGate? w (false, false, i, []) =
      some ⟨1, Gate.not, ⟨![⟨i, hi⟩], fun a b _ => Subsingleton.elim a b⟩⟩ := hp
  rw [applyPhaseGate_eq_of_some hp']
  have h := GateCode.eval_toPlacedGate_ket (m := w) (t := i) (cs := []) hp hi x
  simpa using h

/-- Action of a `CNOT` phase-gate code `(false, false, t, [c])` on a computational basis state. -/
theorem applyPhaseGate_cnot_ket {w c t : ℕ} (hc : c < w) (ht : t < w) (hct : c ≠ t)
    (x : Fin w → Bool) :
    applyPhaseGate w (false, false, t, [c]) (ket x) =
      ket (Function.update x ⟨t, ht⟩ (if x ⟨c, hc⟩ then !(x ⟨t, ht⟩) else x ⟨t, ht⟩)) := by
  have hp : GateCode.toPlacedGate? w (false, t, [c]) =
      some ⟨2, Gate.cnot, ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | rfl | (simp [Fin.ext_iff] at hab; omega)⟩⟩ := by
    simp [GateCode.toPlacedGate?, hc, ht, hct]
  have hp' : PhaseGateCode.toPlacedGate? w (false, false, t, [c]) =
      some ⟨2, Gate.cnot, ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | rfl | (simp [Fin.ext_iff] at hab; omega)⟩⟩ := hp
  rw [applyPhaseGate_eq_of_some hp']
  have h := GateCode.eval_toPlacedGate_ket (m := w) (t := t) (cs := [c]) hp ht x
  rw [h]
  simp only [List.all_cons, List.all_nil, Bool.and_true, List.getD, List.getElem?_ofFn, hc,
    ↓reduceDIte, Option.getD_some]
  cases x ⟨c, hc⟩ <;> simp

/-- Action of a Hadamard gate code `(false, true, i, [])` on a computational basis state. -/
theorem applyPhaseGate_hadamard_ket {w i : ℕ} (hi : i < w) (x : Fin w → Bool) :
    applyPhaseGate w (false, true, i, []) (ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (ket (Function.update x ⟨i, hi⟩ false) +
        (if x ⟨i, hi⟩ then (-1 : ℂ) else 1) • ket (Function.update x ⟨i, hi⟩ true)) := by
  let A : Fin 1 ↪ Fin w := ⟨![⟨i, hi⟩], fun a b _ => Subsingleton.elim a b⟩
  let g : PlacedGate w := ⟨1, Gate.hadamard, A⟩
  have hp : PhaseGateCode.toPlacedGate? w (false, true, i, []) = some g := by
    simp [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?, hi, g, A]
  rw [applyPhaseGate_eq_of_some hp]
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  dsimp only [g]
  by_cases hoff : ∀ j : Fin w, (¬ ∃ k : Fin 1, A k = j) → y j = x j
  · rw [ite_eq_left hoff, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply, ket_apply,
      Gate.hadamard_apply]
    have hy_eq : ∀ b : Bool, y = Function.update x ⟨i, hi⟩ b ↔ y ⟨i, hi⟩ = b := fun b => by
      constructor
      · intro h; rw [h]; simp
      · intro h
        funext j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; simpa using h
        · rw [Function.update_of_ne hj]
          exact hoff j (by rintro ⟨k, hk⟩; fin_cases k; exact hj hk.symm)
    simp only [hy_eq false, hy_eq true]
    have hcomp_y : (y ∘ A) 0 = y ⟨i, hi⟩ := rfl
    have hcomp_x : (x ∘ A) 0 = x ⟨i, hi⟩ := rfl
    rw [hcomp_y, hcomp_x]
    cases y ⟨i, hi⟩ <;> cases x ⟨i, hi⟩ <;> simp
  · rw [ite_eq_right hoff, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
    have hne : ∀ b : Bool, y ≠ Function.update x ⟨i, hi⟩ b := fun b heq => by
      apply hoff
      intro j hj
      have hji : j ≠ ⟨i, hi⟩ := fun h => hj ⟨0, h.symm⟩
      rw [heq, Function.update_of_ne hji]
    simp [hne false, hne true]

/-- Action of a single-qubit phase gate `S` (`inv = false`) or `S†` (`inv = true`) on `|x⟩`. -/
theorem applyPhaseGate_ctrlPhase_ket {w i : ℕ} (inv : Bool) (hi : i < w) (x : Fin w → Bool) :
    applyPhaseGate w (true, inv, i, []) (ket x) =
      (if x ⟨i, hi⟩ then (bif inv then -Complex.I else Complex.I) else 1) • ket x := by
  let A : Fin 1 ↪ Fin w := ⟨![⟨i, hi⟩], fun a b _ => Subsingleton.elim a b⟩
  have hp : PhaseGateCode.toPlacedGate? w (true, inv, i, []) =
      some (PlacedGate.ctrlPhase inv A) := by
    simp [PhaseGateCode.toPlacedGate?, hi, A]
  rw [applyPhaseGate_eq_of_some hp, PlacedGate.eval_ctrlPhase_ket]
  have hiff : (∀ k : Fin 1, x (A k) = true) ↔ x ⟨i, hi⟩ = true := by
    constructor
    · intro h; exact h 0
    · intro h k; fin_cases k; exact h
  simp only [hiff]

/-- Project an `w`-qubit state onto outcome `b` of measuring qubit `wire` in the computational
basis. Out-of-range wires deterministically produce outcome `false` and leave the state fixed. -/
noncomputable def projectWire (w wire : ℕ) (b : Bool) : Qubits w →ₗ[ℂ] Qubits w where
  toFun ψ :=
    if h : wire < w then
      WithLp.toLp 2 fun z => if z ⟨wire, h⟩ = b then ψ.ofLp z else 0
    else if b = false then ψ else 0
  map_add' ψ φ := by
    split_ifs with h hb
    · ext z
      simp only [WithLp.ofLp_add, Pi.add_apply]
      split_ifs <;> simp
    · rfl
    · simp
  map_smul' c ψ := by
    split_ifs with h hb
    · ext z
      simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs <;> simp
    · rfl
    · simp

/-- Coordinate formula for `projectWire` on a valid wire index. -/
theorem projectWire_ofLp_of_lt {w wire : ℕ} (h : wire < w) (b : Bool) (ψ : Qubits w)
    (z : Fin w → Bool) :
    (projectWire w wire b ψ).ofLp z = if z ⟨wire, h⟩ = b then ψ.ofLp z else 0 := by
  simp [projectWire, h]

theorem projectWire_of_ge {w wire : ℕ} (h : w ≤ wire) (b : Bool) (ψ : Qubits w) :
    projectWire w wire b ψ = if b = false then ψ else 0 := by
  simp [projectWire, not_lt.mpr h]

theorem projectWire_ket {w wire : ℕ} (h : wire < w) (b : Bool) (x : Fin w → Bool) :
    projectWire w wire b (ket x) = if x ⟨wire, h⟩ = b then ket x else 0 := by
  ext z
  rw [projectWire_ofLp_of_lt h]
  by_cases hzx : z = x
  · subst hzx; split_ifs <;> simp
  · split_ifs <;> simp [hzx]

theorem projectWire_embedState {w W wire : ℕ} (hw : w ≤ W) (hwire : wire < w) (b : Bool)
    (z : Fin W → Bool) (v : Qubits w) :
    projectWire W wire b (embedState (blockEmb 0 (by simpa using hw)) z v) =
      embedState (blockEmb 0 (by simpa using hw)) z (projectWire w wire b v) := by
  ext y
  have hwireW : wire < W := lt_of_lt_of_le hwire hw
  rw [projectWire_ofLp_of_lt hwireW, embedState_apply, embedState_apply]
  by_cases hy : AgreeOff (blockEmb 0 (by simpa using hw)) y z
  · simp only [hy, ↓reduceIte, projectWire_ofLp_of_lt hwire]
    have hcomp : (y ∘ blockEmb 0 (by simpa using hw)) ⟨wire, hwire⟩ = y ⟨wire, hwireW⟩ := by
      simp [blockEmb]
    rw [hcomp]
  · simp [hy]

/-- Pythagorean norm identity for single-qubit computational-basis measurement. -/
theorem norm_projectWire_sq_add (w wire : ℕ) (ψ : Qubits w) :
    ‖projectWire w wire false ψ‖ ^ 2 + ‖projectWire w wire true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  by_cases h : wire < w
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [projectWire_ofLp_of_lt h]
    cases z ⟨wire, h⟩ <;> simp
  · simp [projectWire, h]

/-! ### Encoded quantum operations -/

/-- A single step operation emitted by a hybrid quantum oracle machine. -/
inductive QOp where
  /-- Apply an elementary gate from `PhaseGateCode`. -/
  | gate (g : PhaseGateCode)
  /-- Apply the quantum oracle unitary on the listed wires. -/
  | oracle (wires : List ℕ)
  /-- Measure a single qubit in the computational basis. -/
  | measure (wire : ℕ)
  /-- No-op step leaving the quantum register unchanged. -/
  | noop
  deriving DecidableEq

/-- Sum-option equivalence underlying the binary encoding of `QOp`. -/
@[expose] def qOpEquiv : QOp ≃ (PhaseGateCode ⊕ List ℕ) ⊕ Option ℕ where
  toFun
    | .gate g => .inl (.inl g)
    | .oracle ws => .inl (.inr ws)
    | .measure i => .inr (some i)
    | .noop => .inr none
  invFun
    | .inl (.inl g) => .gate g
    | .inl (.inr ws) => .oracle ws
    | .inr (some i) => .measure i
    | .inr none => .noop
  left_inv op := by cases op <;> rfl
  right_inv x := by rcases x with (g | ws) | (i | _) <;> rfl

/-- Canonical binary encoding of `QOp`. -/
def encQOp : QOp ↪ List Bool :=
  encOfEquiv qOpEquiv
    (encSum (encSum encPhaseGateCode (encList encUnary)) (encOption encUnary))

theorem encQOp_eq (op : QOp) :
    encQOp op =
      encSum (encSum encPhaseGateCode (encList encUnary)) (encOption encUnary) (qOpEquiv op) := by
  rfl

@[fun_prop]
theorem computableInPolyTime_qOp_gate {α : Type} {enc : α ↪ List Bool}
    {f : α → PhaseGateCode} (hf : ComputableInPolyTime f enc encPhaseGateCode) :
    ComputableInPolyTime (fun x => QOp.gate (f x)) enc encQOp := by
  have h1 : ComputableInPolyTime (fun x => (Sum.inl (Sum.inl (f x)) :
      (PhaseGateCode ⊕ List ℕ) ⊕ Option ℕ)) enc
      (encSum (encSum encPhaseGateCode (encList encUnary)) (encOption encUnary)) := by
    fun_prop
  exact h1.of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_qOp_oracle {α : Type} {enc : α ↪ List Bool}
    {f : α → List ℕ} (hf : ComputableInPolyTime f enc (encList encUnary)) :
    ComputableInPolyTime (fun x => QOp.oracle (f x)) enc encQOp := by
  have h1 : ComputableInPolyTime (fun x => (Sum.inl (Sum.inr (f x)) :
      (PhaseGateCode ⊕ List ℕ) ⊕ Option ℕ)) enc
      (encSum (encSum encPhaseGateCode (encList encUnary)) (encOption encUnary)) := by
    fun_prop
  exact h1.of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_qOp_measure {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => QOp.measure (f x)) enc encQOp := by
  have h1 : ComputableInPolyTime (fun x => (Sum.inr (some (f x)) :
      (PhaseGateCode ⊕ List ℕ) ⊕ Option ℕ)) enc
      (encSum (encSum encPhaseGateCode (encList encUnary)) (encOption encUnary)) := by
    fun_prop
  exact h1.of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_qOp_noop {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun _ : α => QOp.noop) enc encQOp :=
  ComputableInPolyTime.const QOp.noop

/-- A purely unitary oracle circuit instruction: either a phase gate or a unitary oracle call. -/
abbrev QUnitaryOp := PhaseGateCode ⊕ List ℕ

/-- Binary encoding of a purely unitary oracle circuit instruction. -/
abbrev encQUnitaryOp : QUnitaryOp ↪ List Bool :=
  encSum encPhaseGateCode (encList encUnary)

/-- Apply one unitary operation to an `w`-qubit register. -/
noncomputable def applyUnitaryOp (O : QuantumOracle) (w : ℕ) :
    QUnitaryOp → Qubits w ≃ₗᵢ[ℂ] Qubits w
  | .inl g => applyPhaseGate w g
  | .inr ws => applyOracle O w ws

@[simp]
theorem applyUnitaryOp_inl (O : QuantumOracle) (w : ℕ) (g : PhaseGateCode) :
    applyUnitaryOp O w (.inl g) = applyPhaseGate w g := by
  rfl

@[simp]
theorem applyUnitaryOp_inr (O : QuantumOracle) (w : ℕ) (ws : List ℕ) :
    applyUnitaryOp O w (.inr ws) = applyOracle O w ws := by
  rfl

/-- Execute a list of unitary operations sequentially, first to last. -/
noncomputable def evalUnitaryOps (O : QuantumOracle) (w : ℕ) :
    List QUnitaryOp → Qubits w ≃ₗᵢ[ℂ] Qubits w
  | [] => LinearIsometryEquiv.refl ℂ (Qubits w)
  | op :: rest => (applyUnitaryOp O w op).trans (evalUnitaryOps O w rest)

@[simp]
theorem evalUnitaryOps_nil (O : QuantumOracle) (w : ℕ) (ψ : Qubits w) :
    evalUnitaryOps O w [] ψ = ψ := by
  rfl

@[simp]
theorem evalUnitaryOps_cons (O : QuantumOracle) (w : ℕ) (op : QUnitaryOp)
    (rest : List QUnitaryOp) (ψ : Qubits w) :
    evalUnitaryOps O w (op :: rest) ψ =
      evalUnitaryOps O w rest (applyUnitaryOp O w op ψ) := by
  rfl

theorem evalUnitaryOps_append (O : QuantumOracle) (w : ℕ) (ops₁ ops₂ : List QUnitaryOp)
    (ψ : Qubits w) :
    evalUnitaryOps O w (ops₁ ++ ops₂) ψ =
      evalUnitaryOps O w ops₂ (evalUnitaryOps O w ops₁ ψ) := by
  induction ops₁ generalizing ψ with
  | nil => rfl
  | cons op rest ih => simp [ih]

/-! ### Pure-state QPT oracle generators and tensor powers -/

/-- A polynomial-time uniform pure-state quantum oracle generator mapping a classical key `k`
of length `λ` to a pure state on `outQubits λ` qubits (with clean zero ancillas on the
remaining `width λ - outQubits λ` qubits). -/
structure QPTStateGenerator where
  /-- Total qubit register width on keys of length `λ`. -/
  width : ℕ → ℕ
  /-- Output qubit count on keys of length `λ`. -/
  outQubits : ℕ → ℕ
  /-- Unitary circuit instructions generated on classical key `k`. -/
  ops : List Bool → List QUnitaryOp
  /-- `width` is computable in polynomial time in unary. -/
  computableInPolyTime_width : ComputableInPolyTime width encUnary encUnary
  /-- `outQubits` is computable in polynomial time in unary. -/
  computableInPolyTime_outQubits : ComputableInPolyTime outQubits encUnary encUnary
  /-- `ops` is computable in polynomial time. -/
  computableInPolyTime_ops : ComputableInPolyTime ops encBits (encList encQUnitaryOp)
  /-- Output qubits fit in the register. -/
  outQubits_le_width : ∀ lam, outQubits lam ≤ width lam

namespace QPTStateGenerator

/-- The full-register pure state produced by `G` on a `lam`-bit key `k` with oracle `O`. -/
noncomputable def runKey (G : QPTStateGenerator) (O : QuantumOracle) {lam : ℕ}
    (k : Fin lam → Bool) : Qubits (G.width lam) :=
  evalUnitaryOps O (G.width lam) (G.ops (List.ofFn k)) (ket fun _ => false)

theorem runKey_eq (G : QPTStateGenerator) (O : QuantumOracle) {lam : ℕ}
    (k : Fin lam → Bool) :
    G.runKey O k = evalUnitaryOps O (G.width lam) (G.ops (List.ofFn k)) (ket fun _ => false) := by
  rfl

theorem norm_runKey (G : QPTStateGenerator) (O : QuantumOracle) {lam : ℕ}
    (k : Fin lam → Bool) : ‖G.runKey O k‖ = 1 := by
  rw [runKey, LinearIsometryEquiv.norm_map, norm_ket]

/-- `G` cleanly prepares the keyed state family `φ` relative to `O` when for every key `k`
the output register holds `φ lam k` tensored with `|0⟩` on all ancilla qubits. -/
def Prepares (G : QPTStateGenerator) (O : QuantumOracle)
    (φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (G.outQubits lam)) : Prop :=
  ∀ lam (k : Fin lam → Bool),
    G.runKey O k =
      embedState (blockEmb 0 (by simpa using G.outQubits_le_width lam))
        (fun _ => false) (φ lam k)

theorem prepares_iff {G : QPTStateGenerator} {O : QuantumOracle}
    {φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (G.outQubits lam)} :
    G.Prepares O φ ↔
      ∀ lam (k : Fin lam → Bool),
        G.runKey O k =
          embedState (blockEmb 0 (by simpa using G.outQubits_le_width lam))
            (fun _ => false) (φ lam k) := by
  rfl

theorem runKey_eq_of_prepares {G : QPTStateGenerator} {O : QuantumOracle}
    {φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (G.outQubits lam)}
    (h : G.Prepares O φ) (lam : ℕ) (k : Fin lam → Bool) :
    G.runKey O k =
      embedState (blockEmb 0 (by simpa using G.outQubits_le_width lam))
        (fun _ => false) (φ lam k) := by
  exact h lam k

/-- Any state cleanly prepared by `G` has unit norm. -/
theorem norm_eq_one_of_prepares {G : QPTStateGenerator} {O : QuantumOracle}
    {φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (G.outQubits lam)}
    (h : G.Prepares O φ) (lam : ℕ) (k : Fin lam → Bool) :
    ‖φ lam k‖ = 1 := by
  have h1 := G.norm_runKey O k
  rw [h lam k, LinearIsometry.norm_map] at h1
  exact h1

end QPTStateGenerator

/-- Split a bitstring of length `t * n` into `t` consecutive blocks of length `n`. -/
def blockSplit (t n : ℕ) (z : Fin (t * n) → Bool) (r : Fin t) (i : Fin n) : Bool :=
  z (finProdFinEquiv (r, i))

theorem blockSplit_apply (t n : ℕ) (z : Fin (t * n) → Bool) (r : Fin t) (i : Fin n) :
    blockSplit t n z r i = z (finProdFinEquiv (r, i)) := by
  rfl

/-- Equivalence between `Fin (t * n) → Bool` and `Fin t → Fin n → Bool`. -/
def blockSplitEquiv (t n : ℕ) : (Fin (t * n) → Bool) ≃ (Fin t → Fin n → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).symm.trans (Equiv.curry (Fin t) (Fin n) Bool)

theorem blockSplitEquiv_apply (t n : ℕ) (z : Fin (t * n) → Bool) (r : Fin t) (i : Fin n) :
    blockSplitEquiv t n z r i = blockSplit t n z r i := by
  rfl

/-- The `t`-fold tensor power `|φ⟩^{⊗ t}` of an `n`-qubit pure state. -/
noncomputable def stateTensorPow (t : ℕ) {n : ℕ} (φ : Qubits n) : Qubits (t * n) :=
  WithLp.toLp 2 fun z => ∏ r : Fin t, φ.ofLp (blockSplit t n z r)

theorem stateTensorPow_ofLp (t : ℕ) {n : ℕ} (φ : Qubits n) (z : Fin (t * n) → Bool) :
    (stateTensorPow t φ).ofLp z = ∏ r : Fin t, φ.ofLp (blockSplit t n z r) := by
  rfl

private theorem sum_fin_telescoping {E : Type*} [AddCommGroup E] :
    ∀ {t : ℕ} (H : Fin (t + 1) → E),
      ∑ k : Fin t, (H k.succ - H k.castSucc) = H (Fin.last t) - H 0
  | 0, H => by simp
  | t + 1, H => by
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin t, (H i.castSucc.succ - H i.castSucc.castSucc)) =
        ∑ i : Fin t, (H i.succ.castSucc - H i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.castSucc_succ]
    rw [h1, sum_fin_telescoping (fun k => H k.castSucc)]
    have h2 : (Fin.last t).succ = Fin.last (t + 1) := Fin.ext rfl
    rw [h2, Fin.castSucc_zero]
    abel

/-- The norm of `|φ⟩^{⊗ t}` equals `‖φ‖ ^ t`. -/
theorem norm_stateTensorPow (t : ℕ) {n : ℕ} (φ : Qubits n) :
    ‖stateTensorPow t φ‖ = ‖φ‖ ^ t := by
  have hsq : ‖stateTensorPow t φ‖ ^ 2 = (‖φ‖ ^ t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have heq : (∑ z : Fin (t * n) → Bool, ‖(stateTensorPow t φ).ofLp z‖ ^ 2) =
        ∑ f : Fin t → Fin n → Bool, ∏ r : Fin t, ‖φ.ofLp (f r)‖ ^ 2 := by
      refine Fintype.sum_equiv (blockSplitEquiv t n) _ _ fun z => ?_
      rw [stateTensorPow_ofLp, norm_prod, Finset.prod_pow]
      rfl
    rw [heq, ← Fintype.prod_sum (fun (_ : Fin t) (x : Fin n → Bool) => ‖φ.ofLp x‖ ^ 2)]
    simp only [← EuclideanSpace.norm_sq_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  nlinarith [norm_nonneg (stateTensorPow t φ), pow_nonneg (norm_nonneg φ) t]

/-- Tensor-power perturbation bound: for unit states `φ, ψ`,
`‖φ^{⊗ t} - ψ^{⊗ t}‖ ≤ t * ‖φ - ψ‖`. -/
theorem norm_stateTensorPow_sub_le (t : ℕ) {n : ℕ} {φ ψ : Qubits n}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖stateTensorPow t φ - stateTensorPow t ψ‖ ≤ (t : ℝ) * ‖φ - ψ‖ := by
  let H : Fin (t + 1) → Qubits (t * n) := fun k =>
    WithLp.toLp 2 fun z =>
      ∏ r : Fin t, (if r.val < k.val then φ else ψ).ofLp (blockSplit t n z r)
  have hH0 : H 0 = stateTensorPow t ψ := by
    ext z; simp [H, stateTensorPow]
  have hHt : H (Fin.last t) = stateTensorPow t φ := by
    ext z
    simp only [H, stateTensorPow, Fin.val_last]
    exact Finset.prod_congr rfl fun r _ => by simp [r.isLt]
  have hstep : ∀ k : Fin t, ‖H k.succ - H k.castSucc‖ = ‖φ - ψ‖ := fun k => by
    have hsq : ‖H k.succ - H k.castSucc‖ ^ 2 = ‖φ - ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let g : Fin t → Qubits n := fun r =>
        if r = k then (φ - ψ) else if r.val < k.val then φ else ψ
      have hfactor : ∀ z : Fin (t * n) → Bool,
          (H k.succ - H k.castSucc).ofLp z = ∏ r : Fin t, (g r).ofLp (blockSplit t n z r) := by
        intro z
        simp only [H, WithLp.ofLp_sub, Pi.sub_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have hlt : k.val < k.succ.val := Nat.lt_succ_self k.val
        have hnotlt : ¬ k.val < k.castSucc.val := lt_irrefl k.val
        simp only [hlt, ↓reduceIte, hnotlt, g, WithLp.ofLp_sub, Pi.sub_apply]
        have hrest : ∀ r ∈ Finset.univ.erase k,
            (if r.val < k.succ.val then φ else ψ).ofLp (blockSplit t n z r) =
              (g r).ofLp (blockSplit t n z r) := fun r hr => by
          have hne : r ≠ k := (Finset.mem_erase.mp hr).1
          have hnev : r.val ≠ k.val := fun h => hne (Fin.ext h)
          have hiff : r.val < k.val + 1 ↔ r.val < k.val := by omega
          simp [g, hne, Fin.val_succ, hiff]
        have hrest' : ∀ r ∈ Finset.univ.erase k,
            (if r.val < k.castSucc.val then φ else ψ).ofLp (blockSplit t n z r) =
              (g r).ofLp (blockSplit t n z r) := fun r hr => by
          have hne : r ≠ k := (Finset.mem_erase.mp hr).1
          simp [g, hne, Fin.val_castSucc]
        rw [Finset.prod_congr rfl hrest, Finset.prod_congr rfl hrest', ← sub_mul]
      have heq : (∑ z : Fin (t * n) → Bool, ‖(H k.succ - H k.castSucc).ofLp z‖ ^ 2) =
          ∑ f : Fin t → Fin n → Bool, ∏ r : Fin t, ‖(g r).ofLp (f r)‖ ^ 2 := by
        refine Fintype.sum_equiv (blockSplitEquiv t n) _ _ fun z => ?_
        rw [hfactor z, norm_prod, Finset.prod_pow]
        rfl
      rw [heq, ← Fintype.prod_sum (fun (r : Fin t) (x : Fin n → Bool) => ‖(g r).ofLp x‖ ^ 2)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      simp only [← EuclideanSpace.norm_sq_eq]
      have hprod1 : ∏ r ∈ Finset.univ.erase k, ‖g r‖ ^ 2 = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        simp only [g, (Finset.mem_erase.mp hr).1, ↓reduceIte]
        split_ifs <;> simp [hφ, hψ]
      rw [hprod1, mul_one]
      simp [g]
    nlinarith [norm_nonneg (H k.succ - H k.castSucc), norm_nonneg (φ - ψ)]
  rw [← hHt, ← hH0, ← sum_fin_telescoping H]
  calc ‖∑ k : Fin t, (H k.succ - H k.castSucc)‖
      ≤ ∑ k : Fin t, ‖H k.succ - H k.castSucc‖ := norm_sum_le _ _
    _ = ∑ _ : Fin t, ‖φ - ψ‖ := Finset.sum_congr rfl fun k _ => hstep k
    _ = (t : ℝ) * ‖φ - ψ‖ := by simp

/-! ### Hybrid polynomial-time quantum oracle algorithms -/

/-- A polynomial-time uniform transcript-driven hybrid quantum oracle algorithm.
On classical input `x : List Bool` of length `n` and supplied quantum input state
`ψ : Qubits (qWidth n)` placed on qubits `0, …, qWidth n - 1` (with ancillas initialized to `|0⟩`),
the algorithm executes `steps n` operations chosen in polynomial time from `(x, h)` where `h` is
the history of prior measurement outcomes, and produces its classical output via `finish (x, h)`. -/
structure QPTAlgorithm where
  /-- Total number of qubits on classical inputs of length `n`. -/
  width : ℕ → ℕ
  /-- Number of supplied quantum-input qubits on classical inputs of length `n`. -/
  qWidth : ℕ → ℕ
  /-- Number of quantum/measurement steps on classical inputs of length `n`. -/
  steps : ℕ → ℕ
  /-- Next quantum operation given `(x, history)`. -/
  stepOp : List Bool × List Bool → QOp
  /-- Classical output word extracted from `(x, finalHistory)`. -/
  finish : List Bool × List Bool → List Bool
  /-- `width` is computable in polynomial time. -/
  computableInPolyTime_width : ComputableInPolyTime width encUnary encUnary
  /-- `qWidth` is computable in polynomial time. -/
  computableInPolyTime_qWidth : ComputableInPolyTime qWidth encUnary encUnary
  /-- `steps` is computable in polynomial time. -/
  computableInPolyTime_steps : ComputableInPolyTime steps encUnary encUnary
  /-- `stepOp` is computable in polynomial time. -/
  computableInPolyTime_stepOp : ComputableInPolyTime stepOp (encPair encBits encBits) encQOp
  /-- `finish` is computable in polynomial time. -/
  computableInPolyTime_finish : ComputableInPolyTime finish (encPair encBits encBits) encBits
  /-- Quantum input qubits fit inside the register. -/
  qWidth_le_width : ∀ n, qWidth n ≤ width n

namespace QPTAlgorithm

/-- Embedding of the `qWidth n` quantum input qubits at the start of the `width n` register. -/
def inputEmb (A : QPTAlgorithm) (n : ℕ) : Fin (A.qWidth n) ↪ Fin (A.width n) :=
  blockEmb 0 (by simpa using A.qWidth_le_width n)

/-- Initial register state holding `ψ` on the quantum-input qubits and `|0⟩` elsewhere. -/
noncomputable def initState (A : QPTAlgorithm) (n : ℕ) (ψ : Qubits (A.qWidth n)) :
    Qubits (A.width n) :=
  embedState (A.inputEmb n) (fun _ => false) ψ

theorem initState_eq (A : QPTAlgorithm) (n : ℕ) (ψ : Qubits (A.qWidth n)) :
    A.initState n ψ =
      embedState (blockEmb 0 (by simpa using A.qWidth_le_width n)) (fun _ => false) ψ := by
  rfl

theorem norm_initState (A : QPTAlgorithm) (n : ℕ) (ψ : Qubits (A.qWidth n)) :
    ‖A.initState n ψ‖ = ‖ψ‖ :=
  LinearIsometry.norm_map _ ψ

/-- Single-step branch update for one operation `op` and recorded outcome bit `b`. -/
noncomputable def stepBranch (O : QuantumOracle) (w : ℕ) (op : QOp) (b : Bool)
    (v : Qubits w) : Qubits w :=
  match op with
  | .gate g => if b = false then applyPhaseGate w g v else 0
  | .oracle ws => if b = false then applyOracle O w ws v else 0
  | .measure wire => projectWire w wire b v
  | .noop => if b = false then v else 0

theorem stepBranch_gate (O : QuantumOracle) (w : ℕ) (g : PhaseGateCode) (b : Bool)
    (v : Qubits w) :
    stepBranch O w (.gate g) b v = if b = false then applyPhaseGate w g v else 0 := by
  rfl

theorem stepBranch_oracle (O : QuantumOracle) (w : ℕ) (ws : List ℕ) (b : Bool) (v : Qubits w) :
    stepBranch O w (.oracle ws) b v = if b = false then applyOracle O w ws v else 0 := by
  rfl

theorem stepBranch_measure (O : QuantumOracle) (w wire : ℕ) (b : Bool) (v : Qubits w) :
    stepBranch O w (.measure wire) b v = projectWire w wire b v := by
  rfl

theorem stepBranch_noop (O : QuantumOracle) (w : ℕ) (b : Bool) (v : Qubits w) :
    stepBranch O w .noop b v = if b = false then v else 0 := by
  rfl

theorem stepBranch_smul (O : QuantumOracle) (w : ℕ) (op : QOp) (b : Bool) (c : ℂ)
    (v : Qubits w) :
    stepBranch O w op b (c • v) = c • stepBranch O w op b v := by
  cases op <;> cases b <;> simp [stepBranch, map_smul]

theorem stepBranch_add (O : QuantumOracle) (w : ℕ) (op : QOp) (b : Bool) (u v : Qubits w) :
    stepBranch O w op b (u + v) = stepBranch O w op b u + stepBranch O w op b v := by
  cases op <;> cases b <;> simp [stepBranch, map_add]

theorem stepBranch_zero (O : QuantumOracle) (w : ℕ) (op : QOp) (b : Bool) :
    stepBranch O w op b 0 = 0 := by
  cases op <;> cases b <;> simp [stepBranch]

theorem stepBranch_sub (O : QuantumOracle) (w : ℕ) (op : QOp) (b : Bool) (u v : Qubits w) :
    stepBranch O w op b u - stepBranch O w op b v = stepBranch O w op b (u - v) := by
  cases op with
  | gate g => cases b <;> simp [stepBranch, map_sub]
  | oracle ws => cases b <;> simp [stepBranch, map_sub]
  | measure wire => simp [stepBranch, map_sub]
  | noop => cases b <;> simp [stepBranch]

theorem norm_stepBranch_sq_add (O : QuantumOracle) (w : ℕ) (op : QOp) (v : Qubits w) :
    ‖stepBranch O w op false v‖ ^ 2 + ‖stepBranch O w op true v‖ ^ 2 = ‖v‖ ^ 2 := by
  cases op with
  | gate g => simp [stepBranch]
  | oracle ws => simp [stepBranch]
  | measure wire => exact norm_projectWire_sq_add w wire v
  | noop => simp [stepBranch]

/-- Purified branch vector after `t` steps along measurement transcript `h : Fin t → Bool`. -/
noncomputable def evalBranch (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) :
    (t : ℕ) → (Fin t → Bool) → Qubits (A.width x.length)
  | 0, _ => A.initState x.length ψ
  | t + 1, h =>
    let h' : Fin t → Bool := fun i => h i.castSucc
    stepBranch O (A.width x.length) (A.stepOp (x, List.ofFn h')) (h (Fin.last t))
      (A.evalBranch O x ψ t h')

theorem evalBranch_zero (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (h : Fin 0 → Bool) :
    A.evalBranch O x ψ 0 h = A.initState x.length ψ := by
  rfl

theorem evalBranch_succ (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (t : ℕ) (h : Fin (t + 1) → Bool) :
    A.evalBranch O x ψ (t + 1) h =
      stepBranch O (A.width x.length) (A.stepOp (x, List.ofFn fun i : Fin t => h i.castSucc))
        (h (Fin.last t)) (A.evalBranch O x ψ t fun i => h i.castSucc) := by
  rfl

theorem evalBranch_smul (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (c : ℂ) (ψ : Qubits (A.qWidth x.length)) (t : ℕ) (h : Fin t → Bool) :
    A.evalBranch O x (c • ψ) t h = c • A.evalBranch O x ψ t h := by
  induction t with
  | zero => simp [evalBranch, initState, map_smul]
  | succ t ih =>
    rw [evalBranch_succ, evalBranch_succ, ih, stepBranch_smul]

theorem evalBranch_add (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ₁ ψ₂ : Qubits (A.qWidth x.length)) (t : ℕ) (h : Fin t → Bool) :
    A.evalBranch O x (ψ₁ + ψ₂) t h = A.evalBranch O x ψ₁ t h + A.evalBranch O x ψ₂ t h := by
  induction t with
  | zero => simp [evalBranch, initState, map_add]
  | succ t ih =>
    rw [evalBranch_succ, evalBranch_succ, evalBranch_succ, ih, stepBranch_add]

theorem evalBranch_congr_oracle (A : QPTAlgorithm) {O₁ O₂ : QuantumOracle} (x : List Bool)
    (hO : ∀ k ≤ A.width x.length, O₁ k = O₂ k) (ψ : Qubits (A.qWidth x.length))
    (t : ℕ) (h : Fin t → Bool) :
    A.evalBranch O₁ x ψ t h = A.evalBranch O₂ x ψ t h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evalBranch_succ, evalBranch_succ, ih]
    cases A.stepOp (x, List.ofFn fun i : Fin t => h i.castSucc) with
    | gate _ | measure _ | noop => rfl
    | oracle ws =>
      by_cases hvalid : ws.Nodup ∧ ∀ i ∈ ws, i < A.width x.length
      · have hlen : ws.length ≤ A.width x.length := by
          have hinj : Function.Injective (wiresEmb ws hvalid.1 hvalid.2) :=
            (wiresEmb ws hvalid.1 hvalid.2).injective
          simpa using Fintype.card_le_of_injective _ hinj
        simp only [stepBranch_oracle, applyOracle_eq_of_nodup_lt _ hvalid.1 hvalid.2,
          hO ws.length hlen]
      · simp only [stepBranch_oracle, applyOracle_eq_refl_of_not _ hvalid]

private def snocBoolEquiv (t : ℕ) : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) where
  toFun p := Fin.snoc (α := fun _ => Bool) p.1 p.2
  invFun h := (fun i => h i.castSucc, h (Fin.last t))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv h := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

private theorem evalBranch_snoc (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (t : ℕ) (h' : Fin t → Bool) (b : Bool) :
    A.evalBranch O x ψ (t + 1) (snocBoolEquiv t (h', b)) =
      stepBranch O (A.width x.length) (A.stepOp (x, List.ofFn h')) b
        (A.evalBranch O x ψ t h') := by
  have hcast : (fun i : Fin t => snocBoolEquiv t (h', b) i.castSucc) = h' := by
    funext i
    simp [snocBoolEquiv]
  have hlast : snocBoolEquiv t (h', b) (Fin.last t) = b := by
    simp [snocBoolEquiv]
  rw [evalBranch, hcast, hlast]

/-- Total squared norm across all transcript branches is conserved at every step `t`. -/
theorem sum_norm_sq_evalBranch (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (t : ℕ) :
    ∑ h : Fin t → Bool, ‖A.evalBranch O x ψ t h‖ ^ 2 = ‖ψ‖ ^ 2 := by
  induction t with
  | zero =>
    simp [evalBranch, norm_initState]
  | succ t ih =>
    rw [← (snocBoolEquiv t).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ h' : Fin t → Bool,
        ∑ b : Bool, ‖A.evalBranch O x ψ (t + 1) (snocBoolEquiv t (h', b))‖ ^ 2 =
          ‖A.evalBranch O x ψ t h'‖ ^ 2 := fun h' => by
      rw [Fintype.sum_bool, add_comm, evalBranch_snoc, evalBranch_snoc]
      exact norm_stepBranch_sq_add O _ _ _
    simp_rw [hstep]
    exact ih

/-- Measurement transcript probability mass function at termination, for unit quantum input `ψ`. -/
noncomputable def transcriptPMF (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (hψ : ‖ψ‖ = 1) :
    PMF (Fin (A.steps x.length) → Bool) :=
  PMF.ofFintype
    (fun h => ENNReal.ofReal (‖A.evalBranch O x ψ (A.steps x.length) h‖ ^ 2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        A.sum_norm_sq_evalBranch O x ψ (A.steps x.length), hψ, one_pow, ENNReal.ofReal_one])

theorem transcriptPMF_apply (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (hψ : ‖ψ‖ = 1) (h : Fin (A.steps x.length) → Bool) :
    A.transcriptPMF O x ψ hψ h =
      ENNReal.ofReal (‖A.evalBranch O x ψ (A.steps x.length) h‖ ^ 2) := by
  simp [transcriptPMF]

/-- Classical output distribution of `A` on classical input `x` and unit quantum input `ψ`. -/
noncomputable def outputPMF (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (hψ : ‖ψ‖ = 1) : PMF (List Bool) :=
  (A.transcriptPMF O x ψ hψ).map fun h => A.finish (x, List.ofFn h)

theorem outputPMF_eq_map (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (hψ : ‖ψ‖ = 1) :
    A.outputPMF O x ψ hψ =
      (A.transcriptPMF O x ψ hψ).map fun h => A.finish (x, List.ofFn h) := by
  rfl

/-- Classical output distribution with zero-initialized quantum input register. -/
noncomputable def classicalOutputPMF (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) :
    PMF (List Bool) :=
  A.outputPMF O x (ket fun _ => false) (norm_ket _)

theorem classicalOutputPMF_eq (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) :
    A.classicalOutputPMF O x = A.outputPMF O x (ket fun _ => false) (norm_ket _) := by
  rfl

/-- Acceptance probability of `A` on classical input `x` and quantum input `ψ`: the total squared
norm of branches whose classical output word starts with `true`. -/
noncomputable def acceptProb (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) : ℝ :=
  ∑ h : Fin (A.steps x.length) → Bool,
    if (A.finish (x, List.ofFn h)).headD false then
      ‖A.evalBranch O x ψ (A.steps x.length) h‖ ^ 2
    else 0

theorem acceptProb_eq_sum (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) :
    A.acceptProb O x ψ =
      ∑ h : Fin (A.steps x.length) → Bool,
        if (A.finish (x, List.ofFn h)).headD false then
          ‖A.evalBranch O x ψ (A.steps x.length) h‖ ^ 2
        else 0 := by
  rfl

theorem acceptProb_congr_oracle (A : QPTAlgorithm) {O₁ O₂ : QuantumOracle} (x : List Bool)
    (hO : ∀ k ≤ A.width x.length, O₁ k = O₂ k) (ψ : Qubits (A.qWidth x.length)) :
    A.acceptProb O₁ x ψ = A.acceptProb O₂ x ψ := by
  unfold acceptProb
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [A.evalBranch_congr_oracle x hO ψ]

/-- Acceptance probability with zero-initialized quantum input register. -/
noncomputable def classicalAcceptProb (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) :
    ℝ :=
  A.acceptProb O x (ket fun _ => false)

theorem classicalAcceptProb_eq (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool) :
    A.classicalAcceptProb O x = A.acceptProb O x (ket fun _ => false) := by
  rfl

/-- Acceptance probability is homogeneous of degree two in the supplied quantum input state. -/
theorem acceptProb_smul (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (c : ℂ) (φ : Qubits (A.qWidth x.length)) :
    A.acceptProb O x (c • φ) = ‖c‖ ^ 2 * A.acceptProb O x φ := by
  have hbranch : ∀ t h, A.evalBranch O x (c • φ) t h =
      c • A.evalBranch O x φ t h := by
    intro t
    induction t with
    | zero =>
      intro h
      simp [evalBranch, initState, map_smul]
    | succ t ih =>
      intro h
      simp only [evalBranch]
      rw [ih]
      cases A.stepOp (x, List.ofFn fun i : Fin t => h i.castSucc) <;>
        cases h (Fin.last t) <;> simp [stepBranch, map_smul]
  unfold acceptProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · rw [hbranch, norm_smul, mul_pow]
  · simp

theorem acceptProb_nonneg (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) : 0 ≤ A.acceptProb O x ψ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem acceptProb_le_norm_sq (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) : A.acceptProb O x ψ ≤ ‖ψ‖ ^ 2 := by
  calc A.acceptProb O x ψ
      ≤ ∑ h : Fin (A.steps x.length) → Bool,
          ‖A.evalBranch O x ψ (A.steps x.length) h‖ ^ 2 := by
        refine Finset.sum_le_sum fun h _ => ?_
        split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    _ = ‖ψ‖ ^ 2 := A.sum_norm_sq_evalBranch O x ψ (A.steps x.length)

theorem acceptProb_le_one (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    {ψ : Qubits (A.qWidth x.length)} (hψ : ‖ψ‖ = 1) : A.acceptProb O x ψ ≤ 1 := by
  simpa [hψ] using A.acceptProb_le_norm_sq O x ψ

theorem acceptProb_eq_outputPMF_headD (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (hψ : ‖ψ‖ = 1) :
    A.acceptProb O x ψ = (((A.outputPMF O x ψ hψ).map (·.headD false)) true).toReal := by
  rw [outputPMF, PMF.map_comp, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun h _ => by
      split_ifs
      · simp [transcriptPMF]
      · simp)]
  unfold acceptProb
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Function.comp_apply, eq_comm (a := true)]
  split_ifs
  · simp [transcriptPMF]
  · simp

/-! ### Telescoping query-disturbance bound -/

/-- The `ℓ²` norm across all transcript branches of the difference between two executions. -/
noncomputable def branchDist (A : QPTAlgorithm) (O₁ O₂ : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (t : ℕ) : ℝ :=
  Real.sqrt (∑ h : Fin t → Bool, ‖A.evalBranch O₁ x ψ t h - A.evalBranch O₂ x ψ t h‖ ^ 2)

/-- The `ℓ²` single-step oracle perturbation at step `r` when switching from `O₂` to `O₁`. -/
noncomputable def stepOracleDiff (A : QPTAlgorithm) (O₁ O₂ : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (r : ℕ) : ℝ :=
  Real.sqrt (∑ h : Fin r → Bool,
    match A.stepOp (x, List.ofFn h) with
    | .oracle ws =>
      ‖applyOracle O₁ (A.width x.length) ws (A.evalBranch O₂ x ψ r h) -
        applyOracle O₂ (A.width x.length) ws (A.evalBranch O₂ x ψ r h)‖ ^ 2
    | _ => 0)

theorem stepOracleDiff_eq (A : QPTAlgorithm) (O₁ O₂ : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (r : ℕ) :
    A.stepOracleDiff O₁ O₂ x ψ r =
      Real.sqrt (∑ h : Fin r → Bool,
        match A.stepOp (x, List.ofFn h) with
        | .oracle ws =>
          ‖applyOracle O₁ (A.width x.length) ws (A.evalBranch O₂ x ψ r h) -
            applyOracle O₂ (A.width x.length) ws (A.evalBranch O₂ x ψ r h)‖ ^ 2
        | _ => 0) := by
  rfl

/-- Elementary `ℓ²` triangle inequality for finite sums of vectors. -/
private theorem sqrt_sum_norm_add_sq_le {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (u v : ι → E) :
    Real.sqrt (∑ i, ‖u i + v i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) + Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  have hu : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hcs : ∑ i, ‖u i‖ * ‖v i‖ ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i => ‖u i‖)
      (fun i => ‖v i‖)
    have hnonneg : 0 ≤ ∑ i, ‖u i‖ * ‖v i‖ := Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le h
  have hexp : ∑ i, ‖u i + v i‖ ^ 2 ≤
      ∑ i, ‖u i‖ ^ 2 + 2 * (∑ i, ‖u i‖ * ‖v i‖) + ∑ i, ‖v i‖ ^ 2 := by
    calc ∑ i, ‖u i + v i‖ ^ 2
        ≤ ∑ i, (‖u i‖ + ‖v i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = ∑ i, (‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ‖u i‖ ^ 2 + 2 * (∑ i, ‖u i‖ * ‖v i‖) + ∑ i, ‖v i‖ ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
  linarith

/-- **Telescoping oracle disturbance bound**: the `ℓ²` purified-state distance after `t` steps is
at most the sum of single-step oracle perturbation norms across steps `0, …, t - 1`. -/
theorem branchDist_le_sum_stepOracleDiff (A : QPTAlgorithm) (O₁ O₂ : QuantumOracle)
    (x : List Bool) (ψ : Qubits (A.qWidth x.length)) (t : ℕ) :
    A.branchDist O₁ O₂ x ψ t ≤ ∑ r : Fin t, A.stepOracleDiff O₁ O₂ x ψ r.val := by
  induction t with
  | zero =>
    simp [branchDist, evalBranch]
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    have htri : A.branchDist O₁ O₂ x ψ (t + 1) ≤
        A.branchDist O₁ O₂ x ψ t + A.stepOracleDiff O₁ O₂ x ψ t := by
      unfold branchDist stepOracleDiff
      let u : (Fin t → Bool) × Bool → Qubits (A.width x.length) := fun p =>
        stepBranch O₁ (A.width x.length) (A.stepOp (x, List.ofFn p.1)) p.2
          (A.evalBranch O₁ x ψ t p.1 - A.evalBranch O₂ x ψ t p.1)
      let v : (Fin t → Bool) × Bool → Qubits (A.width x.length) := fun p =>
        stepBranch O₁ (A.width x.length) (A.stepOp (x, List.ofFn p.1)) p.2
            (A.evalBranch O₂ x ψ t p.1) -
          stepBranch O₂ (A.width x.length) (A.stepOp (x, List.ofFn p.1)) p.2
            (A.evalBranch O₂ x ψ t p.1)
      have hlhs : ∑ h : Fin (t + 1) → Bool,
            ‖A.evalBranch O₁ x ψ (t + 1) h - A.evalBranch O₂ x ψ (t + 1) h‖ ^ 2 =
          ∑ p : (Fin t → Bool) × Bool, ‖u p + v p‖ ^ 2 := by
        rw [← (snocBoolEquiv t).sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        rcases p with ⟨h', b⟩
        rw [evalBranch_snoc, evalBranch_snoc]
        simp only [u, v, ← stepBranch_sub, sub_add_sub_cancel]
      have hu_eq : ∑ p : (Fin t → Bool) × Bool, ‖u p‖ ^ 2 =
          ∑ h' : Fin t → Bool, ‖A.evalBranch O₁ x ψ t h' - A.evalBranch O₂ x ψ t h'‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Fintype.sum_bool, add_comm]
        exact norm_stepBranch_sq_add O₁ _ _ _
      have hv_eq : ∑ p : (Fin t → Bool) × Bool, ‖v p‖ ^ 2 =
          ∑ h' : Fin t → Bool,
            match A.stepOp (x, List.ofFn h') with
            | .oracle ws =>
              ‖applyOracle O₁ (A.width x.length) ws (A.evalBranch O₂ x ψ t h') -
                applyOracle O₂ (A.width x.length) ws (A.evalBranch O₂ x ψ t h')‖ ^ 2
            | _ => 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Fintype.sum_bool, add_comm]
        dsimp only [v]
        cases A.stepOp (x, List.ofFn h') <;> simp [stepBranch]
      rw [hlhs, ← hu_eq, ← hv_eq]
      exact sqrt_sum_norm_add_sq_le u v
    exact htri.trans (add_le_add ih le_rfl)

/-- Comparing acceptance probabilities of two oracle executions via their purified `ℓ²` distance:
for unit inputs, `|acceptProb O₁ - acceptProb O₂| ≤ 2 * branchDist O₁ O₂`. -/
theorem abs_acceptProb_sub_le_two_mul_branchDist (A : QPTAlgorithm) (O₁ O₂ : QuantumOracle)
    (x : List Bool) {ψ : Qubits (A.qWidth x.length)} (hψ : ‖ψ‖ = 1) :
    |A.acceptProb O₁ x ψ - A.acceptProb O₂ x ψ| ≤
      2 * A.branchDist O₁ O₂ x ψ (A.steps x.length) := by
  let T := A.steps x.length
  let u : (Fin T → Bool) → Qubits (A.width x.length) := fun h => A.evalBranch O₁ x ψ T h
  let v : (Fin T → Bool) → Qubits (A.width x.length) := fun h => A.evalBranch O₂ x ψ T h
  have h1 : ∑ h, ‖u h‖ ^ 2 = 1 := by simpa [u, hψ] using A.sum_norm_sq_evalBranch O₁ x ψ T
  have h2 : ∑ h, ‖v h‖ ^ 2 = 1 := by simpa [v, hψ] using A.sum_norm_sq_evalBranch O₂ x ψ T
  have hbound : |A.acceptProb O₁ x ψ - A.acceptProb O₂ x ψ| ≤
      ∑ h, ‖u h - v h‖ * (‖u h‖ + ‖v h‖) := by
    unfold acceptProb
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    by_cases hb : (A.finish (x, List.ofFn h)).headD false = true
    · simp only [hb, ↓reduceIte, u, v]
      have hsq : ‖u h‖ ^ 2 - ‖v h‖ ^ 2 = (‖u h‖ - ‖v h‖) * (‖u h‖ + ‖v h‖) := by ring
      rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
      positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Bool))
    (fun h => ‖u h - v h‖) (fun h => ‖u h‖ + ‖v h‖)
  have hsum_add : ∑ h, (‖u h‖ + ‖v h‖) ^ 2 ≤ 4 := by
    calc ∑ h, (‖u h‖ + ‖v h‖) ^ 2
        ≤ ∑ h, (2 * ‖u h‖ ^ 2 + 2 * ‖v h‖ ^ 2) :=
          Finset.sum_le_sum fun h _ => by nlinarith [sq_nonneg (‖u h‖ - ‖v h‖)]
      _ = 2 * ∑ h, ‖u h‖ ^ 2 + 2 * ∑ h, ‖v h‖ ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 4 := by rw [h1, h2]; norm_num
  have hcs' : (∑ h, ‖u h - v h‖ * (‖u h‖ + ‖v h‖)) ^ 2 ≤
      (2 * A.branchDist O₁ O₂ x ψ T) ^ 2 := by
    have hnonneg : 0 ≤ ∑ h, ‖u h - v h‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, branchDist, Real.sq_sqrt hnonneg]
    calc (∑ h, ‖u h - v h‖ * (‖u h‖ + ‖v h‖)) ^ 2
        ≤ (∑ h, ‖u h - v h‖ ^ 2) * ∑ h, (‖u h‖ + ‖v h‖) ^ 2 := hcs
      _ ≤ (∑ h, ‖u h - v h‖ ^ 2) * 4 := mul_le_mul_of_nonneg_left hsum_add hnonneg
      _ = 2 ^ 2 * ∑ h, ‖u h - v h‖ ^ 2 := by ring
  have hsum_nonneg : 0 ≤ ∑ h, ‖u h - v h‖ * (‖u h‖ + ‖v h‖) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hrhs_nonneg : 0 ≤ 2 * A.branchDist O₁ O₂ x ψ T := by
    unfold branchDist; positivity
  exact hbound.trans (by nlinarith)

/-- Comparing acceptance probabilities for two quantum inputs `ψ₁, ψ₂` under the same oracle `O`:
`|acceptProb O x ψ₁ - acceptProb O x ψ₂| ≤ 2 * ‖ψ₁ - ψ₂‖` when `‖ψ₁‖ = 1` and `‖ψ₂‖ = 1`. -/
theorem abs_acceptProb_input_sub_le (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    {ψ₁ ψ₂ : Qubits (A.qWidth x.length)} (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    |A.acceptProb O x ψ₁ - A.acceptProb O x ψ₂| ≤ 2 * ‖ψ₁ - ψ₂‖ := by
  have hlin : ∀ t h,
      A.evalBranch O x ψ₁ t h - A.evalBranch O x ψ₂ t h =
        A.evalBranch O x (ψ₁ - ψ₂) t h := by
    intro t
    induction t with
    | zero =>
      intro h
      simp [evalBranch, initState, map_sub]
    | succ t ih =>
      intro h
      simp only [evalBranch]
      rw [stepBranch_sub, ih]
  let T := A.steps x.length
  let u : (Fin T → Bool) → Qubits (A.width x.length) := fun h => A.evalBranch O x ψ₁ T h
  let v : (Fin T → Bool) → Qubits (A.width x.length) := fun h => A.evalBranch O x ψ₂ T h
  have hdiff_sq : ∑ h, ‖u h - v h‖ ^ 2 = ‖ψ₁ - ψ₂‖ ^ 2 := by
    have : ∀ h, u h - v h = A.evalBranch O x (ψ₁ - ψ₂) T h := fun h => hlin T h
    simp_rw [this]
    exact A.sum_norm_sq_evalBranch O x (ψ₁ - ψ₂) T
  have h1 : ∑ h, ‖u h‖ ^ 2 = 1 := by simpa [u, h₁] using A.sum_norm_sq_evalBranch O x ψ₁ T
  have h2 : ∑ h, ‖v h‖ ^ 2 = 1 := by simpa [v, h₂] using A.sum_norm_sq_evalBranch O x ψ₂ T
  have hbound : |A.acceptProb O x ψ₁ - A.acceptProb O x ψ₂| ≤
      ∑ h, ‖u h - v h‖ * (‖u h‖ + ‖v h‖) := by
    unfold acceptProb
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    by_cases hb : (A.finish (x, List.ofFn h)).headD false = true
    · simp only [hb, ↓reduceIte, u, v]
      have hsq : ‖u h‖ ^ 2 - ‖v h‖ ^ 2 = (‖u h‖ - ‖v h‖) * (‖u h‖ + ‖v h‖) := by ring
      rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
      positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Bool))
    (fun h => ‖u h - v h‖) (fun h => ‖u h‖ + ‖v h‖)
  have hsum_add : ∑ h, (‖u h‖ + ‖v h‖) ^ 2 ≤ 4 := by
    calc ∑ h, (‖u h‖ + ‖v h‖) ^ 2
        ≤ ∑ h, (2 * ‖u h‖ ^ 2 + 2 * ‖v h‖ ^ 2) :=
          Finset.sum_le_sum fun h _ => by nlinarith [sq_nonneg (‖u h‖ - ‖v h‖)]
      _ = 2 * ∑ h, ‖u h‖ ^ 2 + 2 * ∑ h, ‖v h‖ ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 4 := by rw [h1, h2]; norm_num
  have hcs' : (∑ h, ‖u h - v h‖ * (‖u h‖ + ‖v h‖)) ^ 2 ≤ (2 * ‖ψ₁ - ψ₂‖) ^ 2 := by
    calc (∑ h, ‖u h - v h‖ * (‖u h‖ + ‖v h‖)) ^ 2
        ≤ (∑ h, ‖u h - v h‖ ^ 2) * ∑ h, (‖u h‖ + ‖v h‖) ^ 2 := hcs
      _ ≤ (∑ h, ‖u h - v h‖ ^ 2) * 4 :=
          mul_le_mul_of_nonneg_left hsum_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (2 * ‖ψ₁ - ψ₂‖) ^ 2 := by rw [hdiff_sq]; ring
  have hsum_nonneg : 0 ≤ ∑ h, ‖u h - v h‖ * (‖u h‖ + ‖v h‖) :=
    Finset.sum_nonneg fun _ _ => by positivity
  exact hbound.trans (by nlinarith [norm_nonneg (ψ₁ - ψ₂)])

/-! ### Countability of uniform QPT oracle algorithms -/

private theorem isComputable_of_computableInPolyTime {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) : IsComputable f encA encB := by
  obtain ⟨_, _, _, _, h⟩ := hf
  exact ComputableInTimeAndSpace.isComputable h

/-- There are countably many polynomial-time uniform hybrid quantum oracle algorithms. -/
instance instCountableQPTAlgorithm : Countable QPTAlgorithm := by
  let S₁ := {f : ℕ → ℕ // IsComputable f encUnary encUnary}
  let S₂ := {f : List Bool × List Bool → QOp // IsComputable f (encPair encBits encBits) encQOp}
  let S₃ := {f : List Bool × List Bool → List Bool //
    IsComputable f (encPair encBits encBits) encBits}
  have : Countable S₁ := Set.countable_coe_iff.mpr (countable_setOf_isComputable _ _)
  have : Countable S₂ := Set.countable_coe_iff.mpr (countable_setOf_isComputable _ _)
  have : Countable S₃ := Set.countable_coe_iff.mpr (countable_setOf_isComputable _ _)
  let emb : QPTAlgorithm → S₁ × S₁ × S₁ × S₂ × S₃ := fun A =>
    (⟨A.width, isComputable_of_computableInPolyTime A.computableInPolyTime_width⟩,
     ⟨A.qWidth, isComputable_of_computableInPolyTime A.computableInPolyTime_qWidth⟩,
     ⟨A.steps, isComputable_of_computableInPolyTime A.computableInPolyTime_steps⟩,
     ⟨A.stepOp, isComputable_of_computableInPolyTime A.computableInPolyTime_stepOp⟩,
     ⟨A.finish, isComputable_of_computableInPolyTime A.computableInPolyTime_finish⟩)
  refine Function.Injective.countable (f := emb) ?_
  intro A B hAB
  cases A; cases B
  simp only [emb, Prod.mk.injEq] at hAB
  obtain ⟨h1, h2, h3, h4, h5⟩ := hAB
  have h1' := congrArg Subtype.val h1
  have h2' := congrArg Subtype.val h2
  have h3' := congrArg Subtype.val h3
  have h4' := congrArg Subtype.val h4
  have h5' := congrArg Subtype.val h5
  subst h1' h2' h3' h4' h5'
  rfl

end QPTAlgorithm

end Papers.arxiv_2402_13324
