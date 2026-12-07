module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.Gates
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Computability.Language
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered Quantum Circuits, Complexity Classes, and Nekomata States

This module defines layered quantum circuits (depth, size, composition, adjoint, wire mapping),
the shallow quantum circuit complexity classes (`QNC^i`, `QAC^i`, `QTC^i`, `QNC^i_{wf}`,
`QNC^i[m]`, `QAC^i[m]`, `BQNC^i`, `BQAC^i`, `BQTC^i`, `BQNC^i_{wf}`), nekomata states, and
exact/approximate unitary implementation for Daniel Grier and Jackson Morris, *"Quantum
Threshold is Powerful"* (`arXiv:2411.04953`, Section 2, `main.tex:228-310`).

## Main definitions

* `PlacedGateDisjoint`, `placedGateDagger`, `circuitDagger`.
* `CircuitLayer`, `LayeredCircuit`, `LayeredCircuit.depth`, `LayeredCircuit.size`,
  `LayeredCircuit.toCircuit`, `LayeredCircuit.matrix`, `LayeredCircuit.eval`,
  `LayeredCircuit.IsOver`, `LayeredCircuit.append`, `LayeredCircuit.seq`,
  `LayeredCircuit.dagger`, `LayeredCircuit.mapWires`, `LayeredCircuit.SupportedOn`.
* `IsPolyBounded`, `embedZero`, `inputPad`, `lastQubitAcceptProb`, `QuantumCircuitFamily`,
  `ExactComputes`, `BoundedErrorComputes`, `ExactClass`, `BoundedErrorClass`, and the named
  circuit classes `QNC`, `QAC`, `QTC`, `QNCwf`, `QACwf`, `QTCwf`, `QNCMod`, `QACMod`, `BQNC`,
  `BQAC`, `BQTC`, `BQNCwf`.
* `permuteQubits`, `tensorQubits`, `mkNekomata`, `IsNekomata`, `IsApproxNekomata`,
  `ExactImplements`, `ApproxImplements`.

## Main results

* `placedGateDisjoint_commute`: disjointly placed gates commute.
* `LayeredCircuit.eval_append`, `LayeredCircuit.eval_dagger_eval`,
  `LayeredCircuit.eval_mapWires_embedState`: semantics of layered circuit operations.
* `measureProb_sub_le_two_mul_norm_sub`: measurement probability stability under `ℓ₂` state
  perturbation.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix Finset

/-! ### Layered Quantum Circuits, Depth, and Size (`main.tex:228-235`) -/

/-- Two placed gates on `n` qubits act on disjoint sets of wires. -/
def PlacedGateDisjoint {n : ℕ} (g₁ g₂ : PlacedGate n) : Prop :=
  ∀ i j, g₁.wires i ≠ g₂.wires j

theorem placedGateDisjoint_iff {n : ℕ} {g₁ g₂ : PlacedGate n} :
    PlacedGateDisjoint g₁ g₂ ↔ ∀ i j, g₁.wires i ≠ g₂.wires j :=
  Iff.rfl

/-- The adjoint (inverse) of a placed gate. -/
noncomputable def placedGateDagger {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, star g.gate, g.wires⟩

theorem placedGateDagger_matrix {n : ℕ} (g : PlacedGate n) :
    (placedGateDagger g).matrix = star g.matrix := by
  apply Subtype.ext
  ext y x
  change ((placedGateDagger g).matrix : Matrix _ _ ℂ) y x = (star (g.matrix : Matrix _ _ ℂ)) y x
  rw [PlacedGate.matrix_apply, Matrix.star_apply, PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i, g.wires i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, g.wires i = j) → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases hc : ∀ j, (¬∃ i, g.wires i = j) → y j = x j
  · have hc' : ∀ j, (¬∃ i, g.wires i = j) → x j = y j := hiff.mp hc
    have hc1 : ∀ j, (¬∃ i, (placedGateDagger g).wires i = j) → y j = x j := hc
    rw [ite_eq_left hc1, ite_eq_left hc']
    change (star (g.gate : Matrix _ _ ℂ)) (y ∘ g.wires) (x ∘ g.wires) = _
    rw [Matrix.star_apply]
  · have hc' : ¬∀ j, (¬∃ i, g.wires i = j) → x j = y j := fun h => hc (hiff.mpr h)
    have hc1 : ¬∀ j, (¬∃ i, (placedGateDagger g).wires i = j) → y j = x j := hc
    rw [ite_eq_right hc1, ite_eq_right hc', star_zero]

theorem placedGateDisjoint_commute {n : ℕ} {g₁ g₂ : PlacedGate n}
    (h : PlacedGateDisjoint g₁ g₂) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply]
  let z₁₂ : Fin n → Bool := fun j => if ∃ i, g₁.wires i = j then y j else x j
  let z₂₁ : Fin n → Bool := fun j => if ∃ i, g₂.wires i = j then y j else x j
  have hL : (∑ z : Fin n → Bool,
      (if ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j then
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) else 0) *
      (if ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j then
          (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires) else 0)) =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
    rw [Finset.sum_eq_single z₂₁]
    · by_cases hcond : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
      · have hc1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₂₁ j := by
          intro j hj1; dsimp only [z₂₁]
          split_ifs with hj2
          · rfl
          · exact hcond j hj1 hj2
        have hc2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₂₁ j = x j := fun j hj2 => ite_eq_right hj2
        have hz1 : z₂₁ ∘ g₁.wires = x ∘ g₁.wires :=
          funext fun i => ite_eq_right fun ⟨j, hj⟩ => h i j hj.symm
        have hz2 : z₂₁ ∘ g₂.wires = y ∘ g₂.wires :=
          funext fun i => ite_eq_left ⟨i, rfl⟩
        rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hcond, hz1, hz2]
      · rw [ite_eq_right hcond]
        split_ifs with hc1 hc2
        · exfalso; apply hcond; intro j hj1 hj2; exact (hc1 j hj1).trans (hc2 j hj2)
        · simp
        · simp
        · simp
    · intro z _ hz
      split_ifs with hc1 hc2
      · exfalso; apply hz; funext j
        dsimp only [z₂₁]
        by_cases hj2 : ∃ i, g₂.wires i = j
        · obtain ⟨i, rfl⟩ := hj2
          have hj1 : ¬∃ k, g₁.wires k = g₂.wires i := fun ⟨k, hk⟩ => h k i hk
          rw [ite_eq_left ⟨i, rfl⟩, ← hc1 _ hj1]
        · rw [ite_eq_right hj2, hc2 j hj2]
      · simp
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR : (∑ z : Fin n → Bool,
      (if ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j then
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) else 0) *
      (if ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j then
          (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires) else 0)) =
      if ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j then
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires) *
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires)
      else 0 := by
    rw [Finset.sum_eq_single z₁₂]
    · by_cases hcond : ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j
      · have hc1 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z₁₂ j := by
          intro j hj2; dsimp only [z₁₂]
          split_ifs with hj1
          · rfl
          · exact hcond j hj2 hj1
        have hc2 : ∀ j, (¬∃ i, g₁.wires i = j) → z₁₂ j = x j := fun j hj1 => ite_eq_right hj1
        have hz2 : z₁₂ ∘ g₂.wires = x ∘ g₂.wires :=
          funext fun i => ite_eq_right fun ⟨j, hj⟩ => h j i hj
        have hz1 : z₁₂ ∘ g₁.wires = y ∘ g₁.wires :=
          funext fun i => ite_eq_left ⟨i, rfl⟩
        rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hcond, hz1, hz2]
      · rw [ite_eq_right hcond]
        split_ifs with hc1 hc2
        · exfalso; apply hcond; intro j hj2 hj1; exact (hc1 j hj2).trans (hc2 j hj1)
        · simp
        · simp
        · simp
    · intro z _ hz
      split_ifs with hc1 hc2
      · exfalso; apply hz; funext j
        dsimp only [z₁₂]
        by_cases hj1 : ∃ i, g₁.wires i = j
        · obtain ⟨i, rfl⟩ := hj1
          have hj2 : ¬∃ k, g₂.wires k = g₁.wires i := fun ⟨k, hk⟩ => h i k hk.symm
          rw [ite_eq_left ⟨i, rfl⟩, ← hc1 _ hj2]
        · rw [ite_eq_right hj1, hc2 j hj1]
      · simp
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hL, hR]
  have hiff : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j) :=
    ⟨fun H j a b => H j b a, fun H j a b => H j b a⟩
  rw [if_congr hiff (mul_comm _ _) rfl]

/-- The adjoint (reversed, gatewise-conjugated) of a flat `Cslib.Quantum.Circuit`. -/
noncomputable def circuitDagger {n : ℕ} (C : Circuit n) : Circuit n :=
  C.reverse.map placedGateDagger

theorem circuitDagger_matrix {n : ℕ} (C : Circuit n) :
    Circuit.matrix (circuitDagger C) = star (Circuit.matrix C) := by
  induction C with
  | nil => simp [circuitDagger]
  | cons g C ih =>
    simp only [circuitDagger, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      placedGateDagger_matrix, star_mul]
    rw [← circuitDagger, ih]

/-- A single layer `(S_i, M_i)` of a layered quantum circuit (`definition:depth`,
`main.tex:229-231`): single-qubit gates `singles` followed by pairwise-disjoint multi-qubit
gates `multis`. -/
structure CircuitLayer (n : ℕ) where
  /-- Single-qubit gates applied before the multi-qubit layer. -/
  singles : List (PlacedGate n)
  /-- Non-overlapping multi-qubit gates applied in parallel. -/
  multis : List (PlacedGate n)
  /-- Every gate in `singles` acts on a single qubit. -/
  singles_arity : ∀ g ∈ singles, g.arity = 1
  /-- Gates in `multis` act on pairwise disjoint sets of qubits. -/
  multis_disjoint : multis.Pairwise PlacedGateDisjoint

/-- A layered quantum circuit `M_d S_d ⋯ M_1 S_1` (with optional trailing single-qubit gates)
explicitly witnessing its depth (`main.tex:229-234`). -/
structure LayeredCircuit (n : ℕ) where
  /-- Ordered list of `(S_i, M_i)` layers, applied first to last. -/
  layers : List (CircuitLayer n)
  /-- Optional trailing single-qubit gates applied after the final multi-qubit layer. -/
  finalSingles : List (PlacedGate n) := []
  /-- Every gate in `finalSingles` acts on a single qubit. -/
  finalSingles_arity : ∀ g ∈ finalSingles, g.arity = 1 := by simp

namespace LayeredCircuit

/-- The depth of a layered quantum circuit (number of multi-qubit layers, `main.tex:229-231`). -/
def depth {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  C.layers.length

/-- The size of a layered quantum circuit (total count of multi-qubit gates,
`main.tex:232-234`). -/
def size {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  (C.layers.map fun L => L.multis.length).sum

/-- Flatten a layered circuit into a `Cslib.Quantum.Circuit`. -/
def toCircuit {n : ℕ} (C : LayeredCircuit n) : Circuit n :=
  C.layers.flatMap (fun L => L.singles ++ L.multis) ++ C.finalSingles

/-- The unitary matrix realized by a layered circuit. -/
noncomputable def matrix {n : ℕ} (C : LayeredCircuit n) : unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix C.toCircuit

/-- The isometric action of a layered circuit on `Qubits n`. -/
noncomputable def eval {n : ℕ} (C : LayeredCircuit n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Circuit.eval C.toCircuit

theorem norm_eval {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) : ‖C.eval ψ‖ = ‖ψ‖ :=
  (C.eval).norm_map ψ

theorem depth_eq {n : ℕ} (C : LayeredCircuit n) : C.depth = C.layers.length := by rfl

theorem size_eq {n : ℕ} (C : LayeredCircuit n) :
    C.size = (C.layers.map fun L => L.multis.length).sum := by rfl

theorem toCircuit_eq {n : ℕ} (C : LayeredCircuit n) :
    C.toCircuit = C.layers.flatMap (fun L => L.singles ++ L.multis) ++ C.finalSingles := by rfl

theorem matrix_eq {n : ℕ} (C : LayeredCircuit n) :
    C.matrix = Circuit.matrix C.toCircuit := by rfl

theorem eval_eq {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval ψ = Circuit.eval C.toCircuit ψ := by rfl

theorem eval_eq_unitaryEquiv {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval ψ = unitaryEquiv C.matrix ψ := by rfl

theorem eval_ket_apply {n : ℕ} (C : LayeredCircuit n) (x y : Fin n → Bool) :
    (C.eval (ket x)).ofLp y = (C.matrix : Matrix _ _ ℂ) y x := by
  rw [eval_eq, matrix_eq]
  exact Circuit.eval_ket_apply C.toCircuit x y

/-- A layered circuit uses gates from `B` if every multi-qubit gate lies in `B` (arbitrary
single-qubit gates are always allowed). -/
def IsOver {n : ℕ} (B : Set (Σ k, Gate k)) (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C.layers, ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B

theorem isOver_iff {n : ℕ} {B : Set (Σ k, Gate k)} {C : LayeredCircuit n} :
    C.IsOver B ↔ ∀ L ∈ C.layers, ∀ g ∈ L.multis, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B :=
  Iff.rfl

theorem IsOver.mono {n : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} (hB : B₁ ⊆ B₂)
    {C : LayeredCircuit n} (hC : C.IsOver B₁) : C.IsOver B₂ :=
  fun L hL g hg => hB (hC L hL g hg)

theorem isOver_toCircuit {n : ℕ} {B : Set (Σ k, Gate k)}
    (h1 : singleQubitGates ⊆ B) {C : LayeredCircuit n} (hC : C.IsOver B) :
    Circuit.IsOver B C.toCircuit := by
  intro g hg
  simp only [toCircuit, List.mem_append, List.mem_flatMap] at hg
  rcases hg with ⟨L, hL, hs | hm⟩ | hfin
  · exact h1 (mem_singleQubitGates_iff.mpr (L.singles_arity g hs))
  · exact hC L hL g hm
  · exact h1 (mem_singleQubitGates_iff.mpr (C.finalSingles_arity g hfin))

/-- The empty depth-`0`, size-`0` layered circuit. -/
def empty (n : ℕ) : LayeredCircuit n where
  layers := []
  finalSingles := []
  finalSingles_arity := by simp

@[simp]
theorem depth_empty (n : ℕ) : (empty n).depth = 0 := by simp [empty, depth]

@[simp]
theorem size_empty (n : ℕ) : (empty n).size = 0 := by simp [empty, size]

@[simp]
theorem matrix_empty (n : ℕ) : (empty n).matrix = 1 := by simp [empty, matrix, toCircuit]

@[simp]
theorem eval_empty (n : ℕ) (ψ : Qubits n) : (empty n).eval ψ = ψ := by
  simp [eval, empty, toCircuit]

theorem isOver_empty (B : Set (Σ k, Gate k)) (n : ℕ) : (empty n).IsOver B := by
  intro L hL; simp [empty] at hL

/-- A depth-`0` layered circuit consisting solely of single-qubit gates. -/
def ofSingles {n : ℕ} (S : List (PlacedGate n)) (hS : ∀ g ∈ S, g.arity = 1) :
    LayeredCircuit n where
  layers := []
  finalSingles := S
  finalSingles_arity := hS

@[simp]
theorem depth_ofSingles {n : ℕ} (S : List (PlacedGate n)) (hS : ∀ g ∈ S, g.arity = 1) :
    (ofSingles S hS).depth = 0 := by simp [ofSingles, depth]

@[simp]
theorem size_ofSingles {n : ℕ} (S : List (PlacedGate n)) (hS : ∀ g ∈ S, g.arity = 1) :
    (ofSingles S hS).size = 0 := by simp [ofSingles, size]

@[simp]
theorem toCircuit_ofSingles {n : ℕ} (S : List (PlacedGate n)) (hS : ∀ g ∈ S, g.arity = 1) :
    (ofSingles S hS).toCircuit = S := by simp [ofSingles, toCircuit]

theorem isOver_ofSingles {n : ℕ} (B : Set (Σ k, Gate k)) (S : List (PlacedGate n))
    (hS : ∀ g ∈ S, g.arity = 1) : (ofSingles S hS).IsOver B := by
  intro L hL; simp [ofSingles] at hL

/-- A depth-`1`, size-`1` layered circuit containing a single placed multi-qubit gate. -/
def singleGate {n : ℕ} (g : PlacedGate n) : LayeredCircuit n where
  layers := [⟨[], [g], by simp, by simp⟩]
  finalSingles := []
  finalSingles_arity := by simp

@[simp]
theorem depth_singleGate {n : ℕ} (g : PlacedGate n) : (singleGate g).depth = 1 := by
  simp [singleGate, depth]

@[simp]
theorem size_singleGate {n : ℕ} (g : PlacedGate n) : (singleGate g).size = 1 := by
  simp [singleGate, size]

@[simp]
theorem toCircuit_singleGate {n : ℕ} (g : PlacedGate n) : (singleGate g).toCircuit = [g] := by
  simp [singleGate, toCircuit]

@[simp]
theorem matrix_singleGate {n : ℕ} (g : PlacedGate n) : (singleGate g).matrix = g.matrix := by
  simp [matrix, singleGate, toCircuit]

@[simp]
theorem eval_singleGate {n : ℕ} (g : PlacedGate n) (ψ : Qubits n) :
    (singleGate g).eval ψ = g.eval ψ := by
  simp [eval, singleGate, toCircuit]

theorem isOver_singleGate {n : ℕ} {B : Set (Σ k, Gate k)} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B) : (singleGate g).IsOver B := by
  intro L hL g' hg'
  simp only [singleGate, List.mem_singleton] at hL
  subst hL
  simp only [List.mem_singleton] at hg'
  subst hg'
  exact hg

/-- A single-qubit placed gate as a depth-`0`, size-`0` layered circuit. -/
def singleQubitGate {n : ℕ} (U : Gate 1) (q : Fin n) : LayeredCircuit n :=
  ofSingles [⟨1, U, ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩⟩] (by simp)

@[simp]
theorem depth_singleQubitGate {n : ℕ} (U : Gate 1) (q : Fin n) :
    (singleQubitGate U q).depth = 0 := by simp [singleQubitGate]

@[simp]
theorem size_singleQubitGate {n : ℕ} (U : Gate 1) (q : Fin n) :
    (singleQubitGate U q).size = 0 := by simp [singleQubitGate]

theorem isOver_singleQubitGate (B : Set (Σ k, Gate k)) {n : ℕ} (U : Gate 1) (q : Fin n) :
    (singleQubitGate U q).IsOver B :=
  isOver_ofSingles B _ _

theorem toCircuit_singleQubitGate {n : ℕ} (U : Gate 1) (q : Fin n) :
    (singleQubitGate U q).toCircuit =
      [⟨1, U, ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩⟩] := by
  simp [singleQubitGate]

/-- Sequential composition `C` followed by `D`, absorbing `C.finalSingles` into `D`'s first
single-qubit layer so depth adds cleanly. -/
def append {n : ℕ} (C D : LayeredCircuit n) : LayeredCircuit n :=
  match D.layers, D.finalSingles, D.finalSingles_arity with
  | [], fs, hfs =>
    { layers := C.layers
      finalSingles := C.finalSingles ++ fs
      finalSingles_arity := fun g hg =>
        (List.mem_append.mp hg).elim (C.finalSingles_arity g) (hfs g) }
  | L :: Ls, fs, hfs =>
    { layers := C.layers ++
        ({ singles := C.finalSingles ++ L.singles
           multis := L.multis
           singles_arity := fun g hg =>
             (List.mem_append.mp hg).elim (C.finalSingles_arity g) (L.singles_arity g)
           multis_disjoint := L.multis_disjoint } :: Ls)
      finalSingles := fs
      finalSingles_arity := hfs }

@[simp]
theorem depth_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).depth = C.depth + D.depth := by
  cases D with
  | mk layers fs hfs =>
    cases layers with
    | nil => simp [append, depth]
    | cons L Ls => simp [append, depth]

@[simp]
theorem size_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).size = C.size + D.size := by
  cases D with
  | mk layers fs hfs =>
    cases layers with
    | nil => simp [append, size]
    | cons L Ls => simp [append, size]

theorem toCircuit_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).toCircuit = C.toCircuit ++ D.toCircuit := by
  cases D with
  | mk layers fs hfs =>
    cases layers with
    | nil => simp [append, toCircuit, List.append_assoc]
    | cons L Ls => simp [append, toCircuit, List.append_assoc]

theorem matrix_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).matrix = D.matrix * C.matrix := by
  rw [matrix, toCircuit_append, Circuit.matrix_append]
  rfl

theorem eval_append {n : ℕ} (C D : LayeredCircuit n) (ψ : Qubits n) :
    (C.append D).eval ψ = D.eval (C.eval ψ) := by
  rw [eval, toCircuit_append, Circuit.eval_append]
  rfl

theorem isOver_append {n : ℕ} {B : Set (Σ k, Gate k)} {C D : LayeredCircuit n}
    (hC : C.IsOver B) (hD : D.IsOver B) : (C.append D).IsOver B := by
  cases D with
  | mk layers fs hfs =>
    cases layers with
    | nil =>
      intro L hL g hg
      exact hC L hL g hg
    | cons L₀ Ls =>
      intro L hL g hg
      simp only [append, List.mem_append, List.mem_cons] at hL
      rcases hL with hL | rfl | hL
      · exact hC L hL g hg
      · exact hD L₀ List.mem_cons_self g hg
      · exact hD L (List.mem_cons_of_mem _ hL) g hg

/-- Fold a list of layered circuits in sequence. -/
def seq {n : ℕ} : List (LayeredCircuit n) → LayeredCircuit n
  | [] => empty n
  | C :: Cs => C.append (seq Cs)

@[simp]
theorem depth_seq {n : ℕ} (Cs : List (LayeredCircuit n)) :
    (seq Cs).depth = (Cs.map depth).sum := by
  induction Cs with
  | nil => simp [seq]
  | cons C Cs ih => simp [seq, ih]

@[simp]
theorem size_seq {n : ℕ} (Cs : List (LayeredCircuit n)) :
    (seq Cs).size = (Cs.map size).sum := by
  induction Cs with
  | nil => simp [seq]
  | cons C Cs ih => simp [seq, ih]

theorem isOver_seq {n : ℕ} {B : Set (Σ k, Gate k)} {Cs : List (LayeredCircuit n)}
    (hCs : ∀ C ∈ Cs, C.IsOver B) : (seq Cs).IsOver B := by
  induction Cs with
  | nil => exact isOver_empty B n
  | cons C Cs ih =>
    exact isOver_append (hCs C List.mem_cons_self)
      (ih fun D hD => hCs D (List.mem_cons_of_mem _ hD))

theorem toCircuit_seq {n : ℕ} (Cs : List (LayeredCircuit n)) :
    (seq Cs).toCircuit = Cs.flatMap toCircuit := by
  induction Cs with
  | nil => simp [seq, empty, toCircuit]
  | cons C Cs ih => simp [seq, toCircuit_append, ih]

@[simp]
theorem eval_seq_nil {n : ℕ} (ψ : Qubits n) : (seq []).eval ψ = ψ := by
  simp [seq]

@[simp]
theorem eval_seq_cons {n : ℕ} (C : LayeredCircuit n) (Cs : List (LayeredCircuit n)) (ψ : Qubits n) :
    (seq (C :: Cs)).eval ψ = (seq Cs).eval (C.eval ψ) := by
  rw [seq, eval_append C]

/-- Structural recursion helper for `LayeredCircuit.dagger`. -/
private noncomputable def daggerLayers {n : ℕ} :
    List (CircuitLayer n) → (fs : List (PlacedGate n)) → (∀ g ∈ fs, g.arity = 1) →
      LayeredCircuit n
  | [], fs, hfs =>
    ofSingles (circuitDagger fs) fun g hg => by
      simp only [circuitDagger, List.mem_map, List.mem_reverse] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      exact hfs g' hg'
  | L :: Ls, fs, hfs =>
    let rest := daggerLayers Ls fs hfs
    let hrev : L.multis.reverse.Pairwise PlacedGateDisjoint :=
      List.pairwise_reverse.mpr (L.multis_disjoint.imp fun {a b} hab i j => (hab j i).symm)
    let Ldag : CircuitLayer n :=
      { singles := rest.finalSingles
        multis := circuitDagger L.multis
        singles_arity := rest.finalSingles_arity
        multis_disjoint := by
          simpa only [circuitDagger] using hrev.map placedGateDagger
            (fun {a b} hab i j => hab i j) }
    { layers := rest.layers ++ [Ldag]
      finalSingles := circuitDagger L.singles
      finalSingles_arity := fun g hg => by
        simp only [circuitDagger, List.mem_map, List.mem_reverse] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        exact L.singles_arity g' hg' }

/-- Adjoint (inverse) of a layered circuit, preserving depth and size. -/
noncomputable def dagger {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit n :=
  daggerLayers C.layers C.finalSingles C.finalSingles_arity

@[simp]
theorem depth_dagger {n : ℕ} (C : LayeredCircuit n) : C.dagger.depth = C.depth := by
  cases C with
  | mk layers fs hfs =>
    induction layers with
    | nil => simp [dagger, daggerLayers, ofSingles, depth]
    | cons L Ls ih =>
      simp only [dagger, daggerLayers, depth, List.length_append, List.length_cons] at ih ⊢
      exact congrArg (· + 1) ih

@[simp]
theorem size_dagger {n : ℕ} (C : LayeredCircuit n) : C.dagger.size = C.size := by
  cases C with
  | mk layers fs hfs =>
    induction layers with
    | nil => simp [dagger, daggerLayers, ofSingles, size]
    | cons L Ls ih =>
      simp only [dagger, daggerLayers, size, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, List.map_nil, List.sum_nil, add_zero, circuitDagger, List.length_map,
        List.length_reverse] at ih ⊢
      rw [ih, add_comm]

theorem toCircuit_dagger {n : ℕ} (C : LayeredCircuit n) :
    C.dagger.toCircuit = circuitDagger C.toCircuit := by
  cases C with
  | mk layers fs hfs =>
    induction layers with
    | nil => simp [dagger, daggerLayers, ofSingles, toCircuit]
    | cons L Ls ih =>
      simp only [dagger, daggerLayers, toCircuit, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] at ih ⊢
      have hcd : circuitDagger (L.singles ++ L.multis ++
            List.flatMap (fun L => L.singles ++ L.multis) Ls ++ fs) =
          circuitDagger (List.flatMap (fun L => L.singles ++ L.multis) Ls ++ fs) ++
          circuitDagger L.multis ++ circuitDagger L.singles := by
        simp [circuitDagger, List.append_assoc]
      rw [hcd, ← ih]
      simp [List.append_assoc]

theorem matrix_dagger {n : ℕ} (C : LayeredCircuit n) :
    C.dagger.matrix = star C.matrix := by
  rw [matrix, toCircuit_dagger C, circuitDagger_matrix]
  rfl

@[simp]
theorem eval_dagger_eval {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.dagger.eval (C.eval ψ) = ψ := by
  rw [← eval_append]
  change unitaryEquiv (C.append C.dagger).matrix ψ = ψ
  rw [matrix_append, matrix_dagger]
  have h1 : star C.matrix * C.matrix = 1 :=
    Subtype.ext (Unitary.coe_star_mul_self C.matrix)
  rw [h1, unitaryEquiv_one]

@[simp]
theorem eval_eval_dagger {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval (C.dagger.eval ψ) = ψ := by
  rw [← eval_append]
  change unitaryEquiv (C.dagger.append C).matrix ψ = ψ
  rw [matrix_append, matrix_dagger]
  have h1 : C.matrix * star C.matrix = 1 :=
    Subtype.ext (Unitary.coe_mul_star_self C.matrix)
  rw [h1, unitaryEquiv_one]

theorem isOver_dagger {n : ℕ} {B : Set (Σ k, Gate k)} (hB : StarClosed B)
    {C : LayeredCircuit n} (hC : C.IsOver B) : C.dagger.IsOver B := by
  cases C with
  | mk layers fs hfs =>
    induction layers with
    | nil =>
      intro L hL; simp [dagger, daggerLayers, ofSingles] at hL
    | cons L₀ Ls ih =>
      intro L hL g hg
      simp only [dagger, daggerLayers, List.mem_append, List.mem_singleton] at hL
      rcases hL with hL | rfl
      · exact ih (fun L' hL' => hC L' (List.mem_cons_of_mem _ hL')) L hL g hg
      · simp only [circuitDagger, List.mem_map, List.mem_reverse] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        exact hB.apply (hC L₀ List.mem_cons_self g' hg')

/-- Map every wire of a layered circuit along an embedding `e : Fin m ↪ Fin N`. -/
def mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) : LayeredCircuit N where
  layers := C.layers.map fun L =>
    { singles := L.singles.map (PlacedGate.mapWires e)
      multis := L.multis.map (PlacedGate.mapWires e)
      singles_arity := fun g hg => by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact L.singles_arity g' hg'
      multis_disjoint := L.multis_disjoint.map _ fun {a b} hab i j h =>
        hab i j (e.injective h) }
  finalSingles := C.finalSingles.map (PlacedGate.mapWires e)
  finalSingles_arity := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact C.finalSingles_arity g' hg'

@[simp]
theorem depth_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).depth = C.depth := by
  calc
    (C.mapWires e).depth = (C.layers.map _).length := rfl
    _ = C.layers.length := List.length_map _
    _ = C.depth := rfl

@[simp]
theorem size_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).size = C.size := by
  rw [size_eq (C.mapWires e), size_eq C]
  simp [mapWires, Function.comp_def]

theorem toCircuit_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).toCircuit = Circuit.mapWires e C.toCircuit := by
  rw [toCircuit_eq (C.mapWires e), toCircuit_eq C]
  simp [mapWires, Circuit.mapWires, List.map_append, List.map_flatMap, List.flatMap_map]

theorem matrix_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m)
    (y x : Fin N → Bool) :
    ((C.mapWires e).matrix : Matrix _ _ ℂ) y x =
      if AgreeOff e y x then (C.matrix : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) else 0 := by
  rw [matrix, toCircuit_mapWires]
  exact Circuit.matrix_mapWires e C.toCircuit y x

theorem eval_mapWires_embedState {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m)
    (x : Fin N → Bool) (ψ : Qubits m) :
    (C.mapWires e).eval (embedState e x ψ) = embedState e x (C.eval ψ) := by
  rw [eval, toCircuit_mapWires]
  exact Circuit.eval_mapWires_embedState C.toCircuit e x ψ

theorem isOver_mapWires {m N : ℕ} {B : Set (Σ k, Gate k)} (e : Fin m ↪ Fin N)
    {C : LayeredCircuit m} (hC : C.IsOver B) : (C.mapWires e).IsOver B := by
  intro L hL g hg
  obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact hC L' hL' g' hg'

/-- A circuit's gates all act within the wire subset `S : Finset (Fin n)`. -/
def SupportedOn {n : ℕ} (C : LayeredCircuit n) (S : Finset (Fin n)) : Prop :=
  (∀ L ∈ C.layers, (∀ g ∈ L.singles, ∀ i, g.wires i ∈ S) ∧
    (∀ g ∈ L.multis, ∀ i, g.wires i ∈ S)) ∧
  (∀ g ∈ C.finalSingles, ∀ i, g.wires i ∈ S)

theorem supportedOn_iff {n : ℕ} {C : LayeredCircuit n} {S : Finset (Fin n)} :
    C.SupportedOn S ↔
      (∀ L ∈ C.layers, (∀ g ∈ L.singles, ∀ i, g.wires i ∈ S) ∧
        (∀ g ∈ L.multis, ∀ i, g.wires i ∈ S)) ∧
      (∀ g ∈ C.finalSingles, ∀ i, g.wires i ∈ S) :=
  Iff.rfl

theorem supportedOn_empty (n : ℕ) (S : Finset (Fin n)) : (empty n).SupportedOn S :=
  ⟨by simp [empty], by simp [empty]⟩

theorem supportedOn_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).SupportedOn (Finset.univ.map e) := by
  refine ⟨fun L hL => ?_, fun g hg i => ?_⟩
  · obtain ⟨L', _, rfl⟩ := List.mem_map.mp hL
    constructor
    · intro g hg i
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      exact Finset.mem_map.mpr ⟨g'.wires i, Finset.mem_univ _, rfl⟩
    · intro g hg i
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      exact Finset.mem_map.mpr ⟨g'.wires i, Finset.mem_univ _, rfl⟩
  · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
    exact Finset.mem_map.mpr ⟨g'.wires i, Finset.mem_univ _, rfl⟩

end LayeredCircuit

/-! ### Quantum Circuit Complexity Classes (`main.tex:236-309`) -/

/-- A function `f : ℕ → ℕ` is polynomially bounded (`f n ≤ C * (n + 1) ^ k`). -/
def IsPolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n, f n ≤ C * (n + 1) ^ k

theorem isPolyBounded_iff {f : ℕ → ℕ} :
    IsPolyBounded f ↔ ∃ C k : ℕ, ∀ n, f n ≤ C * (n + 1) ^ k :=
  Iff.rfl

theorem isPolyBounded_const (c : ℕ) : IsPolyBounded (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

theorem isPolyBounded_id : IsPolyBounded id :=
  ⟨1, 1, fun n => by simp⟩

theorem isPolyBounded_add {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f n + g n) := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, max k₁ k₂, fun n => ?_⟩
  have ha : f n ≤ C₁ * (n + 1) ^ max k₁ k₂ :=
    (h₁ n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
  have hb : g n ≤ C₂ * (n + 1) ^ max k₁ k₂ :=
    (h₂ n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)))
  calc
    f n + g n ≤ C₁ * (n + 1) ^ max k₁ k₂ + C₂ * (n + 1) ^ max k₁ k₂ := Nat.add_le_add ha hb
    _ = (C₁ + C₂) * (n + 1) ^ max k₁ k₂ := (Nat.add_mul _ _ _).symm

theorem isPolyBounded_mul {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f n * g n) := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, k₁ + k₂, fun n => ?_⟩
  calc
    f n * g n ≤ (C₁ * (n + 1) ^ k₁) * (C₂ * (n + 1) ^ k₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (C₁ * C₂) * (n + 1) ^ (k₁ + k₂) := by rw [pow_add]; ring

theorem isPolyBounded_comp {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f (g n)) := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ * (C₂ + 1) ^ k₁, k₁ * k₂, fun n => ?_⟩
  have hgn : g n + 1 ≤ (C₂ + 1) * (n + 1) ^ k₂ := by
    have hpow : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow k₂ (n + 1) (Nat.succ_pos n)
    calc
      g n + 1 ≤ C₂ * (n + 1) ^ k₂ + (n + 1) ^ k₂ := Nat.add_le_add (h₂ n) hpow
      _ = (C₂ + 1) * (n + 1) ^ k₂ := by ring
  calc
    f (g n) ≤ C₁ * (g n + 1) ^ k₁ := h₁ (g n)
    _ ≤ C₁ * ((C₂ + 1) * (n + 1) ^ k₂) ^ k₁ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgn k₁)
    _ = C₁ * (C₂ + 1) ^ k₁ * (n + 1) ^ (k₁ * k₂) := by
        rw [mul_pow, ← pow_mul, mul_comm k₂ k₁, mul_assoc]

theorem isPolyBounded_mono {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) (hg : IsPolyBounded g) :
    IsPolyBounded f := by
  obtain ⟨C, k, hk⟩ := hg
  exact ⟨C, k, fun n => (hfg n).trans (hk n)⟩

/-- Embedding `Fin n ↪ Fin (n + a)` onto the first `n` qubits. -/
def firstEmb (n a : ℕ) : Fin n ↪ Fin (n + a) :=
  ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩

@[simp]
theorem firstEmb_apply (n a : ℕ) (i : Fin n) : firstEmb n a i = Fin.castAdd a i := by
  simp [firstEmb]

/-- Embed a state `ψ : Qubits n` into `Qubits (n + a)` with `a` ancillas initialized to `|0^a⟩`. -/
noncomputable def embedZero {n a : ℕ} (ψ : Qubits n) : Qubits (n + a) :=
  embedState (firstEmb n a) (fun _ => false) ψ

theorem embedZero_eq_embedState {n a : ℕ} (ψ : Qubits n) :
    embedZero (a := a) ψ = embedState (firstEmb n a) (fun _ => false) ψ := by
  simp [embedZero]

theorem embedZero_apply {n a : ℕ} (ψ : Qubits n) (y : Fin (n + a) → Bool) :
    (embedZero (a := a) ψ).ofLp y =
      if AgreeOff (firstEmb n a) y (fun _ => false) then ψ.ofLp (y ∘ firstEmb n a) else 0 := by
  simp [embedZero, embedState_apply]

theorem norm_embedZero {n a : ℕ} (ψ : Qubits n) : ‖embedZero (a := a) ψ‖ = ‖ψ‖ :=
  (embedState (firstEmb n a) (fun _ => false)).norm_map ψ

/-- Initial basis state `|x⟩|0^a⟩` on `n + a` qubits. -/
def inputPad (n a : ℕ) (x : Fin n → Bool) : Fin (n + a) → Bool :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else false

theorem inputPad_apply (n a : ℕ) (x : Fin n → Bool) (i : Fin (n + a)) :
    inputPad n a x i = if h : (i : ℕ) < n then x ⟨i, h⟩ else false := by
  simp [inputPad]

theorem embedZero_ket {n a : ℕ} (x : Fin n → Bool) :
    embedZero (a := a) (ket x) = ket (inputPad n a x) := by
  rw [embedZero, embedState_ket]
  congr 1
  funext i
  dsimp only [inputPad]
  by_cases hi : (i : ℕ) < n
  · have heq : i = firstEmb n a ⟨i, hi⟩ := Fin.ext rfl
    conv_lhs => rw [heq]
    rw [glue_apply_emb, dite_eq_left hi]
  · rw [dite_eq_right hi]
    refine glue_of_not _ _ _ fun j hj => hi ?_
    have : (i : ℕ) = j := (congrArg Fin.val hj).symm
    omega

theorem embedZero_add {n a : ℕ} (ψ φ : Qubits n) :
    embedZero (a := a) (ψ + φ) = embedZero ψ + embedZero φ :=
  map_add _ ψ φ

theorem embedZero_smul {n a : ℕ} (c : ℂ) (ψ : Qubits n) :
    embedZero (a := a) (c • ψ) = c • embedZero ψ :=
  map_smul _ c ψ

/-- The acceptance probability of a circuit `C` on `n + a` qubits (with `n + a > 0`) on input
`x : Fin n → Bool`, measuring the last qubit (`main.tex:244, 302`). -/
noncomputable def lastQubitAcceptProb {n a : ℕ} (hpos : 0 < n + a)
    (C : LayeredCircuit (n + a)) (x : Fin n → Bool) : ℝ :=
  measureProb (C.eval (ket (inputPad n a x)))
    (Finset.univ.filter fun y : Fin (n + a) → Bool =>
      y ⟨n + a - 1, Nat.sub_lt hpos one_pos⟩ = true)

theorem lastQubitAcceptProb_eq {n a : ℕ} (hpos : 0 < n + a)
    (C : LayeredCircuit (n + a)) (x : Fin n → Bool) :
    lastQubitAcceptProb hpos C x =
      measureProb (C.eval (ket (inputPad n a x)))
        (Finset.univ.filter fun y : Fin (n + a) → Bool =>
          y ⟨n + a - 1, Nat.sub_lt hpos one_pos⟩ = true) := by rfl

theorem lastQubitAcceptProb_nonneg {n a : ℕ} (hpos : 0 < n + a)
    (C : LayeredCircuit (n + a)) (x : Fin n → Bool) :
    0 ≤ lastQubitAcceptProb hpos C x :=
  measureProb_nonneg (C.eval (ket (inputPad n a x))) _

theorem lastQubitAcceptProb_le_one {n a : ℕ} (hpos : 0 < n + a)
    (C : LayeredCircuit (n + a)) (x : Fin n → Bool) :
    lastQubitAcceptProb hpos C x ≤ 1 := by
  have h := measureProb_le_measureProb_univ (C.eval (ket (inputPad n a x)))
    (Finset.univ.filter fun y : Fin (n + a) → Bool =>
      y ⟨n + a - 1, Nat.sub_lt hpos one_pos⟩ = true)
  rw [measureProb_univ, LayeredCircuit.norm_eval, norm_ket, one_pow] at h
  exact h

/-- A non-uniform family of layered quantum circuits `{C_n}` (`main.tex:238-241`), where `C_n`
acts on `n + ancilla n` qubits. -/
structure QuantumCircuitFamily where
  /-- Number of ancilla qubits on inputs of length `n`. -/
  ancilla : ℕ → ℕ
  /-- The layered circuit for input length `n`. -/
  circuit : (n : ℕ) → LayeredCircuit (n + ancilla n)

/-- A circuit family is a `B`-circuit family of polynomial width/size and depth `O(log^i n)`
(`main.tex:250-258`). -/
def QuantumCircuitFamily.InResourceBound (F : QuantumCircuitFamily)
    (B : Set (Σ k, Gate k)) (i : ℕ) : Prop :=
  (∀ n, (F.circuit n).IsOver B) ∧
  IsPolyBounded F.ancilla ∧
  IsPolyBounded (fun n => (F.circuit n).size) ∧
  ∃ d : ℕ, ∀ n, (F.circuit n).depth ≤ d * (Nat.log 2 (n + 1) + 1) ^ i

/-- A circuit family *exactly computes* a language `L ⊆ {0, 1}^*` (`definition:circuit-comp`,
`main.tex:243-249`): for all `n ≥ 1` and `x ∈ {0, 1}^n`, measuring the last qubit yields `|1⟩`
with probability `1` if `x ∈ L` and `0` if `x ∉ L`. -/
def ExactComputes (F : QuantumCircuitFamily) (L : Language Bool) : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → Bool),
    let p := lastQubitAcceptProb (by omega : 0 < n + F.ancilla n) (F.circuit n) x
    (List.ofFn x ∈ L → p = 1) ∧ (List.ofFn x ∉ L → p = 0)

/-- A circuit family computes `L ⊆ {0, 1}^*` with bounded error (`main.tex:301-307`): measuring
the last qubit yields `|1⟩` with probability `≥ 2/3` if `x ∈ L` and `≤ 1/3` if `x ∉ L`. -/
def BoundedErrorComputes (F : QuantumCircuitFamily) (L : Language Bool) : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → Bool),
    let p := lastQubitAcceptProb (by omega : 0 < n + F.ancilla n) (F.circuit n) x
    (List.ofFn x ∈ L → (2 : ℝ) / 3 ≤ p) ∧ (List.ofFn x ∉ L → p ≤ (1 : ℝ) / 3)

/-- Exact quantum circuit complexity class for gate set `B` and depth `O(log^i n)`. -/
def ExactClass (B : Set (Σ k, Gate k)) (i : ℕ) : Set (Language Bool) :=
  {L | ∃ F : QuantumCircuitFamily, F.InResourceBound B i ∧ ExactComputes F L}

/-- Bounded-error quantum circuit complexity class for gate set `B` and depth `O(log^i n)`. -/
def BoundedErrorClass (B : Set (Σ k, Gate k)) (i : ℕ) : Set (Language Bool) :=
  {L | ∃ F : QuantumCircuitFamily, F.InResourceBound B i ∧ BoundedErrorComputes F L}

theorem inResourceBound_iff {F : QuantumCircuitFamily} {B : Set (Σ k, Gate k)} {i : ℕ} :
    F.InResourceBound B i ↔
      (∀ n, (F.circuit n).IsOver B) ∧
      IsPolyBounded F.ancilla ∧
      IsPolyBounded (fun n => (F.circuit n).size) ∧
      ∃ d : ℕ, ∀ n, (F.circuit n).depth ≤ d * (Nat.log 2 (n + 1) + 1) ^ i :=
  Iff.rfl

theorem exactComputes_iff {F : QuantumCircuitFamily} {L : Language Bool} :
    ExactComputes F L ↔
      ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → Bool),
        let p := lastQubitAcceptProb (by omega : 0 < n + F.ancilla n) (F.circuit n) x
        (List.ofFn x ∈ L → p = 1) ∧ (List.ofFn x ∉ L → p = 0) :=
  Iff.rfl

theorem boundedErrorComputes_iff {F : QuantumCircuitFamily} {L : Language Bool} :
    BoundedErrorComputes F L ↔
      ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → Bool),
        let p := lastQubitAcceptProb (by omega : 0 < n + F.ancilla n) (F.circuit n) x
        (List.ofFn x ∈ L → (2 : ℝ) / 3 ≤ p) ∧ (List.ofFn x ∉ L → p ≤ (1 : ℝ) / 3) :=
  Iff.rfl

theorem mem_exactClass_iff {B : Set (Σ k, Gate k)} {i : ℕ} {L : Language Bool} :
    L ∈ ExactClass B i ↔ ∃ F : QuantumCircuitFamily, F.InResourceBound B i ∧ ExactComputes F L :=
  Iff.rfl

theorem mem_boundedErrorClass_iff {B : Set (Σ k, Gate k)} {i : ℕ} {L : Language Bool} :
    L ∈ BoundedErrorClass B i ↔
      ∃ F : QuantumCircuitFamily, F.InResourceBound B i ∧ BoundedErrorComputes F L :=
  Iff.rfl

theorem ExactClass.mono {B₁ B₂ : Set (Σ k, Gate k)} (hB : B₁ ⊆ B₂) (i : ℕ) :
    ExactClass B₁ i ⊆ ExactClass B₂ i := by
  rintro L ⟨F, ⟨hOver, hAnc, hSize, hDepth⟩, hComp⟩
  exact ⟨F, ⟨fun n => (hOver n).mono hB, hAnc, hSize, hDepth⟩, hComp⟩

theorem BoundedErrorClass.mono {B₁ B₂ : Set (Σ k, Gate k)} (hB : B₁ ⊆ B₂) (i : ℕ) :
    BoundedErrorClass B₁ i ⊆ BoundedErrorClass B₂ i := by
  rintro L ⟨F, ⟨hOver, hAnc, hSize, hDepth⟩, hComp⟩
  exact ⟨F, ⟨fun n => (hOver n).mono hB, hAnc, hSize, hDepth⟩, hComp⟩

theorem exactClass_subset_boundedErrorClass (B : Set (Σ k, Gate k)) (i : ℕ) :
    ExactClass B i ⊆ BoundedErrorClass B i := by
  rintro L ⟨F, hRes, hComp⟩
  refine ⟨F, hRes, fun n hn x => ?_⟩
  obtain ⟨h1, h0⟩ := hComp n hn x
  exact ⟨fun hx => by rw [h1 hx]; norm_num, fun hx => by rw [h0 hx]; norm_num⟩

/-- `QNC^i`: exact quantum circuits with 1- and 2-qubit gates, poly size, depth `O(log^i n)`. -/
abbrev QNC (i : ℕ) : Set (Language Bool) := ExactClass qncGates i

/-- `QAC^i`: exact quantum circuits with 1-qubit and generalized Toffoli gates. -/
abbrev QAC (i : ℕ) : Set (Language Bool) := ExactClass qacGates i

/-- `QTC^i`: exact quantum circuits with 1-qubit and Threshold gates. -/
abbrev QTC (i : ℕ) : Set (Language Bool) := ExactClass qtcGates i

/-- `QNC^i_{wf}`: exact quantum circuits with 1- and 2-qubit and Fanout gates. -/
abbrev QNCwf (i : ℕ) : Set (Language Bool) := ExactClass qncWfGates i

/-- `QAC^i_{wf}`: exact quantum circuits with 1- and 2-qubit, Toffoli, and Fanout gates. -/
abbrev QACwf (i : ℕ) : Set (Language Bool) := ExactClass qacWfGates i

/-- `QTC^i_{wf}`: exact quantum circuits with 1- and 2-qubit, Threshold, and Fanout gates. -/
abbrev QTCwf (i : ℕ) : Set (Language Bool) := ExactClass qtcWfGates i

/-- `QNC^i[m]`: exact quantum circuits with 1- and 2-qubit and `MOD_{n, m}` gates. -/
abbrev QNCMod (m i : ℕ) : Set (Language Bool) := ExactClass (qncModGates m) i

/-- `QAC^i[m]`: exact quantum circuits with 1- and 2-qubit, Toffoli, and `MOD_{n, m}` gates. -/
abbrev QACMod (m i : ℕ) : Set (Language Bool) := ExactClass (qacModGates m) i

/-- `BQNC^i`: bounded-error `QNC^i` (`main.tex:301-307`). -/
abbrev BQNC (i : ℕ) : Set (Language Bool) := BoundedErrorClass qncGates i

/-- `BQAC^i`: bounded-error `QAC^i` (`main.tex:309`). -/
abbrev BQAC (i : ℕ) : Set (Language Bool) := BoundedErrorClass qacGates i

/-- `BQTC^i`: bounded-error `QTC^i` (`main.tex:309`). -/
abbrev BQTC (i : ℕ) : Set (Language Bool) := BoundedErrorClass qtcGates i

/-- `BQNC^i_{wf}`: bounded-error `QNC^i_{wf}` (`main.tex:309`). -/
abbrev BQNCwf (i : ℕ) : Set (Language Bool) := BoundedErrorClass qncWfGates i

/-! ### Nekomata States and Exact/Approximate Unitary Implementation -/

/-- Reindex an `n`-qubit state by a qubit permutation `σ : Equiv.Perm (Fin n)`. -/
noncomputable def permuteQubits {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toFun φ := WithLp.toLp 2 fun x => φ.ofLp (x ∘ σ)
  invFun φ := WithLp.toLp 2 fun x => φ.ofLp (x ∘ σ.symm)
  map_add' φ ψ := by ext x; simp
  map_smul' c φ := by ext x; simp
  left_inv φ := by
    ext x
    change φ.ofLp ((x ∘ σ.symm) ∘ σ) = φ.ofLp x
    exact congrArg φ.ofLp (funext fun i => by simp)
  right_inv φ := by
    ext x
    change φ.ofLp ((x ∘ σ) ∘ σ.symm) = φ.ofLp x
    exact congrArg φ.ofLp (funext fun i => by simp)
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 fun x : Fin n → Bool => φ.ofLp (x ∘ σ) : Qubits n)‖ ^ 2 =
        ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ fun x => rfl
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

theorem permuteQubits_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (φ : Qubits n)
    (x : Fin n → Bool) :
    (permuteQubits σ φ).ofLp x = φ.ofLp (x ∘ σ) := by
  simp [permuteQubits]

theorem permuteQubits_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (φ : Qubits n)
    (x : Fin n → Bool) :
    ((permuteQubits σ).symm φ).ofLp x = φ.ofLp (x ∘ σ.symm) := by
  rfl

/-- Tensor product of an `n`-qubit state and an `m`-qubit state on `Fin (n + m)`. -/
noncomputable def tensorQubits {n m : ℕ} (φ : Qubits n) (ψ : Qubits m) : Qubits (n + m) :=
  WithLp.toLp 2 fun x : Fin (n + m) → Bool =>
    φ.ofLp (fun i : Fin n => x (Fin.castAdd m i)) *
      ψ.ofLp (fun j : Fin m => x (Fin.natAdd n j))

theorem tensorQubits_apply {n m : ℕ} (φ : Qubits n) (ψ : Qubits m) (x : Fin (n + m) → Bool) :
    (tensorQubits φ ψ).ofLp x =
      φ.ofLp (fun i : Fin n => x (Fin.castAdd m i)) *
        ψ.ofLp (fun j : Fin m => x (Fin.natAdd n j)) := by
  simp [tensorQubits]

/-- Split `Fin (n + m) → Bool` into the first `n` bits and last `m` bits. -/
def splitFinAdd (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun x := (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd n j))
  invFun p k := Fin.addCases p.1 p.2 k
  left_inv x := by funext k; refine Fin.addCases ?_ ?_ k <;> intro i <;> simp
  right_inv p := by ext i <;> simp

theorem splitFinAdd_apply (n m : ℕ) (x : Fin (n + m) → Bool) :
    splitFinAdd n m x = (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd n j)) := by
  simp [splitFinAdd]

theorem splitFinAdd_symm_apply (n m : ℕ) (p : (Fin n → Bool) × (Fin m → Bool)) (k : Fin (n + m)) :
    (splitFinAdd n m).symm p k = Fin.addCases p.1 p.2 k := by
  simp [splitFinAdd]

theorem norm_tensorQubits {n m : ℕ} (φ : Qubits n) (ψ : Qubits m) :
    ‖tensorQubits φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  have hsq : ‖tensorQubits φ ψ‖ ^ 2 = (‖φ‖ * ‖ψ‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : (∑ x : Fin (n + m) → Bool, ‖(tensorQubits φ ψ).ofLp x‖ ^ 2) =
        ∑ p : (Fin n → Bool) × (Fin m → Bool), ‖φ.ofLp p.1‖ ^ 2 * ‖ψ.ofLp p.2‖ ^ 2 := by
      refine Fintype.sum_equiv (splitFinAdd n m) _ _ fun x => ?_
      simp [tensorQubits_apply, splitFinAdd, mul_pow]
    rw [hsum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    two_ne_zero).mp hsq

theorem inner_tensorQubits {n m : ℕ} (φ₁ φ₂ : Qubits n) (ψ₁ ψ₂ : Qubits m) :
    inner ℂ (tensorQubits φ₁ ψ₁) (tensorQubits φ₂ ψ₂) = inner ℂ φ₁ φ₂ * inner ℂ ψ₁ ψ₂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    tensorQubits_apply, star_mul']
  have hsum : (∑ x : Fin (n + m) → Bool,
      ((φ₂.ofLp fun i => x (Fin.castAdd m i)) * (ψ₂.ofLp fun j => x (Fin.natAdd n j))) *
      (star (φ₁.ofLp fun i => x (Fin.castAdd m i)) *
        star (ψ₁.ofLp fun j => x (Fin.natAdd n j)))) =
      ∑ p : (Fin n → Bool) × (Fin m → Bool),
        (φ₂.ofLp p.1 * star (φ₁.ofLp p.1)) * (ψ₂.ofLp p.2 * star (ψ₁.ofLp p.2)) := by
    refine Fintype.sum_equiv (splitFinAdd n m) _ _ fun x => ?_
    simp only [splitFinAdd, Equiv.coe_fn_mk]
    ring
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Canonical `n`-nekomata state on `n + m` qubits with target qubits in the first `n` positions:
`(1 / √2) (|0^n⟩ ⊗ |ψ₀⟩ + |1^n⟩ ⊗ |ψ₁⟩)` (`NEKOMATA`, `main.tex:271-277`). -/
noncomputable def mkNekomata {n m : ℕ} (ψ₀ ψ₁ : Qubits m) : Qubits (n + m) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (tensorQubits (ket (fun _ : Fin n => false)) ψ₀ +
      tensorQubits (ket (fun _ : Fin n => true)) ψ₁)

theorem mkNekomata_eq {n m : ℕ} (ψ₀ ψ₁ : Qubits m) :
    mkNekomata (n := n) ψ₀ ψ₁ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (tensorQubits (ket (fun _ : Fin n => false)) ψ₀ +
          tensorQubits (ket (fun _ : Fin n => true)) ψ₁) := by
  simp [mkNekomata]

theorem norm_mkNekomata {n m : ℕ} (hn : 0 < n) {ψ₀ ψ₁ : Qubits m}
    (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) :
    ‖mkNekomata (n := n) ψ₀ ψ₁‖ = 1 := by
  have h01 : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
    have := congrFun h ⟨0, hn⟩
    simp at this
  have horth : inner ℂ (tensorQubits (ket (fun _ : Fin n => false)) ψ₀)
      (tensorQubits (ket (fun _ : Fin n => true)) ψ₁) = 0 := by
    rw [inner_tensorQubits]
    have hket : inner ℂ (ket (fun _ : Fin n => false)) (ket (fun _ : Fin n => true)) = 0 := by
      simp [ket, EuclideanSpace.inner_single_left, h01]
    rw [hket, zero_mul]
  have hsq : ‖mkNekomata (n := n) ψ₀ ψ₁‖ ^ 2 = 1 := by
    rw [mkNekomata, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_pow, Real.sq_sqrt (by norm_num), norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero,
      add_zero, norm_tensorQubits, norm_tensorQubits, norm_ket, norm_ket, h₀, h₁]
    norm_num
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hsq)

/-- A state `φ` on `n + m` qubits is an `n`-nekomata if up to some qubit ordering it has the form
`(|0^n⟩ ⊗ |ψ₀⟩ + |1^n⟩ ⊗ |ψ₁⟩) / √2` for unit `m`-qubit states `ψ₀, ψ₁`
(`NEKOMATA`, `main.tex:271-277`). -/
def IsNekomata (n m : ℕ) (φ : Qubits (n + m)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin (n + m))) (ψ₀ ψ₁ : Qubits m),
    ‖ψ₀‖ = 1 ∧ ‖ψ₁‖ = 1 ∧ permuteQubits σ φ = mkNekomata (n := n) ψ₀ ψ₁

/-- A state `φ` on `n + m` qubits is an `ε`-approximate `n`-nekomata if `|⟨ν | φ⟩|^2 ≥ 1 - ε`
for some `n`-nekomata `ν` (`ANEKOMATA`, `main.tex:284-286`). -/
def IsApproxNekomata (n m : ℕ) (ε : ℝ) (φ : Qubits (n + m)) : Prop :=
  ∃ ν : Qubits (n + m), IsNekomata n m ν ∧ 1 - ε ≤ ‖inner ℂ ν φ‖ ^ 2

theorem isNekomata_iff {n m : ℕ} {φ : Qubits (n + m)} :
    IsNekomata n m φ ↔
      ∃ (σ : Equiv.Perm (Fin (n + m))) (ψ₀ ψ₁ : Qubits m),
        ‖ψ₀‖ = 1 ∧ ‖ψ₁‖ = 1 ∧ permuteQubits σ φ = mkNekomata (n := n) ψ₀ ψ₁ :=
  Iff.rfl

theorem isApproxNekomata_iff {n m : ℕ} {ε : ℝ} {φ : Qubits (n + m)} :
    IsApproxNekomata n m ε φ ↔
      ∃ ν : Qubits (n + m), IsNekomata n m ν ∧ 1 - ε ≤ ‖inner ℂ ν φ‖ ^ 2 :=
  Iff.rfl

/-- A layered circuit `C` on `n + a` qubits *exactly implements* `U : Gate n` (with `a` clean
zero-initialized ancillas) if `C (|ψ⟩ ⊗ |0^a⟩) = (U |ψ⟩) ⊗ |0^a⟩` for every `ψ : Qubits n`. -/
def ExactImplements {n a : ℕ} (U : Gate n) (C : LayeredCircuit (n + a)) : Prop :=
  ∀ ψ : Qubits n, C.eval (embedZero (a := a) ψ) = embedZero (a := a) (unitaryEquiv U ψ)

theorem exactImplements_iff {n a : ℕ} {U : Gate n} {C : LayeredCircuit (n + a)} :
    ExactImplements U C ↔
      ∀ ψ : Qubits n, C.eval (embedZero (a := a) ψ) = embedZero (a := a) (unitaryEquiv U ψ) :=
  Iff.rfl

/-- A layered circuit `C` on `n + a` qubits *`ε`-approximately implements* `U : Gate n` in
operator norm on the zero-ancilla subspace (`main.tex:287`):
`‖C (|ψ⟩ ⊗ |0^a⟩) - (U |ψ⟩) ⊗ |0^a⟩‖ ≤ ε ‖ψ‖` for all `ψ : Qubits n`. -/
def ApproxImplements {n a : ℕ} (U : Gate n) (C : LayeredCircuit (n + a)) (ε : ℝ) : Prop :=
  ∀ ψ : Qubits n,
    ‖C.eval (embedZero (a := a) ψ) - embedZero (a := a) (unitaryEquiv U ψ)‖ ≤ ε * ‖ψ‖

theorem approxImplements_iff {n a : ℕ} {U : Gate n} {C : LayeredCircuit (n + a)} {ε : ℝ} :
    ApproxImplements U C ε ↔
      ∀ ψ : Qubits n,
        ‖C.eval (embedZero (a := a) ψ) - embedZero (a := a) (unitaryEquiv U ψ)‖ ≤ ε * ‖ψ‖ :=
  Iff.rfl

theorem ExactImplements.toApprox {n a : ℕ} {U : Gate n} {C : LayeredCircuit (n + a)}
    (h : ExactImplements U C) {ε : ℝ} (hε : 0 ≤ ε) : ApproxImplements U C ε := by
  intro ψ
  rw [h ψ, sub_self, norm_zero]
  exact mul_nonneg hε (norm_nonneg ψ)

/-- Measurement probability perturbation from `ℓ₂` state distance: for unit states `φ, ψ`,
`|measureProb φ S - measureProb ψ S| ≤ 2 ‖φ - ψ‖`. -/
theorem measureProb_sub_le_two_mul_norm_sub {ι : Type*} [Fintype ι]
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) (S : Finset ι) :
    |measureProb φ S - measureProb ψ S| ≤ 2 * ‖φ - ψ‖ := by
  classical
  let proj : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun v => WithLp.toLp 2 fun y => if y ∈ S then v.ofLp y else 0
  have hnorm_proj (v : EuclideanSpace ℂ ι) : ‖proj v‖ ^ 2 = measureProb v S := by
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    simp only [proj, apply_ite (‖·‖ ^ 2), norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hproj_le (v : EuclideanSpace ℂ ι) : ‖proj v‖ ≤ ‖v‖ := by
    have hle : ‖proj v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hnorm_proj, ← measureProb_univ]
      exact measureProb_le_measureProb_univ v S
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  have hproj_sub : proj φ - proj ψ = proj (φ - ψ) := by
    ext y
    simp only [proj, WithLp.ofLp_sub, Pi.sub_apply]
    split_ifs <;> simp
  have hdiff : |‖proj φ‖ ^ 2 - ‖proj ψ‖ ^ 2| = |‖proj φ‖ - ‖proj ψ‖| * (‖proj φ‖ + ‖proj ψ‖) := by
    rw [show ‖proj φ‖ ^ 2 - ‖proj ψ‖ ^ 2 = (‖proj φ‖ - ‖proj ψ‖) * (‖proj φ‖ + ‖proj ψ‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [← hnorm_proj φ, ← hnorm_proj ψ, hdiff]
  have h1 : |‖proj φ‖ - ‖proj ψ‖| ≤ ‖φ - ψ‖ :=
    (abs_norm_sub_norm_le (proj φ) (proj ψ)).trans (by rw [hproj_sub]; exact hproj_le (φ - ψ))
  have h2 : ‖proj φ‖ + ‖proj ψ‖ ≤ 2 := by
    have ha := (hproj_le φ).trans_eq hφ
    have hb := (hproj_le ψ).trans_eq hψ
    linarith
  calc
    |‖proj φ‖ - ‖proj ψ‖| * (‖proj φ‖ + ‖proj ψ‖) ≤ ‖φ - ψ‖ * 2 :=
      mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = 2 * ‖φ - ψ‖ := mul_comm _ _

end Papers.arxiv_2411_04953
