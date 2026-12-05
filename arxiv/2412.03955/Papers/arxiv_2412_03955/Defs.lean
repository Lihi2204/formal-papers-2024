module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Szczepanik, Emil Zak, "Utilizing
   redundancies in Qubit Hilbert Space to reduce entangling gate counts in the Unitary
   Vibrational Coupled-Cluster Method", arXiv:2412.03955, https://arxiv.org/abs/2412.03955.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Definitions: Direct Mapping, UVCC Ansatz, and `m`-Excitation Unitaries

This module formalizes the foundational objects of Section 2 of Szczepanik and Zak
(`arXiv:2412.03955`, `main.tex:308-370`) on top of `Cslib.Quantum`:

- **Direct (unary) vibrational encoding** (`main.tex:311-313`, eq. (1)): one-hot encoding of `d`
  harmonic oscillator eigenstates into `d` qubits, its multi-mode extension for arbitrary mode
  basis sizes `d : Fin M → ℕ`, and the resulting `3^m`-dimensional no-double-occupancy physical
  subspace on `2m` active mode qubits (`IsPhysicalBitstring`, `physicalSubspace`).
- **UVCC cluster unitarity** (`main.tex:317`, eq. `eq:UVCC_ansatz`): for any matrix `T`,
  `exp (T - Tᴴ)` is unitary (`exp_sub_conjTranspose_mem_unitaryGroup`).
- **`m`-excitation unitary** (`main.tex:336-361`, eqs. `eq:exc_unitary`, `eq:rot1`, `eq:rot2`,
  `eq:rot3`): `excitationUnitary m θ = exp (θ (|e_m⟩⟨g_m| - |g_m⟩⟨e_m|))` in little-endian mode
  ordering `|q_{2j+1} q_{2j}⟩_j`, its closed-form expansion, and its exact 2D rotation action on
  `|g_m⟩`, `|e_m⟩`, and orthogonal states.
- **Single-qubit Clifford+`T` / `RY` gates, multi-controlled `RY`, and circuit CNOT counts**:
  `pauliY`, `phaseS`, `phaseSdg`, `phaseTdg`, `ryGate` (proved equal to `exp (-i (φ/2) Y)`),
  `multiControlledRY`, `circuitDagger`, and `cnotCount` with structural single-qubit+CNOT gate
  invariants.

## Main definitions

* `Papers.arxiv_2412_03955.unaryBitstring`, `unaryKet`, `multiModeUnaryBitstring`: direct
  (unary) mapping of vibrational modes into qubits.
* `Papers.arxiv_2412_03955.IsPhysicalBitstring`, `physicalSubspace`: the `3^m`-dimensional
  no-double-occupancy subspace on `2m` active qubits.
* `Papers.arxiv_2412_03955.groundBitstring`, `excitedBitstring`, `groundKet`, `excitedKet`:
  the states `|g_m⟩ = ⊗ |01⟩_i` and `|e_m⟩ = ⊗ |10⟩_i`.
* `Papers.arxiv_2412_03955.excitationGen`, `excitationUnitary`: the `m`-excitation generator
  and matrix exponential unitary `U_m(θ)`.
* `Papers.arxiv_2412_03955.pauliY`, `ryGate`, `phaseS`, `phaseSdg`, `phaseTdg`,
  `multiControlledRY`: elementary and multi-controlled rotation gates.
* `Papers.arxiv_2412_03955.cnotCount`, `IsSingleQubitOrCNOTCircuit`, `circuitDagger`: CNOT
  counting and adjoint circuits.

## Main results

* `Papers.arxiv_2412_03955.card_physicalBitstrings`: the active-mode physical subspace has
  dimension `3 ^ m` inside the `4 ^ m`-dimensional qubit space.
* `Papers.arxiv_2412_03955.exp_sub_conjTranspose_mem_unitaryGroup`: `exp (T - Tᴴ)` is unitary.
* `Papers.arxiv_2412_03955.excitationUnitary_apply_ground`, `excitationUnitary_apply_excited`,
  `excitationUnitary_apply_orth`: eqs. `eq:rot1`–`eq:rot3` of `main.tex:348-361`.
* `Papers.arxiv_2412_03955.ryMatrix_eq_exp_pauliY`: `ryMatrix φ = exp (-i (φ/2) Y)`.
-/

public section

namespace Papers.arxiv_2412_03955

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder

/-! ### Direct (unary) mapping and the physical subspace -/

/-- The one-hot computational basis bitstring encoding the `n`-th eigenstate of a `d`-level
vibrational mode in the direct (unary) mapping (`main.tex:311-313`, eq. (1)). -/
def unaryBitstring (d : ℕ) (n : Fin d) : Fin d → Bool :=
  fun j ↦ decide (j = n)

@[simp]
theorem unaryBitstring_apply (d : ℕ) (n j : Fin d) :
    unaryBitstring d n j = decide (j = n) := by
  rfl

/-- The `n`-th eigenstate `|n⟩` of a `d`-level vibrational mode in the direct (unary) mapping
(`main.tex:311-313`, eq. (1)). -/
noncomputable def unaryKet (d : ℕ) (n : Fin d) : Qubits d :=
  ket (unaryBitstring d n)

/-- Distinct eigenstates map to distinct one-hot bitstrings. -/
theorem unaryBitstring_injective (d : ℕ) : Function.Injective (unaryBitstring d) := by
  intro a b hab
  have h := congrFun hab a
  simpa [unaryBitstring] using h

/-- Every unary basis bitstring has Hamming weight `1`. -/
theorem card_unaryBitstring_true (d : ℕ) (n : Fin d) :
    (Finset.univ.filter fun j : Fin d ↦ unaryBitstring d n j = true).card = 1 := by
  have hset : (Finset.univ.filter fun j : Fin d ↦ unaryBitstring d n j = true) = {n} := by
    ext j
    simp [unaryBitstring]
  rw [hset, Finset.card_singleton]

/-- The direct-mapping states `{|n⟩}_{n < d}` form an orthonormal family in `Qubits d`. -/
theorem orthonormal_unaryKet (d : ℕ) : Orthonormal ℂ (unaryKet d) := by
  refine ⟨fun n ↦ ?_, fun a b hab ↦ ?_⟩
  · simp [unaryKet]
  · simp only [unaryKet, ket, EuclideanSpace.inner_single_left, map_one, one_mul]
    change (ket (unaryBitstring d b)).ofLp (unaryBitstring d a) = 0
    rw [ket_apply]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hab (unaryBitstring_injective d h))

/-- The total number of qubits required by the direct mapping for `M` vibrational modes with basis
sizes `d : Fin M → ℕ`. -/
@[expose] def totalModeQubits {M : ℕ} (d : Fin M → ℕ) : ℕ :=
  ∑ i : Fin M, d i

/-- The physical (unary) basis bitstring for an `M`-mode vibrational state `v : ∀ i, Fin (d i)`
indexed by the tagged qubit space `(i : Fin M) × Fin (d i)`. -/
def multiModeUnaryBitstring {M : ℕ} (d : Fin M → ℕ) (v : ∀ i : Fin M, Fin (d i)) :
    (Σ i : Fin M, Fin (d i)) → Bool :=
  fun q ↦ unaryBitstring (d q.1) (v q.1) q.2

/-- A computational basis bitstring on the tagged multi-mode register is physical in the direct
mapping iff each mode has Hamming weight `1`. -/
@[expose] def IsMultiModeUnary {M : ℕ} (d : Fin M → ℕ) (x : (Σ i : Fin M, Fin (d i)) → Bool) :
    Prop :=
  ∀ i : Fin M, ∃! l : Fin (d i), x ⟨i, l⟩ = true

instance instDecidablePredIsMultiModeUnary {M : ℕ} (d : Fin M → ℕ) :
    DecidablePred (IsMultiModeUnary d) := by
  intro x
  unfold IsMultiModeUnary ExistsUnique
  infer_instance

/-- Every encoded multi-mode vibrational state satisfies `IsMultiModeUnary`. -/
theorem isMultiModeUnary_multiModeUnaryBitstring {M : ℕ} (d : Fin M → ℕ)
    (v : ∀ i : Fin M, Fin (d i)) :
    IsMultiModeUnary d (multiModeUnaryBitstring d v) := by
  intro i
  refine ⟨v i, by simp [multiModeUnaryBitstring], fun l hl ↦ ?_⟩
  simpa [multiModeUnaryBitstring] using hl

/-- The number of physical basis states in the multi-mode direct mapping is `∏ i, d i`. -/
theorem card_multiModeUnary {M : ℕ} (d : Fin M → ℕ) :
    Fintype.card {x : (Σ i : Fin M, Fin (d i)) → Bool // IsMultiModeUnary d x} =
      ∏ i : Fin M, d i := by
  let e : (∀ i : Fin M, Fin (d i)) ≃
      {x : (Σ i : Fin M, Fin (d i)) → Bool // IsMultiModeUnary d x} :=
    { toFun := fun v ↦ ⟨multiModeUnaryBitstring d v, isMultiModeUnary_multiModeUnaryBitstring d v⟩
      invFun := fun x i ↦ Classical.choose (x.2 i)
      left_inv := fun v ↦ by
        funext i
        have hspec := Classical.choose_spec (isMultiModeUnary_multiModeUnaryBitstring d v i)
        simpa [multiModeUnaryBitstring] using hspec.1
      right_inv := fun x ↦ by
        apply Subtype.ext
        funext ⟨i, l⟩
        have hspec := Classical.choose_spec (x.2 i)
        simp only [multiModeUnaryBitstring, unaryBitstring_apply]
        by_cases hl : l = Classical.choose (x.2 i)
        · subst hl; simp [hspec.1]
        · simp only [hl, decide_false]
          cases hx : x.1 ⟨i, l⟩
          · rfl
          · exact False.elim (hl (hspec.2 l hx)) }
  rw [← Fintype.card_congr e, Fintype.card_pi]
  simp

/-- Predicate characterizing computational basis bitstrings on `2 * m` active mode qubits that
belong to the direct-mapping physical subspace: no mode pair `(q_{2j}, q_{2j+1})` is simultaneously
occupied in state `|11⟩_j` (`main.tex:369, 407`). -/
@[expose] def IsPhysicalBitstring (m : ℕ) (x : Fin (2 * m) → Bool) : Prop :=
  ∀ j : Fin m, ¬ (x ⟨2 * j.1, by omega⟩ = true ∧ x ⟨2 * j.1 + 1, by omega⟩ = true)

instance instDecidablePredIsPhysicalBitstring (m : ℕ) :
    DecidablePred (IsPhysicalBitstring m) := by
  intro x
  unfold IsPhysicalBitstring
  infer_instance

/-- Restricting any multi-mode unary basis state to two distinct levels `(l₀ j, l₁ j)` of each of
`m` modes always produces a bitstring satisfying `IsPhysicalBitstring m`. -/
theorem isPhysicalBitstring_of_multiModeUnary {M m : ℕ} {d : Fin M → ℕ}
    {x : (Σ i : Fin M, Fin (d i)) → Bool} (hx : IsMultiModeUnary d x)
    (modeIdx : Fin m → Fin M) (l₀ l₁ : ∀ j : Fin m, Fin (d (modeIdx j)))
    (hne : ∀ j : Fin m, l₀ j ≠ l₁ j) :
    IsPhysicalBitstring m (fun k ↦
      if k.1 % 2 = 0 then x ⟨modeIdx ⟨k.1 / 2, by omega⟩, l₀ ⟨k.1 / 2, by omega⟩⟩
      else x ⟨modeIdx ⟨k.1 / 2, by omega⟩, l₁ ⟨k.1 / 2, by omega⟩⟩) := by
  intro j ⟨h0, h1⟩
  have hev : (2 * j.1) % 2 = 0 := by omega
  have hodd : (2 * j.1 + 1) % 2 ≠ 0 := by omega
  have hj0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
  have hj1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
  simp only [hev, ↓reduceIte] at h0
  simp only [hodd, ↓reduceIte] at h1
  rw [hj0] at h0
  rw [hj1] at h1
  obtain ⟨u, _, hu⟩ := hx (modeIdx j)
  exact hne j ((hu _ h0).trans (hu _ h1).symm)

/-- The direct-mapping physical subspace of `Qubits (2 * m)`: states supported exclusively on
bitstrings satisfying `IsPhysicalBitstring m`. -/
noncomputable def physicalSubspace (m : ℕ) : Submodule ℂ (Qubits (2 * m)) where
  carrier := {ψ | ∀ x, ¬ IsPhysicalBitstring m x → ψ.ofLp x = 0}
  add_mem' {ψ φ} hψ hφ x hx := by simp [hψ x hx, hφ x hx]
  zero_mem' _ _ := rfl
  smul_mem' c {ψ} hψ x hx := by simp [hψ x hx]

theorem mem_physicalSubspace_iff {m : ℕ} {ψ : Qubits (2 * m)} :
    ψ ∈ physicalSubspace m ↔ ∀ x, ¬ IsPhysicalBitstring m x → ψ.ofLp x = 0 := by
  rfl

theorem ket_mem_physicalSubspace {m : ℕ} {x : Fin (2 * m) → Bool} (hx : IsPhysicalBitstring m x) :
    ket x ∈ physicalSubspace m := by
  intro y hy
  rw [ket_apply]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hy (h ▸ hx))

/-- Every state in `physicalSubspace m` is a linear combination of physical basis kets. -/
theorem eq_sum_physical_ket {m : ℕ} {ψ : Qubits (2 * m)} (hψ : ψ ∈ physicalSubspace m) :
    ψ = ∑ x ∈ Finset.univ.filter (IsPhysicalBitstring m), ψ.ofLp x • ket x := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (IsPhysicalBitstring m)
    (fun x ↦ ψ.ofLp x • ket x)).trans (sum_smul_ket ψ)
  have hzero :
      ∑ x ∈ Finset.univ.filter (fun y ↦ ¬ IsPhysicalBitstring m y), ψ.ofLp x • ket x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [hψ x (Finset.mem_filter.mp hx).2, zero_smul]
  rw [hzero, add_zero] at hsplit
  exact hsplit.symm

/-- Two linear maps on `Qubits (2 * m)` agree on `physicalSubspace m` iff they agree on every
physical computational basis ket `ket x`. -/
theorem eqOn_physicalSubspace_iff {m : ℕ} (L₁ L₂ : Qubits (2 * m) →ₗ[ℂ] Qubits (2 * m)) :
    (∀ ψ ∈ physicalSubspace m, L₁ ψ = L₂ ψ) ↔
      ∀ x, IsPhysicalBitstring m x → L₁ (ket x) = L₂ (ket x) := by
  constructor
  · intro h x hx
    exact h (ket x) (ket_mem_physicalSubspace hx)
  · intro h ψ hψ
    rw [eq_sum_physical_ket hψ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [map_smul, map_smul, h x (Finset.mem_filter.mp hx).2]

/-- The number of computational basis states in `physicalSubspace m` is `3 ^ m`. -/
theorem card_physicalBitstrings (m : ℕ) :
    (Finset.univ.filter (IsPhysicalBitstring m)).card = 3 ^ m := by
  let pairType := {p : Bool × Bool // ¬ (p.1 = true ∧ p.2 = true)}
  have hpair : Fintype.card pairType = 3 := by decide
  let e : {x : Fin (2 * m) → Bool // IsPhysicalBitstring m x} ≃ (Fin m → pairType) :=
    { toFun := fun x j ↦
        ⟨(x.1 ⟨2 * j.1, by omega⟩, x.1 ⟨2 * j.1 + 1, by omega⟩), x.2 j⟩
      invFun := fun f ↦
        ⟨fun k ↦ if k.1 % 2 = 0 then (f ⟨k.1 / 2, by omega⟩).1.1
          else (f ⟨k.1 / 2, by omega⟩).1.2,
         fun j ↦ by
           have hev : (2 * j.1) % 2 = 0 := by omega
           have hodd : (2 * j.1 + 1) % 2 ≠ 0 := by omega
           have hd0 : (2 * j.1) / 2 = j.1 := by omega
           have hd1 : (2 * j.1 + 1) / 2 = j.1 := by omega
           simpa [hev, hodd, hd0, hd1] using (f j).2⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        funext k
        by_cases hk : k.1 % 2 = 0
        · simp only [hk, ↓reduceIte]
          exact congrArg x.1 (Fin.ext (by dsimp; omega))
        · simp only [hk, ↓reduceIte]
          exact congrArg x.1 (Fin.ext (by dsimp; omega))
      right_inv := fun f ↦ by
        funext j
        apply Subtype.ext
        have hev : (2 * j.1) % 2 = 0 := by omega
        have hd0 : (2 * j.1) / 2 = j.1 := by omega
        have hd1 : (2 * j.1 + 1) / 2 = j.1 := by omega
        ext <;> simp [hev, hd0, hd1] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hpair, Fintype.card_fin]

/-- The full `2m`-qubit computational basis has cardinality `4 ^ m`. -/
theorem card_allBitstrings (m : ℕ) :
    Fintype.card (Fin (2 * m) → Bool) = 4 ^ m := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
  norm_num

/-! ### Ground and excited active-mode basis states (`|g_m⟩` and `|e_m⟩`) -/

/-- Ground active-mode bitstring `g_m` encoding `|g_m⟩ = ⊗_{i=0}^{m-1} |01⟩_i` (`main.tex:341`,
eq. (7)) in little-endian mode ordering `|q_{2i+1} q_{2i}⟩_i`: `q_{2i} = 1`, `q_{2i+1} = 0`. -/
def groundBitstring (m : ℕ) : Fin (2 * m) → Bool :=
  fun k ↦ decide (k.1 % 2 = 0)

/-- Excited active-mode bitstring `e_m` encoding `|e_m⟩ = ⊗_{i=0}^{m-1} |10⟩_i` (`main.tex:341`,
eq. (7)) in little-endian mode ordering `|q_{2i+1} q_{2i}⟩_i`: `q_{2i} = 0`, `q_{2i+1} = 1`. -/
def excitedBitstring (m : ℕ) : Fin (2 * m) → Bool :=
  fun k ↦ decide (k.1 % 2 = 1)

theorem groundBitstring_apply (m : ℕ) (k : Fin (2 * m)) :
    groundBitstring m k = decide (k.1 % 2 = 0) := by
  rfl

theorem excitedBitstring_apply (m : ℕ) (k : Fin (2 * m)) :
    excitedBitstring m k = decide (k.1 % 2 = 1) := by
  rfl

@[simp]
theorem groundBitstring_even {m : ℕ} (j : Fin m) :
    groundBitstring m ⟨2 * j.1, by omega⟩ = true := by
  simp [groundBitstring]

@[simp]
theorem groundBitstring_odd {m : ℕ} (j : Fin m) :
    groundBitstring m ⟨2 * j.1 + 1, by omega⟩ = false := by
  simp [groundBitstring]

@[simp]
theorem excitedBitstring_even {m : ℕ} (j : Fin m) :
    excitedBitstring m ⟨2 * j.1, by omega⟩ = false := by
  simp [excitedBitstring]

@[simp]
theorem excitedBitstring_odd {m : ℕ} (j : Fin m) :
    excitedBitstring m ⟨2 * j.1 + 1, by omega⟩ = true := by
  simp [excitedBitstring]

theorem isPhysicalBitstring_ground (m : ℕ) : IsPhysicalBitstring m (groundBitstring m) := by
  intro j ⟨_, h1⟩
  simp at h1

theorem isPhysicalBitstring_excited (m : ℕ) : IsPhysicalBitstring m (excitedBitstring m) := by
  intro j ⟨h0, _⟩
  simp at h0

theorem groundBitstring_ne_excitedBitstring {m : ℕ} (hm : 1 ≤ m) :
    groundBitstring m ≠ excitedBitstring m := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp [groundBitstring, excitedBitstring] at h0

/-- The ground state `|g_m⟩ = ⊗_{i=0}^{m-1} |01⟩_i` in `Qubits (2 * m)`. -/
noncomputable def groundKet (m : ℕ) : Qubits (2 * m) :=
  ket (groundBitstring m)

/-- The excited state `|e_m⟩ = ⊗_{i=0}^{m-1} |10⟩_i` in `Qubits (2 * m)`. -/
noncomputable def excitedKet (m : ℕ) : Qubits (2 * m) :=
  ket (excitedBitstring m)

theorem groundKet_eq (m : ℕ) : groundKet m = ket (groundBitstring m) := by
  rfl

theorem excitedKet_eq (m : ℕ) : excitedKet m = ket (excitedBitstring m) := by
  rfl

theorem groundKet_mem_physicalSubspace (m : ℕ) : groundKet m ∈ physicalSubspace m :=
  ket_mem_physicalSubspace (isPhysicalBitstring_ground m)

theorem excitedKet_mem_physicalSubspace (m : ℕ) : excitedKet m ∈ physicalSubspace m :=
  ket_mem_physicalSubspace (isPhysicalBitstring_excited m)

theorem inner_groundKet_excitedKet {m : ℕ} (hm : 1 ≤ m) :
    inner ℂ (groundKet m) (excitedKet m) = 0 := by
  simp only [groundKet, excitedKet, ket, EuclideanSpace.inner_single_left, map_one, one_mul]
  change (ket (excitedBitstring m)).ofLp (groundBitstring m) = 0
  rw [ket_apply]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (groundBitstring_ne_excitedBitstring hm h)

/-! ### UVCC cluster unitarity and the `m`-excitation unitary `U_m(θ)` -/

/-- Any skew-Hermitian matrix `A` (`Aᴴ = -A`) exponentiates to a unitary matrix. -/
theorem exp_mem_unitaryGroup_of_skewHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : Aᴴ = -A) :
    NormedSpace.exp A ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- **UVCC ansatz unitarity** (`main.tex:317`, eq. `eq:UVCC_ansatz`): for any cluster operator
matrix `T`, the operator `exp (T - Tᴴ)` is unitary. -/
theorem exp_sub_conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) :
    NormedSpace.exp (T - Tᴴ) ∈ unitaryGroup ι ℂ :=
  exp_mem_unitaryGroup_of_skewHermitian (by simp [conjTranspose_sub])

/-- Closed-form matrix exponential `exp (θ • A) = I + (cos θ - 1) • P + sin θ • A` for any
projection `P` and generator `A` satisfying `A^2 = -P`, `P^2 = P`, and `P * A = A`. -/
theorem exp_smul_of_sq_eq_neg_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℂ} (hA2 : A * A = -P) (hP2 : P * P = P) (hPA : P * A = A)
    (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • A) =
      (1 : Matrix ι ι ℂ) + ((Real.cos θ - 1 : ℝ) : ℂ) • P + (Real.sin θ : ℂ) • A := by
  have htsum : ∀ (f : ℕ → Matrix ι ι ℂ) (M : Matrix ι ι ℂ),
      (∀ i j, HasSum (fun n ↦ f n i j) (M i j)) → (∑' n, f n) = M := by
    intro f M h
    refine HasSum.tsum_eq ?_
    rw [HasSum]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hij : Filter.Tendsto (fun s : Finset ℕ ↦ ∑ b ∈ s, f b i j) _ (nhds (M i j)) := h i j
    simpa only [Matrix.sum_apply] using hij
  have hpow_even : ∀ n : ℕ, A ^ (2 * (n + 1)) = (-1 : ℂ) ^ (n + 1) • P := by
    intro n
    induction n with
    | zero => simp [pow_two, hA2]
    | succ k ih =>
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, pow_add, ih, pow_two, hA2,
        Algebra.smul_mul_assoc, mul_neg, hP2, smul_neg, ← neg_smul]
      congr 1
      ring
  have hpow_odd : ∀ n : ℕ, A ^ (2 * n + 1) = (-1 : ℂ) ^ n • A := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ, hpow_even k, Algebra.smul_mul_assoc, hPA]
  have hcos_c :
      HasSum (fun n : ℕ ↦ Complex.ofReal ((-1 : ℝ) ^ n * θ ^ (2 * n) / ((2 * n).factorial : ℝ)))
        (Real.cos θ : ℂ) :=
    (Real.hasSum_cos θ).map Complex.ofRealCLM.toAddMonoidHom Complex.ofRealCLM.continuous
  have hsin_c :
      HasSum (fun n : ℕ ↦
        Complex.ofReal ((-1 : ℝ) ^ n * θ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)))
        (Real.sin θ : ℂ) :=
    (Real.hasSum_sin θ).map Complex.ofRealCLM.toAddMonoidHom Complex.ofRealCLM.continuous
  have hcos_shift :
      HasSum (fun n : ℕ ↦
        Complex.ofReal ((-1 : ℝ) ^ (n + 1) * θ ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)))
        ((Real.cos θ : ℂ) - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hcos_c
    rw [Finset.sum_range_one] at h
    simpa only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      Complex.ofReal_one] using h
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine htsum _ _ fun i j ↦ ?_
  let g : ℕ → ℂ := fun n ↦ ((((n.factorial : ℂ)⁻¹ : ℂ) • ((θ : ℂ) • A) ^ n) i j)
  have heven_tail : HasSum (fun n : ℕ ↦ g (2 * (n + 1))) (((Real.cos θ - 1 : ℝ) : ℂ) * P i j) := by
    have hmul := hcos_shift.mul_right (P i j)
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    refine hmul.congr_fun fun n ↦ ?_
    dsimp only [g]
    rw [smul_pow, hpow_even n, smul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have heven : HasSum (fun n : ℕ ↦ g (2 * n))
      ((1 : Matrix ι ι ℂ) i j + ((Real.cos θ - 1 : ℝ) : ℂ) * P i j) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have h0 : g (2 * 0) = (1 : Matrix ι ι ℂ) i j := by simp [g]
    rw [h0, add_sub_cancel_left]
    exact heven_tail
  have hodd : HasSum (fun n : ℕ ↦ g (2 * n + 1)) ((Real.sin θ : ℂ) * A i j) := by
    have hmul := hsin_c.mul_right (A i j)
    refine hmul.congr_fun fun n ↦ ?_
    dsimp only [g]
    rw [smul_pow, hpow_odd n, smul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have htot : HasSum g (((1 : Matrix ι ι ℂ) i j + ((Real.cos θ - 1 : ℝ) : ℂ) * P i j) +
      (Real.sin θ : ℂ) * A i j) :=
    heven.even_add_odd hodd
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  exact htot

/-- The skew-Hermitian excitation generator `|e_m⟩⟨g_m| - |g_m⟩⟨e_m|` (`main.tex:336`). -/
def excitationGen (m : ℕ) : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  Matrix.of fun y x ↦
    (if y = excitedBitstring m ∧ x = groundBitstring m then (1 : ℂ) else 0) -
      (if y = groundBitstring m ∧ x = excitedBitstring m then (1 : ℂ) else 0)

theorem excitationGen_apply (m : ℕ) (y x : Fin (2 * m) → Bool) :
    excitationGen m y x =
      (if y = excitedBitstring m ∧ x = groundBitstring m then (1 : ℂ) else 0) -
        (if y = groundBitstring m ∧ x = excitedBitstring m then (1 : ℂ) else 0) := by
  rfl

theorem excitationGen_conjTranspose (m : ℕ) : (excitationGen m)ᴴ = -excitationGen m := by
  ext y x
  rw [conjTranspose_apply, Matrix.neg_apply, excitationGen_apply, excitationGen_apply, star_sub,
    neg_sub]
  simp only [apply_ite star, star_one, star_zero]
  congr 1 <;> exact if_congr and_comm rfl rfl

/-- The rank-2 orthogonal projection `|g_m⟩⟨g_m| + |e_m⟩⟨e_m|` onto `span {|g_m⟩, |e_m⟩}`. -/
def excitationProj (m : ℕ) : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  Matrix.of fun y x ↦
    if (y = groundBitstring m ∧ x = groundBitstring m) ∨
        (y = excitedBitstring m ∧ x = excitedBitstring m) then 1 else 0

theorem excitationProj_apply (m : ℕ) (y x : Fin (2 * m) → Bool) :
    excitationProj m y x =
      if (y = groundBitstring m ∧ x = groundBitstring m) ∨
          (y = excitedBitstring m ∧ x = excitedBitstring m) then 1 else 0 := by
  rfl

private theorem mul_twoState_eq {m : ℕ} (hm : 1 ≤ m)
    {A B C : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ}
    (hsupp : ∀ y z x, z ≠ groundBitstring m → z ≠ excitedBitstring m → A y z * B z x = 0)
    (hG : ∀ x, A (groundBitstring m) (groundBitstring m) * B (groundBitstring m) x +
        A (groundBitstring m) (excitedBitstring m) * B (excitedBitstring m) x =
        C (groundBitstring m) x)
    (hE : ∀ x, A (excitedBitstring m) (groundBitstring m) * B (groundBitstring m) x +
        A (excitedBitstring m) (excitedBitstring m) * B (excitedBitstring m) x =
        C (excitedBitstring m) x)
    (hO : ∀ y x, y ≠ groundBitstring m → y ≠ excitedBitstring m →
        A y (groundBitstring m) = 0 ∧ A y (excitedBitstring m) = 0 ∧ C y x = 0) :
    A * B = C := by
  have hne := groundBitstring_ne_excitedBitstring hm
  ext y x
  rw [Matrix.mul_apply,
    Finset.sum_eq_add (groundBitstring m) (excitedBitstring m) hne
      (fun z _ hz ↦ hsupp y z x hz.1 hz.2)
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hyG : y = groundBitstring m
  · subst hyG
    exact hG x
  · by_cases hyE : y = excitedBitstring m
    · subst hyE
      exact hE x
    · obtain ⟨h1, h2, h3⟩ := hO y x hyG hyE
      simp [h1, h2, h3]

theorem excitationGen_sq {m : ℕ} (hm : 1 ≤ m) :
    excitationGen m * excitationGen m = -excitationProj m :=
  have hne := groundBitstring_ne_excitedBitstring hm
  mul_twoState_eq hm
    (fun _ _ _ h1 h2 ↦ by simp [excitationGen_apply, h1, h2])
    (fun x ↦ by
      by_cases hx : x = groundBitstring m <;>
        simp [excitationGen_apply, excitationProj_apply, hne, hne.symm, hx])
    (fun x ↦ by
      by_cases hx : x = excitedBitstring m <;>
        simp [excitationGen_apply, excitationProj_apply, hne, hne.symm, hx])
    (fun _ _ h1 h2 ↦ by simp [excitationGen_apply, excitationProj_apply, h1, h2])

theorem excitationProj_sq {m : ℕ} (hm : 1 ≤ m) :
    excitationProj m * excitationProj m = excitationProj m :=
  have hne := groundBitstring_ne_excitedBitstring hm
  mul_twoState_eq hm
    (fun _ _ _ h1 h2 ↦ by simp [excitationProj_apply, h1, h2])
    (fun x ↦ by
      by_cases hx : x = groundBitstring m <;>
        simp [excitationProj_apply, hne, hne.symm, hx])
    (fun x ↦ by
      by_cases hx : x = excitedBitstring m <;>
        simp [excitationProj_apply, hne, hne.symm, hx])
    (fun _ _ h1 h2 ↦ by simp [excitationProj_apply, h1, h2])

theorem excitationProj_mul_gen {m : ℕ} (hm : 1 ≤ m) :
    excitationProj m * excitationGen m = excitationGen m :=
  have hne := groundBitstring_ne_excitedBitstring hm
  mul_twoState_eq hm
    (fun _ _ _ h1 h2 ↦ by simp [excitationProj_apply, h1, h2])
    (fun x ↦ by
      by_cases hx : x = excitedBitstring m <;>
        simp [excitationProj_apply, excitationGen_apply, hne, hne.symm, hx])
    (fun x ↦ by
      by_cases hx : x = groundBitstring m <;>
        simp [excitationProj_apply, excitationGen_apply, hne, hne.symm, hx])
    (fun _ _ h1 h2 ↦ by simp [excitationProj_apply, excitationGen_apply, h1, h2])

theorem excitationGen_mul_proj {m : ℕ} (hm : 1 ≤ m) :
    excitationGen m * excitationProj m = excitationGen m :=
  have hne := groundBitstring_ne_excitedBitstring hm
  mul_twoState_eq hm
    (fun _ _ _ h1 h2 ↦ by simp [excitationGen_apply, h1, h2])
    (fun x ↦ by
      by_cases hx : x = excitedBitstring m <;>
        simp [excitationGen_apply, excitationProj_apply, hne, hne.symm, hx])
    (fun x ↦ by
      by_cases hx : x = groundBitstring m <;>
        simp [excitationGen_apply, excitationProj_apply, hne, hne.symm, hx])
    (fun _ _ h1 h2 ↦ by simp [excitationGen_apply, h1, h2])

/-- The `m`-excitation unitary `U_m(θ) = exp [θ (|e_m⟩⟨g_m| - |g_m⟩⟨e_m|)]` (`main.tex:336`,
eq. `eq:exc_unitary`) as an element of `Matrix.unitaryGroup (Fin (2 * m) → Bool) ℂ`. -/
noncomputable def excitationUnitary (m : ℕ) (θ : ℝ) :
    unitaryGroup (Fin (2 * m) → Bool) ℂ :=
  ⟨NormedSpace.exp ((θ : ℂ) • excitationGen m), by
    refine exp_mem_unitaryGroup_of_skewHermitian ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, excitationGen_conjTranspose,
      smul_neg]⟩

/-- Underlying matrix exponential of `excitationUnitary m θ`. -/
theorem coe_excitationUnitary_eq_exp (m : ℕ) (θ : ℝ) :
    (excitationUnitary m θ : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) =
      NormedSpace.exp ((θ : ℂ) • excitationGen m) := by
  rfl

/-- Closed-form matrix expansion of `excitationUnitary m θ` for `m ≥ 1`. -/
theorem coe_excitationUnitary {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (excitationUnitary m θ : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) =
      1 + ((Real.cos θ - 1 : ℝ) : ℂ) • excitationProj m +
        (Real.sin θ : ℂ) • excitationGen m :=
  exp_smul_of_sq_eq_neg_proj (excitationGen_sq hm) (excitationProj_sq hm)
    (excitationProj_mul_gen hm) θ

/-- Matrix entry characterization of `excitationUnitary m θ` for `m ≥ 1`. -/
theorem excitationUnitary_apply {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) (y x : Fin (2 * m) → Bool) :
    (excitationUnitary m θ : Matrix _ _ ℂ) y x =
      if y = groundBitstring m ∧ x = groundBitstring m then (Real.cos θ : ℂ)
      else if y = excitedBitstring m ∧ x = excitedBitstring m then (Real.cos θ : ℂ)
      else if y = excitedBitstring m ∧ x = groundBitstring m then (Real.sin θ : ℂ)
      else if y = groundBitstring m ∧ x = excitedBitstring m then -(Real.sin θ : ℂ)
      else if y = x then 1 else 0 := by
  have hne := groundBitstring_ne_excitedBitstring hm
  rw [coe_excitationUnitary hm θ]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    excitationProj_apply, excitationGen_apply]
  by_cases hyG : y = groundBitstring m <;> by_cases hyE : y = excitedBitstring m <;>
    by_cases hxG : x = groundBitstring m <;> by_cases hxE : x = excitedBitstring m <;>
    simp_all [Complex.ofReal_sub, hne.symm]

/-- **Eq. `eq:rot1` (`main.tex:348`)**:
`U_m(θ) |g_m⟩ = cos θ |g_m⟩ + sin θ |e_m⟩` for all `m ≥ 1` and `θ : ℝ`. -/
theorem excitationUnitary_apply_ground {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    unitaryEquiv (excitationUnitary m θ) (groundKet m) =
      (Real.cos θ : ℂ) • groundKet m + (Real.sin θ : ℂ) • excitedKet m := by
  have hne := groundBitstring_ne_excitedBitstring hm
  ext y
  simp only [unitaryEquiv_apply, groundKet, excitedKet, mulVec, dotProduct, ket_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, excitationUnitary_apply hm θ]
  by_cases hyG : y = groundBitstring m
  · subst hyG; simp [hne]
  · by_cases hyE : y = excitedBitstring m
    · subst hyE; simp [hne, hne.symm]
    · simp [hyG, hyE]

/-- **Eq. `eq:rot2` (`main.tex:353`)**:
`U_m(θ) |e_m⟩ = -sin θ |g_m⟩ + cos θ |e_m⟩` for all `m ≥ 1` and `θ : ℝ`. -/
theorem excitationUnitary_apply_excited {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    unitaryEquiv (excitationUnitary m θ) (excitedKet m) =
      -(Real.sin θ : ℂ) • groundKet m + (Real.cos θ : ℂ) • excitedKet m := by
  have hne := groundBitstring_ne_excitedBitstring hm
  ext y
  simp only [unitaryEquiv_apply, groundKet, excitedKet, mulVec, dotProduct, ket_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, excitationUnitary_apply hm θ]
  by_cases hyG : y = groundBitstring m
  · subst hyG; simp [hne, hne.symm]
  · by_cases hyE : y = excitedBitstring m
    · subst hyE; simp [hne.symm]
    · simp [hyG, hyE]

/-- Basis-state form of **eq. `eq:rot3` (`main.tex:358`)**: `U_m(θ) |x⟩ = |x⟩` whenever
`x ≠ g_m` and `x ≠ e_m`. -/
theorem excitationUnitary_apply_ket_of_ne {m : ℕ} (hm : 1 ≤ m) (θ : ℝ)
    {x : Fin (2 * m) → Bool} (hxg : x ≠ groundBitstring m) (hxe : x ≠ excitedBitstring m) :
    unitaryEquiv (excitationUnitary m θ) (ket x) = ket x := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, excitationUnitary_apply hm θ, hxg, hxe,
    and_false, ↓reduceIte]

/-- **Eq. `eq:rot3` (`main.tex:358-361`)**: `U_m(θ) |l⟩ = |l⟩` for every state `|l⟩` orthogonal to
both `|g_m⟩` and `|e_m⟩`. -/
theorem excitationUnitary_apply_orth {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) {ψ : Qubits (2 * m)}
    (hg : inner ℂ ψ (groundKet m) = 0) (he : inner ℂ ψ (excitedKet m) = 0) :
    unitaryEquiv (excitationUnitary m θ) ψ = ψ := by
  have hψg : ψ.ofLp (groundBitstring m) = 0 := by
    simpa [groundKet, ket, EuclideanSpace.inner_single_right] using hg
  have hψe : ψ.ofLp (excitedBitstring m) = 0 := by
    simpa [excitedKet, ket, EuclideanSpace.inner_single_right] using he
  conv_lhs => rw [← sum_smul_ket ψ]
  conv_rhs => rw [← sum_smul_ket ψ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul]
  by_cases hxg : x = groundBitstring m
  · subst hxg; simp [hψg]
  · by_cases hxe : x = excitedBitstring m
    · subst hxe; simp [hψe]
    · rw [excitationUnitary_apply_ket_of_ne hm θ hxg hxe]

/-- `excitationUnitary m θ` leaves `physicalSubspace m` invariant. -/
theorem excitationUnitary_mem_physicalSubspace {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) {ψ : Qubits (2 * m)}
    (hψ : ψ ∈ physicalSubspace m) :
    unitaryEquiv (excitationUnitary m θ) ψ ∈ physicalSubspace m := by
  rw [eq_sum_physical_ket hψ, map_sum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hxg : x = groundBitstring m
  · subst hxg
    rw [show ket (groundBitstring m) = groundKet m from rfl, excitationUnitary_apply_ground hm θ]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (groundKet_mem_physicalSubspace m))
      (Submodule.smul_mem _ _ (excitedKet_mem_physicalSubspace m))
  · by_cases hxe : x = excitedBitstring m
    · subst hxe
      rw [show ket (excitedBitstring m) = excitedKet m from rfl,
        excitationUnitary_apply_excited hm θ]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (groundKet_mem_physicalSubspace m))
        (Submodule.smul_mem _ _ (excitedKet_mem_physicalSubspace m))
    · rw [excitationUnitary_apply_ket_of_ne hm θ hxg hxe]
      exact ket_mem_physicalSubspace (Finset.mem_filter.mp hx).2

/-- One-parameter group law `U_m(θ₁ + θ₂) = U_m(θ₁) * U_m(θ₂)`. -/
theorem excitationUnitary_add (m : ℕ) (θ₁ θ₂ : ℝ) :
    excitationUnitary m (θ₁ + θ₂) = excitationUnitary m θ₁ * excitationUnitary m θ₂ := by
  apply Subtype.ext
  change NormedSpace.exp (((θ₁ + θ₂ : ℝ) : ℂ) • excitationGen m) =
    NormedSpace.exp ((θ₁ : ℂ) • excitationGen m) * NormedSpace.exp ((θ₂ : ℂ) • excitationGen m)
  rw [Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _
    ((Commute.refl (excitationGen m)).smul_left _ |>.smul_right _)

/-! ### Pauli-`Y`, Clifford+`T` phase gates, `RY`, multi-controlled `RY`, and CNOT counts -/

/-- The single-qubit Pauli-`Y` matrix `Y = [[0, -i], [i, 0]]` indexed by `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = false ∧ c = true then -Complex.I
    else if b = true ∧ c = false then Complex.I
    else 0

theorem pauliY_apply (b c : Bool) :
    pauliY b c =
      if b = false ∧ c = true then -Complex.I
      else if b = true ∧ c = false then Complex.I
      else 0 := by
  rfl

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c; cases b <;> cases c <;> simp [conjTranspose_apply, pauliY_apply]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

theorem pauliY_mem_unitaryGroup : pauliY ∈ unitaryGroup Bool ℂ :=
  pauliY_isHermitian.mem_unitaryGroup_of_mul_self pauliY_mul_self

/-- Single-qubit `S` (`π/2` phase) gate `diag(1, i)`, equal to `Gate.phaseT ^ 2`. -/
noncomputable def phaseS : Gate 1 :=
  Gate.phaseT ^ 2

/-- Single-qubit `S†` (`-π/2` phase) gate `diag(1, -i)`, equal to `phaseS⁻¹`. -/
noncomputable def phaseSdg : Gate 1 :=
  phaseS⁻¹

/-- Single-qubit `T†` (`-π/4` phase) gate `diag(1, e^{-i π/4})`, equal to `Gate.phaseT⁻¹`. -/
noncomputable def phaseTdg : Gate 1 :=
  Gate.phaseT⁻¹

theorem phaseS_apply (y x : Fin 1 → Bool) :
    (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  have hexp : Complex.exp (Complex.I * (Real.pi / 4)) * Complex.exp (Complex.I * (Real.pi / 4)) =
      Complex.I := by
    rw [← Complex.exp_add]
    have hpi : Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
        (Real.pi / 2 : ℂ) * Complex.I := by ring
    rw [hpi, Complex.exp_mul_I]
    norm_cast
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hsq : (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [phaseS, sq, Submonoid.coe_mul]
  rw [hsq, Matrix.mul_apply]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv eqv1 _ (fun b ↦
    (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ b) *
      (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) x)
    (fun z ↦ by
      have hz : z = fun _ ↦ z 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      conv_lhs => rw [hz]
      rfl)]
  rw [Fintype.sum_bool]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Gate.phaseT_apply, hy, hx, hexp]

theorem phaseSdg_apply (y x : Fin 1 → Bool) :
    (phaseSdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then -Complex.I else 1) else 0 := by
  change (star (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x = _
  rw [Matrix.star_apply, phaseS_apply]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

theorem phaseTdg_apply (y x : Fin 1 → Bool) :
    (phaseTdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (-Complex.I * (Real.pi / 4)) else 1) else 0 := by
  change (star (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x = _
  rw [Matrix.star_apply, Gate.phaseT_apply]
  cases hy : y 0 <;> cases hx : x 0
  · simp
  · simp
  · simp
  · simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]

/-- The single-qubit `Y`-rotation matrix `RY(φ) = [[cos(φ/2), -sin(φ/2)], [sin(φ/2), cos(φ/2)]]`
indexed by `Bool`. -/
noncomputable def ryMatrix (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then (Real.cos (φ / 2) : ℂ)
    else if b = false then -(Real.sin (φ / 2) : ℂ)
    else (Real.sin (φ / 2) : ℂ)

theorem ryMatrix_apply (φ : ℝ) (b c : Bool) :
    ryMatrix φ b c =
      if b = c then (Real.cos (φ / 2) : ℂ)
      else if b = false then -(Real.sin (φ / 2) : ℂ)
      else (Real.sin (φ / 2) : ℂ) := by
  rfl

theorem ryMatrix_mem_unitaryGroup (φ : ℝ) : ryMatrix φ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  have hcs : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, ryMatrix_apply,
      Fintype.sum_bool, RCLike.star_def, map_neg, Complex.conj_ofReal, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- Exact exponential identity `ryMatrix φ = exp (-i (φ / 2) Y)`. -/
theorem ryMatrix_eq_exp_pauliY (φ : ℝ) :
    ryMatrix φ = NormedSpace.exp (((-Complex.I * (φ / 2 : ℝ)) : ℂ) • pauliY) := by
  have hA2 : ((-Complex.I) • pauliY) * ((-Complex.I) • pauliY) = -(1 : Matrix Bool Bool ℂ) := by
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, pauliY_mul_self, smul_smul]
    have hi : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by ring_nf; simp
    rw [hi, neg_one_smul]
  have hexp := exp_smul_of_sq_eq_neg_proj hA2 (one_mul 1) (one_mul _) (φ / 2)
  have hsmul : ((φ / 2 : ℝ) : ℂ) • ((-Complex.I) • pauliY) =
      ((-Complex.I * (φ / 2 : ℝ)) : ℂ) • pauliY := by
    rw [smul_smul, mul_comm]
  rw [← hsmul, hexp]
  ext b c
  cases b <;> cases c <;> simp [ryMatrix_apply, pauliY_apply, Complex.ofReal_sub]

/-- Single-qubit `Y`-rotation register gate `RY(φ) = exp (-i (φ / 2) Y)` as a `Gate 1`. -/
noncomputable def ryGate (φ : ℝ) : Gate 1 :=
  ⟨(ryMatrix φ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (ryMatrix_mem_unitaryGroup φ)⟩

theorem ryGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = ryMatrix φ (y 0) (x 0) := by
  rfl

theorem ryGate_zero : ryGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  simp only [ryGate_apply, ryMatrix_apply, Submonoid.coe_one, Matrix.one_apply, heq]
  cases y 0 <;> cases x 0 <;> simp

theorem ryGate_add (φ₁ φ₂ : ℝ) : ryGate (φ₁ + φ₂) = ryGate φ₁ * ryGate φ₂ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, ryGate_apply, Matrix.mul_apply]
  simp_rw [ryGate_apply]
  have hsum : (∑ z : Fin 1 → Bool, ryMatrix φ₁ (y 0) (z 0) * ryMatrix φ₂ (z 0) (x 0)) =
      ∑ b : Bool, ryMatrix φ₁ (y 0) b * ryMatrix φ₂ b (x 0) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_bool]
  have hhalf : (φ₁ + φ₂) / 2 = φ₁ / 2 + φ₂ / 2 := by ring
  cases y 0 <;> cases x 0 <;>
    simp only [ryMatrix_apply, hhalf, Real.cos_add, Real.sin_add, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul] <;> ring

/-- Conjugating `RY(φ)` by Pauli-`X` (`Gate.not`) negates the rotation angle:
`X · RY(φ) · X = RY(-φ)`. -/
theorem not_mul_ryGate_mul_not (φ : ℝ) : Gate.not * ryGate φ * Gate.not = ryGate (-φ) := by
  apply Subtype.ext
  ext y x
  have hnot (a b : Fin 1 → Bool) :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        if a 0 = !b 0 then 1 else 0 := by
    rw [Gate.not_apply]
    refine if_congr
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩ rfl rfl
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ryGate_apply]
  simp only [Matrix.mul_apply, hnot, ryGate_apply]
  have hinner (b : Bool) :
      (∑ a : Fin 1 → Bool, (if y 0 = !a 0 then (1 : ℂ) else 0) * ryMatrix φ (a 0) b) =
        ∑ a : Bool, (if y 0 = !a then (1 : ℂ) else 0) * ryMatrix φ a b :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
  have houter :
      (∑ b : Fin 1 → Bool,
        (∑ a : Fin 1 → Bool, (if y 0 = !a 0 then (1 : ℂ) else 0) * ryMatrix φ (a 0) (b 0)) *
          if b 0 = !x 0 then 1 else 0) =
      ∑ b : Bool,
        (∑ a : Fin 1 → Bool, (if y 0 = !a 0 then (1 : ℂ) else 0) * ryMatrix φ (a 0) b) *
          if b = !x 0 then 1 else 0 :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
  rw [houter]
  simp_rw [hinner]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases y 0 <;> cases x 0 <;>
    simp [ryMatrix_apply, neg_div, Real.cos_neg, Real.sin_neg]

/-- The multi-controlled `Y`-rotation gate `RY(φ, ctrls, tgt)` on an `n`-qubit register
(`main.tex:364, 376`): applies `ryGate φ` to qubit `tgt` when every control qubit `c ∈ ctrls` is
in state `|1⟩`, and acts as the identity otherwise. -/
noncomputable def multiControlledRY {n : ℕ} (ctrls : Finset (Fin n)) (tgt : Fin n)
    (htgt : tgt ∉ ctrls) (φ : ℝ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.of fun y x ↦
      if ∀ j, j ≠ tgt → y j = x j then
        if ∀ c ∈ ctrls, x c = true then ryMatrix φ (y tgt) (x tgt)
        else if y tgt = x tgt then 1 else 0
      else 0, by
    rw [mem_unitaryGroup_iff]
    have hU := mem_unitaryGroup_iff.mp (ryMatrix_mem_unitaryGroup φ)
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases hoff : ∀ j, j ≠ tgt → y j = x j
    · have hsum :
        (∑ z : Fin n → Bool,
          (if ∀ j, j ≠ tgt → y j = z j then
            if ∀ c ∈ ctrls, z c = true then ryMatrix φ (y tgt) (z tgt)
            else if y tgt = z tgt then 1 else 0
          else 0) *
          star (if ∀ j, j ≠ tgt → x j = z j then
            if ∀ c ∈ ctrls, z c = true then ryMatrix φ (x tgt) (z tgt)
            else if x tgt = z tgt then 1 else 0
          else 0)) =
        ∑ b : Bool,
          (if ∀ c ∈ ctrls, x c = true then ryMatrix φ (y tgt) b
            else if y tgt = b then 1 else 0) *
          star (if ∀ c ∈ ctrls, x c = true then ryMatrix φ (x tgt) b
            else if x tgt = b then 1 else 0) := by
        rw [Finset.sum_eq_add (Function.update x tgt true) (Function.update x tgt false)]
        · have hup (b : Bool) :
              (∀ j, j ≠ tgt → y j = Function.update x tgt b j) ∧
              (∀ j, j ≠ tgt → x j = Function.update x tgt b j) ∧
              ((∀ c ∈ ctrls, Function.update x tgt b c = true) ↔ ∀ c ∈ ctrls, x c = true) := by
            refine ⟨fun j hj ↦ by rw [Function.update_of_ne hj]; exact hoff j hj,
              fun j hj ↦ by rw [Function.update_of_ne hj],
              forall₂_congr fun c hc ↦ ?_⟩
            have hne : c ≠ tgt := fun h ↦ htgt (h ▸ hc)
            rw [Function.update_of_ne hne]
          rw [Fintype.sum_bool]
          have ht1 : ∀ j, j ≠ tgt → y j = Function.update x tgt true j := (hup true).1
          have ht2 : ∀ j, j ≠ tgt → x j = Function.update x tgt true j := (hup true).2.1
          have ht3 := (hup true).2.2
          have hf1 : ∀ j, j ≠ tgt → y j = Function.update x tgt false j := (hup false).1
          have hf2 : ∀ j, j ≠ tgt → x j = Function.update x tgt false j := (hup false).2.1
          have hf3 := (hup false).2.2
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd ht2 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hf1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hf2 h]
          simp only [ht3, hf3, Function.update_self]
        · intro h
          have := congrFun h tgt
          simp at this
        · intro z _ hz
          have hnot : ¬ (∀ j, j ≠ tgt → x j = z j) := by
            intro hall
            have hzt : z = Function.update x tgt (z tgt) := by
              funext j
              by_cases hj : j = tgt
              · subst hj; simp
              · rw [Function.update_of_ne hj, ← hall j hj]
            cases hb : z tgt
            · exact hz.2 (hzt.trans (by rw [hb]))
            · exact hz.1 (hzt.trans (by rw [hb]))
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hyx : (y = x) ↔ y tgt = x tgt :=
        ⟨fun h ↦ congrFun h tgt, fun h ↦ funext fun j ↦
          if hj : j = tgt then hj ▸ h else hoff j hj⟩
      rw [if_congr hyx rfl rfl]
      by_cases hc : ∀ c ∈ ctrls, x c = true
      · have htrue : (∀ c ∈ ctrls, x c = true) ↔ True := iff_true_intro hc
        simp only [htrue, ↓reduceIte]
        have h1 := congrFun (congrFun hU (y tgt)) (x tgt)
        simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h1
      · have hfalse : (∀ c ∈ ctrls, x c = true) ↔ False := iff_false_intro hc
        simp only [hfalse, ↓reduceIte, Fintype.sum_bool]
        cases y tgt <;> cases x tgt <;> simp
    · have hne : y ≠ x := fun h ↦ hoff fun j _ ↦ congrFun h j
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : ∀ j, j ≠ tgt → y j = z j
      · have hxz : ¬ (∀ j, j ≠ tgt → x j = z j) :=
          fun h ↦ hoff fun j hj ↦ (hyz j hj).trans (h j hj).symm
        simp [hxz]
      · simp [hyz]⟩

theorem multiControlledRY_apply {n : ℕ} (ctrls : Finset (Fin n)) (tgt : Fin n)
    (htgt : tgt ∉ ctrls) (φ : ℝ) (y x : Fin n → Bool) :
    (multiControlledRY ctrls tgt htgt φ : Matrix _ _ ℂ) y x =
      if ∀ j, j ≠ tgt → y j = x j then
        if ∀ c ∈ ctrls, x c = true then ryMatrix φ (y tgt) (x tgt)
        else if y tgt = x tgt then 1 else 0
      else 0 := by
  rfl

/-- Action of `multiControlledRY` on a computational basis ket `|x⟩`: if any control qubit is `0`,
`|x⟩` is fixed; if all control qubits are `1`, qubit `tgt` rotates by `ryMatrix φ`. -/
theorem multiControlledRY_eval_ket_of_not_all {n : ℕ} (ctrls : Finset (Fin n)) (tgt : Fin n)
    (htgt : tgt ∉ ctrls) (φ : ℝ) {x : Fin n → Bool} (hx : ¬ ∀ c ∈ ctrls, x c = true) :
    unitaryEquiv (multiControlledRY ctrls tgt htgt φ) (ket x) = ket x := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, multiControlledRY_apply, hx]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
    split_ifs with h1 h2
    · exact False.elim (hyx (funext fun j ↦ if hj : j = tgt then hj ▸ h2 else h1 j hj))
    · rfl
    · rfl

theorem multiControlledRY_eval_ket_of_all {n : ℕ} (ctrls : Finset (Fin n)) (tgt : Fin n)
    (htgt : tgt ∉ ctrls) (φ : ℝ) {x : Fin n → Bool} (hx : ∀ c ∈ ctrls, x c = true) :
    unitaryEquiv (multiControlledRY ctrls tgt htgt φ) (ket x) =
      (Real.cos (φ / 2) : ℂ) • ket x +
        (if x tgt then -(Real.sin (φ / 2) : ℂ) else (Real.sin (φ / 2) : ℂ)) •
          ket (Function.update x tgt (!x tgt)) := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, multiControlledRY_apply, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hoff : ∀ j, j ≠ tgt → y j = x j
  · have htrue1 : (∀ j, j ≠ tgt → y j = x j) ↔ True := iff_true_intro hoff
    have htrue2 : (∀ c ∈ ctrls, x c = true) ↔ True := iff_true_intro hx
    simp only [htrue1, htrue2, ↓reduceIte]
    by_cases hyt : y tgt = x tgt
    · have hyx : y = x := funext fun j ↦ if hj : j = tgt then hj ▸ hyt else hoff j hj
      have hne : y ≠ Function.update x tgt (!x tgt) := by
        intro h; have := congrFun h tgt; simp [hyt] at this
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hyx h, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ryMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hyt h]
      ring
    · have hyne : y ≠ x := fun h ↦ hyt (congrFun h tgt)
      have hyf : y = Function.update x tgt (!x tgt) := by
        funext j
        by_cases hj : j = tgt
        · subst hj; rw [Function.update_self]; cases h1 : y j <;> cases h2 : x j <;> simp_all
        · rw [Function.update_of_ne hj]; exact hoff j hj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyne,
        ite_eq_left_iff.mpr fun h ↦ absurd hyf h]
      simp only [zero_add, ryMatrix_apply, hyt, ↓reduceIte]
      cases h1 : y tgt <;> cases h2 : x tgt <;> simp_all
  · have h1 : y ≠ x := fun h ↦ hoff fun j _ ↦ congrFun h j
    have h2 : y ≠ Function.update x tgt (!x tgt) := fun h ↦
      hoff fun j hj ↦ by rw [congrFun h j, Function.update_of_ne hj]
    simp [hoff, h1, h2]

/-! ### Placed-gate constructors, circuit adjoints, and CNOT counting -/

/-- Helper placing a single-qubit gate `U : Gate 1` on wire `q : Fin n`. -/
def place1 {n : ℕ} (U : Gate 1) (q : Fin n) : PlacedGate n :=
  ⟨1, U, ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩⟩

/-- Helper placing a `CNOT` gate with control `ctrl` and target `tgt` (`ctrl ≠ tgt`). -/
noncomputable def placeCNOT {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) : PlacedGate n :=
  ⟨2, Gate.cnot, ⟨fun i ↦ if i = 0 then ctrl else tgt, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- Action of `place1 U q` on a computational basis ket `|x⟩`. -/
theorem place1_eval_ket {n : ℕ} (U : Gate 1) (q : Fin n) (x : Fin n → Bool) :
    (place1 U q).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x q) •
          ket (Function.update x q false) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x q) •
          ket (Function.update x q true) := by
  ext y
  rw [PlacedGate.eval_ket_apply]
  let emb : Fin 1 ↪ Fin n := ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩
  have hmat : ((place1 U q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, (¬ ∃ i, emb i = j) → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ emb) (x ∘ emb)
      else 0 :=
    place_apply emb U y x
  rw [hmat]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
  have hwire : ∀ j : Fin n, (¬ ∃ i : Fin 1, emb i = j) ↔ j ≠ q := fun j ↦ by
    constructor
    · intro h heq; exact h ⟨0, heq.symm⟩
    · intro hne ⟨_, hi⟩; exact hne hi.symm
  have hcond : (∀ j : Fin n, (¬ ∃ i : Fin 1, emb i = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ q → y j = x j) :=
    forall_congr' fun j ↦ imp_congr (hwire j) Iff.rfl
  rw [if_congr hcond rfl rfl]
  by_cases hoff : ∀ j, j ≠ q → y j = x j
  · have htrue : (∀ j, j ≠ q → y j = x j) ↔ True := iff_true_intro hoff
    simp only [htrue, ↓reduceIte]
    have hcomp_y : y ∘ emb = fun _ ↦ y q := rfl
    have hcomp_x : x ∘ emb = fun _ ↦ x q := rfl
    rw [hcomp_y, hcomp_x]
    cases hy : y q
    · have h1 : y = Function.update x q false := by
        funext j
        by_cases hj : j = q
        · subst hj; simpa using hy
        · rw [Function.update_of_ne hj]; exact hoff j hj
      have h2 : y ≠ Function.update x q true := fun h ↦ by
        have := congrFun h q; simp [hy] at this
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      ring
    · have h1 : y ≠ Function.update x q false := fun h ↦ by
        have := congrFun h q; simp [hy] at this
      have h2 : y = Function.update x q true := by
        funext j
        by_cases hj : j = q
        · subst hj; simpa using hy
        · rw [Function.update_of_ne hj]; exact hoff j hj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      ring
  · have h1 : y ≠ Function.update x q false := fun h ↦
      hoff fun j hj ↦ by rw [congrFun h j, Function.update_of_ne hj]
    have h2 : y ≠ Function.update x q true := fun h ↦
      hoff fun j hj ↦ by rw [congrFun h j, Function.update_of_ne hj]
    simp [hoff, h1, h2]

/-- Action of `placeCNOT ctrl tgt h` on a computational basis ket `|x⟩`. -/
theorem placeCNOT_eval_ket {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) (x : Fin n → Bool) :
    (placeCNOT ctrl tgt h).eval (ket x) = ket (Function.update x tgt (x tgt ^^ x ctrl)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, ket_apply]
  let emb : Fin 2 ↪ Fin n := ⟨fun i ↦ if i = 0 then ctrl else tgt, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  have hmat : ((placeCNOT ctrl tgt h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, (¬ ∃ i, emb i = j) → y j = x j then
        (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ emb) (x ∘ emb)
      else 0 :=
    place_apply emb Gate.cnot y x
  rw [hmat]
  have hwire : ∀ j : Fin n, (¬ ∃ i : Fin 2, emb i = j) ↔ j ≠ ctrl ∧ j ≠ tgt := by
    intro j
    constructor
    · intro hall
      refine ⟨fun heq ↦ hall ⟨0, heq.symm⟩, fun heq ↦ hall ⟨1, heq.symm⟩⟩
    · intro ⟨h1, h2⟩ ⟨i, hi⟩
      fin_cases i
      · exact h1 hi.symm
      · exact h2 hi.symm
  have hcond : (∀ j : Fin n, (¬ ∃ i : Fin 2, emb i = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ ctrl ∧ j ≠ tgt → y j = x j) :=
    forall_congr' fun j ↦ imp_congr (hwire j) Iff.rfl
  rw [if_congr hcond rfl rfl]
  by_cases hoff : ∀ j, j ≠ ctrl ∧ j ≠ tgt → y j = x j
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hoff hn, Gate.cnot_apply]
    have hemb0 : emb 0 = ctrl := rfl
    have hemb1 : emb 1 = tgt := rfl
    refine if_congr ?_ rfl rfl
    constructor
    · intro hfun
      have hc : y ctrl = x ctrl := by simpa [hemb0] using congrFun hfun 0
      have ht : y tgt = (x tgt ^^ x ctrl) := by simpa [hemb0, hemb1] using congrFun hfun 1
      funext j
      by_cases hjt : j = tgt
      · subst hjt; simpa using ht
      · by_cases hjc : j = ctrl
        · subst hjc; rw [Function.update_of_ne h]; exact hc
        · rw [Function.update_of_ne hjt]; exact hoff j ⟨hjc, hjt⟩
    · intro hy
      subst hy
      funext i
      fin_cases i
      · simp [hemb0, Function.update_of_ne h]
      · simp [hemb0, hemb1]
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hoff]
    symm
    refine ite_eq_right_iff.mpr fun hy ↦ False.elim (hoff fun j hj ↦ ?_)
    rw [hy, Function.update_of_ne hj.2]

/-- The adjoint (dagger) of a placed gate, replacing `g.gate` by `g.gate⁻¹`. -/
noncomputable def placedGateDagger {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- The adjoint (dagger) of a circuit `C`, reversing the gate order and inverting each gate. -/
noncomputable def circuitDagger {n : ℕ} (C : Circuit n) : Circuit n :=
  (C.map placedGateDagger).reverse

theorem placedGateDagger_matrix {n : ℕ} (g : PlacedGate n) :
    (placedGateDagger g).matrix = g.matrix⁻¹ := by
  simp only [placedGateDagger, PlacedGate.matrix]
  exact map_inv (place g.wires) g.gate

theorem circuitDagger_matrix {n : ℕ} (C : Circuit n) :
    Circuit.matrix (circuitDagger C) = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp [circuitDagger]
  | cons g C ih =>
    simp only [circuitDagger, List.map_cons, List.reverse_cons, Circuit.matrix_append,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedGateDagger_matrix, _root_.mul_inv_rev]
    rw [← circuitDagger, ih]

/-- Structural invariant ensuring every gate in `C` is either a single-qubit gate (`arity = 1`)
or a `Cslib.Quantum.Gate.cnot` gate (`arity = 2`). -/
def IsSingleQubitOrCNOTCircuit {n : ℕ} (C : Circuit n) : Prop :=
  ∀ g ∈ C, g.arity = 1 ∨ ∃ h : g.arity = 2, h ▸ g.gate = Gate.cnot

theorem isSingleQubitOrCNOT_nil {n : ℕ} : IsSingleQubitOrCNOTCircuit ([] : Circuit n) := by
  intro g hg; cases hg

theorem isSingleQubitOrCNOT_cons {n : ℕ} {g : PlacedGate n} {C : Circuit n}
    (hg : g.arity = 1 ∨ ∃ h : g.arity = 2, h ▸ g.gate = Gate.cnot)
    (hC : IsSingleQubitOrCNOTCircuit C) :
    IsSingleQubitOrCNOTCircuit (g :: C) := by
  intro g' hg'
  rcases List.mem_cons.mp hg' with rfl | hmem
  · exact hg
  · exact hC g' hmem

theorem isSingleQubitOrCNOT_append {n : ℕ} {C D : Circuit n}
    (hC : IsSingleQubitOrCNOTCircuit C) (hD : IsSingleQubitOrCNOTCircuit D) :
    IsSingleQubitOrCNOTCircuit (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

theorem isSingleQubitOrCNOT_place1 {n : ℕ} (U : Gate 1) (q : Fin n) :
    (place1 U q).arity = 1 ∨ ∃ h : (place1 U q).arity = 2, h ▸ (place1 U q).gate = Gate.cnot :=
  Or.inl rfl

theorem isSingleQubitOrCNOT_placeCNOT {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    (placeCNOT ctrl tgt h).arity = 1 ∨
      ∃ he : (placeCNOT ctrl tgt h).arity = 2, he ▸ (placeCNOT ctrl tgt h).gate = Gate.cnot :=
  Or.inr ⟨rfl, rfl⟩

theorem cnot_inv : Gate.cnot⁻¹ = Gate.cnot := by
  have hmul : Gate.cnot * Gate.cnot = 1 := by
    apply Subtype.ext
    ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
    simp only [Gate.cnot_apply]
    have hinv : Function.Involutive (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0)) := by
      intro z; funext i; fin_cases i <;> simp [Function.update]
    rw [Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
    · have hinvx :
          Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
            (Function.update x 1 (x 1 ^^ x 0) 1 ^^ Function.update x 1 (x 1 ^^ x 0) 0) = x :=
        hinv x
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, hinvx]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact inv_eq_of_mul_eq_one_left hmul

theorem isSingleQubitOrCNOT_dagger {n : ℕ} {C : Circuit n}
    (hC : IsSingleQubitOrCNOTCircuit C) :
    IsSingleQubitOrCNOTCircuit (circuitDagger C) := by
  intro g hg
  simp only [circuitDagger, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  rcases hC g₀ hg₀ with h1 | ⟨h2, hgate⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h2, ?_⟩
    cases g₀ with
    | mk ar gate wires =>
      dsimp only at h2 hgate
      subst h2
      dsimp only [placedGateDagger] at hgate ⊢
      rw [hgate, cnot_inv]

/-- Computable count of two-qubit (`CNOT`) gates in a `Cslib.Quantum.Circuit`. For any circuit
satisfying `IsSingleQubitOrCNOTCircuit`, this equals the exact number of `Gate.cnot` gates. -/
def cnotCount {n : ℕ} (C : Circuit n) : ℕ :=
  C.countP fun g ↦ decide (g.arity = 2)

@[simp]
theorem cnotCount_nil {n : ℕ} : cnotCount ([] : Circuit n) = 0 := by
  rfl

@[simp]
theorem cnotCount_cons_place1 {n : ℕ} (U : Gate 1) (q : Fin n) (C : Circuit n) :
    cnotCount (place1 U q :: C) = cnotCount C := by
  simp [cnotCount, place1]

@[simp]
theorem cnotCount_cons_placeCNOT {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) (C : Circuit n) :
    cnotCount (placeCNOT ctrl tgt h :: C) = cnotCount C + 1 := by
  simp [cnotCount, placeCNOT]

@[simp]
theorem cnotCount_append {n : ℕ} (C D : Circuit n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by
  simp [cnotCount, List.countP_append]

@[simp]
theorem cnotCount_dagger {n : ℕ} (C : Circuit n) :
    cnotCount (circuitDagger C) = cnotCount C := by
  simp only [cnotCount, circuitDagger, List.countP_reverse, List.countP_map, Function.comp_def,
    placedGateDagger]
  rfl

theorem cnotCount_map_of_arity_eq {k n : ℕ} (f : PlacedGate k → PlacedGate n)
    (hf : ∀ g, (f g).arity = g.arity) (C : Circuit k) :
    cnotCount (C.map f) = cnotCount C := by
  simp only [cnotCount, List.countP_map, Function.comp_def, hf]

theorem isSingleQubitOrCNOT_map_of_gate_eq {k n : ℕ} (f : PlacedGate k → PlacedGate n)
    (har : ∀ g, (f g).arity = g.arity)
    (hgate : ∀ g, (har g) ▸ (f g).gate = g.gate) {C : Circuit k}
    (hC : IsSingleQubitOrCNOTCircuit C) :
    IsSingleQubitOrCNOTCircuit (C.map f) := by
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  rcases hC g₀ hg₀ with h1 | ⟨h2, hg2⟩
  · exact Or.inl ((har g₀).trans h1)
  · refine Or.inr ⟨(har g₀).trans h2, ?_⟩
    have hfg := hgate g₀
    cases g₀ with
    | mk ar gate wires =>
      dsimp only at h2 hg2 hfg
      subst h2
      exact hfg.trans hg2

theorem isSingleQubitOrCNOT_flatMap {α : Type*} {n : ℕ} (l : List α) (f : α → Circuit n)
    (hf : ∀ a ∈ l, IsSingleQubitOrCNOTCircuit (f a)) :
    IsSingleQubitOrCNOTCircuit (l.flatMap f) := by
  intro g hg
  simp only [List.mem_flatMap] at hg
  obtain ⟨a, ha, hga⟩ := hg
  exact hf a ha g hga

theorem place1_matrix_mul {n : ℕ} (U V : Gate 1) (q : Fin n) :
    (place1 U q).matrix * (place1 V q).matrix = (place1 (U * V) q).matrix := by
  simp only [place1, PlacedGate.matrix]
  exact (map_mul (place ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩) U V).symm

theorem place1_matrix_one {n : ℕ} (q : Fin n) :
    (place1 (1 : Gate 1) q).matrix = 1 := by
  simp only [place1, PlacedGate.matrix]
  exact map_one (place ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩)

theorem place1_matrix_apply {n : ℕ} (U : Gate 1) (q : Fin n) (y x : Fin n → Bool) :
    ((place1 U q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ q → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ x q)
      else 0 := by
  let emb : Fin 1 ↪ Fin n := ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩
  have h := place_apply emb U y x
  have hwire : ∀ j : Fin n, (¬ ∃ i : Fin 1, emb i = j) ↔ j ≠ q := fun j ↦
    ⟨fun hn heq ↦ hn ⟨0, heq.symm⟩, fun hne ⟨_, hi⟩ ↦ hne hi.symm⟩
  have hcomp_y : y ∘ emb = fun _ ↦ y q := rfl
  have hcomp_x : x ∘ emb = fun _ ↦ x q := rfl
  rw [hcomp_y, hcomp_x] at h
  have hcond : (∀ j : Fin n, (¬ ∃ i : Fin 1, emb i = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ q → y j = x j) :=
    forall_congr' fun j ↦ imp_congr (hwire j) Iff.rfl
  rw [if_congr hcond rfl rfl] at h
  exact h

theorem placedGateDagger_placeCNOT {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    placedGateDagger (placeCNOT ctrl tgt h) = placeCNOT ctrl tgt h := by
  simp only [placedGateDagger, placeCNOT]
  congr 1
  exact cnot_inv

theorem circuitDagger_append {n : ℕ} (C D : Circuit n) :
    circuitDagger (C ++ D) = circuitDagger D ++ circuitDagger C := by
  simp [circuitDagger]

theorem circuitDagger_singleton_placeCNOT {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    circuitDagger [placeCNOT ctrl tgt h] = [placeCNOT ctrl tgt h] := by
  simp [circuitDagger, placedGateDagger_placeCNOT]

end Papers.arxiv_2412_03955
