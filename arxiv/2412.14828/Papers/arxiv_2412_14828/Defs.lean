module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Circuit Synthesis with SQiSW

Formalizes the core definitions and basic gate properties for *Quantum circuit synthesis with SQiSW*
(`arXiv:2412.14828`, Jialiang Tang, Jialin Zhang, Xiaoming Sun, DOI `10.22331/q-2025-10-20-1889`),
built directly on `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, and
Mathlib's `Matrix.unitaryGroup` / `Matrix.specialUnitaryGroup` / `NormedSpace.exp`.

## Main definitions

- `gateRx`, `gateRy`, `gateRz`, `gatePz`, `gatePhase`, `gateX`, `gateY`, `gateZ`: single-qubit
  unitary gates on `Cslib.Quantum.Gate 1`.
- `sqisw`, `iswap`, `swap`, `cz`, `rzz`: two-qubit gates on `Cslib.Quantum.Gate 2`.
- `IsSingleOrSQiSW`, `sqiswCount`, `SynthesizableBySQiSW`: exact synthesis predicates and gate
  counts for circuits built from single-qubit gates and `SQiSW` gates (plus `CNOT`, `CZ`, and
  arbitrary 2-qubit gate counterparts).
- `multiplexor`, `multiplexorRy`, `multiplexorRz`, `IsDiagonalGate`: quantum multiplexor
  (Section 2.1, Definition 1) and diagonal gates.
- `WeylChamber`, `WeylChamberTwoSQiSW`, `canonicalMatrix`, `LocallyEquiv`, `WeylEquiv`: the Weyl
  chamber `W`, the 2-SQiSW region `W'`, canonical `exp(i k · σ)` matrices, local equivalence
  (Section 2.2, Definition 2), and Weyl equivalence `≈`.

## Main results

- `sqisw_sq_eq_iswap`: `SQiSW² = iSWAP`.
- `property_2_commute_zz`, `property_2_commute_rz_kron`, `property_2_qubit_symmetric`,
  `property_2_conjTranspose_locallyEquiv`: Property 2 (`main.tex:351-358`).
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Kronecker Real

/-! ### Index equivalences between bit strings and `Fin (2^k)` -/

/-- Equivalence between 1-qubit bit strings `Fin 1 → Bool` and `Fin 2` (`0 ↔ false`, `1 ↔ true`). -/
def bit1EquivFin2 : (Fin 1 → Bool) ≃ Fin 2 where
  toFun x := if x 0 then 1 else 0
  invFun i _ := i == 1
  left_inv x := by
    funext k
    fin_cases k
    cases hx : x 0 <;> simp [hx]
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence between 2-qubit bit strings `Fin 2 → Bool` and `Fin 4` in lexicographic order
`00 ↦ 0, 01 ↦ 1, 10 ↦ 2, 11 ↦ 3`. -/
def bit2EquivFin4 : (Fin 2 → Bool) ≃ Fin 4 where
  toFun x := ⟨(if x 0 then 2 else 0) + (if x 1 then 1 else 0), by
    cases x 0 <;> cases x 1 <;> decide⟩
  invFun i k := if k = 0 then i.val ≥ 2 else i.val % 2 == 1
  left_inv x := by
    funext k
    fin_cases k <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1]
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence between 3-qubit bit strings `Fin 3 → Bool` and `Fin 8` in lexicographic order. -/
def bit3EquivFin8 : (Fin 3 → Bool) ≃ Fin 8 where
  toFun x := ⟨(if x 0 then 4 else 0) + (if x 1 then 2 else 0) + (if x 2 then 1 else 0), by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide⟩
  invFun i k :=
    if k = 0 then i.val ≥ 4 else if k = 1 then (i.val / 2) % 2 == 1 else i.val % 2 == 1
  left_inv x := by
    funext k
    fin_cases k <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [hx0, hx1, hx2]
  right_inv i := by fin_cases i <;> rfl

/-- Splitting a `(s + d)`-bit string into its `s` control bits and `d` target bits. -/
def bitSplitEquiv (s d : ℕ) : (Fin (s + d) → Bool) ≃ (Fin s → Bool) × (Fin d → Bool) where
  toFun x := (fun i => x (Fin.castAdd d i), fun j => x (Fin.natAdd s j))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv p := by
    ext i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]

/-- Splitting a `(m + 1)`-bit string into its head qubit `0` and tail `m` qubits. -/
def bitHeadEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp
  right_inv p := by
    ext
    · rfl
    · simp

/-- Equivalence `(Fin 2 → Bool) ≃ (Fin 1 → Bool) × (Fin 1 → Bool)` splitting a 2-qubit register
into its two single qubits. -/
def bit2SplitEquiv : (Fin 2 → Bool) ≃ (Fin 1 → Bool) × (Fin 1 → Bool) where
  toFun x := (fun _ => x 0, fun _ => x 1)
  invFun p i := if i = 0 then p.1 0 else p.2 0
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    ext i <;> fin_cases i <;> rfl

/-- Equivalence `Fin 4 ≃ Fin 2 × Fin 2` via `bit2EquivFin4`, matching Kronecker product indexing. -/
def fin4EquivFin2Prod : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Multiplicative isomorphism between `Cslib.Quantum.Gate 1` and
`Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def gate1EquivUnitaryFin2 : Gate 1 ≃* unitaryGroup (Fin 2) ℂ where
  toFun U :=
    ⟨(U : Matrix _ _ ℂ).submatrix bit1EquivFin2.symm bit1EquivFin2.symm,
      submatrix_equiv_mem_unitary.mpr U.2⟩
  invFun U :=
    ⟨(U : Matrix _ _ ℂ).submatrix bit1EquivFin2 bit1EquivFin2,
      submatrix_equiv_mem_unitary.mpr U.2⟩
  left_inv U := Subtype.ext <| by ext y x; simp
  right_inv U := Subtype.ext <| by ext y x; simp
  map_mul' U V := Subtype.ext <| by
    simp only [Submonoid.coe_mul, submatrix_mul_equiv]

/-- Multiplicative isomorphism between `Cslib.Quantum.Gate 2` and
`Matrix.unitaryGroup (Fin 4) ℂ`. -/
noncomputable def gate2EquivUnitaryFin4 : Gate 2 ≃* unitaryGroup (Fin 4) ℂ where
  toFun U :=
    ⟨(U : Matrix _ _ ℂ).submatrix bit2EquivFin4.symm bit2EquivFin4.symm,
      submatrix_equiv_mem_unitary.mpr U.2⟩
  invFun U :=
    ⟨(U : Matrix _ _ ℂ).submatrix bit2EquivFin4 bit2EquivFin4,
      submatrix_equiv_mem_unitary.mpr U.2⟩
  left_inv U := Subtype.ext <| by ext y x; simp
  right_inv U := Subtype.ext <| by ext y x; simp
  map_mul' U V := Subtype.ext <| by
    simp only [Submonoid.coe_mul, submatrix_mul_equiv]

/-- Helper constructing a `Gate 1` from a unitary `2 × 2` matrix indexed by `Fin 2`. -/
noncomputable def gate1OfFin2 (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M ∈ unitaryGroup (Fin 2) ℂ) : Gate 1 :=
  gate1EquivUnitaryFin2.symm ⟨M, hM⟩

/-- Helper constructing a `Gate 2` from a unitary `4 × 4` matrix indexed by `Fin 4`. -/
noncomputable def gate2OfFin4 (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : M ∈ unitaryGroup (Fin 4) ℂ) : Gate 2 :=
  gate2EquivUnitaryFin4.symm ⟨M, hM⟩

theorem gate1OfFin2_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ unitaryGroup (Fin 2) ℂ)
    (y x : Fin 1 → Bool) :
    (gate1OfFin2 M hM : Matrix _ _ ℂ) y x = M (bit1EquivFin2 y) (bit1EquivFin2 x) := by
  rfl

theorem gate2OfFin4_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M ∈ unitaryGroup (Fin 4) ℂ)
    (y x : Fin 2 → Bool) :
    (gate2OfFin4 M hM : Matrix _ _ ℂ) y x = M (bit2EquivFin4 y) (bit2EquivFin4 x) := by
  rfl

theorem gate1EquivUnitaryFin2_gate1OfFin2 (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M ∈ unitaryGroup (Fin 2) ℂ) :
    (gate1EquivUnitaryFin2 (gate1OfFin2 M hM) : Matrix (Fin 2) (Fin 2) ℂ) = M := by
  simp [gate1OfFin2]

theorem gate2EquivUnitaryFin4_gate2OfFin4 (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : M ∈ unitaryGroup (Fin 4) ℂ) :
    (gate2EquivUnitaryFin4 (gate2OfFin4 M hM) : Matrix (Fin 4) (Fin 4) ℂ) = M := by
  simp [gate2OfFin4]

/-! ### Wire embeddings for 1- and 2-qubit gates -/

/-- Embedding of a single qubit `q : Fin n` as `Fin 1 ↪ Fin n`. -/
def wire1 {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

/-- Embedding of two distinct qubits `q₀ ≠ q₁` in `Fin n` as `Fin 2 ↪ Fin n`. -/
def wire2 {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then q₀ else q₁, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp]
theorem wire1_apply {n : ℕ} (q : Fin n) (i : Fin 1) : wire1 q i = q := by
  rfl

@[simp]
theorem wire2_zero {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : wire2 q₀ q₁ h 0 = q₀ := by
  rfl

@[simp]
theorem wire2_one {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : wire2 q₀ q₁ h 1 = q₁ := by
  rfl

/-- Tensor product of two single-qubit gates `A ⊗ B` as a 2-qubit gate `Gate 2`. -/
noncomputable def kroneckerGate (A B : Gate 1) : Gate 2 :=
  ⟨((A : Matrix _ _ ℂ) ⊗ₖ (B : Matrix _ _ ℂ)).submatrix bit2SplitEquiv bit2SplitEquiv,
    submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary A.2 B.2)⟩

theorem kroneckerGate_apply (A B : Gate 1) (y x : Fin 2 → Bool) :
    (kroneckerGate A B : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 0) (fun _ => x 0) *
        (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 1) (fun _ => x 1) := by
  rfl

theorem kroneckerGate_mul (A₁ B₁ A₂ B₂ : Gate 1) :
    kroneckerGate A₁ B₁ * kroneckerGate A₂ B₂ = kroneckerGate (A₁ * A₂) (B₁ * B₂) := by
  apply Subtype.ext
  simp only [kroneckerGate, Submonoid.coe_mul, submatrix_mul_equiv, ← mul_kronecker_mul]

theorem kroneckerGate_one : kroneckerGate 1 1 = 1 := by
  apply Subtype.ext
  ext y x
  simp only [kroneckerGate_apply, OneMemClass.coe_one, Matrix.one_apply]
  have h : (y = x) ↔ (fun _ : Fin 1 => y 0) = (fun _ => x 0) ∧
      (fun _ : Fin 1 => y 1) = (fun _ => x 1) := by
    simp [funext_iff, Fin.forall_fin_two]
  by_cases hyx : y = x
  · simp [hyx]
  · simp only [hyx, ↓reduceIte]
    by_cases h0 : (fun _ : Fin 1 => y 0) = (fun _ => x 0)
    · have h1 : (fun _ : Fin 1 => y 1) ≠ (fun _ => x 1) := fun h1 => hyx (h.mpr ⟨h0, h1⟩)
      simp [h0, h1]
    · simp [h0]

theorem star_kroneckerGate (A B : Gate 1) :
    star (kroneckerGate A B) = kroneckerGate (star A) (star B) := by
  apply Subtype.ext
  ext y x
  change star ((kroneckerGate A B : Matrix _ _ ℂ) x y) = _
  simp [kroneckerGate_apply, star_apply]

/-- `kroneckerGate A B` is the product of placing `A` on qubit `0` and `B` on qubit `1`. -/
theorem kroneckerGate_eq_place_mul_place (A B : Gate 1) :
    kroneckerGate A B =
      place (wire1 (0 : Fin 2)) A * place (wire1 (1 : Fin 2)) B := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  let z0 : Fin 2 → Bool := fun i => if i = 0 then x 0 else y 1
  rw [Finset.sum_eq_single z0]
  · have hA : ∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (0 : Fin 2) i = j) → y j = z0 j := by
      intro j hj
      fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · rfl
    have hB : ∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (1 : Fin 2) i = j) → z0 j = x j := by
      intro j hj
      fin_cases j
      · rfl
      · exact absurd ⟨0, rfl⟩ hj
    rw [place_apply, place_apply, ite_eq_left hA, ite_eq_left hB, kroneckerGate_apply]
    have hc1 : y ∘ wire1 (0 : Fin 2) = fun _ => y 0 := rfl
    have hc2 : z0 ∘ wire1 (0 : Fin 2) = fun _ => x 0 := rfl
    have hc3 : z0 ∘ wire1 (1 : Fin 2) = fun _ => y 1 := rfl
    have hc4 : x ∘ wire1 (1 : Fin 2) = fun _ => x 1 := rfl
    rw [hc1, hc2, hc3, hc4]
  · intro z _ hz
    by_cases h1 : y 1 = z 1
    · have h0 : z 0 ≠ x 0 := by
        intro h0
        apply hz
        funext i
        fin_cases i
        · exact h0
        · exact h1.symm
      have hnot : ¬∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (1 : Fin 2) i = j) → z j = x j := by
        intro hall
        exact h0 (hall 0 (by simp))
      rw [place_apply, place_apply, ite_eq_right hnot, mul_zero]
    · have hnot : ¬∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (0 : Fin 2) i = j) → y j = z j := by
        intro hall
        exact h1 (hall 1 (by simp))
      rw [place_apply, ite_eq_right hnot, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ z0) hmem

/-- Tensor product of two `2 × 2` matrices on `Fin 2`, reindexed to `Fin 4`. -/
def kronFin2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (A ⊗ₖ B).submatrix fin4EquivFin2Prod fin4EquivFin2Prod

theorem kronFin2_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    kronFin2 A B i j =
      A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
        B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩ := by
  rfl

theorem kronFin2_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronFin2 A₁ B₁ * kronFin2 A₂ B₂ = kronFin2 (A₁ * A₂) (B₁ * B₂) := by
  simp only [kronFin2, submatrix_mul_equiv, ← mul_kronecker_mul]

theorem gate2EquivUnitaryFin4_kroneckerGate (A B : Gate 1) :
    (gate2EquivUnitaryFin4 (kroneckerGate A B) : Matrix (Fin 4) (Fin 4) ℂ) =
      kronFin2 (gate1EquivUnitaryFin2 A : Matrix (Fin 2) (Fin 2) ℂ)
        (gate1EquivUnitaryFin2 B : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  change (kroneckerGate A B : Matrix _ _ ℂ) (bit2EquivFin4.symm i) (bit2EquivFin4.symm j) = _
  rw [kroneckerGate_apply, kronFin2_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Standard single-qubit matrices and gates -/

/-- Pauli `X = [[0, 1], [1, 0]]` on `Fin 2`. -/
def matX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- Pauli `Y = [[0, -i], [i, 0]]` on `Fin 2`. -/
def matY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then -I else if i = 1 ∧ j = 0 then I else 0

/-- Pauli `Z = [[1, 0], [0, -1]]` on `Fin 2`. -/
def matZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then 1 else -1

/-- Single-qubit rotation `R_x(θ) = [[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]`. -/
noncomputable def matRx (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = j then (Real.cos (θ / 2) : ℂ) else -I * (Real.sin (θ / 2) : ℂ)

/-- Single-qubit rotation `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def matRy (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = j then (Real.cos (θ / 2) : ℂ)
    else if i = 0 then -(Real.sin (θ / 2) : ℂ)
    else (Real.sin (θ / 2) : ℂ)

/-- Single-qubit rotation `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def matRz (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i =>
    if i = 0 then Complex.exp (-I * (θ / 2 : ℝ)) else Complex.exp (I * (θ / 2 : ℝ))

/-- Single-qubit phase gate `P_z(θ) = diag(1, e^{iθ}) = e^{iθ/2} R_z(θ)`. -/
noncomputable def matPz (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then 1 else Complex.exp (I * (θ : ℂ))

/-- Global phase matrix `e^{iφ} I₂`. -/
noncomputable def matPhase (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (I * (φ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private lemma exp_I_mul_conj (r : ℝ) :
    Complex.exp (I * (r : ℂ)) * (starRingEnd ℂ) (Complex.exp (I * (r : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : I * (r : ℂ) + (starRingEnd ℂ) (I * (r : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h, Complex.exp_zero]

private lemma exp_neg_I_mul_conj (r : ℝ) :
    Complex.exp (-(I * (r : ℂ))) * (starRingEnd ℂ) (Complex.exp (-(I * (r : ℂ)))) = 1 := by
  have h : -(I * (r : ℂ)) = I * ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  exact exp_I_mul_conj (-r)

theorem matX_mem_unitaryGroup : matX ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX, Matrix.mul_apply, Fin.sum_univ_two]

theorem matY_mem_unitaryGroup : matY ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matY, Matrix.mul_apply]

theorem matZ_mem_unitaryGroup : matZ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem matRx_mem_unitaryGroup (θ : ℝ) : matRx θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
    norm_cast
    simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matRx, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * I_sq
  · ring
  · ring
  · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * I_sq

theorem matRy_mem_unitaryGroup (θ : ℝ) : matRy θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
    norm_cast
    simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matRy, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

theorem matRz_mem_unitaryGroup (θ : ℝ) : matRz θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  have h0 := exp_neg_I_mul_conj (θ / 2)
  have h1 := exp_I_mul_conj (θ / 2)
  push_cast at h0 h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matRz, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

theorem matPz_mem_unitaryGroup (θ : ℝ) : matPz θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matPz, Matrix.mul_apply, Fin.sum_univ_two, exp_I_mul_conj]

theorem matPhase_mem_unitaryGroup (φ : ℝ) : matPhase φ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matPhase, Matrix.mul_apply, Fin.sum_univ_two, exp_I_mul_conj]

theorem matRx_mem_specialUnitaryGroup (θ : ℝ) : matRx θ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨matRx_mem_unitaryGroup θ, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [matRx, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * I_sq

theorem matRy_mem_specialUnitaryGroup (θ : ℝ) : matRy θ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨matRy_mem_unitaryGroup θ, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [matRy, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination hcs

theorem matRz_mem_specialUnitaryGroup (θ : ℝ) : matRz θ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨matRz_mem_unitaryGroup θ, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [matRz, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ zero_ne_one,
    Matrix.diagonal_apply_ne _ one_ne_zero, ↓reduceIte, one_ne_zero, mul_zero, sub_zero,
    ← Complex.exp_add]
  have h : -I * ↑(θ / 2) + I * ↑(θ / 2) = 0 := by ring
  rw [h, Complex.exp_zero]

/-- Single-qubit Pauli-`X` gate on `Cslib.Quantum.Gate 1`. -/
noncomputable def gateX : Gate 1 := gate1OfFin2 matX matX_mem_unitaryGroup

/-- Single-qubit Pauli-`Y` gate on `Cslib.Quantum.Gate 1`. -/
noncomputable def gateY : Gate 1 := gate1OfFin2 matY matY_mem_unitaryGroup

/-- Single-qubit Pauli-`Z` gate on `Cslib.Quantum.Gate 1`. -/
noncomputable def gateZ : Gate 1 := gate1OfFin2 matZ matZ_mem_unitaryGroup

/-- Single-qubit `R_x(θ)` rotation gate on `Cslib.Quantum.Gate 1`. -/
noncomputable def gateRx (θ : ℝ) : Gate 1 := gate1OfFin2 (matRx θ) (matRx_mem_unitaryGroup θ)

/-- Single-qubit `R_y(θ)` rotation gate on `Cslib.Quantum.Gate 1`. -/
noncomputable def gateRy (θ : ℝ) : Gate 1 := gate1OfFin2 (matRy θ) (matRy_mem_unitaryGroup θ)

/-- Single-qubit `R_z(θ)` rotation gate on `Cslib.Quantum.Gate 1`. -/
noncomputable def gateRz (θ : ℝ) : Gate 1 := gate1OfFin2 (matRz θ) (matRz_mem_unitaryGroup θ)

/-- Single-qubit phase gate `P_z(θ) = diag(1, e^{iθ})` on `Cslib.Quantum.Gate 1`. -/
noncomputable def gatePz (θ : ℝ) : Gate 1 := gate1OfFin2 (matPz θ) (matPz_mem_unitaryGroup θ)

/-- Single-qubit global phase gate `e^{iφ} I` on `Cslib.Quantum.Gate 1`. -/
noncomputable def gatePhase (φ : ℝ) : Gate 1 :=
  gate1OfFin2 (matPhase φ) (matPhase_mem_unitaryGroup φ)

theorem matRy_add (α β : ℝ) : matRy α * matRy β = matRy (α + β) := by
  ext i j
  have h1 : (α + β) / 2 = α / 2 + β / 2 := by ring
  fin_cases i <;> fin_cases j <;>
    simp [matRy, Matrix.mul_apply, Fin.sum_univ_two, h1, Real.cos_add, Real.sin_add] <;> ring

theorem matRz_add (α β : ℝ) : matRz α * matRz β = matRz (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matRz, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · congr 1; ring
  · congr 1; ring

theorem matRx_add (α β : ℝ) : matRx α * matRx β = matRx (α + β) := by
  ext i j
  have h1 : (α + β) / 2 = α / 2 + β / 2 := by ring
  fin_cases i <;> fin_cases j <;>
    simp [matRx, Matrix.mul_apply, Fin.sum_univ_two, h1, Real.cos_add, Real.sin_add,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination (Real.sin (α / 2) : ℂ) * (Real.sin (β / 2) : ℂ) * I_sq
  · ring
  · ring
  · linear_combination (Real.sin (α / 2) : ℂ) * (Real.sin (β / 2) : ℂ) * I_sq

@[simp]
theorem gateRy_zero : gateRy 0 = 1 := by
  apply gate1EquivUnitaryFin2.injective
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gateRy, gate1OfFin2, matRy]

@[simp]
theorem gateRz_zero : gateRz 0 = 1 := by
  apply gate1EquivUnitaryFin2.injective
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gateRz, gate1OfFin2, matRz]

@[simp]
theorem gateRy_mul (α β : ℝ) : gateRy α * gateRy β = gateRy (α + β) := by
  apply gate1EquivUnitaryFin2.injective
  apply Subtype.ext
  simpa [gateRy, gate1OfFin2] using matRy_add α β

@[simp]
theorem gateRz_mul (α β : ℝ) : gateRz α * gateRz β = gateRz (α + β) := by
  apply gate1EquivUnitaryFin2.injective
  apply Subtype.ext
  simpa [gateRz, gate1OfFin2] using matRz_add α β

theorem gateX_mul_gateRy_mul_gateX (θ : ℝ) : gateX * gateRy θ * gateX = gateRy (-θ) := by
  apply gate1EquivUnitaryFin2.injective
  apply Subtype.ext
  ext i j
  have h : (-θ) / 2 = -(θ / 2) := by ring
  fin_cases i <;> fin_cases j <;>
    simp [gateX, gateRy, gate1OfFin2, matX, matRy, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem gateX_mul_gateRz_mul_gateX (θ : ℝ) : gateX * gateRz θ * gateX = gateRz (-θ) := by
  apply gate1EquivUnitaryFin2.injective
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gateX, gateRz, gate1OfFin2, matX, matRz, Matrix.mul_apply, Fin.sum_univ_two]
  · congr 1; ring
  · congr 1; ring

theorem gateZ_mul_gateRy_mul_gateZ (θ : ℝ) : gateZ * gateRy θ * gateZ = gateRy (-θ) := by
  apply gate1EquivUnitaryFin2.injective
  apply Subtype.ext
  ext i j
  have h : (-θ) / 2 = -(θ / 2) := by ring
  fin_cases i <;> fin_cases j <;>
    simp [gateZ, gateRy, gate1OfFin2, matZ, matRy, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem gatePz_eq_gatePhase_mul_gateRz (θ : ℝ) :
    gatePz θ = gatePhase (θ / 2) * gateRz θ := by
  apply gate1EquivUnitaryFin2.injective
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gatePz, gatePhase, gateRz, gate1OfFin2, matPz, matPhase, matRz, ← Complex.exp_add]
  · congr 1; ring

theorem gateX_eq_not : gateX = Gate.not := by
  apply Subtype.ext
  ext y x
  rw [gateX, gate1OfFin2_apply, Gate.not_apply]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp [bit1EquivFin2, matX, funext_iff, Fin.forall_fin_one, hy0, hx0]

theorem gateZ_eq_pauliZ : gateZ = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  rw [gateZ, gate1OfFin2_apply, Gate.pauliZ_apply]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp [bit1EquivFin2, matZ, hy0, hx0]

/-! ### Standard two-qubit gates: `SQiSW`, `iSWAP`, `SWAP`, `CZ`, `R_{zz}` -/

/-- The `4 × 4` matrix of the `SQiSW = √iSWAP` gate (`main.tex:339-349`). -/
noncomputable def sqiswMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 3 ∧ j = 3 then 1
    else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else 0

/-- The `4 × 4` matrix of the `iSWAP` gate. -/
def iswapMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then I
    else 0

/-- The `4 × 4` matrix of the `SWAP` gate. -/
def swapMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1 else 0

/-- The `4 × 4` matrix of the controlled-`Z` (`CZ`) gate `diag(1, 1, 1, -1)`. -/
def czMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i => if i = 3 then -1 else 1

/-- The `4 × 4` matrix of `R_{zz}(θ) = exp(-i (θ/2) Z ⊗ Z) = diag(e^{-iθ/2}, e^{iθ/2},
e^{iθ/2}, e^{-iθ/2})` (`main.tex:595-606`). -/
noncomputable def rzzMatrix (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i =>
    if i = 0 ∨ i = 3 then Complex.exp (-I * (θ / 2 : ℝ)) else Complex.exp (I * (θ / 2 : ℝ))

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqiswMatrix_mem_unitaryGroup : sqiswMatrix ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) ^ 2 = 2⁻¹ := by
    simpa [sq] using inv_sqrt_two_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqiswMatrix, Matrix.mul_apply, Fin.sum_univ_four, inv_sqrt_two_mul_self]
  · linear_combination -I ^ 2 * hsq - (2⁻¹ : ℂ) * I_sq
  · ring
  · ring
  · linear_combination -I ^ 2 * hsq - (2⁻¹ : ℂ) * I_sq

theorem sqiswMatrix_det : sqiswMatrix.det = 1 := by
  rw [Matrix.det_fin_four]
  simp only [sqiswMatrix, Matrix.of_apply]
  simp only [Fin.reduceEq, and_self, and_false, false_and, or_self, or_true, or_false, ↓reduceIte,
    mul_zero, zero_mul, sub_zero, add_zero, one_mul, mul_one]
  have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) ^ 2 = 2⁻¹ := by
    simpa [sq] using inv_sqrt_two_mul_self
  linear_combination hsq - I ^ 2 * hsq - (2⁻¹ : ℂ) * I_sq

theorem sqiswMatrix_mem_specialUnitaryGroup : sqiswMatrix ∈ specialUnitaryGroup (Fin 4) ℂ :=
  mem_specialUnitaryGroup_iff.mpr ⟨sqiswMatrix_mem_unitaryGroup, sqiswMatrix_det⟩

theorem iswapMatrix_mem_unitaryGroup : iswapMatrix ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iswapMatrix, Matrix.mul_apply]

theorem swapMatrix_mem_unitaryGroup : swapMatrix ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.mul_apply]

theorem czMatrix_mem_unitaryGroup : czMatrix ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [czMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem rzzMatrix_mem_unitaryGroup (θ : ℝ) : rzzMatrix θ ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  have h0 := exp_neg_I_mul_conj (θ / 2)
  have h1 := exp_I_mul_conj (θ / 2)
  push_cast at h0 h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzzMatrix, Matrix.mul_apply, Fin.sum_univ_four, h0, h1]

/-- The **SQiSW** (`√iSWAP`) two-qubit gate on `Cslib.Quantum.Gate 2` (`main.tex:339-349`). -/
noncomputable def sqisw : Gate 2 :=
  gate2OfFin4 sqiswMatrix sqiswMatrix_mem_unitaryGroup

/-- The **iSWAP** two-qubit gate on `Cslib.Quantum.Gate 2`. -/
noncomputable def iswap : Gate 2 :=
  gate2OfFin4 iswapMatrix iswapMatrix_mem_unitaryGroup

/-- The **SWAP** two-qubit gate on `Cslib.Quantum.Gate 2`. -/
noncomputable def swap : Gate 2 :=
  gate2OfFin4 swapMatrix swapMatrix_mem_unitaryGroup

/-- The controlled-`Z` (**CZ**) two-qubit gate on `Cslib.Quantum.Gate 2`. -/
noncomputable def cz : Gate 2 :=
  gate2OfFin4 czMatrix czMatrix_mem_unitaryGroup

/-- The two-qubit `R_{zz}(θ)` rotation gate on `Cslib.Quantum.Gate 2` (`main.tex:595-606`). -/
noncomputable def rzz (θ : ℝ) : Gate 2 :=
  gate2OfFin4 (rzzMatrix θ) (rzzMatrix_mem_unitaryGroup θ)

/-- `SQiSW` is the matrix square root of `iSWAP`: `SQiSW² = iSWAP` (`main.tex:337-349`). -/
theorem sqisw_sq_eq_iswap : sqisw * sqisw = iswap := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  ext i j
  have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) ^ 2 = 2⁻¹ := by
    simpa [sq] using inv_sqrt_two_mul_self
  fin_cases i <;> fin_cases j <;>
    simp [sqisw, iswap, gate2OfFin4, sqiswMatrix, iswapMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  · linear_combination hsq + I ^ 2 * hsq + (2⁻¹ : ℂ) * I_sq
  · linear_combination 2 * I * hsq
  · linear_combination 2 * I * hsq
  · linear_combination hsq + I ^ 2 * hsq + (2⁻¹ : ℂ) * I_sq

/-- The `4 × 4` matrix of `CNOT` indexed by `Fin 4`. -/
def cnotFin4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

theorem gate2EquivUnitaryFin4_cnot :
    (gate2EquivUnitaryFin4 Gate.cnot : Matrix (Fin 4) (Fin 4) ℂ) = cnotFin4 := by
  ext i j
  change (Gate.cnot : Matrix _ _ ℂ) (bit2EquivFin4.symm i) (bit2EquivFin4.symm j) = cnotFin4 i j
  rw [Gate.cnot_apply]
  fin_cases i <;> fin_cases j <;>
    simp [cnotFin4, bit2EquivFin4, funext_iff, Fin.forall_fin_two, Function.update]

/-- The `2 × 2` Hadamard matrix indexed by `Fin 2`. -/
noncomputable def hadamardFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (if i = 1 ∧ j = 1 then -1 else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

theorem gate1EquivUnitaryFin2_hadamard :
    (gate1EquivUnitaryFin2 Gate.hadamard : Matrix (Fin 2) (Fin 2) ℂ) = hadamardFin2 := by
  ext i j
  change (Gate.hadamard : Matrix _ _ ℂ) (bit1EquivFin2.symm i) (bit1EquivFin2.symm j) =
    hadamardFin2 i j
  rw [Gate.hadamard_apply]
  fin_cases i <;> fin_cases j <;> simp [hadamardFin2, bit1EquivFin2]

/-- `CZ` equals `CNOT` conjugated by `H` on its target qubit (`main.tex:868-903`). -/
theorem cz_eq_hadamard_cnot_hadamard :
    cz = kroneckerGate 1 Gate.hadamard * Gate.cnot * kroneckerGate 1 Gate.hadamard := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  ext i j
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_cnot, map_one,
    gate1EquivUnitaryFin2_hadamard, cz, gate2EquivUnitaryFin4_gate2OfFin4]
  have h1 : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  have h2 : (-(2⁻¹ : ℂ)) + -(2⁻¹ : ℂ) = -1 := by norm_num
  fin_cases i <;> fin_cases j <;>
    simp [czMatrix, kronFin2_apply, hadamardFin2, cnotFin4, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply, inv_sqrt_two_mul_self, h1, h2]

/-- `CZ` equals `CNOT` conjugated by `R_y(±π/2)` on its target qubit (`main.tex:880-896`,
`fig:cnot`). -/
theorem cz_eq_ry_cnot_ry :
    cz = kroneckerGate 1 (gateRy (-Real.pi / 2)) * Gate.cnot *
      kroneckerGate 1 (gateRy (Real.pi / 2)) := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  ext i j
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
    gate2EquivUnitaryFin4_cnot, map_one, cz, gate2EquivUnitaryFin4_gate2OfFin4]
  simp only [gateRy, gate1EquivUnitaryFin2_gate1OfFin2]
  have hcs : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsn : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq : ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = 2⁻¹ := by
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    linear_combination this / 4
  have h1 : (-Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  have h2 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have h3 : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  have h4 : (-(2⁻¹ : ℂ)) + -(2⁻¹ : ℂ) = -1 := by norm_num
  fin_cases i <;> fin_cases j <;>
    simp [czMatrix, kronFin2_apply, matRy, cnotFin4, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply, h1, h2, hcs, hsn, hsq, h3, h4,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-! ### Circuit synthesis predicates and gate counts -/

/-- A circuit uses only arbitrary single-qubit gates and `SQiSW` gates (`main.tex:144-145`). -/
def IsSingleOrSQiSW {n : ℕ} (C : Circuit n) : Prop :=
  ∀ g ∈ C, g.arity = 1 ∨ (∃ h : g.arity = 2, h ▸ g.gate = sqisw)

/-- Number of `SQiSW` (2-qubit) gates in a circuit `C`. -/
def sqiswCount {n : ℕ} (C : Circuit n) : ℕ :=
  C.countP fun g => g.arity == 2

@[simp]
theorem sqiswCount_nil {n : ℕ} : sqiswCount ([] : Circuit n) = 0 := by
  rfl

@[simp]
theorem sqiswCount_cons {n : ℕ} (g : PlacedGate n) (C : Circuit n) :
    sqiswCount (g :: C) = (if g.arity = 2 then 1 else 0) + sqiswCount C := by
  simp [sqiswCount, List.countP_cons, Nat.add_comm]

@[simp]
theorem sqiswCount_append {n : ℕ} (C D : Circuit n) :
    sqiswCount (C ++ D) = sqiswCount C + sqiswCount D := by
  simp [sqiswCount, List.countP_append]

@[simp]
theorem sqiswCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    sqiswCount (Circuit.mapWires e C) = sqiswCount C := by
  induction C with
  | nil => rfl
  | cons g C ih => simp [PlacedGate.mapWires, ih]

theorem isSingleOrSQiSW_nil {n : ℕ} : IsSingleOrSQiSW ([] : Circuit n) := by
  intro g hg
  cases hg

theorem isSingleOrSQiSW_append {n : ℕ} {C D : Circuit n}
    (hC : IsSingleOrSQiSW C) (hD : IsSingleOrSQiSW D) :
    IsSingleOrSQiSW (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

theorem isSingleOrSQiSW_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) {C : Circuit m}
    (hC : IsSingleOrSQiSW C) :
    IsSingleOrSQiSW (Circuit.mapWires e C) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
  exact hC g' hg'

/-- A circuit uses only single-qubit gates and `CNOT` gates. -/
def IsSingleOrCNOT {n : ℕ} (C : Circuit n) : Prop :=
  ∀ g ∈ C, g.arity = 1 ∨ (∃ h : g.arity = 2, h ▸ g.gate = Gate.cnot)

/-- Number of `CNOT` (2-qubit) gates in a circuit `C`. -/
def cnotCount {n : ℕ} (C : Circuit n) : ℕ :=
  C.countP fun g => g.arity == 2

/-- A circuit uses only single-qubit gates and `CZ` gates. -/
def IsSingleOrCZ {n : ℕ} (C : Circuit n) : Prop :=
  ∀ g ∈ C, g.arity = 1 ∨ (∃ h : g.arity = 2, h ▸ g.gate = cz)

/-- Number of `CZ` (2-qubit) gates in a circuit `C`. -/
def czCount {n : ℕ} (C : Circuit n) : ℕ :=
  C.countP fun g => g.arity == 2

/-- Exact synthesis of an `n`-qubit gate `U` using single-qubit gates and at most `k` `SQiSW`
gates (`main.tex:144-153, 167-169`). -/
def SynthesizableBySQiSW (n k : ℕ) (U : Gate n) : Prop :=
  ∃ C : Circuit n, IsSingleOrSQiSW C ∧ sqiswCount C ≤ k ∧ Circuit.matrix C = U

/-- Exact synthesis of an `n`-qubit gate `U` using single-qubit gates and exactly `k` `SQiSW`
gates. -/
def SynthesizableByExactSQiSW (n k : ℕ) (U : Gate n) : Prop :=
  ∃ C : Circuit n, IsSingleOrSQiSW C ∧ sqiswCount C = k ∧ Circuit.matrix C = U

theorem synthesizableBySQiSW_mono {n k₁ k₂ : ℕ} {U : Gate n} (hk : k₁ ≤ k₂)
    (h : SynthesizableBySQiSW n k₁ U) : SynthesizableBySQiSW n k₂ U := by
  rcases h with ⟨C, hC, hcnt, hmat⟩
  exact ⟨C, hC, le_trans hcnt hk, hmat⟩

theorem synthesizableBySQiSW_of_exact {n k : ℕ} {U : Gate n}
    (h : SynthesizableByExactSQiSW n k U) : SynthesizableBySQiSW n k U := by
  rcases h with ⟨C, hC, hcnt, hmat⟩
  exact ⟨C, hC, hcnt.le, hmat⟩

theorem synthesizableBySQiSW_one (n : ℕ) : SynthesizableBySQiSW n 0 (1 : Gate n) :=
  ⟨[], isSingleOrSQiSW_nil, by simp, rfl⟩

theorem synthesizableBySQiSW_mul {n k₁ k₂ : ℕ} {U V : Gate n}
    (hU : SynthesizableBySQiSW n k₁ U) (hV : SynthesizableBySQiSW n k₂ V) :
    SynthesizableBySQiSW n (k₁ + k₂) (U * V) := by
  rcases hU with ⟨C₁, hC₁, hc₁, hm₁⟩
  rcases hV with ⟨C₂, hC₂, hc₂, hm₂⟩
  refine ⟨C₂ ++ C₁, isSingleOrSQiSW_append hC₂ hC₁, ?_, ?_⟩
  · simp [Nat.add_comm]; omega
  · simp [hm₁, hm₂]

theorem synthesizableBySQiSW_place_single {n : ℕ} (q : Fin n) (U : Gate 1) :
    SynthesizableBySQiSW n 0 (place (wire1 q) U) := by
  refine ⟨[⟨1, U, wire1 q⟩], ?_, by simp, ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact Or.inl rfl
  · simp [PlacedGate.matrix]

theorem synthesizableBySQiSW_place_sqisw {n : ℕ} (q₀ q₁ : Fin n) (hq : q₀ ≠ q₁) :
    SynthesizableBySQiSW n 1 (place (wire2 q₀ q₁ hq) sqisw) := by
  refine ⟨[⟨2, sqisw, wire2 q₀ q₁ hq⟩], ?_, by simp, ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact Or.inr ⟨rfl, rfl⟩
  · simp [PlacedGate.matrix]

theorem synthesizableBySQiSW_place {m n k : ℕ} (e : Fin m ↪ Fin n) {U : Gate m}
    (hU : SynthesizableBySQiSW m k U) :
    SynthesizableBySQiSW n k (place e U) := by
  rcases hU with ⟨C, hC, hcnt, hmat⟩
  refine ⟨Circuit.mapWires e C, isSingleOrSQiSW_mapWires e hC, by simpa using hcnt, ?_⟩
  apply Subtype.ext
  ext y x
  rw [Circuit.matrix_mapWires, hmat, place_apply]
  have hiff : AgreeOff e y x ↔ ∀ j, (¬∃ i, e i = j) → y j = x j := by
    simp [AgreeOff]
  rw [if_congr hiff rfl rfl]

/-! ### Quantum multiplexors and diagonal gates (`main.tex:187-197`) -/

/-- **Definition 1 (Quantum multiplexor, `main.tex:187-197`)**: A block-diagonal unitary matrix with
`s` control qubits (highest indices `0, …, s - 1`) and `d` target qubits (`s, …, s + d - 1`),
comprising `2^s` unitaries `U_c ∈ U(2^d)` indexed by `c : Fin s → Bool`. -/
noncomputable def multiplexor {s d : ℕ} (U : (Fin s → Bool) → Gate d) : Gate (s + d) :=
  ⟨Matrix.of fun y x =>
      if (bitSplitEquiv s d y).1 = (bitSplitEquiv s d x).1 then
        (U (bitSplitEquiv s d x).1 : Matrix _ _ ℂ)
          (bitSplitEquiv s d y).2 (bitSplitEquiv s d x).2
      else 0, by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv (bitSplitEquiv s d) _ (fun p =>
      (if (bitSplitEquiv s d y).1 = p.1 then
        (U p.1 : Matrix _ _ ℂ) (bitSplitEquiv s d y).2 p.2 else 0) *
      star (if (bitSplitEquiv s d x).1 = p.1 then
        (U p.1 : Matrix _ _ ℂ) (bitSplitEquiv s d x).2 p.2 else 0)) (fun _ => by
      simp [star_apply])]
    rw [Fintype.sum_prod_type]
    have hEq : (y = x) ↔ (bitSplitEquiv s d y).1 = (bitSplitEquiv s d x).1 ∧
        (bitSplitEquiv s d y).2 = (bitSplitEquiv s d x).2 := by
      rw [← (bitSplitEquiv s d).apply_eq_iff_eq, Prod.ext_iff]
    rw [if_congr hEq rfl rfl]
    by_cases hc : (bitSplitEquiv s d y).1 = (bitSplitEquiv s d x).1
    · rw [Finset.sum_eq_single (bitSplitEquiv s d x).1]
      · simp only [hc, ↓reduceIte, true_and]
        have hU := congrFun (congrFun (mem_unitaryGroup_iff.mp (U (bitSplitEquiv s d x).1).2)
          (bitSplitEquiv s d y).2) (bitSplitEquiv s d x).2
        simpa [Matrix.mul_apply, star_apply, Matrix.one_apply] using hU
      · intro c _ hne
        simp [hc, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right (fun h => hc h.1)]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun t _ => ?_
      by_cases hyc : (bitSplitEquiv s d y).1 = c
      · have hxc : (bitSplitEquiv s d x).1 ≠ c := fun h => hc (hyc.trans h.symm)
        simp [hyc, hxc]
      · simp [hyc]⟩

theorem multiplexor_apply {s d : ℕ} (U : (Fin s → Bool) → Gate d) (y x : Fin (s + d) → Bool) :
    (multiplexor U : Matrix _ _ ℂ) y x =
      if (bitSplitEquiv s d y).1 = (bitSplitEquiv s d x).1 then
        (U (bitSplitEquiv s d x).1 : Matrix _ _ ℂ)
          (bitSplitEquiv s d y).2 (bitSplitEquiv s d x).2
      else 0 := by
  rfl

theorem multiplexor_mul {s d : ℕ} (U V : (Fin s → Bool) → Gate d) :
    multiplexor U * multiplexor V = multiplexor (fun c => U c * V c) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, multiplexor_apply]
  have hsum : (∑ z : Fin (s + d) → Bool,
      (multiplexor U : Matrix _ _ ℂ) y z * (multiplexor V : Matrix _ _ ℂ) z x) =
      ∑ p : (Fin s → Bool) × (Fin d → Bool),
        (if (bitSplitEquiv s d y).1 = p.1 then
          (U p.1 : Matrix _ _ ℂ) (bitSplitEquiv s d y).2 p.2 else 0) *
        (if p.1 = (bitSplitEquiv s d x).1 then
          (V (bitSplitEquiv s d x).1 : Matrix _ _ ℂ) p.2 (bitSplitEquiv s d x).2 else 0) :=
    Fintype.sum_equiv (bitSplitEquiv s d) _ _ (fun _ => by
      simp only [multiplexor_apply])
  rw [hsum, Fintype.sum_prod_type]
  by_cases hc : (bitSplitEquiv s d y).1 = (bitSplitEquiv s d x).1
  · rw [ite_eq_left hc, Finset.sum_eq_single (bitSplitEquiv s d x).1]
    · simp [hc, Submonoid.coe_mul, Matrix.mul_apply]
    · intro c _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases hxc : c = (bitSplitEquiv s d x).1
    · have hyc : (bitSplitEquiv s d y).1 ≠ c := fun h => hc (h.trans hxc)
      simp [hyc]
    · simp [hxc]

/-- Multiplexor-`R_y` gate with `s` control qubits and 1 target qubit (`main.tex:199-218`). -/
noncomputable def multiplexorRy {s : ℕ} (θ : (Fin s → Bool) → ℝ) : Gate (s + 1) :=
  multiplexor fun c => gateRy (θ c)

/-- Multiplexor-`R_z` gate with `s` control qubits and 1 target qubit (`main.tex:220-255`). -/
noncomputable def multiplexorRz {s : ℕ} (θ : (Fin s → Bool) → ℝ) : Gate (s + 1) :=
  multiplexor fun c => gateRz (θ c)

/-- A gate `D : Gate n` is **diagonal** if all off-diagonal entries vanish. -/
def IsDiagonalGate {n : ℕ} (D : Gate n) : Prop :=
  ∀ y x : Fin n → Bool, y ≠ x → (D : Matrix _ _ ℂ) y x = 0

theorem isDiagonalGate_one {n : ℕ} : IsDiagonalGate (1 : Gate n) := by
  intro y x h
  simp [h]

theorem isDiagonalGate_mul {n : ℕ} {D₁ D₂ : Gate n}
    (h₁ : IsDiagonalGate D₁) (h₂ : IsDiagonalGate D₂) :
    IsDiagonalGate (D₁ * D₂) := by
  intro y x hyx
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : y = z
  · subst h
    rw [h₂ y x hyx, mul_zero]
  · rw [h₁ y z h, zero_mul]

theorem isDiagonalGate_star {n : ℕ} {D : Gate n} (hD : IsDiagonalGate D) :
    IsDiagonalGate (star D) := by
  intro y x hyx
  change star ((D : Matrix _ _ ℂ) x y) = 0
  rw [hD x y hyx.symm, star_zero]

theorem isDiagonalGate_commute {n : ℕ} {D₁ D₂ : Gate n}
    (h₁ : IsDiagonalGate D₁) (h₂ : IsDiagonalGate D₂) :
    D₁ * D₂ = D₂ * D₁ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [Finset.sum_eq_single y, Finset.sum_eq_single y]
    · ring
    · intro z _ hz; rw [h₁ z y hz, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ y) hm
    · intro z _ hz; rw [h₂ z y hz, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ y) hm
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro z _
      by_cases h : y = z
      · subst h; rw [h₁ y x hyx, mul_zero]
      · rw [h₂ y z h, zero_mul]
    · intro z _
      by_cases h : y = z
      · subst h; rw [h₂ y x hyx, mul_zero]
      · rw [h₁ y z h, zero_mul]

theorem isDiagonalGate_place {m n : ℕ} (e : Fin m ↪ Fin n) {D : Gate m}
    (hD : IsDiagonalGate D) : IsDiagonalGate (place e D) := by
  intro y x hyx
  rw [place_apply]
  split_ifs with h
  · refine hD _ _ fun hcomp => hyx (funext fun j => ?_)
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      exact congrFun hcomp i
    · exact h j hj
  · rfl

theorem isDiagonalGate_cz : IsDiagonalGate cz := by
  intro y x hyx
  rw [cz, gate2OfFin4_apply, czMatrix, Matrix.diagonal_apply_ne]
  exact fun h => hyx (bit2EquivFin4.injective h)

theorem isDiagonalGate_rzz (θ : ℝ) : IsDiagonalGate (rzz θ) := by
  intro y x hyx
  rw [rzz, gate2OfFin4_apply, rzzMatrix, Matrix.diagonal_apply_ne]
  exact fun h => hyx (bit2EquivFin4.injective h)

theorem isDiagonalGate_multiplexorRz {s : ℕ} (θ : (Fin s → Bool) → ℝ) :
    IsDiagonalGate (multiplexorRz θ) := by
  intro y x hyx
  rw [multiplexorRz, multiplexor_apply]
  split_ifs with hc
  · have ht : (bitSplitEquiv s 1 y).2 ≠ (bitSplitEquiv s 1 x).2 := by
      intro ht
      exact hyx ((bitSplitEquiv s 1).injective (Prod.ext hc ht))
    rw [gateRz, gate1OfFin2_apply, matRz, Matrix.diagonal_apply_ne]
    exact fun h => ht (bit1EquivFin2.injective h)
  · rfl

/-! ### Weyl chamber, canonical `exp(i k · σ)` gate, and local equivalence (`main.tex:258-334`) -/

/-- The Pauli tensor generators `X ⊗ X`, `Y ⊗ Y`, `Z ⊗ Z` on `Fin 4`. -/
def pauliXX : Matrix (Fin 4) (Fin 4) ℂ := kronFin2 matX matX

/-- The Pauli tensor generator `Y ⊗ Y` on `Fin 4`. -/
def pauliYY : Matrix (Fin 4) (Fin 4) ℂ := kronFin2 matY matY

/-- The Pauli tensor generator `Z ⊗ Z` on `Fin 4`. -/
def pauliZZ : Matrix (Fin 4) (Fin 4) ℂ := kronFin2 matZ matZ

/-- The canonical 2-qubit interaction matrix `exp(i (x X⊗X + y Y⊗Y + z Z⊗Z))` in `M₄(ℂ)`,
defined genuinely via Mathlib's `NormedSpace.exp` (`main.tex:263-265`). -/
noncomputable def canonicalMatrix (k : ℝ × ℝ × ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  NormedSpace.exp
    (I • ((k.1 : ℂ) • pauliXX + (k.2.1 : ℂ) • pauliYY + (k.2.2 : ℂ) • pauliZZ))

/-- **Weyl chamber `W`** (`main.tex:261, 269, 403`, Fig. 1):
`{(x, y, z) ∈ ℝ³ | π/4 ≥ x ≥ y ≥ |z| and (x = π/4 → z ≥ 0)}`. -/
def WeylChamber : Set (ℝ × ℝ × ℝ) :=
  {k | k.1 ≤ Real.pi / 4 ∧ k.2.1 ≤ k.1 ∧ |k.2.2| ≤ k.2.1 ∧ (k.1 = Real.pi / 4 → 0 ≤ k.2.2)}

/-- **2-SQiSW Weyl chamber region `W'`** (`main.tex:403-404`, Fig. 2):
`{(x, y, z) ∈ W | x ≥ y + |z|}`. -/
def WeylChamberTwoSQiSW : Set (ℝ × ℝ × ℝ) :=
  {k | k ∈ WeylChamber ∧ k.2.1 + |k.2.2| ≤ k.1}

/-- Two 2-qubit gates `U, V : Gate 2` are **locally equivalent** (up to single-qubit unitaries on
both sides; note a global phase `e^{iφ}` absorbs into `A₀ ∈ U(2)`). Equivalent to sharing the same
interaction coefficients in `W` (`main.tex:306-308`, proved in `KAK.lean`). -/
def LocallyEquiv (U V : Gate 2) : Prop :=
  ∃ A₀ A₁ B₀ B₁ : Gate 1, U = kroneckerGate A₀ A₁ * V * kroneckerGate B₀ B₁

theorem locallyEquiv_refl (U : Gate 2) : LocallyEquiv U U :=
  ⟨1, 1, 1, 1, by simp [kroneckerGate_one]⟩

theorem locallyEquiv_symm {U V : Gate 2} (h : LocallyEquiv U V) : LocallyEquiv V U := by
  rcases h with ⟨A₀, A₁, B₀, B₁, hU⟩
  refine ⟨star A₀, star A₁, star B₀, star B₁, ?_⟩
  rw [hU, ← star_kroneckerGate, ← star_kroneckerGate]
  have hA : star (kroneckerGate A₀ A₁) * kroneckerGate A₀ A₁ = 1 :=
    Subtype.ext (Unitary.coe_star_mul_self _)
  have hB : kroneckerGate B₀ B₁ * star (kroneckerGate B₀ B₁) = 1 :=
    Subtype.ext (Unitary.coe_mul_star_self _)
  calc
    V = 1 * V * 1 := by simp
    _ = (star (kroneckerGate A₀ A₁) * kroneckerGate A₀ A₁) * V *
          (kroneckerGate B₀ B₁ * star (kroneckerGate B₀ B₁)) := by rw [hA, hB]
    _ = star (kroneckerGate A₀ A₁) * (kroneckerGate A₀ A₁ * V * kroneckerGate B₀ B₁) *
          star (kroneckerGate B₀ B₁) := by simp only [mul_assoc]

theorem locallyEquiv_trans {U V W : Gate 2} (h₁ : LocallyEquiv U V) (h₂ : LocallyEquiv V W) :
    LocallyEquiv U W := by
  rcases h₁ with ⟨A₀, A₁, B₀, B₁, hU⟩
  rcases h₂ with ⟨C₀, C₁, D₀, D₁, hV⟩
  refine ⟨A₀ * C₀, A₁ * C₁, D₀ * B₀, D₁ * B₁, ?_⟩
  rw [hU, hV, ← kroneckerGate_mul, ← kroneckerGate_mul]
  simp [mul_assoc]

/-- If `U` and `V` are locally equivalent and `V` is synthesizable by `k` `SQiSW` gates, then so is
`U`. -/
theorem synthesizableBySQiSW_of_locallyEquiv {k : ℕ} {U V : Gate 2}
    (hUV : LocallyEquiv U V) (hV : SynthesizableBySQiSW 2 k V) :
    SynthesizableBySQiSW 2 k U := by
  rcases hUV with ⟨A₀, A₁, B₀, B₁, rfl⟩
  have hA : SynthesizableBySQiSW 2 0 (kroneckerGate A₀ A₁) := by
    rw [kroneckerGate_eq_place_mul_place]
    exact synthesizableBySQiSW_mul (synthesizableBySQiSW_place_single 0 A₀)
      (synthesizableBySQiSW_place_single 1 A₁)
  have hB : SynthesizableBySQiSW 2 0 (kroneckerGate B₀ B₁) := by
    rw [kroneckerGate_eq_place_mul_place]
    exact synthesizableBySQiSW_mul (synthesizableBySQiSW_place_single 0 B₀)
      (synthesizableBySQiSW_place_single 1 B₁)
  simpa using synthesizableBySQiSW_mul (synthesizableBySQiSW_mul hA hV) hB

/-- Equivalence relation `≈` on `ℝ³` generated by the three Weyl-chamber transformations of
Property 1 (`main.tex:311-331`): shifting a coordinate by `±π/2`, negating two coordinates, and
swapping two coordinates. -/
inductive WeylEquivStep : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop
  | shiftX (x y z : ℝ) : WeylEquivStep (x, y, z) (x + Real.pi / 2, y, z)
  | shiftY (x y z : ℝ) : WeylEquivStep (x, y, z) (x, y + Real.pi / 2, z)
  | shiftZ (x y z : ℝ) : WeylEquivStep (x, y, z) (x, y, z + Real.pi / 2)
  | negXY (x y z : ℝ) : WeylEquivStep (x, y, z) (-x, -y, z)
  | negXZ (x y z : ℝ) : WeylEquivStep (x, y, z) (-x, y, -z)
  | negYZ (x y z : ℝ) : WeylEquivStep (x, y, z) (x, -y, -z)
  | swapXY (x y z : ℝ) : WeylEquivStep (x, y, z) (y, x, z)
  | swapXZ (x y z : ℝ) : WeylEquivStep (x, y, z) (z, y, x)
  | swapYZ (x y z : ℝ) : WeylEquivStep (x, y, z) (x, z, y)

/-- The Weyl equivalence relation `≈` on `ℝ³` (`main.tex:328-331`). -/
def WeylEquiv : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
  Relation.EqvGen WeylEquivStep

/-! ### Property 2: Mathematical Properties of `SQiSW` (`main.tex:351-358`) -/

/-- **Property 2, Item 1a (`main.tex:354`)**: `SQiSW` commutes with `Z ⊗ Z`. -/
theorem property_2_commute_zz :
    sqisw * kroneckerGate gateZ gateZ = kroneckerGate gateZ gateZ * sqisw := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  ext i j
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    gate2EquivUnitaryFin4_kroneckerGate, sqisw, gate2EquivUnitaryFin4_gate2OfFin4,
    gateZ, gate1EquivUnitaryFin2_gate1OfFin2]
  fin_cases i <;> fin_cases j <;>
    simp [sqiswMatrix, kronFin2_apply, matZ, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Property 2, Item 1b (`main.tex:354`)**: `SQiSW` commutes with `R_z(θ) ⊗ R_z(θ)` for all
`θ`. -/
theorem property_2_commute_rz_kron (θ : ℝ) :
    sqisw * kroneckerGate (gateRz θ) (gateRz θ) =
      kroneckerGate (gateRz θ) (gateRz θ) * sqisw := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  ext i j
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    gate2EquivUnitaryFin4_kroneckerGate, sqisw, gate2EquivUnitaryFin4_gate2OfFin4,
    gateRz, gate1EquivUnitaryFin2_gate1OfFin2]
  fin_cases i <;> fin_cases j <;>
    simp [sqiswMatrix, kronFin2_apply, matRz, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **Property 2, Item 2 (`main.tex:355`)**: `SQiSW` is qubit symmetrical:
`SQiSW = SWAP · SQiSW · SWAP`. -/
theorem property_2_qubit_symmetric : sqisw = swap * sqisw * swap := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  ext i j
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    sqisw, swap, gate2EquivUnitaryFin4_gate2OfFin4, gate2EquivUnitaryFin4_gate2OfFin4]
  fin_cases i <;> fin_cases j <;>
    simp [sqiswMatrix, swapMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit identity `(Z ⊗ I) · SQiSW · (Z ⊗ I) = SQiSW†`. -/
theorem star_sqisw_eq_conj_gateZ :
    star sqisw = kroneckerGate gateZ 1 * sqisw * kroneckerGate gateZ 1 := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  ext i j
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    gate2EquivUnitaryFin4_kroneckerGate, sqisw, gate2EquivUnitaryFin4_gate2OfFin4,
    gateZ, gate1EquivUnitaryFin2_gate1OfFin2, map_one]
  have hst : (gate2EquivUnitaryFin4 (star (gate2OfFin4 sqiswMatrix sqiswMatrix_mem_unitaryGroup)) :
      Matrix (Fin 4) (Fin 4) ℂ) i j = star (sqiswMatrix j i) := by
    change star ((gate2OfFin4 sqiswMatrix sqiswMatrix_mem_unitaryGroup : Matrix _ _ ℂ)
      (bit2EquivFin4.symm j) (bit2EquivFin4.symm i)) = star (sqiswMatrix j i)
    rw [gate2OfFin4_apply, bit2EquivFin4.apply_symm_apply, bit2EquivFin4.apply_symm_apply]
  rw [hst]
  fin_cases i <;> fin_cases j <;>
    simp [sqiswMatrix, kronFin2_apply, matZ, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Property 2, Item 3 (`main.tex:356`)**: `SQiSW†` is locally equivalent to `SQiSW`. -/
theorem property_2_conjTranspose_locallyEquiv : LocallyEquiv (star sqisw) sqisw :=
  ⟨gateZ, 1, gateZ, 1, star_sqisw_eq_conj_gateZ⟩

/-- Placing `SQiSW` on `(q₁, q₀)` gives the exact same matrix as placing it on `(q₀, q₁)`. -/
theorem place_sqisw_comm {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    place (wire2 q₁ q₀ h.symm) sqisw = place (wire2 q₀ q₁ h) sqisw := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply]
  have hiff : (∀ j, (¬∃ i, wire2 q₁ q₀ h.symm i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, wire2 q₀ q₁ h i = j) → y j = x j) := by
    constructor <;> intro hall j hj <;> apply hall j
    · rintro ⟨i, hi⟩; fin_cases i
      · exact hj ⟨1, hi⟩
      · exact hj ⟨0, hi⟩
    · rintro ⟨i, hi⟩; fin_cases i
      · exact hj ⟨1, hi⟩
      · exact hj ⟨0, hi⟩
  rw [if_congr hiff rfl rfl]
  split_ifs
  · rw [sqisw, gate2OfFin4_apply, gate2OfFin4_apply]
    cases hy0 : y q₀ <;> cases hy1 : y q₁ <;> cases hx0 : x q₀ <;> cases hx1 : x q₁ <;>
      simp [bit2EquivFin4, sqiswMatrix, hy0, hy1, hx0, hx1]
  · rfl

/-! ### Semantic entry, coercion, and predicate interface lemmas -/

theorem matX_apply (i j : Fin 2) : matX i j = if i = j then 0 else 1 := by rfl

theorem matY_apply (i j : Fin 2) :
    matY i j = if i = 0 ∧ j = 1 then -I else if i = 1 ∧ j = 0 then I else 0 := by rfl

theorem matZ_apply (i j : Fin 2) :
    matZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  simp [matZ, Matrix.diagonal_apply]

theorem matRx_apply (θ : ℝ) (i j : Fin 2) :
    matRx θ i j = if i = j then (Real.cos (θ / 2) : ℂ) else -I * (Real.sin (θ / 2) : ℂ) := by rfl

theorem matRy_apply (θ : ℝ) (i j : Fin 2) :
    matRy θ i j = if i = j then (Real.cos (θ / 2) : ℂ)
      else if i = 0 then -(Real.sin (θ / 2) : ℂ) else (Real.sin (θ / 2) : ℂ) := by rfl

theorem matRz_apply (θ : ℝ) (i j : Fin 2) :
    matRz θ i j = if i = j then
      (if i = 0 then Complex.exp (-(I * ((θ / 2 : ℝ) : ℂ)))
        else Complex.exp (I * ((θ / 2 : ℝ) : ℂ)))
      else 0 := by
  simp [matRz, Matrix.diagonal_apply]

theorem matPz_apply (θ : ℝ) (i j : Fin 2) :
    matPz θ i j = if i = j then (if i = 0 then 1 else Complex.exp (I * (θ : ℂ))) else 0 := by
  simp [matPz, Matrix.diagonal_apply]

theorem matPhase_apply (φ : ℝ) (i j : Fin 2) :
    matPhase φ i j = if i = j then Complex.exp (I * (φ : ℂ)) else 0 := by
  simp [matPhase, Matrix.one_apply]

theorem gate1EquivUnitaryFin2_gateX :
    (gate1EquivUnitaryFin2 gateX : Matrix (Fin 2) (Fin 2) ℂ) = matX := by
  simp [gateX, gate1EquivUnitaryFin2_gate1OfFin2]

theorem gate1EquivUnitaryFin2_gateY :
    (gate1EquivUnitaryFin2 gateY : Matrix (Fin 2) (Fin 2) ℂ) = matY := by
  simp [gateY, gate1EquivUnitaryFin2_gate1OfFin2]

theorem gate1EquivUnitaryFin2_gateZ :
    (gate1EquivUnitaryFin2 gateZ : Matrix (Fin 2) (Fin 2) ℂ) = matZ := by
  simp [gateZ, gate1EquivUnitaryFin2_gate1OfFin2]

theorem gate1EquivUnitaryFin2_gateRx (θ : ℝ) :
    (gate1EquivUnitaryFin2 (gateRx θ) : Matrix (Fin 2) (Fin 2) ℂ) = matRx θ := by
  simp [gateRx, gate1EquivUnitaryFin2_gate1OfFin2]

theorem gate1EquivUnitaryFin2_gateRy (θ : ℝ) :
    (gate1EquivUnitaryFin2 (gateRy θ) : Matrix (Fin 2) (Fin 2) ℂ) = matRy θ := by
  simp [gateRy, gate1EquivUnitaryFin2_gate1OfFin2]

theorem gate1EquivUnitaryFin2_gateRz (θ : ℝ) :
    (gate1EquivUnitaryFin2 (gateRz θ) : Matrix (Fin 2) (Fin 2) ℂ) = matRz θ := by
  simp [gateRz, gate1EquivUnitaryFin2_gate1OfFin2]

theorem gate1EquivUnitaryFin2_gatePz (θ : ℝ) :
    (gate1EquivUnitaryFin2 (gatePz θ) : Matrix (Fin 2) (Fin 2) ℂ) = matPz θ := by
  simp [gatePz, gate1EquivUnitaryFin2_gate1OfFin2]

theorem gate1EquivUnitaryFin2_gatePhase (φ : ℝ) :
    (gate1EquivUnitaryFin2 (gatePhase φ) : Matrix (Fin 2) (Fin 2) ℂ) = matPhase φ := by
  simp [gatePhase, gate1EquivUnitaryFin2_gate1OfFin2]

theorem sqiswMatrix_apply (i j : Fin 4) :
    sqiswMatrix i j =
      if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1
      else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then ((Real.sqrt 2 : ℂ)⁻¹)
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then I * ((Real.sqrt 2 : ℂ)⁻¹)
      else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sqiswMatrix]

theorem swapMatrix_apply (i j : Fin 4) :
    swapMatrix i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1
      else 0 := by rfl

theorem czMatrix_apply (i j : Fin 4) :
    czMatrix i j = if i = j then (if i = 3 then -1 else 1) else 0 := by
  simp [czMatrix, Matrix.diagonal_apply]

theorem rzzMatrix_apply (θ : ℝ) (i j : Fin 4) :
    rzzMatrix θ i j = if i = j then
      (if i = 0 ∨ i = 3 then Complex.exp (-(I * ((θ / 2 : ℝ) : ℂ)))
        else Complex.exp (I * ((θ / 2 : ℝ) : ℂ)))
      else 0 := by
  simp [rzzMatrix, Matrix.diagonal_apply]

theorem gate2EquivUnitaryFin4_sqisw :
    (gate2EquivUnitaryFin4 sqisw : Matrix (Fin 4) (Fin 4) ℂ) = sqiswMatrix := by
  simp [sqisw, gate2EquivUnitaryFin4_gate2OfFin4]

theorem gate2EquivUnitaryFin4_swap :
    (gate2EquivUnitaryFin4 swap : Matrix (Fin 4) (Fin 4) ℂ) = swapMatrix := by
  simp [swap, gate2EquivUnitaryFin4_gate2OfFin4]

theorem gate2EquivUnitaryFin4_cz :
    (gate2EquivUnitaryFin4 cz : Matrix (Fin 4) (Fin 4) ℂ) = czMatrix := by
  simp [cz, gate2EquivUnitaryFin4_gate2OfFin4]

theorem gate2EquivUnitaryFin4_rzz (θ : ℝ) :
    (gate2EquivUnitaryFin4 (rzz θ) : Matrix (Fin 4) (Fin 4) ℂ) = rzzMatrix θ := by
  simp [rzz, gate2EquivUnitaryFin4_gate2OfFin4]

theorem pauliXX_eq : pauliXX = kronFin2 matX matX := by rfl

theorem pauliYY_eq : pauliYY = kronFin2 matY matY := by rfl

theorem pauliZZ_eq : pauliZZ = kronFin2 matZ matZ := by rfl

theorem canonicalMatrix_eq (k : ℝ × ℝ × ℝ) :
    canonicalMatrix k = NormedSpace.exp
      (I • ((k.1 : ℂ) • pauliXX + (k.2.1 : ℂ) • pauliYY + (k.2.2 : ℂ) • pauliZZ)) := by rfl

theorem mem_weylChamber_iff (k : ℝ × ℝ × ℝ) :
    k ∈ WeylChamber ↔
      k.1 ≤ Real.pi / 4 ∧ k.2.1 ≤ k.1 ∧ |k.2.2| ≤ k.2.1 ∧ (k.1 = Real.pi / 4 → 0 ≤ k.2.2) := by
  rfl

theorem mem_weylChamberTwoSQiSW_iff (k : ℝ × ℝ × ℝ) :
    k ∈ WeylChamberTwoSQiSW ↔ k ∈ WeylChamber ∧ k.2.1 + |k.2.2| ≤ k.1 := by rfl

theorem locallyEquiv_iff (U V : Gate 2) :
    LocallyEquiv U V ↔
      ∃ A₀ A₁ B₀ B₁ : Gate 1, U = kroneckerGate A₀ A₁ * V * kroneckerGate B₀ B₁ := by rfl

theorem weylEquiv_iff (k₁ k₂ : ℝ × ℝ × ℝ) :
    WeylEquiv k₁ k₂ ↔ Relation.EqvGen WeylEquivStep k₁ k₂ := by rfl

theorem isDiagonalGate_iff {n : ℕ} (D : Gate n) :
    IsDiagonalGate D ↔ ∀ y x : Fin n → Bool, y ≠ x → (D : Matrix _ _ ℂ) y x = 0 := by rfl

theorem multiplexorRy_eq {s : ℕ} (θ : (Fin s → Bool) → ℝ) :
    multiplexorRy θ = multiplexor fun c => gateRy (θ c) := by rfl

theorem multiplexorRz_eq {s : ℕ} (θ : (Fin s → Bool) → ℝ) :
    multiplexorRz θ = multiplexor fun c => gateRz (θ c) := by rfl

theorem isSingleOrSQiSW_iff {n : ℕ} (C : Circuit n) :
    IsSingleOrSQiSW C ↔ ∀ g ∈ C, g.arity = 1 ∨ (∃ h : g.arity = 2, h ▸ g.gate = sqisw) := by rfl

theorem synthesizableBySQiSW_iff (n k : ℕ) (U : Gate n) :
    SynthesizableBySQiSW n k U ↔
      ∃ C : Circuit n, IsSingleOrSQiSW C ∧ sqiswCount C ≤ k ∧ Circuit.matrix C = U := by rfl

theorem synthesizableByExactSQiSW_iff (n k : ℕ) (U : Gate n) :
    SynthesizableByExactSQiSW n k U ↔
      ∃ C : Circuit n, IsSingleOrSQiSW C ∧ sqiswCount C = k ∧ Circuit.matrix C = U := by rfl

theorem isSingleOrCNOT_iff {n : ℕ} (C : Circuit n) :
    IsSingleOrCNOT C ↔
      ∀ g ∈ C, g.arity = 1 ∨ (∃ h : g.arity = 2, h ▸ g.gate = Gate.cnot) := by rfl

theorem isSingleOrCZ_iff {n : ℕ} (C : Circuit n) :
    IsSingleOrCZ C ↔
      ∀ g ∈ C, g.arity = 1 ∨ (∃ h : g.arity = 2, h ▸ g.gate = cz) := by rfl

@[simp]
theorem cnotCount_nil {n : ℕ} : cnotCount ([] : Circuit n) = 0 := by rfl

@[simp]
theorem cnotCount_cons {n : ℕ} (g : PlacedGate n) (C : Circuit n) :
    cnotCount (g :: C) = (if g.arity = 2 then 1 else 0) + cnotCount C := by
  simp [cnotCount, List.countP_cons, Nat.add_comm]

@[simp]
theorem cnotCount_append {n : ℕ} (C D : Circuit n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by
  simp [cnotCount, List.countP_append]

@[simp]
theorem czCount_nil {n : ℕ} : czCount ([] : Circuit n) = 0 := by rfl

@[simp]
theorem czCount_cons {n : ℕ} (g : PlacedGate n) (C : Circuit n) :
    czCount (g :: C) = (if g.arity = 2 then 1 else 0) + czCount C := by
  simp [czCount, List.countP_cons, Nat.add_comm]

@[simp]
theorem czCount_append {n : ℕ} (C D : Circuit n) :
    czCount (C ++ D) = czCount C + czCount D := by
  simp [czCount, List.countP_append]

theorem bit1EquivFin2_apply (x : Fin 1 → Bool) :
    bit1EquivFin2 x = if x 0 then 1 else 0 := by rfl

theorem bit1EquivFin2_symm_apply (i : Fin 2) (k : Fin 1) :
    bit1EquivFin2.symm i k = (i == 1) := by rfl

theorem bit2EquivFin4_apply (x : Fin 2 → Bool) :
    bit2EquivFin4 x = ⟨(if x 0 then 2 else 0) + (if x 1 then 1 else 0), by
      cases x 0 <;> cases x 1 <;> decide⟩ := by rfl

theorem bit2EquivFin4_symm_apply (i : Fin 4) (k : Fin 2) :
    bit2EquivFin4.symm i k = (if k = 0 then decide (i.val ≥ 2) else i.val % 2 == 1) := by rfl

theorem bit3EquivFin8_apply (x : Fin 3 → Bool) :
    bit3EquivFin8 x = ⟨(if x 0 then 4 else 0) + (if x 1 then 2 else 0) + (if x 2 then 1 else 0),
      by cases x 0 <;> cases x 1 <;> cases x 2 <;> decide⟩ := by rfl

theorem bit3EquivFin8_symm_apply (i : Fin 8) (k : Fin 3) :
    bit3EquivFin8.symm i k =
      (if k = 0 then decide (i.val ≥ 4)
        else if k = 1 then (i.val / 2) % 2 == 1 else i.val % 2 == 1) := by
  rfl

theorem bitSplitEquiv_apply {s d : ℕ} (x : Fin (s + d) → Bool) :
    bitSplitEquiv s d x = (fun i => x (Fin.castAdd d i), fun j => x (Fin.natAdd s j)) := by rfl

theorem bitSplitEquiv_symm_apply {s d : ℕ} (p : (Fin s → Bool) × (Fin d → Bool)) :
    (bitSplitEquiv s d).symm p = Fin.addCases p.1 p.2 := by rfl

theorem bitHeadEquiv_apply {m : ℕ} (x : Fin (m + 1) → Bool) :
    bitHeadEquiv m x = (x 0, fun i => x i.succ) := by rfl

theorem bitHeadEquiv_symm_apply {m : ℕ} (p : Bool × (Fin m → Bool)) :
    (bitHeadEquiv m).symm p = Fin.cons p.1 p.2 := by rfl

attribute [nolint defsWithUnderscore] bit1EquivFin2 bit2EquivFin4 bit3EquivFin8 bitSplitEquiv
  bitHeadEquiv bit2SplitEquiv fin4EquivFin2Prod gate1EquivUnitaryFin2 gate2EquivUnitaryFin4
  gate1OfFin2 gate2OfFin4 wire1 wire2 kroneckerGate kronFin2 matX matY matZ matRx matRy matRz
  matPz matPhase gateX gateY gateZ gateRx gateRy gateRz gatePz gatePhase sqiswMatrix iswapMatrix
  swapMatrix czMatrix rzzMatrix sqisw iswap swap cz rzz cnotFin4 hadamardFin2 IsSingleOrSQiSW
  sqiswCount IsSingleOrCNOT cnotCount IsSingleOrCZ czCount SynthesizableBySQiSW
  SynthesizableByExactSQiSW multiplexor multiplexorRy multiplexorRz IsDiagonalGate pauliXX pauliYY
  pauliZZ canonicalMatrix WeylChamber WeylChamberTwoSQiSW LocallyEquiv WeylEquiv

end Papers.arxiv_2412_14828
