module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Faster and shorter synthesis of Hamiltonian simulation circuits", arXiv:2404.03280,
   https://arxiv.org/abs/2404.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2404_03280.PauliNetwork

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clifford Chunks, Commutation Rules, and Completeness

This module formalizes the single-CNOT Clifford chunk family of Section 3 (`main.tex:233-366`)
of Timothée Goubault de Brugière and Simon Martiel, *Faster and shorter synthesis of Hamiltonian
simulation circuits* (`arXiv:2404.03280`):

* The elementary `{CNOT, H, √X}` gate predicate and `cnotCount`.
* The 6 single-qubit Clifford operations modulo Paulis (`I, H, S, HS, SH, √X`), their bijection
  with permutations of `{X, Y, Z}`, and the identities `H S H ∝ √X` and `S H S ∝ X √X`.
* Co-reducibility conditions with `Z ⊗ Z` (Equations 1–2, `main.tex:238, 242`).
* All 6 CNOT/single-qubit commutation rules of Figure 1(a–f) (`main.tex:263-366`) and CNOT reversal
  `CNOT_{j,i} = (H ⊗ H) CNOT_{i,j} (H ⊗ H)`.
* The 9-element chunk family `𝒟 = {CNOT · (U₁ ⊗ U₂) | U₁ ∈ {I, H, √X}, U₂ ∈ {I, H, S}}`
  (`main.tex:260`), its `{CNOT, H, √X}`-only expansion replacing `S` with `[H, √X, H]`, and its
  completeness over all single-CNOT 2-qubit Clifford circuits of both CNOT orientations.

## Main definitions

* `Papers.arxiv_2404_03280.IsElementaryGate`, `IsElementaryCircuit`, `cnotCount`.
* `Papers.arxiv_2404_03280.SingleQubitClifford`: the 6 single-qubit Cliffords modulo Paulis.
* `Papers.arxiv_2404_03280.ControlGate`, `TargetGate`, `Chunk`: the 9-chunk family `𝒟`.

## Main results

* `Papers.arxiv_2404_03280.singleQubitClifford_bijective_on_XYZ`: bijection with `Perm (Fin 3)`.
* `Papers.arxiv_2404_03280.cnot_coreducible_with_ZZ_iff`: Equation (1) (`main.tex:238`).
* `Papers.arxiv_2404_03280.cnot_gateS_coreducible_with_ZZ_iff`: Equation (2) (`main.tex:242`).
* `Papers.arxiv_2404_03280.fig1a_conj`–`fig1f_conj` and matrix counterparts: Figure 1(a–f).
* `Papers.arxiv_2404_03280.card_chunk_eq_nine`: `|𝒟| = 9` (source note for `main.tex:260-261`).
* `Papers.arxiv_2404_03280.chunk_completeness_both_orientations`: every single-CNOT 2-qubit
  Clifford circuit equals some `d ∈ 𝒟` followed by 1-qubit Cliffords.
-/

public section

namespace Papers.arxiv_2404_03280

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Elementary gate set `{CNOT, H, √X}` and CNOT counting -/

/-- A placed gate belongs to the elementary gate set `{CNOT, H, √X}` (`main.tex:189, 411, 454`). -/
def IsElementaryGate {n : ℕ} (g : PlacedGate n) : Prop :=
  (∃ (i j : Fin n) (hij : i ≠ j), g = PlacedGate.mk 2 Gate.cnot (pairEmb i j hij)) ∨
    (∃ q : Fin n, g = PlacedGate.mk 1 Gate.hadamard (singleEmb q)) ∨
    (∃ q : Fin n, g = PlacedGate.mk 1 gateSqrtX (singleEmb q))

/-- A circuit uses only gates from `{CNOT, H, √X}`. -/
def IsElementaryCircuit {n : ℕ} (C : Circuit n) : Prop :=
  ∀ g ∈ C, IsElementaryGate g

theorem isElementaryCircuit_nil (n : ℕ) : IsElementaryCircuit ([] : Circuit n) := by
  intro g hg; simp at hg

theorem isElementaryCircuit_append {n : ℕ} {C₁ C₂ : Circuit n}
    (h₁ : IsElementaryCircuit C₁) (h₂ : IsElementaryCircuit C₂) :
    IsElementaryCircuit (C₁ ++ C₂) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h₁ g hg
  · exact h₂ g hg

theorem IsElementaryGate.isClifford {n : ℕ} {g : PlacedGate n} (hg : IsElementaryGate g) :
    IsClifford g.matrix := by
  rcases hg with ⟨i, j, hij, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact isClifford_cnot i j hij
  · exact isClifford_hadamard q
  · exact isClifford_sqrtX q

theorem IsElementaryCircuit.isCliffordCircuit {n : ℕ} {C : Circuit n}
    (hC : IsElementaryCircuit C) : IsCliffordCircuit C :=
  isCliffordCircuit_iff.mpr fun g hg => (hC g hg).isClifford

/-- Number of 2-qubit (CNOT) gates in a circuit. -/
@[expose] def cnotCount {n : ℕ} (C : Circuit n) : ℕ :=
  C.countP (fun g => g.arity == 2)

@[simp]
theorem cnotCount_nil (n : ℕ) : cnotCount ([] : Circuit n) = 0 := by rfl

@[simp]
theorem cnotCount_cons {n : ℕ} (g : PlacedGate n) (C : Circuit n) :
    cnotCount (g :: C) = (if g.arity = 2 then 1 else 0) + cnotCount C := by
  simp only [cnotCount, List.countP_cons, beq_iff_eq]
  split_ifs <;> omega

@[simp]
theorem cnotCount_append {n : ℕ} (C₁ C₂ : Circuit n) :
    cnotCount (C₁ ++ C₂) = cnotCount C₁ + cnotCount C₂ := by
  simp only [cnotCount, List.countP_append]

/-! ### The 6 single-qubit Cliffords modulo Paulis -/

/-- The 6 single-qubit Clifford operations modulo the Pauli group (`main.tex:259`):
`id`, `H`, `S`, `HS` (matrix `H · S`, i.e., `S` then `H`), `SH` (matrix `S · H`, i.e., `H` then
`S`), and `√X`. -/
inductive SingleQubitClifford where
  | id
  | H
  | S
  | HS
  | SH
  | sqrtX
  deriving DecidableEq, Repr

/-- Enumeration of `SingleQubitClifford` into `Fin 6`. -/
@[expose] def SingleQubitClifford.toFin : SingleQubitClifford → Fin 6
  | .id => 0
  | .H => 1
  | .S => 2
  | .HS => 3
  | .SH => 4
  | .sqrtX => 5

/-- Inverse enumeration from `Fin 6` into `SingleQubitClifford`. -/
@[expose] def SingleQubitClifford.ofFin : Fin 6 → SingleQubitClifford
  | ⟨0, _⟩ => .id
  | ⟨1, _⟩ => .H
  | ⟨2, _⟩ => .S
  | ⟨3, _⟩ => .HS
  | ⟨4, _⟩ => .SH
  | ⟨5, _⟩ => .sqrtX

/-- Equivalence establishing `|SingleQubitClifford| = 6`. -/
def SingleQubitClifford.equivFin6 : SingleQubitClifford ≃ Fin 6 where
  toFun := toFin
  invFun := ofFin
  left_inv u := by cases u <;> rfl
  right_inv k := by fin_cases k <;> rfl

instance : Fintype SingleQubitClifford :=
  Fintype.ofEquiv (Fin 6) SingleQubitClifford.equivFin6.symm

theorem card_singleQubitClifford : Fintype.card SingleQubitClifford = 6 := by
  rw [Fintype.card_congr SingleQubitClifford.equivFin6, Fintype.card_fin]

/-- Symplectic action of a single-qubit Clifford on qubit `q` of `PauliVec n`. -/
@[expose] def SingleQubitClifford.applyVec {n : ℕ} (q : Fin n) :
    SingleQubitClifford → PauliVec n → PauliVec n
  | .id, v => v
  | .H, v => conjH q v
  | .S, v => conjS q v
  | .HS, v => conjH q (conjS q v)
  | .SH, v => conjS q (conjH q v)
  | .sqrtX, v => conjSqrtX q v

/-- Realization of a single-qubit Clifford as a `Circuit n` on qubit `q`. -/
noncomputable def SingleQubitClifford.toCircuit {n : ℕ} (q : Fin n) :
    SingleQubitClifford → Circuit n
  | .id => []
  | .H => [PlacedGate.mk 1 Gate.hadamard (singleEmb q)]
  | .S => [PlacedGate.mk 1 gateS (singleEmb q)]
  | .HS => [PlacedGate.mk 1 gateS (singleEmb q), PlacedGate.mk 1 Gate.hadamard (singleEmb q)]
  | .SH => [PlacedGate.mk 1 Gate.hadamard (singleEmb q), PlacedGate.mk 1 gateS (singleEmb q)]
  | .sqrtX => [PlacedGate.mk 1 gateSqrtX (singleEmb q)]

theorem SingleQubitClifford.applyVec_isNonId {n : ℕ} (q : Fin n) (u : SingleQubitClifford)
    (v : PauliVec n) (k : Fin n) :
    (u.applyVec q v).isNonId k = v.isNonId k := by
  have hH (w : PauliVec n) : (conjH q w).isNonId k = w.isNonId k := by
    by_cases hkq : k = q
    · subst hkq
      exact Bool.eq_iff_iff.mpr (by simp [or_comm])
    · exact PauliVec.isNonId_congr (by simp [hkq]) (by simp [hkq])
  have hS (w : PauliVec n) : (conjS q w).isNonId k = w.isNonId k := by
    by_cases hkq : k = q
    · subst hkq
      exact Bool.eq_iff_iff.mpr (by
        simp only [PauliVec.isNonId_eq_true_iff, conjS_z, conjS_x, ↓reduceIte]
        cases w.z k <;> cases w.x k <;> simp)
    · exact PauliVec.isNonId_congr (by simp [hkq]) (by simp)
  have hX (w : PauliVec n) : (conjSqrtX q w).isNonId k = w.isNonId k := by
    by_cases hkq : k = q
    · subst hkq
      exact Bool.eq_iff_iff.mpr (by
        simp only [PauliVec.isNonId_eq_true_iff, conjSqrtX_z, conjSqrtX_x, ↓reduceIte]
        cases w.z k <;> cases w.x k <;> simp)
    · exact PauliVec.isNonId_congr (by simp) (by simp [hkq])
  cases u with
  | id => rfl
  | H => exact hH v
  | S => exact hS v
  | HS => rw [SingleQubitClifford.applyVec, hH, hS]
  | SH => rw [SingleQubitClifford.applyVec, hS, hH]
  | sqrtX => exact hX v

theorem SingleQubitClifford.applyVec_supportSize {n : ℕ} (q : Fin n) (u : SingleQubitClifford)
    (v : PauliVec n) : (u.applyVec q v).supportSize = v.supportSize :=
  PauliVec.supportSize_eq_of_isNonId_eq (u.applyVec_isNonId q v)

theorem SingleQubitClifford.applyVec_ne {n : ℕ} {q k : Fin n} (hkq : k ≠ q)
    (u : SingleQubitClifford) (v : PauliVec n) :
    (u.applyVec q v).z k = v.z k ∧ (u.applyVec q v).x k = v.x k := by
  cases u <;> simp [SingleQubitClifford.applyVec, hkq]

/-- Matrix soundness of `SingleQubitClifford.toCircuit`. -/
theorem SingleQubitClifford.conj_pauliPlusMatrix {n : ℕ} (q : Fin n) (u : SingleQubitClifford)
    (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Circuit.matrix (u.toCircuit q)).1 * pauliPlusMatrix v *
          (Circuit.matrix (u.toCircuit q)).1ᴴ =
        s • pauliPlusMatrix (u.applyVec q v) := by
  cases u with
  | id =>
    exact ⟨1, Or.inl rfl, by simp [SingleQubitClifford.toCircuit, SingleQubitClifford.applyVec]⟩
  | H =>
    simpa [SingleQubitClifford.toCircuit, SingleQubitClifford.applyVec, PlacedGate.matrix] using
      hadamard_conj_pauliPlusMatrix q v
  | S =>
    simpa [SingleQubitClifford.toCircuit, SingleQubitClifford.applyVec, PlacedGate.matrix] using
      gateS_conj_pauliPlusMatrix q v
  | sqrtX =>
    simpa [SingleQubitClifford.toCircuit, SingleQubitClifford.applyVec, PlacedGate.matrix] using
      sqrtX_conj_pauliPlusMatrix q v
  | HS =>
    obtain ⟨s₁, hs₁, h₁⟩ := gateS_conj_pauliPlusMatrix q v
    obtain ⟨s₂, hs₂, h₂⟩ := hadamard_conj_pauliPlusMatrix q (conjS q v)
    refine ⟨s₁ * s₂, by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp, ?_⟩
    simp only [SingleQubitClifford.toCircuit, SingleQubitClifford.applyVec, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, Submonoid.coe_mul, PlacedGate.matrix, conjTranspose_mul]
    calc (place (singleEmb q) Gate.hadamard).1 * (place (singleEmb q) gateS).1 *
          pauliPlusMatrix v *
          ((place (singleEmb q) gateS).1ᴴ * (place (singleEmb q) Gate.hadamard).1ᴴ)
        = (place (singleEmb q) Gate.hadamard).1 *
            ((place (singleEmb q) gateS).1 * pauliPlusMatrix v *
              (place (singleEmb q) gateS).1ᴴ) *
            (place (singleEmb q) Gate.hadamard).1ᴴ := by simp only [mul_assoc]
      _ = (place (singleEmb q) Gate.hadamard).1 * (s₁ • pauliPlusMatrix (conjS q v)) *
            (place (singleEmb q) Gate.hadamard).1ᴴ := by rw [h₁]
      _ = (s₁ * s₂) • pauliPlusMatrix (conjH q (conjS q v)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]
  | SH =>
    obtain ⟨s₁, hs₁, h₁⟩ := hadamard_conj_pauliPlusMatrix q v
    obtain ⟨s₂, hs₂, h₂⟩ := gateS_conj_pauliPlusMatrix q (conjH q v)
    refine ⟨s₁ * s₂, by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp, ?_⟩
    simp only [SingleQubitClifford.toCircuit, SingleQubitClifford.applyVec, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, Submonoid.coe_mul, PlacedGate.matrix, conjTranspose_mul]
    calc (place (singleEmb q) gateS).1 * (place (singleEmb q) Gate.hadamard).1 *
          pauliPlusMatrix v *
          ((place (singleEmb q) Gate.hadamard).1ᴴ * (place (singleEmb q) gateS).1ᴴ)
        = (place (singleEmb q) gateS).1 *
            ((place (singleEmb q) Gate.hadamard).1 * pauliPlusMatrix v *
              (place (singleEmb q) Gate.hadamard).1ᴴ) *
            (place (singleEmb q) gateS).1ᴴ := by simp only [mul_assoc]
      _ = (place (singleEmb q) gateS).1 * (s₁ • pauliPlusMatrix (conjH q v)) *
            (place (singleEmb q) gateS).1ᴴ := by rw [h₁]
      _ = (s₁ * s₂) • pauliPlusMatrix (conjS q (conjH q v)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]

/-- Action of a single-qubit Clifford on a single qubit encoded as `(z, x) : Bool × Bool`. -/
@[expose] def SingleQubitClifford.applyBit : SingleQubitClifford → Bool × Bool → Bool × Bool
  | .id, (z, x) => (z, x)
  | .H, (z, x) => (x, z)
  | .S, (z, x) => (z ^^ x, x)
  | .HS, (z, x) => (x, z ^^ x)
  | .SH, (z, x) => (x ^^ z, z)
  | .sqrtX, (z, x) => (z, x ^^ z)

/-- The 6 single-qubit Cliffords induce a bijection onto all 6 permutations of the 3 non-identity
1-qubit Paulis `{X = (0,1), Y = (1,1), Z = (1,0)}` (`main.tex:259`). -/
theorem singleQubitClifford_bijective_on_XYZ :
    let nonId : Fin 3 → Bool × Bool := ![(false, true), (true, true), (true, false)]
    (∀ u₁ u₂ : SingleQubitClifford,
      (∀ k : Fin 3, u₁.applyBit (nonId k) = u₂.applyBit (nonId k)) → u₁ = u₂) ∧
    (∀ σ : Equiv.Perm (Fin 3), ∃ u : SingleQubitClifford,
      ∀ k : Fin 3, u.applyBit (nonId k) = nonId (σ k)) := by
  constructor
  · intro u₁ u₂ h
    cases u₁ <;> cases u₂ <;> first | rfl | (
      exfalso
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp [SingleQubitClifford.applyBit] at h0 h1 h2)
  · intro σ
    have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; exact absurd this (by decide)
    have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; exact absurd this (by decide)
    have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; exact absurd this (by decide)
    generalize hσ0 : σ 0 = a at h01 h02
    generalize hσ1 : σ 1 = b at h01 h12
    generalize hσ2 : σ 2 = c at h02 h12
    fin_cases a <;> fin_cases b <;> fin_cases c
    · exact absurd rfl h01
    · exact absurd rfl h01
    · exact absurd rfl h01
    · exact absurd rfl h02
    · exact absurd rfl h12
    · refine ⟨.id, fun k => ?_⟩
      fin_cases k <;> simp [hσ0, hσ1, hσ2, SingleQubitClifford.applyBit]
    · exact absurd rfl h02
    · refine ⟨.sqrtX, fun k => ?_⟩
      fin_cases k <;> simp [hσ0, hσ1, hσ2, SingleQubitClifford.applyBit]
    · exact absurd rfl h12
    · exact absurd rfl h12
    · exact absurd rfl h02
    · refine ⟨.S, fun k => ?_⟩
      fin_cases k <;> simp [hσ0, hσ1, hσ2, SingleQubitClifford.applyBit]
    · exact absurd rfl h01
    · exact absurd rfl h01
    · exact absurd rfl h01
    · refine ⟨.HS, fun k => ?_⟩
      fin_cases k <;> simp [hσ0, hσ1, hσ2, SingleQubitClifford.applyBit]
    · exact absurd rfl h02
    · exact absurd rfl h12
    · exact absurd rfl h12
    · refine ⟨.SH, fun k => ?_⟩
      fin_cases k <;> simp [hσ0, hσ1, hσ2, SingleQubitClifford.applyBit]
    · exact absurd rfl h02
    · refine ⟨.H, fun k => ?_⟩
      fin_cases k <;> simp [hσ0, hσ1, hσ2, SingleQubitClifford.applyBit]
    · exact absurd rfl h12
    · exact absurd rfl h02
    · exact absurd rfl h01
    · exact absurd rfl h01
    · exact absurd rfl h01

/-- Matrix identity `H · S · H = ((1 + i) / √2) · √X` (`main.tex:259`: `√X = HSH` up to phase). -/
theorem hadamard_gateS_hadamard_eq_phase_sqrtX :
    Gate.hadamardMatrix * phaseSMatrix * Gate.hadamardMatrix =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • sqrtXMatrix := by
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext a b
  cases a <;> cases b
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Gate.hadamardMatrix, phaseSMatrix_apply, sqrtXMatrix_apply, Bool.false_eq_true,
      Bool.true_eq_false, Bool.and_false, Bool.false_and, ↓reduceIte, Complex.ofReal_inv]
    field_simp [h2ne]; ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Gate.hadamardMatrix, phaseSMatrix_apply, sqrtXMatrix_apply, Bool.false_eq_true,
      Bool.true_eq_false, Bool.and_self, Bool.false_and, ↓reduceIte,
      Complex.ofReal_inv]
    field_simp [h2ne]; ring_nf; simp only [hI2]; ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Gate.hadamardMatrix, phaseSMatrix_apply, sqrtXMatrix_apply, Bool.false_eq_true,
      Bool.true_eq_false, Bool.and_self, Bool.and_false, ↓reduceIte, Complex.ofReal_inv]
    field_simp [h2ne]; ring_nf; simp only [hI2]; ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Gate.hadamardMatrix, phaseSMatrix_apply, sqrtXMatrix_apply, Bool.false_eq_true,
      Bool.true_eq_false, Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte,
      Complex.ofReal_inv]
    field_simp [h2ne]; ring

/-- Matrix identity `S · H · S = i · X · √X` (`main.tex:259`: `√X = SHS` modulo Pauli and
global phase). -/
theorem gateS_hadamard_gateS_eq_phase_pauliX_sqrtX :
    phaseSMatrix * Gate.hadamardMatrix * phaseSMatrix =
      Complex.I • (pauliX * sqrtXMatrix) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext a b
  cases a <;> cases b
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Gate.hadamardMatrix, phaseSMatrix_apply, sqrtXMatrix_apply, pauliX_apply,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      Bool.and_false, ↓reduceIte, Complex.ofReal_inv]
    ring_nf; simp only [hI2]; ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Gate.hadamardMatrix, phaseSMatrix_apply, sqrtXMatrix_apply, pauliX_apply,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and,
      ↓reduceIte, Complex.ofReal_inv]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Gate.hadamardMatrix, phaseSMatrix_apply, sqrtXMatrix_apply, pauliX_apply,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      Bool.and_false, Bool.false_and, ↓reduceIte, Complex.ofReal_inv]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      Gate.hadamardMatrix, phaseSMatrix_apply, sqrtXMatrix_apply, pauliX_apply,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte, Complex.ofReal_inv]
    ring_nf

/-- Symplectic identity: `H S H` acts identically to `√X` on all `n`-qubit Paulis. -/
theorem conjH_conjS_conjH_eq_conjSqrtX {n : ℕ} (q : Fin n) (v : PauliVec n) :
    conjH q (conjS q (conjH q v)) = conjSqrtX q v := by
  ext k <;> by_cases hkq : k = q <;> simp [hkq]

/-- Symplectic identity: `S H S` acts identically to `√X` on all `n`-qubit Paulis. -/
theorem conjS_conjH_conjS_eq_conjSqrtX {n : ℕ} (q : Fin n) (v : PauliVec n) :
    conjS q (conjH q (conjS q v)) = conjSqrtX q v := by
  ext k
  · by_cases hkq : k = q
    · subst hkq; simp only [conjS_z, conjH_z, conjH_x, conjS_x, conjSqrtX_z, ↓reduceIte]
      cases v.z k <;> cases v.x k <;> rfl
    · simp [hkq]
  · by_cases hkq : k = q
    · subst hkq; simp only [conjS_x, conjH_x, conjS_z, conjSqrtX_x, ↓reduceIte]
      cases v.z k <;> cases v.x k <;> rfl
    · simp [hkq]

/-- Symplectic identity: `H √X H` acts identically to `S` on all `n`-qubit Paulis. -/
theorem conjH_conjSqrtX_conjH_eq_conjS {n : ℕ} (q : Fin n) (v : PauliVec n) :
    conjH q (conjSqrtX q (conjH q v)) = conjS q v := by
  ext k <;> by_cases hkq : k = q <;> simp [hkq]

/-! ### Co-reducibility conditions with `Z ⊗ Z` (Equations 1 and 2, `main.tex:236-244`) -/

/-- **Equation (1) (`main.tex:238`)**: a weight-2 two-qubit Pauli operator `P ⊗ Q` (`P ≠ I, Q ≠ I`)
is co-reducible with `Z ⊗ Z` to `I ⊗ Q'` via `CNOT_{0,1}` iff `P = Z` and `Q ∈ {Y, Z}`. -/
theorem cnot_coreducible_with_ZZ_iff (v : PauliVec 2)
    (hv0 : v.isNonId 0 = true) (hv1 : v.isNonId 1 = true) :
    (conjCnot (0 : Fin 2) (1 : Fin 2) (by decide) v).isNonId 0 = false ↔
      (v.z 0 = true ∧ v.x 0 = false) ∧ (v.z 1 = true) := by
  simp only [PauliVec.isNonId_eq_true_iff, PauliVec.isNonId_eq_false_iff, conjCnot_z, conjCnot_x,
    ↓reduceIte, show ((0 : Fin 2) = 1) = False from by decide] at hv0 hv1 ⊢
  cases hz0 : v.z 0 <;> cases hx0 : v.x 0 <;> cases hz1 : v.z 1 <;> cases hx1 : v.x 1 <;>
    simp [hz0, hx0, hz1, hx1] at hv0 hv1 ⊢

/-- **Equation (2) (`main.tex:242`)**: a weight-2 two-qubit Pauli operator `P ⊗ Q` (`P ≠ I, Q ≠ I`)
is co-reducible with `Z ⊗ Z` to `I ⊗ Q'` via `CNOT_{0,1} · (I ⊗ S^b)` for some `b ∈ Bool` iff
`P = Z` and `Q ∈ {X, Y, Z}` (equivalently `P = Z`, since `Q ≠ I`). -/
theorem cnot_gateS_coreducible_with_ZZ_iff (v : PauliVec 2)
    (hv0 : v.isNonId 0 = true) (hv1 : v.isNonId 1 = true) :
    (∃ b : Bool,
      (conjCnot (0 : Fin 2) (1 : Fin 2) (by decide) (if b then conjS 1 v else v)).isNonId 0 =
        false) ↔
      (v.z 0 = true ∧ v.x 0 = false) := by
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      exact ((cnot_coreducible_with_ZZ_iff v hv0 hv1).mp hb).1
    · simp only [↓reduceIte, PauliVec.isNonId_eq_true_iff, PauliVec.isNonId_eq_false_iff,
        conjCnot_z, conjCnot_x, conjS_z, conjS_x,
        show ((0 : Fin 2) = 1) = False from by decide] at hv0 hv1 hb
      cases hz0 : v.z 0 <;> cases hx0 : v.x 0 <;> cases hz1 : v.z 1 <;> cases hx1 : v.x 1 <;>
        simp [hz0, hx0, hz1, hx1] at hv0 hv1 hb ⊢
  · rintro ⟨hz0, hx0⟩
    cases hz1 : v.z 1
    · refine ⟨true, ?_⟩
      have hx1 : v.x 1 = true := by
        rcases (PauliVec.isNonId_eq_true_iff v 1).mp hv1 with h | h
        · rw [hz1] at h; exact absurd h (by decide)
        · exact h
      simp [hz0, hx0, hz1, hx1]
    · refine ⟨false, ?_⟩
      exact (cnot_coreducible_with_ZZ_iff v hv0 hv1).mpr ⟨⟨hz0, hx0⟩, hz1⟩

/-! ### Figure 1(a–f) commutation rules and CNOT reversal (`main.tex:263-366`) -/

/-- **Figure 1(a) (`main.tex:266-275`), matrix form**: `CNOT · (S ⊗ I) = (S ⊗ I) · CNOT`. -/
theorem fig1a_cnot_gateS_ctrl_matrix :
    Gate.cnotMatrix * (phaseSMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      (phaseSMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) * Gate.cnotMatrix := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Gate.cnotMatrix_apply,
      phaseSMatrix_apply, Matrix.kroneckerMap_apply]

/-- **Figure 1(a), symplectic form**: `S` commutes through the control qubit of `CNOT`. -/
theorem fig1a_conj {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    conjCnot i j hij (conjS i v) = conjS i (conjCnot i j hij v) := by
  ext k
  · by_cases hki : k = i
    · subst hki; simp [hij, hij.symm, Bool.xor_comm]
    · simp [hki]
  · simp

/-- **Figure 1(b) (`main.tex:280-293`), symplectic form**:
`CNOT · (HS ⊗ I)` has the same Pauli action as `(S ⊗ I) · CNOT · (√X ⊗ I)`. -/
theorem fig1b_conj {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    conjCnot i j hij (conjH i (conjS i v)) = conjS i (conjCnot i j hij (conjSqrtX i v)) := by
  ext k
  · by_cases hki : k = i
    · subst hki
      simp only [conjCnot_z, conjH_z, conjS_z, conjS_x, conjCnot_x, conjSqrtX_z, conjSqrtX_x,
        hij, hij.symm, ↓reduceIte]
      cases v.z k <;> cases v.x k <;> cases v.z j <;> rfl
    · simp [hki]
  · by_cases hkj : k = j
    · subst hkj
      simp only [conjCnot_x, conjH_x, conjS_z, conjS_x, conjSqrtX_x, hij.symm, ↓reduceIte]
      cases v.z i <;> cases v.x i <;> cases v.x k <;> rfl
    · by_cases hki : k = i
      · subst hki
        simp only [conjCnot_x, conjH_x, conjS_z, conjS_x, conjSqrtX_x, hkj, ↓reduceIte]
        cases v.z k <;> cases v.x k <;> rfl
      · simp [hki, hkj]

/-- **Figure 1(c) (`main.tex:298-307`), matrix form**:
`CNOT · (SH ⊗ I) = (S ⊗ I) · CNOT · (H ⊗ I)`. -/
theorem fig1c_cnot_SH_ctrl_matrix :
    Gate.cnotMatrix * ((phaseSMatrix * Gate.hadamardMatrix) ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      (phaseSMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) * Gate.cnotMatrix *
        (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
  have hmul : (phaseSMatrix * Gate.hadamardMatrix) ⊗ₖ (1 : Matrix Bool Bool ℂ) =
      (phaseSMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hmul, ← Matrix.mul_assoc, fig1a_cnot_gateS_ctrl_matrix]

/-- **Figure 1(c), symplectic form**: `SH` on control reduces to `H` before CNOT and `S` after. -/
theorem fig1c_conj {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    conjCnot i j hij (conjS i (conjH i v)) = conjS i (conjCnot i j hij (conjH i v)) :=
  fig1a_conj i j hij (conjH i v)

/-- **Figure 1(d) (`main.tex:313-322`), matrix form**:
`CNOT · (I ⊗ √X) = (I ⊗ √X) · CNOT`. -/
theorem fig1d_cnot_sqrtX_targ_matrix :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ sqrtXMatrix) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ sqrtXMatrix) * Gate.cnotMatrix := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Gate.cnotMatrix_apply,
      sqrtXMatrix_apply, Matrix.kroneckerMap_apply]

/-- **Figure 1(d), symplectic form**: `√X` commutes through the target qubit of `CNOT`. -/
theorem fig1d_conj {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    conjCnot i j hij (conjSqrtX j v) = conjSqrtX j (conjCnot i j hij v) := by
  ext k
  · simp
  · by_cases hkj : k = j
    · subst hkj
      simp only [conjCnot_x, conjSqrtX_x, conjCnot_z, hij, hij.symm, ↓reduceIte]
      cases v.x k <;> cases v.z k <;> cases v.x i <;> rfl
    · simp [hkj]

/-- **Figure 1(e) (`main.tex:328-342`), matrix form**:
`CNOT · (I ⊗ HS) = ((1 + i) / √2) · ((I ⊗ √X) · CNOT · (I ⊗ H))`. -/
theorem fig1e_cnot_HS_targ_matrix :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ (Gate.hadamardMatrix * phaseSMatrix)) =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) •
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ sqrtXMatrix) * Gate.cnotMatrix *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix)) := by
  have hH2 : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have h2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
    have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    ext a b
    cases a <;> cases b <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Gate.hadamardMatrix, Matrix.one_apply,
        Bool.false_eq_true, Bool.true_eq_false, Bool.and_self, Bool.and_false, Bool.false_and,
        ↓reduceIte, Complex.ofReal_inv] <;>
      field_simp [h2ne] <;>
      ring_nf <;>
      simp only [h2]
  have hHS : Gate.hadamardMatrix * phaseSMatrix =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • (sqrtXMatrix * Gate.hadamardMatrix) := by
    calc Gate.hadamardMatrix * phaseSMatrix
        = (Gate.hadamardMatrix * phaseSMatrix * Gate.hadamardMatrix) * Gate.hadamardMatrix := by
          rw [Matrix.mul_assoc, hH2, Matrix.mul_one]
      _ = (((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • sqrtXMatrix) * Gate.hadamardMatrix := by
          rw [hadamard_gateS_hadamard_eq_phase_sqrtX]
      _ = ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • (sqrtXMatrix * Gate.hadamardMatrix) := by
          rw [Matrix.smul_mul]
  have hkron_smul : (1 : Matrix Bool Bool ℂ) ⊗ₖ
        (((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • (sqrtXMatrix * Gate.hadamardMatrix)) =
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) •
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (sqrtXMatrix * Gate.hadamardMatrix)) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hHS, hkron_smul, Matrix.mul_smul]
  congr 1
  have hmul : (1 : Matrix Bool Bool ℂ) ⊗ₖ (sqrtXMatrix * Gate.hadamardMatrix) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ sqrtXMatrix) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hmul, ← Matrix.mul_assoc, fig1d_cnot_sqrtX_targ_matrix]

/-- **Figure 1(e), symplectic form**: `HS` on target reduces to `H` before CNOT and `√X` after. -/
theorem fig1e_conj {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    conjCnot i j hij (conjH j (conjS j v)) = conjSqrtX j (conjCnot i j hij (conjH j v)) := by
  rw [← fig1d_conj i j hij (conjH j v), ← conjH_conjS_conjH_eq_conjSqrtX j (conjH j v),
    conjH_involutive]

/-- **Figure 1(f) (`main.tex:347-361`), symplectic form**:
`CNOT · (I ⊗ SH)` has the same Pauli action as `(I ⊗ √X) · CNOT · (I ⊗ S)`. -/
theorem fig1f_conj {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    conjCnot i j hij (conjS j (conjH j v)) = conjSqrtX j (conjCnot i j hij (conjS j v)) := by
  rw [← fig1d_conj i j hij (conjS j v), ← conjS_conjH_conjS_eq_conjSqrtX j (conjS j v),
    conjS_involutive]

/-- **CNOT reversal** (symplectic form): reversing CNOT direction is conjugate by `H ⊗ H`. -/
theorem cnot_reverse_conj {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    conjCnot j i hij.symm v = conjH i (conjH j (conjCnot i j hij (conjH i (conjH j v)))) := by
  ext k
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij, hij.symm, Bool.xor_comm]
      · simp [hki, hkj]
  · by_cases hki : k = i
    · subst hki; simp [hij, hij.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj]

/-! ### The 9-chunk family `𝒟` (`main.tex:260-261`) -/

/-- Pre-CNOT single-qubit Clifford on the control qubit: `U₁ ∈ {I, H, √X}` (`main.tex:260`). -/
inductive ControlGate where
  | id
  | H
  | sqrtX
  deriving DecidableEq, Repr

/-- Pre-CNOT single-qubit Clifford on the target qubit: `U₂ ∈ {I, H, S}` (`main.tex:260`). -/
inductive TargetGate where
  | id
  | H
  | S
  deriving DecidableEq, Repr

/-- A **Clifford chunk** `D = CNOT · (U₁ ⊗ U₂) ∈ 𝒟` (`main.tex:260`). -/
@[ext]
structure Chunk where
  /-- Single-qubit gate `U₁ ∈ {I, H, √X}` applied on the CNOT control wire. -/
  ctrl : ControlGate
  /-- Single-qubit gate `U₂ ∈ {I, H, S}` applied on the CNOT target wire. -/
  targ : TargetGate
  deriving DecidableEq, Repr

/-- Enumeration of `ControlGate` into `Fin 3`. -/
@[expose] def ControlGate.toFin : ControlGate → Fin 3
  | .id => 0
  | .H => 1
  | .sqrtX => 2

/-- Inverse enumeration from `Fin 3` into `ControlGate`. -/
@[expose] def ControlGate.ofFin : Fin 3 → ControlGate
  | ⟨0, _⟩ => .id
  | ⟨1, _⟩ => .H
  | ⟨2, _⟩ => .sqrtX

/-- Equivalence establishing `|ControlGate| = 3`. -/
def ControlGate.equivFin3 : ControlGate ≃ Fin 3 where
  toFun := toFin
  invFun := ofFin
  left_inv g := by cases g <;> rfl
  right_inv k := by fin_cases k <;> rfl

instance : Fintype ControlGate := Fintype.ofEquiv (Fin 3) ControlGate.equivFin3.symm

/-- Enumeration of `TargetGate` into `Fin 3`. -/
@[expose] def TargetGate.toFin : TargetGate → Fin 3
  | .id => 0
  | .H => 1
  | .S => 2

/-- Inverse enumeration from `Fin 3` into `TargetGate`. -/
@[expose] def TargetGate.ofFin : Fin 3 → TargetGate
  | ⟨0, _⟩ => .id
  | ⟨1, _⟩ => .H
  | ⟨2, _⟩ => .S

/-- Equivalence establishing `|TargetGate| = 3`. -/
def TargetGate.equivFin3 : TargetGate ≃ Fin 3 where
  toFun := toFin
  invFun := ofFin
  left_inv g := by cases g <;> rfl
  right_inv k := by fin_cases k <;> rfl

instance : Fintype TargetGate := Fintype.ofEquiv (Fin 3) TargetGate.equivFin3.symm

/-- Product equivalence `Chunk ≃ ControlGate × TargetGate`. -/
def Chunk.equivProd : Chunk ≃ ControlGate × TargetGate where
  toFun d := (d.ctrl, d.targ)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Chunk := Fintype.ofEquiv (ControlGate × TargetGate) Chunk.equivProd.symm

/-- **Cardinality of `𝒟`** (source note for `main.tex:260-261`): the reduced set
`𝒟 = {CNOT · (U₁ ⊗ U₂) | U₁ ∈ {I, H, √X}, U₂ ∈ {I, H, S}}` defined on `main.tex:260` has exact
cardinality `3 × 3 = 9` (rather than the `2 · 3² = 18` stated on `main.tex:261`, which corresponds
either to including both CNOT orientations or to the unreduced `b ∈ {0, 1}` family of line 256). -/
theorem card_chunk_eq_nine : Fintype.card Chunk = 9 := by
  rw [Fintype.card_congr Chunk.equivProd, Fintype.card_prod,
    Fintype.card_congr ControlGate.equivFin3, Fintype.card_congr TargetGate.equivFin3,
    Fintype.card_fin]

/-- Complete deterministic list of all 9 chunks in `𝒟`. -/
@[expose] def Chunk.all : List Chunk :=
  [⟨.id, .id⟩, ⟨.id, .H⟩, ⟨.id, .S⟩,
   ⟨.H, .id⟩, ⟨.H, .H⟩, ⟨.H, .S⟩,
   ⟨.sqrtX, .id⟩, ⟨.sqrtX, .H⟩, ⟨.sqrtX, .S⟩]

theorem Chunk.mem_all (d : Chunk) : d ∈ Chunk.all := by
  rcases d with ⟨c, t⟩
  cases c <;> cases t <;> simp [Chunk.all]

theorem Chunk.length_all : Chunk.all.length = 9 := by rfl

/-- Symplectic action of `ControlGate` on qubit `i`. -/
@[expose] def ControlGate.applyVec {n : ℕ} (i : Fin n) : ControlGate → PauliVec n → PauliVec n
  | .id, v => v
  | .H, v => conjH i v
  | .sqrtX, v => conjSqrtX i v

/-- Symplectic action of `TargetGate` on qubit `j`. -/
@[expose] def TargetGate.applyVec {n : ℕ} (j : Fin n) : TargetGate → PauliVec n → PauliVec n
  | .id, v => v
  | .H, v => conjH j v
  | .S, v => conjS j v

/-- Symplectic action of a chunk `d = CNOT_{i,j} · (U₁^{(i)} ⊗ U₂^{(j)})` on `v : PauliVec n`. -/
@[expose] def Chunk.applyVec {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j)
    (v : PauliVec n) : PauliVec n :=
  conjCnot i j hij (d.ctrl.applyVec i (d.targ.applyVec j v))

theorem ControlGate.applyVec_id {n : ℕ} (i : Fin n) (v : PauliVec n) :
    ControlGate.id.applyVec i v = v := by rfl

theorem ControlGate.applyVec_H {n : ℕ} (i : Fin n) (v : PauliVec n) :
    ControlGate.H.applyVec i v = conjH i v := by rfl

theorem ControlGate.applyVec_sqrtX {n : ℕ} (i : Fin n) (v : PauliVec n) :
    ControlGate.sqrtX.applyVec i v = conjSqrtX i v := by rfl

theorem ControlGate.applyVec_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i)
    (c : ControlGate) (v : PauliVec n) :
    (c.applyVec i v).z k = v.z k ∧ (c.applyVec i v).x k = v.x k := by
  cases c <;> simp [ControlGate.applyVec, hki]

theorem ControlGate.applyVec_isNonId {n : ℕ} (c : ControlGate) (i : Fin n) (v : PauliVec n)
    (k : Fin n) : (c.applyVec i v).isNonId k = v.isNonId k := by
  cases c with
  | id => rfl
  | H => exact SingleQubitClifford.H.applyVec_isNonId i v k
  | sqrtX => exact SingleQubitClifford.sqrtX.applyVec_isNonId i v k

theorem TargetGate.applyVec_id {n : ℕ} (j : Fin n) (v : PauliVec n) :
    TargetGate.id.applyVec j v = v := by rfl

theorem TargetGate.applyVec_H {n : ℕ} (j : Fin n) (v : PauliVec n) :
    TargetGate.H.applyVec j v = conjH j v := by rfl

theorem TargetGate.applyVec_S {n : ℕ} (j : Fin n) (v : PauliVec n) :
    TargetGate.S.applyVec j v = conjS j v := by rfl

theorem TargetGate.applyVec_ne {n : ℕ} {j k : Fin n} (hkj : k ≠ j)
    (t : TargetGate) (v : PauliVec n) :
    (t.applyVec j v).z k = v.z k ∧ (t.applyVec j v).x k = v.x k := by
  cases t <;> simp [TargetGate.applyVec, hkj]

theorem TargetGate.applyVec_isNonId {n : ℕ} (t : TargetGate) (j : Fin n) (v : PauliVec n)
    (k : Fin n) : (t.applyVec j v).isNonId k = v.isNonId k := by
  cases t with
  | id => rfl
  | H => exact SingleQubitClifford.H.applyVec_isNonId j v k
  | S => exact SingleQubitClifford.S.applyVec_isNonId j v k

theorem Chunk.applyVec_mk {n : ℕ} (c : ControlGate) (t : TargetGate) (i j : Fin n) (hij : i ≠ j)
    (v : PauliVec n) :
    (Chunk.mk c t).applyVec i j hij v = conjCnot i j hij (c.applyVec i (t.applyVec j v)) := by
  rfl

theorem Chunk.applyVec_ne {n : ℕ} (d : Chunk) {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (v : PauliVec n) :
    (d.applyVec i j hij v).z k = v.z k ∧ (d.applyVec i j hij v).x k = v.x k := by
  rcases d with ⟨c, t⟩
  simp only [Chunk.applyVec, conjCnot_z, conjCnot_x, hki, hkj, ↓reduceIte]
  rw [(c.applyVec_ne hki _).1, (c.applyVec_ne hki _).2,
    (t.applyVec_ne hkj _).1, (t.applyVec_ne hkj _).2]
  exact ⟨rfl, rfl⟩

theorem Chunk.applyVec_local_congr {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j)
    {w v : PauliVec n}
    (hzi : w.z i = v.z i) (hxi : w.x i = v.x i)
    (hzj : w.z j = v.z j) (hxj : w.x j = v.x j) :
    (d.applyVec i j hij w).z i = (d.applyVec i j hij v).z i ∧
    (d.applyVec i j hij w).x i = (d.applyVec i j hij v).x i ∧
    (d.applyVec i j hij w).z j = (d.applyVec i j hij v).z j ∧
    (d.applyVec i j hij w).x j = (d.applyVec i j hij v).x j := by
  rcases d with ⟨c, t⟩
  simp only [Chunk.applyVec, conjCnot_z, conjCnot_x, hij, hij.symm, ↓reduceIte]
  cases c <;> cases t <;>
    simp [ControlGate.applyVec, TargetGate.applyVec, hij, hij.symm, hzi, hxi, hzj, hxj]

/-- Gate list realizing `ControlGate` on qubit `i` inside `{CNOT, H, √X}`. -/
noncomputable def ControlGate.toCircuit {n : ℕ} (i : Fin n) : ControlGate → Circuit n
  | .id => []
  | .H => [PlacedGate.mk 1 Gate.hadamard (singleEmb i)]
  | .sqrtX => [PlacedGate.mk 1 gateSqrtX (singleEmb i)]

/-- Gate list realizing `TargetGate` on qubit `j` (using `S` directly). -/
noncomputable def TargetGate.toCircuit {n : ℕ} (j : Fin n) : TargetGate → Circuit n
  | .id => []
  | .H => [PlacedGate.mk 1 Gate.hadamard (singleEmb j)]
  | .S => [PlacedGate.mk 1 gateS (singleEmb j)]

/-- Gate list realizing `TargetGate` on qubit `j` strictly inside `{H, √X}` (expanding
`S ∝ H · √X · H` via `hadamardMatrix_mul_sqrtXMatrix_mul_hadamardMatrix`). -/
noncomputable def TargetGate.toCircuitNoS {n : ℕ} (j : Fin n) : TargetGate → Circuit n
  | .id => []
  | .H => [PlacedGate.mk 1 Gate.hadamard (singleEmb j)]
  | .S => [PlacedGate.mk 1 Gate.hadamard (singleEmb j),
           PlacedGate.mk 1 gateSqrtX (singleEmb j),
           PlacedGate.mk 1 Gate.hadamard (singleEmb j)]

/-- Circuit realization of a chunk `d` on ordered pair `(i, j)` (`i ≠ j`) using
`{CNOT, H, √X, S}`. -/
noncomputable def Chunk.toCircuit {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j) : Circuit n :=
  d.targ.toCircuit j ++ d.ctrl.toCircuit i ++ [PlacedGate.mk 2 Gate.cnot (pairEmb i j hij)]

/-- Circuit realization of a chunk `d` on `(i, j)` strictly inside `{CNOT, H, √X}`
(`main.tex:189, 411, 454`). -/
noncomputable def Chunk.toCircuitNoS {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j) : Circuit n :=
  d.targ.toCircuitNoS j ++ d.ctrl.toCircuit i ++ [PlacedGate.mk 2 Gate.cnot (pairEmb i j hij)]

theorem Chunk.cnotCount_toCircuit {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j) :
    cnotCount (d.toCircuit i j hij) = 1 := by
  rcases d with ⟨c, t⟩
  cases c <;> cases t <;> simp [Chunk.toCircuit, ControlGate.toCircuit, TargetGate.toCircuit]

theorem Chunk.cnotCount_toCircuitNoS {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j) :
    cnotCount (d.toCircuitNoS i j hij) = 1 := by
  rcases d with ⟨c, t⟩
  cases c <;> cases t <;> simp [Chunk.toCircuitNoS, ControlGate.toCircuit, TargetGate.toCircuitNoS]

theorem Chunk.isCliffordCircuit_toCircuit {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j) :
    IsCliffordCircuit (d.toCircuit i j hij) := by
  rcases d with ⟨c, t⟩
  refine isCliffordCircuit_append (isCliffordCircuit_append ?_ ?_) ?_
  · cases t with
    | id => exact isCliffordCircuit_nil n
    | H => exact isCliffordCircuit_cons (isClifford_hadamard j) (isCliffordCircuit_nil n)
    | S => exact isCliffordCircuit_cons (isClifford_gateS j) (isCliffordCircuit_nil n)
  · cases c with
    | id => exact isCliffordCircuit_nil n
    | H => exact isCliffordCircuit_cons (isClifford_hadamard i) (isCliffordCircuit_nil n)
    | sqrtX => exact isCliffordCircuit_cons (isClifford_sqrtX i) (isCliffordCircuit_nil n)
  · exact isCliffordCircuit_cons (isClifford_cnot i j hij) (isCliffordCircuit_nil n)

theorem Chunk.isElementaryCircuit_toCircuitNoS {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j) :
    IsElementaryCircuit (d.toCircuitNoS i j hij) := by
  rcases d with ⟨c, t⟩
  refine isElementaryCircuit_append (isElementaryCircuit_append ?_ ?_) ?_
  · cases t with
    | id => exact isElementaryCircuit_nil n
    | H =>
      intro g hg
      simp only [TargetGate.toCircuitNoS, List.mem_singleton] at hg
      exact Or.inr (Or.inl ⟨j, hg⟩)
    | S =>
      intro g hg
      simp only [TargetGate.toCircuitNoS, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · cases c with
    | id => exact isElementaryCircuit_nil n
    | H =>
      intro g hg
      simp only [ControlGate.toCircuit, List.mem_singleton] at hg
      exact Or.inr (Or.inl ⟨i, hg⟩)
    | sqrtX =>
      intro g hg
      simp only [ControlGate.toCircuit, List.mem_singleton] at hg
      exact Or.inr (Or.inr ⟨i, hg⟩)
  · intro g hg
    simp only [List.mem_singleton] at hg
    exact Or.inl ⟨i, j, hij, hg⟩

theorem circuit_matrix_append {n : ℕ} (C₁ C₂ : Circuit n) :
    Circuit.matrix (C₁ ++ C₂) = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₁ with
  | nil => simp [Circuit.matrix]
  | cons g C₁ ih => simp [Circuit.matrix_cons, ih, mul_assoc]

private theorem controlGate_conj_pauliPlusMatrix {n : ℕ} (i : Fin n) (c : ControlGate)
    (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Circuit.matrix (c.toCircuit i)).1 * pauliPlusMatrix v *
          (Circuit.matrix (c.toCircuit i)).1ᴴ =
        s • pauliPlusMatrix (c.applyVec i v) := by
  cases c with
  | id => exact ⟨1, Or.inl rfl, by simp [ControlGate.toCircuit, ControlGate.applyVec]⟩
  | H =>
    simpa [ControlGate.toCircuit, ControlGate.applyVec, PlacedGate.matrix] using
      hadamard_conj_pauliPlusMatrix i v
  | sqrtX =>
    simpa [ControlGate.toCircuit, ControlGate.applyVec, PlacedGate.matrix] using
      sqrtX_conj_pauliPlusMatrix i v

private theorem targetGate_conj_pauliPlusMatrix {n : ℕ} (j : Fin n) (t : TargetGate)
    (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Circuit.matrix (t.toCircuit j)).1 * pauliPlusMatrix v *
          (Circuit.matrix (t.toCircuit j)).1ᴴ =
        s • pauliPlusMatrix (t.applyVec j v) := by
  cases t with
  | id => exact ⟨1, Or.inl rfl, by simp [TargetGate.toCircuit, TargetGate.applyVec]⟩
  | H =>
    simpa [TargetGate.toCircuit, TargetGate.applyVec, PlacedGate.matrix] using
      hadamard_conj_pauliPlusMatrix j v
  | S =>
    simpa [TargetGate.toCircuit, TargetGate.applyVec, PlacedGate.matrix] using
      gateS_conj_pauliPlusMatrix j v

private theorem targetGate_noS_conj_pauliPlusMatrix {n : ℕ} (j : Fin n) (t : TargetGate)
    (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Circuit.matrix (t.toCircuitNoS j)).1 * pauliPlusMatrix v *
          (Circuit.matrix (t.toCircuitNoS j)).1ᴴ =
        s • pauliPlusMatrix (t.applyVec j v) := by
  cases t with
  | id => exact ⟨1, Or.inl rfl, by simp [TargetGate.toCircuitNoS, TargetGate.applyVec]⟩
  | H =>
    simpa [TargetGate.toCircuitNoS, TargetGate.applyVec, PlacedGate.matrix] using
      hadamard_conj_pauliPlusMatrix j v
  | S =>
    obtain ⟨s₁, hs₁, h₁⟩ := hadamard_conj_pauliPlusMatrix j v
    obtain ⟨s₂, hs₂, h₂⟩ := sqrtX_conj_pauliPlusMatrix j (conjH j v)
    obtain ⟨s₃, hs₃, h₃⟩ := hadamard_conj_pauliPlusMatrix j (conjSqrtX j (conjH j v))
    refine ⟨s₁ * s₂ * s₃, ?_, ?_⟩
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;>
        simp
    · rw [TargetGate.applyVec, ← conjH_conjSqrtX_conjH_eq_conjS j v]
      simp only [TargetGate.toCircuitNoS, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
        Submonoid.coe_mul, PlacedGate.matrix, conjTranspose_mul]
      let gH := (place (singleEmb j) Gate.hadamard).1
      let gX := (place (singleEmb j) gateSqrtX).1
      change (gH * gX * gH) * pauliPlusMatrix v * (gHᴴ * (gXᴴ * gHᴴ)) = _
      calc (gH * gX * gH) * pauliPlusMatrix v * (gHᴴ * (gXᴴ * gHᴴ))
          = gH * (gX * (gH * pauliPlusMatrix v * gHᴴ) * gXᴴ) * gHᴴ := by simp only [mul_assoc]
        _ = gH * (gX * (s₁ • pauliPlusMatrix (conjH j v)) * gXᴴ) * gHᴴ := by rw [h₁]
        _ = gH * ((s₁ * s₂) • pauliPlusMatrix (conjSqrtX j (conjH j v))) * gHᴴ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]
        _ = (s₁ * s₂ * s₃) • pauliPlusMatrix (conjH j (conjSqrtX j (conjH j v))) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, h₃, smul_smul]

/-- **Matrix soundness of `Chunk.toCircuit`**: conjugating `pauliPlusMatrix v` by the chunk
circuit `d.toCircuit i j hij` yields `± pauliPlusMatrix (d.applyVec i j hij v)`. -/
theorem Chunk.conj_pauliPlusMatrix {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j)
    (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Circuit.matrix (d.toCircuit i j hij)).1 * pauliPlusMatrix v *
          (Circuit.matrix (d.toCircuit i j hij)).1ᴴ =
        s • pauliPlusMatrix (d.applyVec i j hij v) := by
  obtain ⟨s₁, hs₁, h₁⟩ := targetGate_conj_pauliPlusMatrix j d.targ v
  obtain ⟨s₂, hs₂, h₂⟩ := controlGate_conj_pauliPlusMatrix i d.ctrl (d.targ.applyVec j v)
  obtain ⟨s₃, hs₃, h₃⟩ := cnot_conj_pauliPlusMatrix i j hij
    (d.ctrl.applyVec i (d.targ.applyVec j v))
  refine ⟨s₁ * s₂ * s₃, ?_, ?_⟩
  · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;> simp
  · rw [Chunk.toCircuit, circuit_matrix_append, circuit_matrix_append, Chunk.applyVec]
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul,
      PlacedGate.matrix, conjTranspose_mul]
    let gC := (place (pairEmb i j hij) Gate.cnot).1
    let g1 := (Circuit.matrix (d.ctrl.toCircuit i)).1
    let g2 := (Circuit.matrix (d.targ.toCircuit j)).1
    change gC * (g1 * g2) * pauliPlusMatrix v * ((g2ᴴ * g1ᴴ) * gCᴴ) = _
    calc gC * (g1 * g2) * pauliPlusMatrix v * ((g2ᴴ * g1ᴴ) * gCᴴ)
        = gC * (g1 * (g2 * pauliPlusMatrix v * g2ᴴ) * g1ᴴ) * gCᴴ := by simp only [mul_assoc]
      _ = gC * (g1 * (s₁ • pauliPlusMatrix (d.targ.applyVec j v)) * g1ᴴ) * gCᴴ := by rw [h₁]
      _ = gC * ((s₁ * s₂) • pauliPlusMatrix (d.ctrl.applyVec i (d.targ.applyVec j v))) * gCᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]
      _ = (s₁ * s₂ * s₃) • pauliPlusMatrix
            (conjCnot i j hij (d.ctrl.applyVec i (d.targ.applyVec j v))) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, h₃, smul_smul]

/-- **Matrix soundness of `Chunk.toCircuitNoS`** (strictly `{CNOT, H, √X}` gate set):
conjugating `pauliPlusMatrix v` by `d.toCircuitNoS i j hij` yields the exact same Pauli vector
`± pauliPlusMatrix (d.applyVec i j hij v)`. -/
theorem Chunk.conj_pauliPlusMatrix_noS {n : ℕ} (d : Chunk) (i j : Fin n) (hij : i ≠ j)
    (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Circuit.matrix (d.toCircuitNoS i j hij)).1 * pauliPlusMatrix v *
          (Circuit.matrix (d.toCircuitNoS i j hij)).1ᴴ =
        s • pauliPlusMatrix (d.applyVec i j hij v) := by
  obtain ⟨s₁, hs₁, h₁⟩ := targetGate_noS_conj_pauliPlusMatrix j d.targ v
  obtain ⟨s₂, hs₂, h₂⟩ := controlGate_conj_pauliPlusMatrix i d.ctrl (d.targ.applyVec j v)
  obtain ⟨s₃, hs₃, h₃⟩ := cnot_conj_pauliPlusMatrix i j hij
    (d.ctrl.applyVec i (d.targ.applyVec j v))
  refine ⟨s₁ * s₂ * s₃, ?_, ?_⟩
  · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;> simp
  · rw [Chunk.toCircuitNoS, circuit_matrix_append, circuit_matrix_append, Chunk.applyVec]
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul,
      PlacedGate.matrix, conjTranspose_mul]
    let gC := (place (pairEmb i j hij) Gate.cnot).1
    let g1 := (Circuit.matrix (d.ctrl.toCircuit i)).1
    let g2 := (Circuit.matrix (d.targ.toCircuitNoS j)).1
    change gC * (g1 * g2) * pauliPlusMatrix v * ((g2ᴴ * g1ᴴ) * gCᴴ) = _
    calc gC * (g1 * g2) * pauliPlusMatrix v * ((g2ᴴ * g1ᴴ) * gCᴴ)
        = gC * (g1 * (g2 * pauliPlusMatrix v * g2ᴴ) * g1ᴴ) * gCᴴ := by simp only [mul_assoc]
      _ = gC * (g1 * (s₁ • pauliPlusMatrix (d.targ.applyVec j v)) * g1ᴴ) * gCᴴ := by rw [h₁]
      _ = gC * ((s₁ * s₂) • pauliPlusMatrix (d.ctrl.applyVec i (d.targ.applyVec j v))) * gCᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]
      _ = (s₁ * s₂ * s₃) • pauliPlusMatrix
            (conjCnot i j hij (d.ctrl.applyVec i (d.targ.applyVec j v))) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, h₃, smul_smul]

/-! ### Completeness of the 9-chunk family over all single-CNOT 2-qubit Cliffords -/

private theorem singleQubitClifford_comm_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (u₁ u₂ : SingleQubitClifford) (v : PauliVec n) :
    u₁.applyVec i (u₂.applyVec j v) = u₂.applyVec j (u₁.applyVec i v) := by
  ext k
  · by_cases hki : k = i
    · subst hki
      cases u₁ <;> cases u₂ <;> simp [SingleQubitClifford.applyVec, hij]
    · by_cases hkj : k = j
      · subst hkj
        cases u₁ <;> cases u₂ <;> simp [SingleQubitClifford.applyVec, hij.symm]
      · cases u₁ <;> cases u₂ <;> simp [SingleQubitClifford.applyVec, hki, hkj]
  · by_cases hki : k = i
    · subst hki
      cases u₁ <;> cases u₂ <;> simp [SingleQubitClifford.applyVec, hij]
    · by_cases hkj : k = j
      · subst hkj
        cases u₁ <;> cases u₂ <;> simp [SingleQubitClifford.applyVec, hij.symm]
      · cases u₁ <;> cases u₂ <;> simp [SingleQubitClifford.applyVec, hki, hkj]

private def reduceControl : SingleQubitClifford → ControlGate × SingleQubitClifford
  | .id => (.id, .id)
  | .H => (.H, .id)
  | .S => (.id, .S)
  | .HS => (.sqrtX, .S)
  | .SH => (.H, .S)
  | .sqrtX => (.sqrtX, .id)

private def reduceTarget : SingleQubitClifford → TargetGate × SingleQubitClifford
  | .id => (.id, .id)
  | .H => (.H, .id)
  | .S => (.S, .id)
  | .HS => (.H, .sqrtX)
  | .SH => (.S, .sqrtX)
  | .sqrtX => (.id, .sqrtX)

private theorem reduceControl_spec {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (u : SingleQubitClifford) (v : PauliVec n) :
    conjCnot i j hij (u.applyVec i v) =
      (reduceControl u).2.applyVec i (conjCnot i j hij ((reduceControl u).1.applyVec i v)) := by
  cases u with
  | id => rfl
  | H => rfl
  | S => exact fig1a_conj i j hij v
  | HS => exact fig1b_conj i j hij v
  | SH => exact fig1c_conj i j hij v
  | sqrtX => rfl

private theorem reduceTarget_spec {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (u : SingleQubitClifford) (v : PauliVec n) :
    conjCnot i j hij (u.applyVec j v) =
      (reduceTarget u).2.applyVec j (conjCnot i j hij ((reduceTarget u).1.applyVec j v)) := by
  cases u with
  | id => rfl
  | H => rfl
  | S => rfl
  | HS => exact fig1e_conj i j hij v
  | SH => exact fig1f_conj i j hij v
  | sqrtX => exact fig1d_conj i j hij v

/-- **Completeness of `𝒟` (forward CNOT orientation, `main.tex:259-261`)**: every circuit of the
form `CNOT_{i,j} · (u₁^{(i)} ⊗ u₂^{(j)})` with arbitrary 1-qubit Cliffords `u₁, u₂` equals some
chunk `d ∈ 𝒟` followed by post-CNOT 1-qubit Cliffords `w₁^{(i)} ⊗ w₂^{(j)}`. -/
theorem chunk_completeness_forward {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (u₁ u₂ : SingleQubitClifford) :
    ∃ (d : Chunk) (w₁ w₂ : SingleQubitClifford), ∀ v : PauliVec n,
      conjCnot i j hij (u₁.applyVec i (u₂.applyVec j v)) =
        w₁.applyVec i (w₂.applyVec j (d.applyVec i j hij v)) := by
  let rc := reduceControl u₁
  let rt := reduceTarget u₂
  refine ⟨⟨rc.1, rt.1⟩, rc.2, rt.2, fun v => ?_⟩
  rw [reduceControl_spec i j hij u₁ (u₂.applyVec j v)]
  have hcomm : rc.1.applyVec i (u₂.applyVec j v) = u₂.applyVec j (rc.1.applyVec i v) := by
    cases hrc : rc.1 with
    | id => rfl
    | H => exact singleQubitClifford_comm_ne hij .H u₂ v
    | sqrtX => exact singleQubitClifford_comm_ne hij .sqrtX u₂ v
  rw [hcomm, reduceTarget_spec i j hij u₂ (rc.1.applyVec i v)]
  have hcomm2 : rc.1.applyVec i (rt.1.applyVec j v) = rt.1.applyVec j (rc.1.applyVec i v) := by
    have h1 : ∀ (c : ControlGate) (t : TargetGate),
        c.applyVec i (t.applyVec j v) = t.applyVec j (c.applyVec i v) := by
      intro c t
      cases c with
      | id => rfl
      | H =>
        cases t with
        | id => rfl
        | H => exact singleQubitClifford_comm_ne hij .H .H v
        | S => exact singleQubitClifford_comm_ne hij .H .S v
      | sqrtX =>
        cases t with
        | id => rfl
        | H => exact singleQubitClifford_comm_ne hij .sqrtX .H v
        | S => exact singleQubitClifford_comm_ne hij .sqrtX .S v
    exact h1 rc.1 rt.1
  rw [Chunk.applyVec, hcomm2]

private def composeHLeft : SingleQubitClifford → SingleQubitClifford
  | .id => .H
  | .H => .id
  | .S => .HS
  | .HS => .S
  | .SH => .sqrtX
  | .sqrtX => .SH

private theorem composeHLeft_applyVec {n : ℕ} (q : Fin n) (u : SingleQubitClifford)
    (v : PauliVec n) :
    (composeHLeft u).applyVec q v = conjH q (u.applyVec q v) := by
  cases u with
  | id => rfl
  | H => exact (conjH_involutive q v).symm
  | S => rfl
  | HS => exact (conjH_involutive q (conjS q v)).symm
  | SH => exact (conjH_conjS_conjH_eq_conjSqrtX q v).symm
  | sqrtX =>
    simp only [composeHLeft, SingleQubitClifford.applyVec]
    rw [← conjH_conjS_conjH_eq_conjSqrtX q v, conjH_involutive]

/-- **Completeness of `𝒟` for BOTH CNOT orientations**: even a reversed CNOT circuit
`CNOT_{j,i} · (u₁^{(i)} ⊗ u₂^{(j)})` has the exact same Pauli support action (and hence the same
`CLI` and `Score`) as one of the 9 forward chunks `d ∈ 𝒟` on `(i, j)`. -/
theorem chunk_completeness_both_orientations {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (u₁ u₂ : SingleQubitClifford) :
    ∃ d : Chunk, ∀ (v : PauliVec n) (k : Fin n),
      (conjCnot j i hij.symm (u₁.applyVec i (u₂.applyVec j v))).isNonId k =
        (d.applyVec i j hij v).isNonId k := by
  obtain ⟨d, w₁, w₂, hspec⟩ :=
    chunk_completeness_forward i j hij (composeHLeft u₁) (composeHLeft u₂)
  refine ⟨d, fun v k => ?_⟩
  rw [cnot_reverse_conj i j hij]
  have h1 : conjH j (u₁.applyVec i (u₂.applyVec j v)) =
      u₁.applyVec i (conjH j (u₂.applyVec j v)) :=
    singleQubitClifford_comm_ne hij.symm .H u₁ (u₂.applyVec j v)
  rw [h1, ← composeHLeft_applyVec j u₂ v,
    ← composeHLeft_applyVec i u₁ ((composeHLeft u₂).applyVec j v), hspec v]
  change (SingleQubitClifford.H.applyVec i (SingleQubitClifford.H.applyVec j
    (w₁.applyVec i (w₂.applyVec j (d.applyVec i j hij v))))).isNonId k = _
  rw [SingleQubitClifford.applyVec_isNonId i .H, SingleQubitClifford.applyVec_isNonId j .H,
    SingleQubitClifford.applyVec_isNonId i w₁, SingleQubitClifford.applyVec_isNonId j w₂]

end Papers.arxiv_2404_03280
