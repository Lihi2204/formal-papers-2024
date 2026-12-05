module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Laura Mančinska,
   Manaswi Paraashar, "Quantum Advantage with Faulty Oracle", arXiv:2411.04931,
   https://arxiv.org/abs/2411.04931. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Quantum Advantage with Faulty Oracle

This module formalizes Section 3 (Preliminaries) of David Rasmussen Lolck, Laura Mančinska,
and Manaswi Paraashar, *Quantum Advantage with Faulty Oracle* (`arXiv:2411.04931`):

- Single-qubit states `ketPlus` and `angleState`, clockwise rotation `rotUnitary` (`R_θ`),
  and Pauli-X reflection `pauliXUnitary`.
- Ideal and faulty query oracles for Boolean and multi-bit functions (`boolOracleUnitary`,
  `multiOracleUnitary`, `faultyBoolOracleUnitary`, `faultyMultiOracleUnitary`, and the
  channel-level `faultyOracleChannel`), plus the noise-padding reduction from any error
  rate `p ≤ 1 / 2` to `p = 1 / 2`.
- Definition 3.1 (`absAngleDiff`, `Φ`), Observation 3.2 (`obs:replace-angle-difference`),
  Observation 3.3 (`obs:oracle-action`), and Lemma 3.4 (`lem:dist-to-trace-dist`).
-/

public section

namespace Papers.arxiv_2411_04931

open Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Single-qubit real-plane states, rotations, and Pauli-X -/

/-- The `|+⟩ = (|0⟩ + |1⟩) / √2` qubit state. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ => ((Real.sqrt 2)⁻¹ : ℂ)

/-- Real unit qubit state at clockwise angle `α` from `|+⟩`, namely
`cos(π/4 - α)|0⟩ + sin(π/4 - α)|1⟩`. -/
noncomputable def angleState (α : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then (Real.sin (Real.pi / 4 - α) : ℂ) else (Real.cos (Real.pi / 4 - α) : ℂ)

@[simp]
theorem angleState_apply_false (α : ℝ) :
    (angleState α).ofLp false = (Real.cos (Real.pi / 4 - α) : ℂ) := by rfl

@[simp]
theorem angleState_apply_true (α : ℝ) :
    (angleState α).ofLp true = (Real.sin (Real.pi / 4 - α) : ℂ) := by rfl

@[simp]
theorem ketPlus_apply (b : Bool) : (ketPlus).ofLp b = ((Real.sqrt 2)⁻¹ : ℂ) := by rfl

theorem angleState_zero : angleState 0 = ketPlus := by
  have hsq : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), eq_comm,
      inv_mul_eq_iff_eq_mul₀ (by positivity : Real.sqrt 2 ≠ 0),
      Real.mul_self_sqrt (by norm_num)]
  ext b
  cases b <;>
    simp only [angleState_apply_false, angleState_apply_true, ketPlus_apply, sub_zero,
      Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    exact_mod_cast hsq

theorem angleState_pi_div_four : angleState (Real.pi / 4) = ket false := by
  ext b
  cases b <;> simp [ket_apply]

theorem angleState_neg_pi_div_four : angleState (-(Real.pi / 4)) = ket true := by
  ext b
  cases b
  · simp only [angleState_apply_false, ket_apply, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
    have h : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
    rw [h, Real.cos_pi_div_two, Complex.ofReal_zero]
  · simp only [angleState_apply_true, ket_apply, ↓reduceIte, sub_neg_eq_add]
    have h : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
    rw [h, Real.sin_pi_div_two, Complex.ofReal_one]

theorem norm_angleState (α : ℝ) : ‖angleState α‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fintype.sum_bool, angleState_apply_true, angleState_apply_false, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq, Real.sqrt_one]

theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [← angleState_zero]
  exact norm_angleState 0

theorem inner_angleState (α β : ℝ) :
    inner ℂ (angleState α) (angleState β) = (Real.cos (α - β) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
  simp only [Pi.star_apply, angleState_apply_true, angleState_apply_false, Complex.star_def,
    Complex.conj_ofReal]
  norm_cast
  have hcos := Real.cos_sub (Real.pi / 4 - β) (Real.pi / 4 - α)
  have harg : (Real.pi / 4 - β) - (Real.pi / 4 - α) = α - β := by ring
  rw [harg] at hcos
  linarith

/-- Clockwise 2D rotation matrix `R_θ = [[cos θ, sin θ], [-sin θ, cos θ]]` (`main.tex:492-495`). -/
noncomputable def rotMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | false, false => (Real.cos θ : ℂ)
    | false, true  => (Real.sin θ : ℂ)
    | true,  false => -(Real.sin θ : ℂ)
    | true,  true  => (Real.cos θ : ℂ)

@[simp]
theorem rotMatrix_false_false (θ : ℝ) : rotMatrix θ false false = (Real.cos θ : ℂ) := by rfl

@[simp]
theorem rotMatrix_false_true (θ : ℝ) : rotMatrix θ false true = (Real.sin θ : ℂ) := by rfl

@[simp]
theorem rotMatrix_true_false (θ : ℝ) : rotMatrix θ true false = -(Real.sin θ : ℂ) := by rfl

@[simp]
theorem rotMatrix_true_true (θ : ℝ) : rotMatrix θ true true = (Real.cos θ : ℂ) := by rfl

theorem rotMatrix_zero : rotMatrix 0 = 1 := by
  ext i j
  cases i <;> cases j <;> simp [rotMatrix]

theorem rotMatrix_mul (α β : ℝ) : rotMatrix α * rotMatrix β = rotMatrix (α + β) := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, rotMatrix_false_false, rotMatrix_false_true,
      rotMatrix_true_false, rotMatrix_true_true] <;>
    norm_cast <;>
    simp only [Real.cos_add, Real.sin_add] <;>
    ring

theorem rotMatrix_conjTranspose (θ : ℝ) : (rotMatrix θ)ᴴ = rotMatrix (-θ) := by
  ext i j
  cases i <;> cases j <;>
    simp only [conjTranspose_apply, rotMatrix_false_false, rotMatrix_false_true,
      rotMatrix_true_false, rotMatrix_true_true, star_neg, Complex.star_def,
      Complex.conj_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_neg]

theorem rotMatrix_mem_unitaryGroup (θ : ℝ) : rotMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, rotMatrix_conjTranspose, rotMatrix_mul,
    add_neg_cancel, rotMatrix_zero]

/-- Clockwise rotation `R_θ` as an element of `unitaryGroup Bool ℂ`. -/
noncomputable def rotUnitary (θ : ℝ) : unitaryGroup Bool ℂ :=
  ⟨rotMatrix θ, rotMatrix_mem_unitaryGroup θ⟩

@[simp]
theorem coe_rotUnitary (θ : ℝ) : (rotUnitary θ : Matrix Bool Bool ℂ) = rotMatrix θ := by rfl

theorem rotUnitary_zero : rotUnitary 0 = 1 := Subtype.ext rotMatrix_zero

theorem rotUnitary_mul (α β : ℝ) : rotUnitary α * rotUnitary β = rotUnitary (α + β) :=
  Subtype.ext (rotMatrix_mul α β)

theorem rotUnitary_pow (θ : ℝ) (k : ℕ) : rotUnitary θ ^ k = rotUnitary (k * θ) := by
  induction k with
  | zero => simp [rotUnitary_zero]
  | succ k ih =>
    rw [pow_succ, ih, rotUnitary_mul]
    congr 1
    push_cast
    ring

/-- Clockwise rotation `R_θ` acting as a unitary operator on `EuclideanSpace ℂ Bool`. -/
noncomputable def rotOp (θ : ℝ) : EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  unitaryEquiv (rotUnitary θ)

theorem rotOp_eq_unitaryEquiv (θ : ℝ) : rotOp θ = unitaryEquiv (rotUnitary θ) := by rfl

theorem rotOp_zero (φ : EuclideanSpace ℂ Bool) : rotOp 0 φ = φ := by
  rw [rotOp_eq_unitaryEquiv, rotUnitary_zero, unitaryEquiv_one]

theorem rotOp_comp (α β : ℝ) (φ : EuclideanSpace ℂ Bool) :
    rotOp α (rotOp β φ) = rotOp (α + β) φ := by
  rw [rotOp_eq_unitaryEquiv, rotOp_eq_unitaryEquiv, rotOp_eq_unitaryEquiv, ← unitaryEquiv_mul,
    rotUnitary_mul]

theorem rotOp_angleState (θ α : ℝ) : rotOp θ (angleState α) = angleState (α + θ) := by
  ext b
  rw [rotOp, unitaryEquiv_apply, coe_rotUnitary]
  cases b
  · simp only [mulVec, dotProduct, Fintype.sum_bool, rotMatrix_false_false, rotMatrix_false_true,
      angleState_apply_false, angleState_apply_true]
    norm_cast
    have hcos := Real.cos_sub (Real.pi / 4 - α) θ
    have harg : (Real.pi / 4 - α) - θ = Real.pi / 4 - (α + θ) := by ring
    rw [harg] at hcos
    linarith
  · simp only [mulVec, dotProduct, Fintype.sum_bool, rotMatrix_true_false, rotMatrix_true_true,
      angleState_apply_false, angleState_apply_true]
    norm_cast
    have hsin := Real.sin_sub (Real.pi / 4 - α) θ
    have harg : (Real.pi / 4 - α) - θ = Real.pi / 4 - (α + θ) := by ring
    rw [harg] at hsin
    linarith

theorem rotOp_ket_false : rotOp (-(Real.pi / 4)) (ket false) = ketPlus := by
  rw [← angleState_pi_div_four, rotOp_angleState, add_neg_cancel, angleState_zero]

theorem rotOp_ketPlus : rotOp (-(Real.pi / 4)) ketPlus = ket true := by
  rw [← angleState_zero, rotOp_angleState, zero_add, angleState_neg_pi_div_four]

/-- Single-qubit Pauli-X matrix swapping `|0⟩` and `|1⟩`. -/
def pauliXMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = !j then 1 else 0

@[simp]
theorem pauliXMatrix_apply (i j : Bool) :
    pauliXMatrix i j = if i = !j then 1 else 0 := by rfl

theorem pauliXMatrix_conjTranspose : pauliXMatrixᴴ = pauliXMatrix := by
  ext i j
  cases i <;> cases j <;> simp [pauliXMatrix]

theorem pauliXMatrix_mul_self : pauliXMatrix * pauliXMatrix = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, pauliXMatrix]

theorem pauliXMatrix_mem_unitaryGroup : pauliXMatrix ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, pauliXMatrix_conjTranspose,
    pauliXMatrix_mul_self]

/-- Single-qubit Pauli-X gate in `unitaryGroup Bool ℂ`. -/
def pauliXUnitary : unitaryGroup Bool ℂ :=
  ⟨pauliXMatrix, pauliXMatrix_mem_unitaryGroup⟩

@[simp]
theorem coe_pauliXUnitary : (pauliXUnitary : Matrix Bool Bool ℂ) = pauliXMatrix := by rfl

theorem pauliXUnitary_mul_self : pauliXUnitary * pauliXUnitary = 1 :=
  Subtype.ext pauliXMatrix_mul_self

/-- Pauli-X acting as a unitary operator on `EuclideanSpace ℂ Bool`. -/
noncomputable def pauliXOp : EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  unitaryEquiv pauliXUnitary

theorem pauliXOp_eq_unitaryEquiv : pauliXOp = unitaryEquiv pauliXUnitary := by rfl

@[simp]
theorem pauliXOp_apply (φ : EuclideanSpace ℂ Bool) (b : Bool) :
    (pauliXOp φ).ofLp b = φ.ofLp (!b) := by
  rw [pauliXOp, unitaryEquiv_apply, coe_pauliXUnitary]
  cases b <;> simp [mulVec, dotProduct, pauliXMatrix]

theorem pauliXOp_ket (b : Bool) : pauliXOp (ket b) = ket (!b) := by
  ext b'
  cases b <;> cases b' <;> simp [ket_apply]

/-- Pauli-X acts as reflection across `|+⟩`: `X|φ⟩ = 2⟨+|φ⟩|+⟩ - |φ⟩`. -/
theorem pauliXOp_eq_reflection_ketPlus (φ : EuclideanSpace ℂ Bool) :
    pauliXOp φ = (2 * inner ℂ ketPlus φ) • ketPlus - φ := by
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    simp
  have h2 : (2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = 1 := by
    rw [hsqrt]
    norm_num
  ext b
  rw [pauliXOp_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ketPlus_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool, Pi.star_apply,
    Complex.star_def, map_inv₀, Complex.conj_ofReal]
  cases b <;> simp only [Bool.not_false, Bool.not_true] <;>
    linear_combination -(φ.ofLp false + φ.ofLp true) * h2

theorem pauliXOp_angleState (α : ℝ) : pauliXOp (angleState α) = angleState (-α) := by
  ext b
  rw [pauliXOp_apply]
  cases b
  · simp only [Bool.not_false, angleState_apply_true, angleState_apply_false, sub_neg_eq_add]
    norm_cast
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    ring
  · simp only [Bool.not_true, angleState_apply_false, angleState_apply_true, sub_neg_eq_add]
    norm_cast
    rw [← Real.sin_pi_div_two_sub]
    congr 1
    ring

/-! ### Ideal and faulty quantum query oracles -/

/-- Bitwise XOR on bitstrings `Fin m → Bool`. -/
def bitXor {m : ℕ} (b c : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (b i) (c i)

@[simp]
theorem bitXor_apply {m : ℕ} (b c : Fin m → Bool) (i : Fin m) :
    bitXor b c i = xor (b i) (c i) := by rfl

theorem bitXor_involutive {m : ℕ} (c : Fin m → Bool) (b : Fin m → Bool) :
    bitXor (bitXor b c) c = b := by
  ext i
  simp [bitXor]

/-- All-zero `m`-bit string `0^m`. -/
def zeroBits (m : ℕ) : Fin m → Bool := fun _ => false

@[simp]
theorem zeroBits_apply (m : ℕ) (i : Fin m) : zeroBits m i = false := by rfl

/-- Ideal Boolean oracle matrix `O_f |z, b⟩ = |z, b ⊕ f(z)⟩` (`main.tex:417`). -/
def boolOracleMatrix {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Matrix ((Fin n → Bool) × Bool) ((Fin n → Bool) × Bool) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2 = xor q.2 (f q.1) then 1 else 0

theorem boolOracleMatrix_conjTranspose {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (boolOracleMatrix f)ᴴ = boolOracleMatrix f := by
  ext ⟨z₁, b₁⟩ ⟨z₂, b₂⟩
  simp only [conjTranspose_apply, boolOracleMatrix, Matrix.of_apply]
  by_cases hz : z₁ = z₂
  · subst hz
    cases b₁ <;> cases b₂ <;> cases f z₁ <;> simp
  · have hz' : z₂ ≠ z₁ := Ne.symm hz
    simp [hz, hz']

theorem boolOracleMatrix_mul_self {n : ℕ} (f : (Fin n → Bool) → Bool) :
    boolOracleMatrix f * boolOracleMatrix f = 1 := by
  ext ⟨z₁, b₁⟩ ⟨z₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [boolOracleMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single z₂]
  · simp only [Fintype.sum_bool]
    by_cases hz : z₁ = z₂
    · subst hz
      cases b₁ <;> cases b₂ <;> cases f z₁ <;> simp
    · simp [hz]
  · intro z _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ z₂) h

theorem boolOracleMatrix_mem_unitaryGroup {n : ℕ} (f : (Fin n → Bool) → Bool) :
    boolOracleMatrix f ∈ unitaryGroup ((Fin n → Bool) × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, boolOracleMatrix_conjTranspose,
    boolOracleMatrix_mul_self]

/-- Ideal Boolean oracle `O_f` as an element of `unitaryGroup`. -/
def boolOracleUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) :
    unitaryGroup ((Fin n → Bool) × Bool) ℂ :=
  ⟨boolOracleMatrix f, boolOracleMatrix_mem_unitaryGroup f⟩

/-- Ideal Boolean oracle `O_f` as a linear isometry equivalence. -/
noncomputable def boolOracleOp {n : ℕ} (f : (Fin n → Bool) → Bool) :
    EuclideanSpace ℂ ((Fin n → Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin n → Bool) × Bool) :=
  unitaryEquiv (boolOracleUnitary f)

theorem boolOracleOp_eq_unitaryEquiv {n : ℕ} (f : (Fin n → Bool) → Bool) :
    boolOracleOp f = unitaryEquiv (boolOracleUnitary f) := by rfl

theorem boolOracleOp_apply {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ψ : EuclideanSpace ℂ ((Fin n → Bool) × Bool)) (z : Fin n → Bool) (b : Bool) :
    (boolOracleOp f ψ).ofLp (z, b) = ψ.ofLp (z, xor b (f z)) := by
  rw [boolOracleOp, unitaryEquiv_apply]
  change (boolOracleMatrix f *ᵥ ψ.ofLp) (z, b) = _
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · simp only [Fintype.sum_bool, boolOracleMatrix, Matrix.of_apply]
    cases b <;> cases f z <;> simp
  · intro z' _ hne
    have hne' : z ≠ z' := Ne.symm hne
    simp [boolOracleMatrix, hne']
  · intro h
    exact absurd (Finset.mem_univ z) h

theorem boolOracleOp_prodState_ket {n : ℕ} (f : (Fin n → Bool) → Bool)
    (z : Fin n → Bool) (φ : EuclideanSpace ℂ Bool) :
    boolOracleOp f (prodState (ket z) φ) =
      prodState (ket z) (if f z then pauliXOp φ else φ) := by
  ext ⟨z', b⟩
  rw [boolOracleOp_apply, prodState_apply, prodState_apply]
  by_cases hz : z' = z
  · subst hz
    cases hf : f z' <;> simp [ket_apply]
  · simp [ket_apply, hz]

/-- Single-call realization of the Boolean faulty oracle `O_{f,p}`: applies `O_f` if `c = true`
and identity `I` if `c = false` (`main.tex:449-452`). -/
def faultyBoolOracleUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) (c : Bool) :
    unitaryGroup ((Fin n → Bool) × Bool) ℂ :=
  if c then boolOracleUnitary f else 1

@[simp]
theorem faultyBoolOracleUnitary_true {n : ℕ} (f : (Fin n → Bool) → Bool) :
    faultyBoolOracleUnitary f true = boolOracleUnitary f := by rfl

@[simp]
theorem faultyBoolOracleUnitary_false {n : ℕ} (f : (Fin n → Bool) → Bool) :
    faultyBoolOracleUnitary f false = 1 := by rfl

/-- Single-call realization of the Boolean faulty oracle as a linear isometry equivalence. -/
noncomputable def faultyBoolOracleOp {n : ℕ} (f : (Fin n → Bool) → Bool) (c : Bool) :
    EuclideanSpace ℂ ((Fin n → Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin n → Bool) × Bool) :=
  unitaryEquiv (faultyBoolOracleUnitary f c)

theorem faultyBoolOracleOp_eq_unitaryEquiv {n : ℕ} (f : (Fin n → Bool) → Bool) (c : Bool) :
    faultyBoolOracleOp f c = unitaryEquiv (faultyBoolOracleUnitary f c) := by rfl

/-- Ideal multi-bit oracle matrix `O_f |z, b⟩ = |z, b ⊕ f(z)⟩` for `f : {0,1}^n → {0,1}^m`
(`main.tex:417`). -/
def multiOracleMatrix {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2 = bitXor q.2 (f q.1) then 1 else 0

theorem multiOracleMatrix_conjTranspose {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    (multiOracleMatrix f)ᴴ = multiOracleMatrix f := by
  ext ⟨z₁, b₁⟩ ⟨z₂, b₂⟩
  simp only [conjTranspose_apply, multiOracleMatrix, Matrix.of_apply]
  by_cases hz : z₁ = z₂
  · subst hz
    have hiff : (b₂ = bitXor b₁ (f z₁)) ↔ (b₁ = bitXor b₂ (f z₁)) := by
      constructor <;> rintro rfl <;> exact (bitXor_involutive (f z₁) _).symm
    by_cases hb : b₁ = bitXor b₂ (f z₁)
    · rw [ite_eq_left ⟨rfl, hiff.mpr hb⟩, ite_eq_left ⟨rfl, hb⟩, star_one]
    · rw [ite_eq_right (fun h => hb (hiff.mp h.2)), ite_eq_right (fun h => hb h.2), star_zero]
  · have hz' : z₂ ≠ z₁ := Ne.symm hz
    rw [ite_eq_right (fun h => hz' h.1), ite_eq_right (fun h => hz h.1), star_zero]

theorem multiOracleMatrix_mul_self {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    multiOracleMatrix f * multiOracleMatrix f = 1 := by
  ext ⟨z₁, b₁⟩ ⟨z₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [multiOracleMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single z₂]
  · rw [Finset.sum_eq_single (bitXor b₂ (f z₂))]
    · by_cases hz : z₁ = z₂
      · subst hz
        rw [bitXor_involutive]
        by_cases h : b₁ = b₂
        · subst h; simp
        · simp [h]
      · simp [hz]
    · intro b _ hbne
      simp [hbne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ z₂) h

theorem multiOracleMatrix_mem_unitaryGroup {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    multiOracleMatrix f ∈ unitaryGroup ((Fin n → Bool) × (Fin m → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, multiOracleMatrix_conjTranspose,
    multiOracleMatrix_mul_self]

/-- Ideal multi-bit oracle `O_f` as an element of `unitaryGroup`. -/
def multiOracleUnitary {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    unitaryGroup ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
  ⟨multiOracleMatrix f, multiOracleMatrix_mem_unitaryGroup f⟩

theorem multiOracleUnitary_apply {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool))
    (p q : (Fin n → Bool) × (Fin m → Bool)) :
    (multiOracleUnitary f : Matrix _ _ ℂ) p q =
      if p.1 = q.1 ∧ p.2 = bitXor q.2 (f q.1) then 1 else 0 := by rfl

/-- Ideal multi-bit oracle `O_f` as a linear isometry equivalence. -/
noncomputable def multiOracleOp {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin m → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → Bool) × (Fin m → Bool)) :=
  unitaryEquiv (multiOracleUnitary f)

theorem multiOracleOp_eq_unitaryEquiv {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    multiOracleOp f = unitaryEquiv (multiOracleUnitary f) := by rfl

theorem multiOracleOp_apply {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool))
    (ψ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin m → Bool)))
    (z : Fin n → Bool) (b : Fin m → Bool) :
    (multiOracleOp f ψ).ofLp (z, b) = ψ.ofLp (z, bitXor b (f z)) := by
  rw [multiOracleOp, unitaryEquiv_apply]
  change (multiOracleMatrix f *ᵥ ψ.ofLp) (z, b) = _
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single (bitXor b (f z))]
    · simp [multiOracleMatrix, bitXor_involutive]
    · intro b' _ hbne
      have hne : b ≠ bitXor b' (f z) := by
        intro h
        apply hbne
        rw [h, bitXor_involutive]
      simp [multiOracleMatrix, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z' _ hne
    have hne' : z ≠ z' := Ne.symm hne
    simp [multiOracleMatrix, hne']
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- Single-call realization of the multi-bit faulty oracle `O_{f,p}`. -/
def faultyMultiOracleUnitary {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) (c : Bool) :
    unitaryGroup ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
  if c then multiOracleUnitary f else 1

@[simp]
theorem faultyMultiOracleUnitary_true {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    faultyMultiOracleUnitary f true = multiOracleUnitary f := by rfl

@[simp]
theorem faultyMultiOracleUnitary_false {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    faultyMultiOracleUnitary f false = 1 := by rfl

/-- The faulty oracle quantum channel `O_{f,p}(ρ) = (1 - p) O_f ρ O_f† + p ρ` on density matrices
(`main.tex:431-435`). -/
noncomputable def faultyOracleChannel {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) (p : ℝ) :
    Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ →ₗ[ℂ]
      Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
  ((1 - p : ℝ) : ℂ) • densityConj (multiOracleUnitary f : Matrix _ _ ℂ) +
    (p : ℂ) • LinearMap.id

@[simp]
theorem faultyOracleChannel_apply {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) (p : ℝ)
    (ρ : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ) :
    faultyOracleChannel f p ρ =
      ((1 - p : ℝ) : ℂ) • densityConj (multiOracleUnitary f : Matrix _ _ ℂ) ρ + (p : ℂ) • ρ := by
  rfl

/-- Noise-padding reduction (`main.tex:555-556`): for any known error rate `0 ≤ p ≤ 1/2`,
skipping the call to `O_{f,p}` with probability `r = 1 - 1 / (2 (1 - p)) ∈ [0, 1/2]`
and calling `O_{f,p}` with probability `1 - r` yields the exact channel `O_{f, 1/2}`. -/
theorem noisePadding_faultyOracleChannel {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (ρ : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ) :
    let r : ℝ := 1 - (2 * (1 - p))⁻¹
    0 ≤ r ∧ r ≤ 1 / 2 ∧
      ((1 - r : ℝ) : ℂ) • faultyOracleChannel f p ρ + (r : ℂ) • ρ =
        faultyOracleChannel f (1 / 2) ρ := by
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have h2p : (1 : ℝ) ≤ 2 * (1 - p) := by linarith
  have hinv_le : (2 * (1 - p))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2p
  have hinv_ge : (1 / 2 : ℝ) ≤ (2 * (1 - p))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [faultyOracleChannel_apply, faultyOracleChannel_apply, smul_add, smul_smul, smul_smul,
    add_assoc, ← add_smul]
  have hc1 : ((1 - (1 - (2 * (1 - p))⁻¹) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) =
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) := by
    norm_cast
    have hne : 1 - p ≠ 0 := ne_of_gt h1p
    field_simp
    ring
  have hc2 : ((1 - (1 - (2 * (1 - p))⁻¹) : ℝ) : ℂ) * (p : ℂ) +
      ((1 - (2 * (1 - p))⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    norm_cast
    have hne : 1 - p ≠ 0 := ne_of_gt h1p
    field_simp
    ring
  rw [hc1, hc2]

/-! ### Definition 3.1, Observation 3.2, Observation 3.3, and Lemma 3.4 -/

/-- **Definition 3.1 (Absolute Angle Difference, `main.tex:460-465`)**:
`Φ(u, v) = |arccos(Re ⟨u, v⟩)| ∈ [0, π]`. On states `|z, φ⟩, |z, ψ⟩` with real amplitudes,
`Re ⟨z, φ | z, ψ⟩ = ⟨φ | ψ⟩`, matching the paper verbatim. -/
noncomputable def absAngleDiff {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) : ℝ :=
  |Real.arccos (inner ℂ u v).re|

theorem absAngleDiff_eq_arccos {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    absAngleDiff u v = Real.arccos (inner ℂ u v).re :=
  abs_of_nonneg (Real.arccos_nonneg _)

theorem absAngleDiff_mem_Icc {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    absAngleDiff u v ∈ Set.Icc 0 Real.pi := by
  rw [absAngleDiff_eq_arccos]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem absAngleDiff_prodState_ket {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (φ ψ : EuclideanSpace ℂ κ) :
    absAngleDiff (prodState (ket z) φ) (prodState (ket z) ψ) = absAngleDiff φ ψ := by
  unfold absAngleDiff
  rw [inner_prodState, inner_self_eq_norm_sq_to_K, norm_ket]
  simp

theorem absAngleDiff_angleState {α β : ℝ} (h : |α - β| ≤ Real.pi) :
    absAngleDiff (angleState α) (angleState β) = |α - β| := by
  rw [absAngleDiff_eq_arccos, inner_angleState, Complex.ofReal_re, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) h]

/-- **Observation 3.2 (`obs:replace-angle-difference`, `main.tex:468-472`)**:
For unit vectors `u, v` (and in particular real-amplitude states `|z, φ⟩, |z, ψ⟩`),
`‖u - v‖ ≤ Φ(u, v)`. -/
theorem norm_sub_le_absAngleDiff {ι : Type*} [Fintype ι] {u v : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ≤ absAngleDiff u v := by
  rw [absAngleDiff_eq_arccos]
  set r : ℝ := (inner ℂ u v).re
  have hr_abs : |r| ≤ 1 := by
    calc |r| = |(inner ℂ u v).re| := rfl
      _ ≤ ‖inner ℂ u v‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  set θ : ℝ := Real.arccos r
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg r
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi r
  have hcos : Real.cos θ = r := Real.cos_arccos (abs_le.mp hr_abs).1 (abs_le.mp hr_abs).2
  have hsq : ‖u - v‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hu, hv]
    have hre : RCLike.re (inner ℂ u v) = Real.cos θ := hcos.symm
    rw [hre]
    have htrig : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
      linarith
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  have hnorm_eq : ‖u - v‖ = 2 * Real.sin (θ / 2) := by
    nlinarith [norm_nonneg (u - v)]
  linarith

/-- Bipartite specialization of Observation 3.2 (`obs:replace-angle-difference`, `main.tex:468-472`)
matching the exact `|z, φ⟩, |z, ψ⟩` statement in the paper. -/
theorem norm_prodState_ket_sub_le_absAngleDiff {n : ℕ} (z : Fin n → Bool)
    {φ ψ : EuclideanSpace ℂ Bool} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖prodState (ket z) φ - prodState (ket z) ψ‖ ≤
      absAngleDiff (prodState (ket z) φ) (prodState (ket z) ψ) :=
  norm_sub_le_absAngleDiff (by rw [norm_prodState, norm_ket, hφ, mul_one])
    (by rw [norm_prodState, norm_ket, hψ, mul_one])

/-- **Observation 3.3 (`obs:oracle-action`, `main.tex:480-487`)**:
For any `φ ∈ ℂ²` and `z ∈ {0,1}^n`, each realization `c` of the faulty oracle `O_{f,p}` acts on
`|z, φ⟩` as:
- the identity whenever `f(z) = false`, regardless of `c`;
- reflection across `|z, +⟩` when `f(z) = true` and `c = true` (which occurs with probability
  `1 - p`), and the identity when `c = false` (probability `p`). -/
theorem faultyBoolOracleOp_action {n : ℕ} (f : (Fin n → Bool) → Bool)
    (z : Fin n → Bool) (φ : EuclideanSpace ℂ Bool) (c : Bool) :
    (f z = false → faultyBoolOracleOp f c (prodState (ket z) φ) = prodState (ket z) φ) ∧
    (f z = true →
      faultyBoolOracleOp f true (prodState (ket z) φ) =
        prodState (ket z) ((2 * inner ℂ ketPlus φ) • ketPlus - φ) ∧
      faultyBoolOracleOp f false (prodState (ket z) φ) = prodState (ket z) φ) := by
  refine ⟨fun hf0 => ?_, fun hf1 => ⟨?_, ?_⟩⟩
  · cases c
    · simp [faultyBoolOracleOp, faultyBoolOracleUnitary, unitaryEquiv_one]
    · change boolOracleOp f (prodState (ket z) φ) = prodState (ket z) φ
      rw [boolOracleOp_prodState_ket, hf0, ite_eq_right Bool.false_ne_true]
  · change boolOracleOp f (prodState (ket z) φ) = _
    rw [boolOracleOp_prodState_ket, hf1, ite_eq_left rfl, pauliXOp_eq_reflection_ketPlus]
  · simp [faultyBoolOracleOp, faultyBoolOracleUnitary, unitaryEquiv_one]

/-- Helper: the root fidelity of two pure states `|φ⟩⟨φ|` and `|ψ⟩⟨ψ|` equals `‖⟨φ, ψ⟩‖`. -/
private theorem rootFidelity_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    rootFidelity (pureState φ) (pureState ψ) = ‖inner ℂ φ ψ‖ := by
  have hPφ : CFC.sqrt (pureState φ) = pureState φ := by
    have hidem : pureState φ * pureState φ = pureState φ :=
      pureState_mul_self_of_norm_eq_one φ hφ
    have hnn : (0 : Matrix ι ι ℂ) ≤ pureState φ := (posSemidef_pureState φ).nonneg
    exact (CFC.sqrt_eq_iff (pureState φ) (pureState φ) hnn hnn).mpr hidem
  have hPψ : CFC.sqrt (pureState ψ) = pureState ψ := by
    have hidem : pureState ψ * pureState ψ = pureState ψ :=
      pureState_mul_self_of_norm_eq_one ψ hψ
    have hnn : (0 : Matrix ι ι ℂ) ≤ pureState ψ := (posSemidef_pureState ψ).nonneg
    exact (CFC.sqrt_eq_iff (pureState ψ) (pureState ψ) hnn hnn).mpr hidem
  unfold rootFidelity
  rw [hPφ, hPψ]
  have hprod : pureState φ * pureState ψ =
      (inner ℂ φ ψ) • Matrix.vecMulVec φ.ofLp (star ψ.ofLp) := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.star_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hprod, Matrix.traceNorm_smul]
  have hvec_norm : (Matrix.vecMulVec φ.ofLp (star ψ.ofLp)).traceNorm = 1 := by
    have hH : (Matrix.vecMulVec φ.ofLp (star ψ.ofLp))ᴴ * Matrix.vecMulVec φ.ofLp (star ψ.ofLp) =
        pureState ψ := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        pureState_apply, star_mul', star_star]
      have hsum : ∑ k : ι, star (φ.ofLp k) * φ.ofLp k = 1 := by
        have h := trace_pureState φ
        rw [hφ, one_pow, Complex.ofReal_one] at h
        simpa only [Matrix.trace, Matrix.diag_apply, pureState_apply, mul_comm] using h
      calc ∑ k : ι, star (φ.ofLp k) * ψ.ofLp i * (φ.ofLp k * star (ψ.ofLp j))
          = ψ.ofLp i * star (ψ.ofLp j) * ∑ k : ι, star (φ.ofLp k) * φ.ofLp k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hsum, mul_one]
    unfold Matrix.traceNorm
    rw [hH, hPψ, trace_pureState, hψ]
    simp
  rw [hvec_norm, mul_one]

/-- Pure-state trace distance formula (`main.tex:503`):
`T(|φ⟩⟨φ|, |ψ⟩⟨ψ|) = √(1 - |⟨φ, ψ⟩|²)` for normalized pure states. -/
theorem traceDistance_pureState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState φ) (pureState ψ) = Real.sqrt (1 - ‖inner ℂ φ ψ‖ ^ 2) := by
  have hle : traceDistance (pureState φ) (pureState ψ) ≤ Real.sqrt (1 - ‖inner ℂ φ ψ‖ ^ 2) := by
    rw [← rootFidelity_pureState hφ hψ]
    exact traceDistance_le_sqrt_one_sub_rootFidelity_sq
      (isDensityMatrix_pureState hφ) (isDensityMatrix_pureState hψ)
  refine le_antisymm hle ?_
  -- Lower bound via explicit Hermitian unitary/test matrix on span{φ, ψ}:
  -- If ‖⟨φ, ψ⟩‖ = 1 then RHS = 0 ≤ traceDistance; otherwise construct orthonormal e₁, e₂.
  set c : ℂ := inner ℂ φ ψ
  have hc_le : ‖c‖ ≤ 1 := by
    calc ‖c‖ ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm φ ψ
      _ = 1 := by rw [hφ, hψ, mul_one]
  by_cases h1 : ‖c‖ = 1
  · rw [h1, one_pow, sub_self, Real.sqrt_zero]
    exact traceDistance_nonneg _ _
  have hc_lt : ‖c‖ < 1 := lt_of_le_of_ne hc_le h1
  have hden_pos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  -- Let Δ = pureState φ - pureState ψ. Show Δ * Δ = (1 - ‖c‖²) • (P_span), or directly use
  -- `re_trace_conjTranspose_mul_le_traceNorm` with an explicit unitary U!
  -- Even simpler: compute (pureState φ - pureState ψ) ^ 2 and apply Hermitian spectral theorem.
  let Δ : Matrix ι ι ℂ := pureState φ - pureState ψ
  have hΔH : Δ.IsHermitian :=
    (posSemidef_pureState φ).isHermitian.sub (posSemidef_pureState ψ).isHermitian
  -- Consider v = ψ - c • φ, orthogonal to φ with ‖v‖² = 1 - ‖c‖².
  let v : EuclideanSpace ℂ ι := ψ - c • φ
  have hv_inner : inner ℂ φ v = 0 := by
    rw [show v = ψ - c • φ from rfl, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hφ]
    simp [c]
  have hv_norm_sq : ‖v‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    rw [show v = ψ - c • φ from rfl, norm_sub_sq (𝕜 := ℂ), hψ, norm_smul, hφ, mul_one,
      inner_smul_right]
    have hsymm : inner ℂ ψ φ = starRingEnd ℂ c := by simp [c, inner_conj_symm]
    rw [hsymm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change 1 ^ 2 - 2 * ((‖c‖ ^ 2 : ℝ) : ℂ).re + ‖c‖ ^ 2 = 1 - ‖c‖ ^ 2
    rw [Complex.ofReal_re]
    ring
  have hv_pos : 0 < ‖v‖ := by
    by_contra h
    push Not at h
    have h0 : ‖v‖ = 0 := le_antisymm h (norm_nonneg v)
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hv_norm_sq
    linarith
  let e : EuclideanSpace ℂ ι := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ (ne_of_gt hv_pos)]
  have he_inner : inner ℂ φ e = 0 := by
    simp only [e, inner_smul_right, hv_inner, mul_zero]
  have hsum_inner : ∀ (x y : EuclideanSpace ℂ ι),
      ∑ k : ι, star (x.ofLp k) * y.ofLp k = inner ℂ x y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  let P : Matrix ι ι ℂ := pureState φ + pureState e
  have hPφe : pureState φ * pureState e = 0 := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, Matrix.zero_apply]
    calc ∑ k : ι, φ.ofLp i * star (φ.ofLp k) * (e.ofLp k * star (e.ofLp j))
        = φ.ofLp i * star (e.ofLp j) * ∑ k : ι, star (φ.ofLp k) * e.ofLp k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hsum_inner, he_inner, mul_zero]
  have hPeφ : pureState e * pureState φ = 0 := by
    have h := congrArg Matrix.conjTranspose hPφe
    rw [conjTranspose_mul, (posSemidef_pureState φ).isHermitian.eq,
      (posSemidef_pureState e).isHermitian.eq, conjTranspose_zero] at h
    exact h
  have hP_sq : P * P = P := by
    simp only [P, mul_add, add_mul, pureState_mul_self_of_norm_eq_one φ hφ,
      pureState_mul_self_of_norm_eq_one e he_norm, hPφe, hPeφ, add_zero, zero_add]
  have hP_herm : Pᴴ = P :=
    ((posSemidef_pureState φ).isHermitian.add (posSemidef_pureState e).isHermitian).eq
  have hψ_decomp : ψ = c • φ + ((‖v‖ : ℝ) : ℂ) • e := by
    simp only [e, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hv_pos),
      Complex.ofReal_one, one_smul, v, add_sub_cancel]
  have hψ_in_P : P * pureState ψ = pureState ψ := by
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.add_apply, pureState_apply]
    have hinner : inner ℂ e ψ = ((‖v‖ : ℝ) : ℂ) := by
      rw [hψ_decomp, inner_add_right, inner_smul_right, inner_smul_right,
        show inner ℂ e φ = 0 by rw [← inner_conj_symm, he_inner, map_zero],
        inner_self_eq_norm_sq_to_K, he_norm]
      simp
    have hpsi_i : ψ.ofLp i = c * φ.ofLp i + ((‖v‖ : ℝ) : ℂ) * e.ofLp i := by
      have := congrArg (fun x : EuclideanSpace ℂ ι => x.ofLp i) hψ_decomp
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    calc ∑ k : ι, (φ.ofLp i * star (φ.ofLp k) + e.ofLp i * star (e.ofLp k)) *
            (ψ.ofLp k * star (ψ.ofLp j))
        = φ.ofLp i * star (ψ.ofLp j) * (∑ k : ι, star (φ.ofLp k) * ψ.ofLp k) +
          e.ofLp i * star (ψ.ofLp j) * (∑ k : ι, star (e.ofLp k) * ψ.ofLp k) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ψ.ofLp i * star (ψ.ofLp j) := by
          rw [hsum_inner, hsum_inner, hinner, show inner ℂ φ ψ = c from rfl, hpsi_i]; ring
  have hPΔ : P * Δ = Δ := by
    have hPφ_mul : P * pureState φ = pureState φ := by
      simp [P, add_mul, pureState_mul_self_of_norm_eq_one φ hφ, hPeφ]
    simp only [Δ, mul_sub, hPφ_mul, hψ_in_P]
  have hΔP : Δ * P = Δ := by
    have h := congrArg Matrix.conjTranspose hPΔ
    rwa [conjTranspose_mul, hΔH.eq, hP_herm] at h
  have hΔ_sq : Δ * Δ = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • P := by
    have hPφ_sq := pureState_mul_self_of_norm_eq_one φ hφ
    have hPψ_sq := pureState_mul_self_of_norm_eq_one ψ hψ
    ext i j
    simp only [Δ, sub_mul, mul_sub, hPφ_sq, hPψ_sq, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, P]
    have hφψ : (pureState φ * pureState ψ) i j = c * φ.ofLp i * star (ψ.ofLp j) := by
      simp only [Matrix.mul_apply, pureState_apply]
      calc ∑ k : ι, φ.ofLp i * star (φ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
          = φ.ofLp i * star (ψ.ofLp j) * ∑ k : ι, star (φ.ofLp k) * ψ.ofLp k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = c * φ.ofLp i * star (ψ.ofLp j) := by rw [hsum_inner]; ring
    have hψφ : (pureState ψ * pureState φ) i j = star c * ψ.ofLp i * star (φ.ofLp j) := by
      simp only [Matrix.mul_apply, pureState_apply]
      have hsymm : inner ℂ ψ φ = star c := by simp [c, inner_conj_symm]
      calc ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (φ.ofLp k * star (φ.ofLp j))
          = ψ.ofLp i * star (φ.ofLp j) * ∑ k : ι, star (ψ.ofLp k) * φ.ofLp k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = star c * ψ.ofLp i * star (φ.ofLp j) := by rw [hsum_inner, hsymm]; ring
    rw [hφψ, hψφ]
    simp only [pureState_apply]
    have hpsi_i : ψ.ofLp i = c * φ.ofLp i + ((‖v‖ : ℝ) : ℂ) * e.ofLp i := by
      have := congrArg (fun x : EuclideanSpace ℂ ι => x.ofLp i) hψ_decomp
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hpsi_j : star (ψ.ofLp j) =
        star c * star (φ.ofLp j) + ((‖v‖ : ℝ) : ℂ) * star (e.ofLp j) := by
      have := congrArg (fun x : EuclideanSpace ℂ ι => star (x.ofLp j)) hψ_decomp
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal, mul_comm] using this
    rw [hpsi_i, hpsi_j]
    have hcc : c * star c = ((‖c‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hvv : ((‖v‖ : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) = 1 - ((‖c‖ : ℂ) ^ 2) := by
      rw [← Complex.ofReal_mul, ← sq, hv_norm_sq]
      push_cast
      rfl
    push_cast
    linear_combination -(φ.ofLp i * star (φ.ofLp j)) * hcc + (e.ofLp i * star (e.ofLp j)) * hvv
  -- Now construct unitary U = s⁻¹ • Δ + (1 - P) where s = √(1 - ‖c‖²).
  set s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hden_pos
  have hs_sq : ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h : s * s = 1 - ‖c‖ ^ 2 := Real.mul_self_sqrt (le_of_lt hden_pos)
    have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    rw [← h, Complex.ofReal_mul]
    field_simp
  let U : Matrix ι ι ℂ := ((s⁻¹ : ℝ) : ℂ) • Δ + (1 - P)
  have hU_herm : Uᴴ = U := by
    simp only [U, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      hΔH.eq, hP_herm, Complex.star_def, Complex.conj_ofReal]
  have hU_mem : U ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hU_herm]
    simp only [U, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hΔ_sq,
      mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hΔP, hPΔ, hP_sq, sub_self, add_zero]
    have hcoeff : ((s⁻¹ : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * ((1 - ‖c‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← mul_assoc]
      simpa only [Complex.ofReal_inv] using hs_sq
    rw [hcoeff, one_smul]
    abel
  have hbound := re_trace_conjTranspose_mul_le_traceNorm Δ U hU_mem
  have hUΔ : Uᴴ * Δ = ((s⁻¹ : ℝ) : ℂ) • (Δ * Δ) := by
    rw [hU_herm]
    simp only [U, add_mul, Matrix.smul_mul, sub_mul, Matrix.one_mul, hPΔ, sub_self, add_zero]
  rw [hUΔ, hΔ_sq, smul_smul] at hbound
  have htrP : P.trace = 2 := by
    simp only [P, Matrix.trace_add, trace_pureState, hφ, he_norm]
    norm_num
  rw [Matrix.trace_smul, htrP, smul_eq_mul] at hbound
  have hval : ((((s⁻¹ : ℝ) : ℂ) * ((1 - ‖c‖ ^ 2 : ℝ) : ℂ)) * 2).re = 2 * s := by
    have hs2 : 1 - ‖c‖ ^ 2 = s * s := (Real.mul_self_sqrt (le_of_lt hden_pos)).symm
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, hs2]
    field_simp
  rw [hval] at hbound
  unfold traceDistance
  change s ≤ Δ.traceNorm / 2
  linarith

/-- **Lemma 3.4 (`lem:dist-to-trace-dist`, `main.tex:507-547`)**:
For any normalized pure states `|φ⟩, |ψ⟩`, `T(|φ⟩⟨φ|, |ψ⟩⟨ψ|) ≤ ‖|φ⟩ - |ψ⟩‖`. -/
theorem traceDistance_pureState_le_norm_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState φ) (pureState ψ) ≤ ‖φ - ψ‖ := by
  rw [traceDistance_pureState_eq hφ hψ]
  have hle : 1 - ‖inner ℂ φ ψ‖ ^ 2 ≤ ‖φ - ψ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hφ, hψ]
    have hre : RCLike.re (inner ℂ φ ψ) ≤ ‖inner ℂ φ ψ‖ :=
      le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    nlinarith [sq_nonneg (1 - ‖inner ℂ φ ψ‖)]
  calc Real.sqrt (1 - ‖inner ℂ φ ψ‖ ^ 2)
      ≤ Real.sqrt (‖φ - ψ‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = ‖φ - ψ‖ := Real.sqrt_sq (norm_nonneg _)

end Papers.arxiv_2411_04931
