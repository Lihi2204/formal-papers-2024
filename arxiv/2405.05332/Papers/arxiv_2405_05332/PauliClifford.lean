module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita A. Nemkov, Evgeniy O. Kiktenko,
   Aleksey K. Fedorov, "Barren plateaus are swamped with traps", arXiv:2405.05332,
   https://arxiv.org/abs/2405.05332, DOI: https://doi.org/10.1103/PhysRevA.111.012441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2405_05332.TrigPoly
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-qubit Hermitian Pauli strings, Pauli rotations, Clifford unitaries, and stabilizer states

This module builds the quantum-algebraic foundations of `arXiv:2405.05332` ("Barren plateaus are
swamped with traps") directly on top of `CslibFrontier.Foundations.Quantum` (`pauliXPow`,
`pauliZPow`, `pauliString`, `IsDensityMatrix`, `pureState`, `ket`, `sum_pauliTwirl`):

- **Hermitian Pauli strings** (`PauliLabel`, `hermitianPauli`): phase-corrected Pauli strings
  $P(a, b) = i^{\mathrm{wt}(a \wedge b)} X^a Z^b$ which are Hermitian involutions (hence unitary),
  satisfy the symplectic commutation/anticommutation law (`sympInner`), and form an orthogonal
  basis with trace $2^n \delta_{(a,b),(0,0)}$.
- **Pauli rotation gates** (`pauliRotation`): defined via the genuine matrix exponential
  `NormedSpace.exp ((-(Complex.I * (φ / 2 : ℂ))) • P)` and proved via the spectral theorem to
  satisfy Euler's formula $\cos(\phi/2) I - i \sin(\phi/2) P$, unitarity, and exact Heisenberg
  conjugation on commuting/anticommuting Pauli strings (Appendix A.3, Eq. (17)).
- **Clifford group and stabilizer states** (`IsCliffordUnitary`, `allZeroState`,
  `IsStabilizerState`): unitary normalizer of the Pauli group, closed under identity, composition,
  adjoint, and Clifford-angle Pauli rotations; pure stabilizer states
  $C |0\rangle\langle 0|^{\otimes n} C^\dagger$ having expectation values in $\{-1, 0, 1\}$ on
  every Pauli string, with product closure of non-zero expectations (Section 4, line 332).
- **Commutation counting**: any non-identity Pauli string commutes with exactly half ($4^n / 2$) of
  all $n$-qubit Pauli strings (Section 3.1, line 184; Section 3.4, line 255).
-/

public section

namespace Papers.arxiv_2405_05332

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder

/-! ### Multi-qubit Hermitian Pauli strings -/

/-- Index label `(a, b)` for an `n`-qubit Pauli string representing `i^{wt(a ∧ b)} X^a Z^b`. -/
abbrev PauliLabel (n : ℕ) : Type := (Fin n → Bool) × (Fin n → Bool)

/-- Number of qubit positions where both `a` and `b` are `true` (corresponding to Pauli `Y`
factors). -/
def overlapWeight {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun q : Fin n ↦ a q && b q).card

/-- Card formula for `overlapWeight`. -/
theorem overlapWeight_eq_card {n : ℕ} (a b : Fin n → Bool) :
    overlapWeight a b = (Finset.univ.filter fun q : Fin n ↦ a q && b q).card := by
  rfl

/-- Parity of `overlapWeight a b` equals the Boolean dot product `a ⬝ᵥ b`. -/
theorem neg_one_pow_overlapWeight {n : ℕ} (a b : Fin n → Bool) :
    ((-1 : ℂ) ^ overlapWeight a b) = (signVal (a ⬝ᵥ b) : ℂ) := by
  have hfin : ∀ (s : Finset (Fin n)),
      ((-1 : ℂ) ^ (s.filter fun q ↦ a q && b q).card) =
        (signVal (∑ q ∈ s, a q * b q) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hz : (0 : Bool) = false := rfl
      simp [hz]
    | insert q s hq ih =>
      rw [Finset.filter_insert, Finset.sum_insert hq]
      have hxor : (a q * b q) + (∑ x ∈ s, a x * b x) =
          xor (a q * b q) (∑ x ∈ s, a x * b x) := rfl
      rw [hxor, signVal_xor, Complex.ofReal_mul, ← ih]
      split_ifs with hab
      · rw [Finset.card_insert_of_notMem (by simp [hq]), pow_succ']
        have hmul : a q * b q = true := hab
        rw [hmul, signVal_true, Complex.ofReal_neg, Complex.ofReal_one]
      · have hmul : a q * b q = false := Bool.eq_false_iff.mpr hab
        rw [hmul, signVal_false, Complex.ofReal_one, one_mul]
  simpa [overlapWeight, dotProduct] using hfin Finset.univ

/-- The Hermitian `n`-qubit Pauli string `i^{wt(a ∧ b)} X^a Z^b`. -/
noncomputable def hermitianPauli {n : ℕ} (p : PauliLabel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Complex.I ^ overlapWeight p.1 p.2) • pauliString p.1 p.2

/-- Phase-scaled expression of `hermitianPauli` in terms of `Cslib.Quantum.pauliString`. -/
theorem hermitianPauli_eq_smul {n : ℕ} (p : PauliLabel n) :
    hermitianPauli p = (Complex.I ^ overlapWeight p.1 p.2) • pauliString p.1 p.2 := by
  rfl

/-- The identity Pauli label `(0, 0)` maps to the identity matrix `1`. -/
@[simp] theorem hermitianPauli_zero (n : ℕ) :
    hermitianPauli ((0, 0) : PauliLabel n) = 1 := by
  have hw : overlapWeight (0 : Fin n → Bool) 0 = 0 := by
    simp [overlapWeight]
  rw [hermitianPauli, hw, pow_zero, one_smul, pauliString, pauliXPow_zero, pauliZPow_zero,
    Matrix.mul_one]

/-- Every `hermitianPauli p` is Hermitian. -/
theorem hermitianPauli_isHermitian {n : ℕ} (p : PauliLabel n) :
    (hermitianPauli p).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianPauli, conjTranspose_smul, pauliString, conjTranspose_mul,
    (pauliZPow_isHermitian p.2).eq, (pauliXPow_isHermitian p.1).eq, pauliZPow_mul_pauliXPow,
    smul_smul]
  congr 1
  rw [star_pow, Complex.star_def, Complex.conj_I, neg_pow, ← neg_one_pow_overlapWeight]
  calc
    (-1 : ℂ) ^ overlapWeight p.1 p.2 * Complex.I ^ overlapWeight p.1 p.2 *
        (-1 : ℂ) ^ overlapWeight p.1 p.2
      = ((-1 : ℂ) ^ overlapWeight p.1 p.2 * (-1 : ℂ) ^ overlapWeight p.1 p.2) *
          Complex.I ^ overlapWeight p.1 p.2 := by ring
    _ = ((-1 : ℂ) * (-1 : ℂ)) ^ overlapWeight p.1 p.2 * Complex.I ^ overlapWeight p.1 p.2 := by
        rw [← mul_pow]
    _ = Complex.I ^ overlapWeight p.1 p.2 := by norm_num

/-- Every `hermitianPauli p` squares to the identity matrix. -/
theorem hermitianPauli_mul_self {n : ℕ} (p : PauliLabel n) :
    hermitianPauli p * hermitianPauli p = 1 := by
  rw [hermitianPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliString]
  have hmul : pauliXPow p.1 * pauliZPow p.2 * (pauliXPow p.1 * pauliZPow p.2) =
      (signVal (p.1 ⬝ᵥ p.2) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    calc
      pauliXPow p.1 * pauliZPow p.2 * (pauliXPow p.1 * pauliZPow p.2)
        = pauliXPow p.1 * (pauliZPow p.2 * pauliXPow p.1) * pauliZPow p.2 := by
          simp only [Matrix.mul_assoc]
      _ = pauliXPow p.1 * ((signVal (p.1 ⬝ᵥ p.2) : ℂ) • (pauliXPow p.1 * pauliZPow p.2)) *
            pauliZPow p.2 := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (p.1 ⬝ᵥ p.2) : ℂ) •
            ((pauliXPow p.1 * pauliXPow p.1) * (pauliZPow p.2 * pauliZPow p.2)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (p.1 ⬝ᵥ p.2) : ℂ) • 1 := by
          rw [pauliXPow_mul_self, pauliZPow_mul_self, Matrix.mul_one]
  rw [hmul, smul_smul, ← neg_one_pow_overlapWeight]
  have hc :
      Complex.I ^ overlapWeight p.1 p.2 * Complex.I ^ overlapWeight p.1 p.2 *
          (-1 : ℂ) ^ overlapWeight p.1 p.2 = 1 := by
    rw [← mul_pow, Complex.I_mul_I, ← mul_pow]
    norm_num
  rw [hc, one_smul]

/-- Every `hermitianPauli p` is unitary. -/
theorem hermitianPauli_mem_unitaryGroup {n : ℕ} (p : PauliLabel n) :
    hermitianPauli p ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (hermitianPauli_isHermitian p).mem_unitaryGroup_of_mul_self (hermitianPauli_mul_self p)

/-- Symplectic inner product `a₁ · b₂ ⊕ b₁ · a₂` determining commutation of Pauli strings. -/
def sympInner {n : ℕ} (p q : PauliLabel n) : Bool :=
  (p.1 ⬝ᵥ q.2) ^^ (p.2 ⬝ᵥ q.1)

/-- Explicit dot-product formula for `sympInner`. -/
theorem sympInner_eq_xor {n : ℕ} (p q : PauliLabel n) :
    sympInner p q = ((p.1 ⬝ᵥ q.2) ^^ (p.2 ⬝ᵥ q.1)) := by
  rfl

/-- Symplectic inner product is symmetric. -/
theorem sympInner_comm {n : ℕ} (p q : PauliLabel n) : sympInner p q = sympInner q p := by
  simp only [sympInner, dotProduct_comm]
  exact Bool.xor_comm _ _

/-- Product of two Hermitian Pauli strings equals a power of `I` times the summed-label Pauli
string. -/
theorem hermitianPauli_mul_eq_I_pow {n : ℕ} (p q : PauliLabel n) :
    ∃ k : ℕ, hermitianPauli p * hermitianPauli q =
      (Complex.I ^ k) • hermitianPauli (p.1 + q.1, p.2 + q.2) := by
  have hmul : pauliString p.1 p.2 * pauliString q.1 q.2 =
      (signVal (q.1 ⬝ᵥ p.2) : ℂ) • pauliString (p.1 + q.1) (p.2 + q.2) := by
    calc
      pauliString p.1 p.2 * pauliString q.1 q.2
        = pauliXPow p.1 * (pauliZPow p.2 * pauliXPow q.1) * pauliZPow q.2 := by
          simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow p.1 * ((signVal (q.1 ⬝ᵥ p.2) : ℂ) • (pauliXPow q.1 * pauliZPow p.2)) *
            pauliZPow q.2 := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (q.1 ⬝ᵥ p.2) : ℂ) •
            ((pauliXPow p.1 * pauliXPow q.1) * (pauliZPow p.2 * pauliZPow q.2)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (q.1 ⬝ᵥ p.2) : ℂ) • pauliString (p.1 + q.1) (p.2 + q.2) := by
          rw [pauliXPow_mul, pauliZPow_mul, pauliString]
  have hsign : ∃ s : ℕ, (signVal (q.1 ⬝ᵥ p.2) : ℂ) = Complex.I ^ s := by
    cases q.1 ⬝ᵥ p.2
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp [Complex.I_sq]⟩
  rcases hsign with ⟨s, hs⟩
  refine ⟨overlapWeight p.1 p.2 + overlapWeight q.1 q.2 + s +
      3 * overlapWeight (p.1 + q.1) (p.2 + q.2), ?_⟩
  rw [hermitianPauli, hermitianPauli, hermitianPauli, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hmul, smul_smul, smul_smul, hs]
  congr 1
  have hI4 : Complex.I ^ (4 * overlapWeight (p.1 + q.1) (p.2 + q.2)) = 1 := by
    rw [pow_mul, show Complex.I ^ 4 = 1 by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num, one_pow]
  calc
    Complex.I ^ overlapWeight p.1 p.2 * Complex.I ^ overlapWeight q.1 q.2 * Complex.I ^ s
      = Complex.I ^ overlapWeight p.1 p.2 * Complex.I ^ overlapWeight q.1 q.2 * Complex.I ^ s *
          Complex.I ^ (4 * overlapWeight (p.1 + q.1) (p.2 + q.2)) := by rw [hI4, mul_one]
    _ = Complex.I ^ (overlapWeight p.1 p.2 + overlapWeight q.1 q.2 + s +
          3 * overlapWeight (p.1 + q.1) (p.2 + q.2)) *
          Complex.I ^ overlapWeight (p.1 + q.1) (p.2 + q.2) := by
        simp only [← pow_add]
        congr 1
        omega

/-- Commutation/anticommutation relation between any two Hermitian Pauli strings. -/
theorem hermitianPauli_mul_comm_or_anticomm {n : ℕ} (p q : PauliLabel n) :
    hermitianPauli p * hermitianPauli q =
      (signVal (sympInner p q) : ℂ) • (hermitianPauli q * hermitianPauli p) := by
  have h1 : pauliString p.1 p.2 * pauliString q.1 q.2 =
      (signVal (q.1 ⬝ᵥ p.2) : ℂ) • pauliString (p.1 + q.1) (p.2 + q.2) := by
    calc
      pauliString p.1 p.2 * pauliString q.1 q.2
        = pauliXPow p.1 * (pauliZPow p.2 * pauliXPow q.1) * pauliZPow q.2 := by
          simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow p.1 * ((signVal (q.1 ⬝ᵥ p.2) : ℂ) • (pauliXPow q.1 * pauliZPow p.2)) *
            pauliZPow q.2 := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (q.1 ⬝ᵥ p.2) : ℂ) •
            ((pauliXPow p.1 * pauliXPow q.1) * (pauliZPow p.2 * pauliZPow q.2)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (q.1 ⬝ᵥ p.2) : ℂ) • pauliString (p.1 + q.1) (p.2 + q.2) := by
          rw [pauliXPow_mul, pauliZPow_mul, pauliString]
  have h2 : pauliString q.1 q.2 * pauliString p.1 p.2 =
      (signVal (p.1 ⬝ᵥ q.2) : ℂ) • pauliString (p.1 + q.1) (p.2 + q.2) := by
    calc
      pauliString q.1 q.2 * pauliString p.1 p.2
        = pauliXPow q.1 * (pauliZPow q.2 * pauliXPow p.1) * pauliZPow p.2 := by
          simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow q.1 * ((signVal (p.1 ⬝ᵥ q.2) : ℂ) • (pauliXPow p.1 * pauliZPow q.2)) *
            pauliZPow p.2 := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (p.1 ⬝ᵥ q.2) : ℂ) •
            ((pauliXPow q.1 * pauliXPow p.1) * (pauliZPow q.2 * pauliZPow p.2)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (p.1 ⬝ᵥ q.2) : ℂ) • pauliString (p.1 + q.1) (p.2 + q.2) := by
          rw [pauliXPow_mul, pauliZPow_mul, add_comm q.1 p.1, add_comm q.2 p.2, pauliString]
  simp only [hermitianPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, h2]
  congr 1
  rw [sympInner, signVal_xor, Complex.ofReal_mul, dotProduct_comm p.2 q.1]
  have hsq : (signVal (p.1 ⬝ᵥ q.2) : ℂ) * (signVal (p.1 ⬝ᵥ q.2) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (p.1 ⬝ᵥ q.2)
  linear_combination
    -(Complex.I ^ overlapWeight p.1 p.2 * Complex.I ^ overlapWeight q.1 q.2 *
        (signVal (q.1 ⬝ᵥ p.2) : ℂ)) * hsq

/-- Trace of a Hermitian Pauli string: `2^n` for identity and `0` otherwise. -/
theorem trace_hermitianPauli {n : ℕ} (p : PauliLabel n) :
    (hermitianPauli p).trace = if p = (0, 0) then (2 ^ n : ℂ) else 0 := by
  rw [hermitianPauli, Matrix.trace_smul, smul_eq_mul]
  by_cases hp : p = (0, 0)
  · subst hp
    have hw : overlapWeight (0 : Fin n → Bool) 0 = 0 := by simp [overlapWeight]
    simp only [↓reduceIte]
    rw [hw, pow_zero, one_mul, pauliString,
      pauliXPow_zero, pauliZPow_zero, Matrix.mul_one, Matrix.trace_one, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
    norm_cast
  · simp only [hp, ↓reduceIte]
    have htr : (pauliString p.1 p.2).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, pauliString_apply]
      by_cases ha : p.1 = 0
      · have hb : p.2 ≠ 0 := fun h ↦ hp (Prod.ext ha h)
        simp only [ha, add_zero, ↓reduceIte]
        have hsum := sum_signVal_dotProduct_mul_signVal_dotProduct p.2 (0 : Fin n → Bool)
        simp only [hb, ↓reduceIte] at hsum
        have hcast :
            (∑ z : Fin n → Bool, (signVal (p.2 ⬝ᵥ z) : ℂ)) =
              ((∑ z : Fin n → Bool, signVal (p.2 ⬝ᵥ z) * signVal ((0 : Fin n → Bool) ⬝ᵥ z) : ℝ) :
                ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have h0 : (0 : Bool) = false := rfl
          rw [zero_dotProduct, h0, signVal_false, Complex.ofReal_one, mul_one]
        rw [hcast, hsum, Complex.ofReal_zero]
      · refine Finset.sum_eq_zero fun z _ ↦ ?_
        have hne : z ≠ z + p.1 := by
          intro h
          apply ha
          funext i
          have hi := congrFun h i
          change z i = (z i ^^ p.1 i) at hi
          cases hzi : z i <;> cases hpi : p.1 i <;> rw [hzi, hpi] at hi <;>
            first | rfl | exact absurd hi (by decide)
        simp [hne]
    rw [htr, mul_zero]

/-- Two signed Hermitian Pauli strings are equal iff their signs and labels coincide. -/
theorem signed_hermitianPauli_eq_iff {n : ℕ} {s₁ s₂ : Bool} {p₁ p₂ : PauliLabel n} :
    ((signVal s₁ : ℂ) • hermitianPauli p₁ = (signVal s₂ : ℂ) • hermitianPauli p₂) ↔
      (s₁ = s₂ ∧ p₁ = p₂) := by
  constructor
  · intro heq
    have hmul :
        (signVal s₁ : ℂ) • (hermitianPauli p₁ * hermitianPauli p₂) =
          (signVal s₂ : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      calc
        (signVal s₁ : ℂ) • (hermitianPauli p₁ * hermitianPauli p₂)
          = ((signVal s₁ : ℂ) • hermitianPauli p₁) * hermitianPauli p₂ := by rw [Matrix.smul_mul]
        _ = ((signVal s₂ : ℂ) • hermitianPauli p₂) * hermitianPauli p₂ := by rw [heq]
        _ = (signVal s₂ : ℂ) • 1 := by rw [Matrix.smul_mul, hermitianPauli_mul_self]
    rcases hermitianPauli_mul_eq_I_pow p₁ p₂ with ⟨k, hk⟩
    have htr := congrArg Matrix.trace hmul
    rw [hk, smul_smul, Matrix.trace_smul, Matrix.trace_smul, trace_hermitianPauli,
      Matrix.trace_one, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul, smul_eq_mul] at htr
    have hp : (p₁.1 + p₂.1, p₁.2 + p₂.2) = (0, 0) := by
      by_contra hne
      simp only [hne, ↓reduceIte, mul_zero] at htr
      have h2n : ((2 : ℕ) ^ n : ℂ) ≠ 0 := by positivity
      have hs2 : (signVal s₂ : ℂ) ≠ 0 := by cases s₂ <;> simp
      have : (signVal s₂ : ℂ) * ((2 : ℕ) ^ n : ℂ) = 0 := by
        simpa [Nat.cast_pow] using htr.symm
      exact mul_ne_zero hs2 h2n this
    have hp_eq : p₁ = p₂ := by
      ext q
      · have h1 : p₁.1 q + p₂.1 q = false := congrFun (congrArg Prod.fst hp) q
        cases hq1 : p₁.1 q <;> cases hq2 : p₂.1 q <;> simp_all
      · have h2 : p₁.2 q + p₂.2 q = false := congrFun (congrArg Prod.snd hp) q
        cases hq1 : p₁.2 q <;> cases hq2 : p₂.2 q <;> simp_all
    subst hp_eq
    have htr2 := congrArg (fun M ↦ (M * hermitianPauli p₁).trace) heq
    simp only [Matrix.smul_mul, hermitianPauli_mul_self, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul] at htr2
    have h2n : ((2 : ℕ) ^ n : ℂ) ≠ 0 := by positivity
    have hs_eq : (signVal s₁ : ℂ) = (signVal s₂ : ℂ) := mul_right_cancel₀ h2n (by
      simpa [Nat.cast_pow] using htr2)
    have hbool : s₁ = s₂ := by
      cases s₁ <;> cases s₂ <;> simp at hs_eq ⊢
      · norm_num at hs_eq
      · norm_num at hs_eq
    exact ⟨hbool, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem I_pow_eq_signVal_of_conj_eq {k : ℕ} (h : star (Complex.I ^ k) = Complex.I ^ k) :
    ∃ s : Bool, Complex.I ^ k = (signVal s : ℂ) := by
  have hmod : Complex.I ^ k = Complex.I ^ (k % 4) := by
    have hd : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    conv_lhs => rw [hd, pow_add, pow_mul]
    have h4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
    rw [h4, one_pow, one_mul]
  rw [hmod] at h ⊢
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  interval_cases (k % 4)
  · exact ⟨false, by simp⟩
  · exfalso
    have him := congrArg Complex.im h
    simp only [pow_one, Complex.star_def, Complex.conj_I, Complex.neg_im, Complex.I_im] at him
    linarith
  · exact ⟨true, by simp [Complex.I_sq]⟩
  · exfalso
    have h3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [h3] at h
    have him := congrArg Complex.im h
    simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, Complex.neg_im,
      Complex.I_im] at him
    linarith

/-- If `p` and `q` commute, their product is a signed Hermitian Pauli string. -/
theorem hermitianPauli_mul_of_commute {n : ℕ} {p q : PauliLabel n} (h : sympInner p q = false) :
    ∃ s : Bool, hermitianPauli p * hermitianPauli q =
      (signVal s : ℂ) • hermitianPauli (p.1 + q.1, p.2 + q.2) := by
  rcases hermitianPauli_mul_eq_I_pow p q with ⟨k, hk⟩
  have hcomm : hermitianPauli p * hermitianPauli q = hermitianPauli q * hermitianPauli p := by
    rw [hermitianPauli_mul_comm_or_anticomm, h, signVal_false, Complex.ofReal_one, one_smul]
  have hHerm : (hermitianPauli p * hermitianPauli q).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, (hermitianPauli_isHermitian q).eq,
      (hermitianPauli_isHermitian p).eq, ← hcomm]
  have hconj : star (Complex.I ^ k) • hermitianPauli (p.1 + q.1, p.2 + q.2) =
      Complex.I ^ k • hermitianPauli (p.1 + q.1, p.2 + q.2) := by
    have h1 := hHerm.eq
    rw [hk, conjTranspose_smul, (hermitianPauli_isHermitian _).eq] at h1
    exact h1
  have hc : star (Complex.I ^ k) = Complex.I ^ k := by
    have htr := congrArg (fun M ↦ (M * hermitianPauli (p.1 + q.1, p.2 + q.2)).trace) hconj
    simp only [Matrix.smul_mul, hermitianPauli_mul_self, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul] at htr
    have h2n : ((2 : ℕ) ^ n : ℂ) ≠ 0 := by positivity
    exact mul_right_cancel₀ h2n (by simpa [Nat.cast_pow] using htr)
  rcases I_pow_eq_signVal_of_conj_eq hc with ⟨s, hs⟩
  exact ⟨s, by rw [hk, hs]⟩

/-- If `p` and `q` anticommute, `i P_p P_q` is a signed Hermitian Pauli string. -/
theorem I_smul_hermitianPauli_mul_of_anticommute {n : ℕ} {p q : PauliLabel n}
    (h : sympInner p q = true) :
    ∃ s : Bool, Complex.I • (hermitianPauli p * hermitianPauli q) =
      (signVal s : ℂ) • hermitianPauli (p.1 + q.1, p.2 + q.2) := by
  rcases hermitianPauli_mul_eq_I_pow p q with ⟨k, hk⟩
  have hanti : hermitianPauli p * hermitianPauli q = -(hermitianPauli q * hermitianPauli p) := by
    rw [hermitianPauli_mul_comm_or_anticomm, h, signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul]
  have hHerm : (Complex.I • (hermitianPauli p * hermitianPauli q)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_mul,
      (hermitianPauli_isHermitian q).eq, (hermitianPauli_isHermitian p).eq, Complex.star_def,
      Complex.conj_I, neg_smul, ← smul_neg, ← hanti]
  have hk' : Complex.I • (hermitianPauli p * hermitianPauli q) =
      (Complex.I ^ (k + 1)) • hermitianPauli (p.1 + q.1, p.2 + q.2) := by
    rw [hk, smul_smul, pow_succ']
  have hconj : star (Complex.I ^ (k + 1)) • hermitianPauli (p.1 + q.1, p.2 + q.2) =
      Complex.I ^ (k + 1) • hermitianPauli (p.1 + q.1, p.2 + q.2) := by
    have h1 := hHerm.eq
    rw [hk', conjTranspose_smul, (hermitianPauli_isHermitian _).eq] at h1
    exact h1
  have hc : star (Complex.I ^ (k + 1)) = Complex.I ^ (k + 1) := by
    have htr := congrArg (fun M ↦ (M * hermitianPauli (p.1 + q.1, p.2 + q.2)).trace) hconj
    simp only [Matrix.smul_mul, hermitianPauli_mul_self, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul] at htr
    have h2n : ((2 : ℕ) ^ n : ℂ) ≠ 0 := by positivity
    exact mul_right_cancel₀ h2n (by simpa [Nat.cast_pow] using htr)
  rcases I_pow_eq_signVal_of_conj_eq hc with ⟨s, hs⟩
  exact ⟨s, by rw [hk', hs]⟩

/-- Any non-identity Pauli string commutes with exactly half (`2 * card = 4^n`) of all
`n`-qubit Pauli strings (Section 3.1, line 184; Section 3.4, line 255). -/
theorem commuting_pauli_card {n : ℕ} {p : PauliLabel n} (hp : p ≠ (0, 0)) :
    2 * (Finset.univ.filter fun q : PauliLabel n ↦ sympInner p q = false).card = 4 ^ n := by
  have hbool0 : (0 : Bool) = false := rfl
  have hbool_mul : ∀ x y : Bool, x * y = (x && y) := fun _ _ ↦ rfl
  have hex : ∃ r : PauliLabel n, sympInner p r = true := by
    by_cases ha : p.1 ≠ 0
    · have hq : ∃ q : Fin n, p.1 q = true := by
        by_contra hall; push Not at hall
        exact ha (funext fun q ↦ Bool.eq_false_iff.mpr (hall q))
      rcases hq with ⟨q₀, hq₀⟩
      refine ⟨(0, fun q ↦ decide (q = q₀)), ?_⟩
      have hdot : (p.1 ⬝ᵥ fun q ↦ decide (q = q₀)) = true := by
        rw [dotProduct, Finset.sum_eq_single q₀]
        · simp only [hq₀, decide_true, hbool_mul]; rfl
        · intro q _ hne
          rw [decide_eq_false hne, hbool_mul, Bool.and_false, hbool0]
        · intro h; exact (h (Finset.mem_univ q₀)).elim
      have hdot0 : p.2 ⬝ᵥ (0 : Fin n → Bool) = false := by
        rw [dotProduct_zero]; rfl
      simp only [sympInner, hdot, hdot0, Bool.xor_false]
    · push Not at ha
      have hb : p.2 ≠ 0 := fun h ↦ hp (Prod.ext ha h)
      have hq : ∃ q : Fin n, p.2 q = true := by
        by_contra hall; push Not at hall
        exact hb (funext fun q ↦ Bool.eq_false_iff.mpr (hall q))
      rcases hq with ⟨q₀, hq₀⟩
      refine ⟨(fun q ↦ decide (q = q₀), 0), ?_⟩
      have hdot : (p.2 ⬝ᵥ fun q ↦ decide (q = q₀)) = true := by
        rw [dotProduct, Finset.sum_eq_single q₀]
        · simp only [hq₀, decide_true, hbool_mul]; rfl
        · intro q _ hne
          rw [decide_eq_false hne, hbool_mul, Bool.and_false, hbool0]
        · intro h; exact (h (Finset.mem_univ q₀)).elim
      have hdot0 : p.1 ⬝ᵥ (0 : Fin n → Bool) = false := by
        rw [dotProduct_zero]; rfl
      simp only [sympInner, hdot, hdot0, Bool.false_xor]
  rcases hex with ⟨r, hr⟩
  have hadd : ∀ q : PauliLabel n,
      sympInner p (q.1 + r.1, q.2 + r.2) = !(sympInner p q) := by
    intro q
    change ((p.1 ⬝ᵥ (q.2 + r.2)) ^^ (p.2 ⬝ᵥ (q.1 + r.1))) =
      !((p.1 ⬝ᵥ q.2) ^^ (p.2 ⬝ᵥ q.1))
    rw [dotProduct_add, dotProduct_add]
    have hxor : ∀ x y : Bool, x + y = xor x y := fun _ _ ↦ rfl
    rw [hxor, hxor]
    change (p.1 ⬝ᵥ r.2) ^^ (p.2 ⬝ᵥ r.1) = true at hr
    cases h1 : p.1 ⬝ᵥ q.2 <;> cases h2 : p.2 ⬝ᵥ q.1 <;>
      cases h3 : p.1 ⬝ᵥ r.2 <;> cases h4 : p.2 ⬝ᵥ r.1 <;> simp_all
  have hbij :
      (Finset.univ.filter fun q : PauliLabel n ↦ sympInner p q = false).card =
        (Finset.univ.filter fun q : PauliLabel n ↦ sympInner p q = true).card := by
    refine Finset.card_bij (fun q _ ↦ (q.1 + r.1, q.2 + r.2))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [hadd q, hq]; rfl)
      (fun q₁ _ q₂ _ h ↦ by
        have h1 : q₁.1 + r.1 = q₂.1 + r.1 := congrArg Prod.fst h
        have h2 : q₁.2 + r.2 = q₂.2 + r.2 := congrArg Prod.snd h
        exact Prod.ext (add_right_cancel h1) (add_right_cancel h2))
      (fun q hq ↦ by
        refine ⟨(q.1 + r.1, q.2 + r.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rw [hadd q, hq]; rfl
        · ext i
          · change (q.1 i + r.1 i) + r.1 i = q.1 i; cases q.1 i <;> cases r.1 i <;> rfl
          · change (q.2 i + r.2 i) + r.2 i = q.2 i; cases q.2 i <;> cases r.2 i <;> rfl)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (PauliLabel n))) (fun q ↦ sympInner p q = false)
  have hnot : (Finset.univ.filter fun q : PauliLabel n ↦ ¬ sympInner p q = false) =
      Finset.univ.filter fun q : PauliLabel n ↦ sympInner p q = true := by
    ext q; simp
  rw [hnot, ← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_bool] at htot
  have h4 : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  omega

/-! ### Pauli rotation gates via the matrix exponential -/

/-- Parameterized Pauli rotation gate `e^{-i P φ / 2}`, defined via the genuine matrix exponential
`NormedSpace.exp`. -/
noncomputable def pauliRotation {n : ℕ}
    (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (φ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-(Complex.I * ((φ / 2 : ℝ) : ℂ))) • P)

/-- **Euler's formula for a Hermitian involution:** if `P` is Hermitian and `P * P = 1`, then
`e^{-i P φ / 2} = cos(φ/2) · 1 - i sin(φ/2) · P`. -/
theorem pauliRotation_eq_cos_sub_sin {n : ℕ}
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : P.IsHermitian) (hsq : P * P = 1) (φ : ℝ) :
    pauliRotation P φ =
      (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        (Complex.I * (Real.sin (φ / 2) : ℂ)) • P := by
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hH.eigenvectorUnitary.1
  let d : (Fin n → Bool) → ℂ := fun i ↦ (hH.eigenvalues i : ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := hH.eigenvectorUnitary.2
  have hU_mul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_exists_inv.mpr ⟨Uᴴ.det, by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]⟩
  have hU_inv : U⁻¹ = Uᴴ := by
    calc
      U⁻¹ = U⁻¹ * (U * Uᴴ) := by rw [hU_mul, Matrix.mul_one]
      _ = (U⁻¹ * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = Uᴴ := by rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det U |>.mp hU_unit),
        Matrix.one_mul]
  have hspec : P = U * Matrix.diagonal d * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hH.spectral_theorem
  have heig_sq : ∀ i, hH.eigenvalues i = 1 ∨ hH.eigenvalues i = -1 := by
    intro i
    have hdiag_sq : Matrix.diagonal d * Matrix.diagonal d = 1 := by
      calc
        Matrix.diagonal d * Matrix.diagonal d
          = (Uᴴ * U) * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * (Uᴴ * U) := by
            rw [hU_mul', Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        _ = Uᴴ * ((U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)) * U := by
            simp only [Matrix.mul_assoc]
        _ = Uᴴ * (P * P) * U := by rw [← hspec]
        _ = 1 := by rw [hsq, Matrix.mul_one, hU_mul']
    have hdi := congrFun (congrFun hdiag_sq i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, d] at hdi
    have hreal : hH.eigenvalues i * hH.eigenvalues i = 1 := by exact_mod_cast hdi
    exact mul_self_eq_one_iff.mp hreal
  let c : ℂ := -(Complex.I * ((φ / 2 : ℝ) : ℂ))
  have hcP : c • P = U * Matrix.diagonal (fun i ↦ c * d i) * U⁻¹ := by
    rw [hU_inv, hspec]
    have hsd : c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ c * d i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← hsd, Matrix.mul_smul, Matrix.smul_mul]
  rw [pauliRotation, show (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) • P = c • P from rfl, hcP,
    Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  have hdiag_eq :
      Matrix.diagonal (NormedSpace.exp (fun i ↦ c * d i)) =
        (Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          (Complex.I * (Real.sin (φ / 2) : ℂ)) • Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      have hexp_pi : NormedSpace.exp (fun k ↦ c * d k) i = Complex.exp (c * d i) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact congrFun (Pi.exp_def (fun k ↦ c * d k)) i
      rw [hexp_pi]
      rcases heig_sq i with hi | hi
      · simp only [c, d, hi, Complex.ofReal_one, mul_one]
        rw [show -(Complex.I * ((φ / 2 : ℝ) : ℂ)) = ((-(φ / 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
        ring
      · simp only [c, d, hi, Complex.ofReal_neg, Complex.ofReal_one]
        rw [show -(Complex.I * ((φ / 2 : ℝ) : ℂ)) * -1 = ((φ / 2 : ℝ) : ℂ) * Complex.I by ring,
          Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
        ring
    · simp [hij]
  rw [hdiag_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul, ← hspec]

/-- Every Pauli rotation generated by a Hermitian involution is unitary. -/
theorem pauliRotation_mem_unitaryGroup {n : ℕ}
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : P.IsHermitian) (hsq : P * P = 1) (φ : ℝ) :
    pauliRotation P φ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, pauliRotation_eq_cos_sub_sin hH hsq]
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hH.eq]
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul, neg_smul,
    sub_neg_eq_add]
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hsq]
  simp only [smul_smul]
  have h1 : (Real.cos (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) -
      (Complex.I * (Real.sin (φ / 2) : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ)) = 1 := by
    have hcs : ((Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
    linear_combination hcs - (Real.sin (φ / 2) : ℂ) ^ 2 * Complex.I_sq
  have h2 : (Real.cos (φ / 2) : ℂ) * (Complex.I * (Real.sin (φ / 2) : ℂ)) =
      (Complex.I * (Real.sin (φ / 2) : ℂ)) * (Real.cos (φ / 2) : ℂ) := by ring
  rw [h2]
  calc
    ((Real.cos (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ)) • (1 : Matrix _ _ ℂ) +
        ((Complex.I * (Real.sin (φ / 2) : ℂ)) * (Real.cos (φ / 2) : ℂ)) • P -
        (((Complex.I * (Real.sin (φ / 2) : ℂ)) * (Real.cos (φ / 2) : ℂ)) • P +
          ((Complex.I * (Real.sin (φ / 2) : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ))) • 1)
      = ((Real.cos (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) -
          (Complex.I * (Real.sin (φ / 2) : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ))) • 1 := by
        rw [sub_smul]; abel
    _ = 1 := by rw [h1, one_smul]

/-- Adjoint of `pauliRotation P φ` equals `pauliRotation P (-φ)`. -/
theorem pauliRotation_conjTranspose {n : ℕ}
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : P.IsHermitian) (hsq : P * P = 1) (φ : ℝ) :
    (pauliRotation P φ)ᴴ = pauliRotation P (-φ) := by
  rw [pauliRotation_eq_cos_sub_sin hH hsq φ, pauliRotation_eq_cos_sub_sin hH hsq (-φ),
    conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hH.eq]
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul, neg_smul,
    sub_neg_eq_add, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg]

/-- Conjugation by a Pauli rotation leaves any commuting operator invariant (Eq. (8)). -/
theorem pauliRotation_conj_of_commute {n : ℕ}
    {P Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : P.IsHermitian) (hsq : P * P = 1) (hcomm : P * Q = Q * P) (φ : ℝ) :
    (pauliRotation P φ)ᴴ * Q * pauliRotation P φ = Q := by
  have hQ : Q * pauliRotation P φ = pauliRotation P φ * Q := by
    rw [pauliRotation_eq_cos_sub_sin hH hsq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hcomm]
  have hU : (pauliRotation P φ)ᴴ * pauliRotation P φ = 1 := by
    simpa [star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (pauliRotation_mem_unitaryGroup hH hsq φ)
  rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Heisenberg conjugation of an anticommuting operator by a Pauli rotation
(Appendix A.3, Eq. (17)): `e^{i P φ/2} Q e^{-i P φ/2} = cos φ · Q + sin φ · (i P Q)`. -/
theorem pauliRotation_conj_of_anticommute {n : ℕ}
    {P Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : P.IsHermitian) (hsq : P * P = 1) (hanti : P * Q = -(Q * P)) (φ : ℝ) :
    (pauliRotation P φ)ᴴ * Q * pauliRotation P φ =
      (Real.cos φ : ℂ) • Q + (Real.sin φ : ℂ) • (Complex.I • (P * Q)) := by
  rw [pauliRotation_conjTranspose hH hsq, pauliRotation_eq_cos_sub_sin hH hsq (-φ),
    pauliRotation_eq_cos_sub_sin hH hsq φ]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
    sub_neg_eq_add]
  have hQP : Q * P = -(P * Q) := by rw [hanti, neg_neg]
  have hPQP : P * Q * P = -Q := by
    calc
      P * Q * P = P * (Q * P) := Matrix.mul_assoc _ _ _
      _ = P * (-(P * Q)) := by rw [hQP]
      _ = -((P * P) * Q) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -Q := by rw [hsq, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hQP, hPQP, smul_add, smul_neg, smul_smul]
  have hcos : (Real.cos (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) +
      (Complex.I * (Real.sin (φ / 2) : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ)) =
      (Real.cos φ : ℂ) := by
    have h2 : φ = 2 * (φ / 2) := by ring
    conv_rhs => rw [h2, Real.cos_two_mul', Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_pow]
    linear_combination (Real.sin (φ / 2) : ℂ) ^ 2 * Complex.I_sq
  have hsin : (Real.cos (φ / 2) : ℂ) * (Complex.I * (Real.sin (φ / 2) : ℂ)) +
      (Complex.I * (Real.sin (φ / 2) : ℂ)) * (Real.cos (φ / 2) : ℂ) =
      (Real.sin φ : ℂ) * Complex.I := by
    have h2 : φ = 2 * (φ / 2) := by ring
    conv_rhs => rw [h2, Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  calc
    ((Real.cos (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ)) • Q +
        ((Real.cos (φ / 2) : ℂ) * (Complex.I * (Real.sin (φ / 2) : ℂ))) • (P * Q) -
        (-(((Complex.I * (Real.sin (φ / 2) : ℂ)) * (Real.cos (φ / 2) : ℂ)) • (P * Q)) +
          -(((Complex.I * (Real.sin (φ / 2) : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ))) • Q))
      = ((Real.cos (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) +
          (Complex.I * (Real.sin (φ / 2) : ℂ)) * (Complex.I * (Real.sin (φ / 2) : ℂ))) • Q +
        ((Real.cos (φ / 2) : ℂ) * (Complex.I * (Real.sin (φ / 2) : ℂ)) +
          (Complex.I * (Real.sin (φ / 2) : ℂ)) * (Real.cos (φ / 2) : ℂ)) • (P * Q) := by
        rw [add_smul, add_smul]; abel
    _ = (Real.cos φ : ℂ) • Q + ((Real.sin φ : ℂ) * Complex.I) • (P * Q) := by rw [hcos, hsin]

/-- Unitary conjugation of a Pauli rotation equals the rotation generated by the conjugated
operator. -/
theorem pauliRotation_conj_unitary {n : ℕ}
    {U P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (φ : ℝ) :
    U * pauliRotation P φ * Uᴴ = pauliRotation (U * P * Uᴴ) φ := by
  have hU_mul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_exists_inv.mpr ⟨Uᴴ.det, by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]⟩
  have hU_inv : U⁻¹ = Uᴴ := by
    calc
      U⁻¹ = U⁻¹ * (U * Uᴴ) := by rw [hU_mul, Matrix.mul_one]
      _ = (U⁻¹ * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = Uᴴ := by rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det U |>.mp hU_unit),
        Matrix.one_mul]
  rw [pauliRotation, pauliRotation, ← hU_inv, ← Matrix.exp_conj U _ hU_unit]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Negating the generator of a Pauli rotation negates the rotation angle. -/
theorem pauliRotation_neg_gen {n : ℕ}
    (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (φ : ℝ) :
    pauliRotation (-P) φ = pauliRotation P (-φ) := by
  rw [pauliRotation, pauliRotation, smul_neg, ← neg_smul]
  congr 2
  simp only [neg_div, Complex.ofReal_neg]
  ring

/-! ### Clifford unitaries and stabilizer states -/

/-- A unitary matrix `U` on `n` qubits is a **Clifford unitary** if conjugation by `U` maps every
Hermitian Pauli string to a signed Hermitian Pauli string (normalizer of the Pauli group). -/
def IsCliffordUnitary {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
    ∀ p : PauliLabel n, ∃ (s : Bool) (q : PauliLabel n),
      Uᴴ * hermitianPauli p * U = (signVal s : ℂ) • hermitianPauli q

/-- Unfolding characterization of `IsCliffordUnitary`. -/
theorem isCliffordUnitary_iff {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsCliffordUnitary U ↔
      U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        ∀ p : PauliLabel n, ∃ (s : Bool) (q : PauliLabel n),
          Uᴴ * hermitianPauli p * U = (signVal s : ℂ) • hermitianPauli q :=
  Iff.rfl

/-- Every Clifford unitary belongs to `Matrix.unitaryGroup`. -/
theorem IsCliffordUnitary.mem_unitaryGroup {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : IsCliffordUnitary U) :
    U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  hU.1

/-- Conjugating a Hermitian Pauli string by a Clifford unitary yields a signed Hermitian Pauli
string. -/
theorem IsCliffordUnitary.conj_pauli {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : IsCliffordUnitary U) (p : PauliLabel n) :
    ∃ (s : Bool) (q : PauliLabel n),
      Uᴴ * hermitianPauli p * U = (signVal s : ℂ) • hermitianPauli q :=
  hU.2 p

/-- The identity matrix is a Clifford unitary. -/
theorem isCliffordUnitary_one (n : ℕ) :
    IsCliffordUnitary (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  refine ⟨(Matrix.unitaryGroup _ ℂ).one_mem, fun p ↦ ⟨false, p, ?_⟩⟩
  simp

/-- The product of two Clifford unitaries is a Clifford unitary. -/
theorem IsCliffordUnitary.mul {n : ℕ}
    {U V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  refine ⟨(Matrix.unitaryGroup _ ℂ).mul_mem hU.1 hV.1, fun p ↦ ?_⟩
  rcases hU.2 p with ⟨s₁, q₁, hq₁⟩
  rcases hV.2 q₁ with ⟨s₂, q₂, hq₂⟩
  refine ⟨s₁ ^^ s₂, q₂, ?_⟩
  calc
    (U * V)ᴴ * hermitianPauli p * (U * V)
      = Vᴴ * (Uᴴ * hermitianPauli p * U) * V := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Vᴴ * ((signVal s₁ : ℂ) • hermitianPauli q₁) * V := by rw [hq₁]
    _ = (signVal s₁ : ℂ) • (Vᴴ * hermitianPauli q₁ * V) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (signVal (s₁ ^^ s₂) : ℂ) • hermitianPauli q₂ := by
        rw [hq₂, smul_smul, signVal_xor, Complex.ofReal_mul]

/-- The Pauli-label map induced by conjugation with a Clifford unitary is bijective. -/
theorem IsCliffordUnitary.exists_pauli_equiv {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : IsCliffordUnitary U) :
    ∃ (e : PauliLabel n ≃ PauliLabel n) (s : PauliLabel n → Bool),
      ∀ p : PauliLabel n,
        Uᴴ * hermitianPauli p * U = (signVal (s p) : ℂ) • hermitianPauli (e p) := by
  classical
  let s : PauliLabel n → Bool := fun p ↦ (hU.2 p).choose
  let f : PauliLabel n → PauliLabel n := fun p ↦ (hU.2 p).choose_spec.choose
  have hf : ∀ p, Uᴴ * hermitianPauli p * U = (signVal (s p) : ℂ) • hermitianPauli (f p) :=
    fun p ↦ (hU.2 p).choose_spec.choose_spec
  have hU_mul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1
  have hinj : Function.Injective f := by
    intro p₁ p₂ hfp
    have hconj_eq :
        (signVal (s p₁) : ℂ) • (Uᴴ * hermitianPauli p₁ * U) =
          (signVal (s p₂) : ℂ) • (Uᴴ * hermitianPauli p₂ * U) := by
      rw [hf p₁, hf p₂, hfp, smul_smul, smul_smul]
      have hs1 : (signVal (s p₁) : ℂ) * (signVal (s p₁) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self (s p₁)
      have hs2 : (signVal (s p₂) : ℂ) * (signVal (s p₂) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self (s p₂)
      rw [hs1, hs2]
    have hmat :
        (signVal (s p₁) : ℂ) • hermitianPauli p₁ =
          (signVal (s p₂) : ℂ) • hermitianPauli p₂ := by
      have := congrArg (fun M ↦ U * M * Uᴴ) hconj_eq
      simp only [Matrix.mul_smul, Matrix.smul_mul] at this
      have hsimp : ∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
          U * (Uᴴ * A * U) * Uᴴ = A := fun A ↦ by
        calc
          U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = A := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hsimp, hsimp] at this
      exact this
    exact (signed_hermitianPauli_eq_iff.mp hmat).2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), s, hf⟩

/-- The adjoint of a Clifford unitary is a Clifford unitary. -/
theorem IsCliffordUnitary.conjTranspose {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : IsCliffordUnitary U) :
    IsCliffordUnitary Uᴴ := by
  have hU_mul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hmem : Uᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hU_mul'
  refine ⟨hmem, fun q ↦ ?_⟩
  rcases hU.exists_pauli_equiv with ⟨e, s, he⟩
  refine ⟨s (e.symm q), e.symm q, ?_⟩
  have h1 := he (e.symm q)
  rw [Equiv.apply_symm_apply] at h1
  have h2 := congrArg (fun M ↦ (signVal (s (e.symm q)) : ℂ) • (U * M * Uᴴ)) h1
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h2
  have hsq : (signVal (s (e.symm q)) : ℂ) * (signVal (s (e.symm q)) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (s (e.symm q))
  rw [hsq, one_smul] at h2
  have hcancel : U * (Uᴴ * hermitianPauli (e.symm q) * U) * Uᴴ = hermitianPauli (e.symm q) := by
    calc
      U * (Uᴴ * hermitianPauli (e.symm q) * U) * Uᴴ
        = (U * Uᴴ) * hermitianPauli (e.symm q) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = hermitianPauli (e.symm q) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel] at h2
  simpa [Matrix.conjTranspose_conjTranspose] using h2.symm

/-- Any Pauli rotation evaluated at a Clifford angle `0, π/2, π, 3π/2` is a Clifford unitary
(Section 2.2, line 137). -/
theorem pauliRotation_cliffordAngle_isClifford {n : ℕ} (p : PauliLabel n) (k : Fin 4) :
    IsCliffordUnitary (pauliRotation (hermitianPauli p) (cliffordAngle k)) := by
  have hH := hermitianPauli_isHermitian p
  have hsq := hermitianPauli_mul_self p
  refine ⟨pauliRotation_mem_unitaryGroup hH hsq _, fun q ↦ ?_⟩
  by_cases hcomm : sympInner p q = false
  · have hc : hermitianPauli p * hermitianPauli q = hermitianPauli q * hermitianPauli p := by
      rw [hermitianPauli_mul_comm_or_anticomm, hcomm, signVal_false, Complex.ofReal_one, one_smul]
    exact ⟨false, q, by
      rw [pauliRotation_conj_of_commute hH hsq hc, signVal_false, Complex.ofReal_one, one_smul]⟩
  · have hanti_bool : sympInner p q = true := Bool.eq_true_of_not_eq_false hcomm
    have hanti : hermitianPauli p * hermitianPauli q = -(hermitianPauli q * hermitianPauli p) := by
      rw [hermitianPauli_mul_comm_or_anticomm, hanti_bool, signVal_true, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_smul]
    rw [pauliRotation_conj_of_anticommute hH hsq hanti]
    rcases I_smul_hermitianPauli_mul_of_anticommute hanti_bool with ⟨s, hs⟩
    rw [hs]
    fin_cases k
    · exact ⟨false, q, by simp [cliffordAngle_zero]⟩
    · exact ⟨s, (p.1 + q.1, p.2 + q.2), by simp [cliffordAngle_one]⟩
    · exact ⟨true, q, by simp [cliffordAngle_two]⟩
    · refine ⟨!s, (p.1 + q.1, p.2 + q.2), ?_⟩
      have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_two]
      simp [cliffordAngle_three, hcos3, hsin3]

/-- The computational all-zero state `(|0⟩⟨0|)^{⊗ n}` built on `Cslib.Quantum.pureState` and
`Cslib.Quantum.ket`. -/
noncomputable def allZeroState (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pureState (ket (fun _ : Fin n ↦ false))

/-- `allZeroState n` is a valid density matrix. -/
theorem isDensityMatrix_allZeroState (n : ℕ) : IsDensityMatrix (allZeroState n) :=
  isDensityMatrix_pureState (norm_ket _)

/-- Expectation value of `hermitianPauli p` in `allZeroState n`: `1` if `p` is `Z`-type (`p.1 = 0`)
and `0` otherwise. -/
theorem trace_allZeroState_mul_hermitianPauli {n : ℕ} (p : PauliLabel n) :
    (allZeroState n * hermitianPauli p).trace = if p.1 = 0 then 1 else 0 := by
  have htr : (allZeroState n * hermitianPauli p).trace =
      hermitianPauli p (fun _ ↦ false) (fun _ ↦ false) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, allZeroState, pureState_apply,
      ket_apply]
    rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
    · rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [htr, hermitianPauli, Matrix.smul_apply, pauliString_apply, smul_eq_mul]
  have hz : (fun _ : Fin n ↦ false) = (0 : Fin n → Bool) := rfl
  by_cases ha : p.1 = 0
  · have hw : overlapWeight (0 : Fin n → Bool) p.2 = 0 := by
      simp [overlapWeight]
    have h0 : (0 : Bool) = false := rfl
    simp only [ha, ↓reduceIte, hw, pow_zero, one_mul, hz, zero_add]
    rw [dotProduct_zero, h0, signVal_false, Complex.ofReal_one]
  · simp only [ha, ↓reduceIte]
    rw [hz, zero_add]
    have hne : (0 : Fin n → Bool) ≠ p.1 := fun h ↦ ha h.symm
    simp only [hne, ↓reduceIte, mul_zero]

/-- A pure **stabilizer state** on `n` qubits: `C (|0⟩⟨0|)^{⊗ n} Cᴴ` for some Clifford unitary
`C`. -/
def IsStabilizerState {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
    IsCliffordUnitary C ∧ ρ = C * allZeroState n * Cᴴ

/-- `allZeroState n` is a stabilizer state. -/
theorem isStabilizerState_allZeroState (n : ℕ) : IsStabilizerState (allZeroState n) :=
  ⟨1, isCliffordUnitary_one n, by simp⟩

/-- Every stabilizer state is a density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem IsStabilizerState.isDensityMatrix {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ) :
    IsDensityMatrix ρ := by
  rcases hρ with ⟨C, hC, rfl⟩
  exact (isDensityMatrix_allZeroState n).conj_unitary hC.1

/-- Conjugating a stabilizer state by a Clifford unitary yields a stabilizer state. -/
theorem IsStabilizerState.conj_clifford {n : ℕ}
    {ρ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsStabilizerState ρ) (hU : IsCliffordUnitary U) :
    IsStabilizerState (U * ρ * Uᴴ) := by
  rcases hρ with ⟨C, hC, rfl⟩
  refine ⟨U * C, hU.mul hC, ?_⟩
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Every pure stabilizer state is a rank-1 projection (`ρ * ρ = ρ`). -/
theorem IsStabilizerState.mul_self {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ) :
    ρ * ρ = ρ := by
  have hall : allZeroState n * allZeroState n = allZeroState n := by
    ext i j
    simp only [allZeroState, Matrix.mul_apply, pureState_apply, ket_apply]
    rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rcases hρ with ⟨C, hC, rfl⟩
  have hC' : Cᴴ * C = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC.1
  calc
    C * allZeroState n * Cᴴ * (C * allZeroState n * Cᴴ)
      = C * allZeroState n * (Cᴴ * C) * allZeroState n * Cᴴ := by simp only [Matrix.mul_assoc]
    _ = C * (allZeroState n * allZeroState n) * Cᴴ := by
        rw [hC', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = C * allZeroState n * Cᴴ := by rw [hall]

/-- Expectation value of a Hermitian Pauli string in a stabilizer state is real and lies in
`{-1, 0, 1}` (Section 2.2, line 142). -/
theorem IsStabilizerState.trace_hermitianPauli_values {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ) (p : PauliLabel n) :
    (ρ * hermitianPauli p).trace = 0 ∨
      (ρ * hermitianPauli p).trace = 1 ∨
      (ρ * hermitianPauli p).trace = -1 := by
  rcases hρ with ⟨C, hC, rfl⟩
  have hcyc : (C * allZeroState n * Cᴴ * hermitianPauli p).trace =
      (allZeroState n * (Cᴴ * hermitianPauli p * C)).trace := by
    calc
      (C * allZeroState n * Cᴴ * hermitianPauli p).trace
        = (C * (allZeroState n * Cᴴ * hermitianPauli p)).trace := by simp only [Matrix.mul_assoc]
      _ = (allZeroState n * Cᴴ * hermitianPauli p * C).trace := Matrix.trace_mul_comm _ _
      _ = (allZeroState n * (Cᴴ * hermitianPauli p * C)).trace := by simp only [Matrix.mul_assoc]
  rcases hC.2 p with ⟨s, q, hq⟩
  rw [hcyc, hq, Matrix.mul_smul, Matrix.trace_smul, trace_allZeroState_mul_hermitianPauli,
    smul_eq_mul]
  by_cases hq1 : q.1 = 0
  · simp only [hq1, ↓reduceIte, mul_one]
    cases s
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by simp))
  · simp only [hq1, ↓reduceIte, mul_zero, true_or]

/-- **Product closure of non-zero Pauli strings in a stabilizer state (Section 4, line 332):**
if two Pauli strings `p₁, p₂` both have non-zero expectation in a stabilizer state `ρ`, then they
commute and their Hermitian product has non-zero expectation equal to the product of their
expectations. -/
theorem stabilizer_nonzero_pauli_mul {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ)
    {p₁ p₂ : PauliLabel n}
    (h₁ : (ρ * hermitianPauli p₁).trace ≠ 0)
    (h₂ : (ρ * hermitianPauli p₂).trace ≠ 0) :
    sympInner p₁ p₂ = false ∧
      (ρ * (hermitianPauli p₁ * hermitianPauli p₂)).trace =
        (ρ * hermitianPauli p₁).trace * (ρ * hermitianPauli p₂).trace := by
  rcases hρ with ⟨C, hC, rfl⟩
  have hcyc : ∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      (C * allZeroState n * Cᴴ * A).trace = (allZeroState n * (Cᴴ * A * C)).trace := fun A ↦ by
    calc
      (C * allZeroState n * Cᴴ * A).trace
        = (C * (allZeroState n * Cᴴ * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (allZeroState n * Cᴴ * A * C).trace := Matrix.trace_mul_comm _ _
      _ = (allZeroState n * (Cᴴ * A * C)).trace := by simp only [Matrix.mul_assoc]
  rcases hC.2 p₁ with ⟨s₁, q₁, hq₁⟩
  rcases hC.2 p₂ with ⟨s₂, q₂, hq₂⟩
  rw [hcyc, hq₁, Matrix.mul_smul, Matrix.trace_smul, trace_allZeroState_mul_hermitianPauli,
    smul_eq_mul] at h₁
  rw [hcyc, hq₂, Matrix.mul_smul, Matrix.trace_smul, trace_allZeroState_mul_hermitianPauli,
    smul_eq_mul] at h₂
  have hq1_zero : q₁.1 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero] at h₁
    exact h₁ rfl
  have hq2_zero : q₂.1 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero] at h₂
    exact h₂ rfl
  have hC_mul : C * Cᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC.1
  have hq_prod :
      Cᴴ * (hermitianPauli p₁ * hermitianPauli p₂) * C =
        (signVal (s₁ ^^ s₂) : ℂ) • hermitianPauli (0, q₁.2 + q₂.2) := by
    have hq_comm : hermitianPauli q₁ * hermitianPauli q₂ = hermitianPauli (0, q₁.2 + q₂.2) := by
      have hw0 : ∀ b : Fin n → Bool, overlapWeight (0 : Fin n → Bool) b = 0 := fun _ ↦ by
        simp [overlapWeight]
      simp only [hermitianPauli, hq1_zero, hq2_zero, hw0, pow_zero, one_smul, pauliString,
        pauliXPow_zero, Matrix.one_mul, pauliZPow_mul]
    calc
      Cᴴ * (hermitianPauli p₁ * hermitianPauli p₂) * C
        = (Cᴴ * hermitianPauli p₁ * C) * (Cᴴ * hermitianPauli p₂ * C) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc C Cᴴ, hC_mul, Matrix.one_mul]
      _ = ((signVal s₁ : ℂ) • hermitianPauli q₁) * ((signVal s₂ : ℂ) • hermitianPauli q₂) := by
          rw [hq₁, hq₂]
      _ = (signVal (s₁ ^^ s₂) : ℂ) • hermitianPauli (0, q₁.2 + q₂.2) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← signVal_xor,
            hq_comm]
  have hcomm : sympInner p₁ p₂ = false := by
    have hq_symp : sympInner q₁ q₂ = false := by simp [sympInner, hq1_zero, hq2_zero]
    have hq_c : hermitianPauli q₁ * hermitianPauli q₂ = hermitianPauli q₂ * hermitianPauli q₁ := by
      rw [hermitianPauli_mul_comm_or_anticomm, hq_symp, signVal_false, Complex.ofReal_one, one_smul]
    have hp_c : hermitianPauli p₁ * hermitianPauli p₂ = hermitianPauli p₂ * hermitianPauli p₁ := by
      have hconj : Cᴴ * (hermitianPauli p₁ * hermitianPauli p₂) * C =
          Cᴴ * (hermitianPauli p₂ * hermitianPauli p₁) * C := by
        calc
          Cᴴ * (hermitianPauli p₁ * hermitianPauli p₂) * C
            = (Cᴴ * hermitianPauli p₁ * C) * (Cᴴ * hermitianPauli p₂ * C) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc C Cᴴ, hC_mul, Matrix.one_mul]
          _ = ((signVal s₁ : ℂ) • hermitianPauli q₁) * ((signVal s₂ : ℂ) • hermitianPauli q₂) := by
              rw [hq₁, hq₂]
          _ = ((signVal s₂ : ℂ) • hermitianPauli q₂) * ((signVal s₁ : ℂ) • hermitianPauli q₁) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul, smul_smul, mul_comm, hq_c]
          _ = (Cᴴ * hermitianPauli p₂ * C) * (Cᴴ * hermitianPauli p₁ * C) := by rw [hq₁, hq₂]
          _ = Cᴴ * (hermitianPauli p₂ * hermitianPauli p₁) * C := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc C Cᴴ, hC_mul, Matrix.one_mul]
      have hcancel := congrArg (fun M ↦ C * M * Cᴴ) hconj
      have hsimp : ∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, C * (Cᴴ * A * C) * Cᴴ = A :=
        fun A ↦ by
          calc
            C * (Cᴴ * A * C) * Cᴴ = (C * Cᴴ) * A * (C * Cᴴ) := by simp only [Matrix.mul_assoc]
            _ = A := by rw [hC_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hsimp, hsimp] at hcancel
      exact hcancel
    by_contra hne
    have htrue : sympInner p₁ p₂ = true := Bool.eq_true_of_not_eq_false hne
    rw [hermitianPauli_mul_comm_or_anticomm, htrue, signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul] at hp_c
    have hzero : hermitianPauli p₂ * hermitianPauli p₁ = 0 := by
      have h2 : (2 : ℂ) • (hermitianPauli p₂ * hermitianPauli p₁) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hp_c.symm
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      exact (smul_eq_zero.mp h2).resolve_left h2ne
    have h1eq0 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
      calc
        1 = hermitianPauli p₂ * (hermitianPauli p₂ * hermitianPauli p₁) * hermitianPauli p₁ := by
          simp only [Matrix.mul_assoc, hermitianPauli_mul_self, Matrix.mul_one]
        _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    have := congrFun (congrFun h1eq0 (fun _ ↦ false)) (fun _ ↦ false)
    simp at this
  refine ⟨hcomm, ?_⟩
  rw [hcyc, hq_prod, hcyc, hq₁, hcyc, hq₂]
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_allZeroState_mul_hermitianPauli,
    hq1_zero, hq2_zero, ↓reduceIte, smul_eq_mul, mul_one, signVal_xor, Complex.ofReal_mul]

/-! ### Real-valued expectation values and operator bounds -/

/-- Quantum expectation value `Re(Tr[ρ Uᴴ O U])` of an observable `O` under unitary `U` and
initial state `ρ` (Eq. (1)). -/
noncomputable def expectVal {n : ℕ}
    (ρ U O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  (ρ * Uᴴ * O * U).trace.re

/-- Unfolding `expectVal` as the real part of the trace `Tr[ρ Uᴴ O U]`. -/
theorem expectVal_eq_re_trace {n : ℕ}
    (ρ U O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    expectVal ρ U O = (ρ * Uᴴ * O * U).trace.re := by
  rfl

/-- Expectation value under a factored unitary `U = A * V * B` transforms `ρ ↦ B ρ Bᴴ` and
`O ↦ Aᴴ O A`. -/
theorem expectVal_mul_mul {n : ℕ}
    (ρ A V B O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    expectVal ρ (A * V * B) O = expectVal (B * ρ * Bᴴ) V (Aᴴ * O * A) := by
  rw [expectVal, expectVal, conjTranspose_mul, conjTranspose_mul]
  congr 1
  calc
    (ρ * (Bᴴ * (Vᴴ * Aᴴ)) * O * (A * V * B)).trace
      = (B * (ρ * (Bᴴ * (Vᴴ * Aᴴ)) * O * (A * V))).trace := by
        simpa only [Matrix.mul_assoc] using
          Matrix.trace_mul_comm (ρ * (Bᴴ * (Vᴴ * Aᴴ)) * O * (A * V)) B
    _ = (B * ρ * Bᴴ * Vᴴ * (Aᴴ * O * A) * V).trace := by
        simp only [Matrix.mul_assoc]

/-- Expectation value of a Hermitian Pauli string in a stabilizer state after a Clifford unitary
lies in `{0, 1, -1}` (Section 2.2, line 142). -/
theorem IsStabilizerState.expectVal_clifford_values {n : ℕ}
    {ρ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsStabilizerState ρ) (hU : IsCliffordUnitary U) (p : PauliLabel n) :
    expectVal ρ U (hermitianPauli p) = 0 ∨
      expectVal ρ U (hermitianPauli p) = 1 ∨
      expectVal ρ U (hermitianPauli p) = -1 := by
  have hstab : IsStabilizerState (U * ρ * Uᴴ) := hρ.conj_clifford hU
  have hcyc : (ρ * Uᴴ * hermitianPauli p * U).trace = ((U * ρ * Uᴴ) * hermitianPauli p).trace := by
    calc
      (ρ * Uᴴ * hermitianPauli p * U).trace
        = (U * (ρ * Uᴴ * hermitianPauli p)).trace := Matrix.trace_mul_comm _ _
      _ = ((U * ρ * Uᴴ) * hermitianPauli p).trace := by simp only [Matrix.mul_assoc]
  have hval := hstab.trace_hermitianPauli_values p
  rw [← hcyc] at hval
  rcases hval with h0 | h1 | hm1
  · left; simp [expectVal, h0]
  · right; left; simp [expectVal, h1]
  · right; right; simp [expectVal, hm1]

/-- For Hermitian `ρ` and `O`, the complex trace `Tr[ρ Uᴴ O U]` is purely real. -/
theorem trace_expectVal_im_eq_zero {n : ℕ}
    {ρ U O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ρ.IsHermitian) (hO : O.IsHermitian) :
    (ρ * Uᴴ * O * U).trace.im = 0 := by
  have hconj : star (ρ * Uᴴ * O * U).trace = (ρ * Uᴴ * O * U).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.eq, hO.eq]
    calc
      (Uᴴ * (O * (U * ρ))).trace = ((Uᴴ * O * U) * ρ).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * (Uᴴ * O * U)).trace := Matrix.trace_mul_comm _ _
      _ = (ρ * Uᴴ * O * U).trace := by simp only [Matrix.mul_assoc]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The complex trace `Tr[ρ Uᴴ O U]` equals `(expectVal ρ U O : ℂ)` for Hermitian `ρ, O`. -/
theorem trace_eq_ofReal_expectVal {n : ℕ}
    {ρ U O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ρ.IsHermitian) (hO : O.IsHermitian) :
    (ρ * Uᴴ * O * U).trace = (expectVal ρ U O : ℂ) := by
  apply Complex.ext
  · simp [expectVal]
  · simpa using trace_expectVal_im_eq_zero hρ hO

/-- Linearity of `expectVal` in the observable under finite sums. -/
theorem expectVal_sum_smul {n : ℕ} {α : Type*} (s : Finset α)
    (ρ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (c : α → ℝ) (O : α → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    expectVal ρ U (∑ a ∈ s, (c a : ℂ) • O a) = ∑ a ∈ s, c a * expectVal ρ U (O a) := by
  simp only [expectVal, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- For any density matrix `ρ`, unitary `U`, and Hermitian Pauli string `P`, the expectation value
satisfies `|Tr[ρ Uᴴ P U]| ≤ 1` (Section 3.1, line 174). -/
theorem abs_expectVal_hermitianPauli_le_one {n : ℕ}
    {ρ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (p : PauliLabel n) :
    |expectVal ρ U (hermitianPauli p)| ≤ 1 := by
  let σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U * ρ * Uᴴ
  have hσ : IsDensityMatrix σ := hρ.conj_unitary hU
  let P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hermitianPauli p
  have hPH : P.IsHermitian := hermitianPauli_isHermitian p
  have hPsq : P * P = 1 := hermitianPauli_mul_self p
  have hcyc : (ρ * Uᴴ * P * U).trace = (σ * P).trace := by
    calc
      (ρ * Uᴴ * P * U).trace = (U * (ρ * Uᴴ * P)).trace := Matrix.trace_mul_comm _ _
      _ = (σ * P).trace := by simp only [σ, Matrix.mul_assoc]
  have hsub_psd : ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - P).PosSemidef := by
    have hfac : (1 - P) = ((1 / 2 : ℝ) : ℂ) • ((1 - P)ᴴ * (1 - P)) := by
      rw [conjTranspose_sub, conjTranspose_one, hPH.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPsq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hfac]
    have hnn : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.le_def]; simp
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 - P)).smul hnn
  have hadd_psd : ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + P).PosSemidef := by
    have hfac : (1 + P) = ((1 / 2 : ℝ) : ℂ) • ((1 + P)ᴴ * (1 + P)) := by
      rw [conjTranspose_add, conjTranspose_one, hPH.eq, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPsq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hfac]
    have hnn : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.le_def]; simp
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 + P)).smul hnn
  have h1 := Matrix.PosSemidef.trace_mul_nonneg hσ.posSemidef hsub_psd
  have h2 := Matrix.PosSemidef.trace_mul_nonneg hσ.posSemidef hadd_psd
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hσ.trace_eq_one, Complex.le_def] at h1
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, hσ.trace_eq_one, Complex.le_def] at h2
  simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.one_re] at h1 h2
  rw [expectVal, hcyc, abs_le]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2405_05332
