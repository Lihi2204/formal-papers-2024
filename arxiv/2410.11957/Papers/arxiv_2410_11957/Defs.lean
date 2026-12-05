module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Quantum Definitions for Agnostic Process Tomography

Core definitions and foundational lemmas for `arXiv:2410.11957` (*Agnostic Process Tomography* by
Chirag Wadhwa, Laura Lewis, Elham Kashefi, and Mina Doosti), Section 2 and
the shared Pauli, Choi-state, channel Fourier, locality, and Frobenius distance infrastructure
used throughout Section 3.

## Main definitions

* `Papers.arxiv_2410_11957.Pauli1`: single-qubit Pauli alphabet `{I, X, Y, Z}` and matrix
  representation reusing `Cslib.Quantum.pauliX`, `pauliY`, and `pauliZ`.
* `Papers.arxiv_2410_11957.PauliString`: `n`-qubit Pauli strings `Fin n → Pauli1`, with matrix
  `pauliStringMatrix`, support `pauliSupport`, and weight `pauliWeight`.
* `Papers.arxiv_2410_11957.pauliCoeff`: normalized Pauli coefficient `Â_x = Tr(σ_xᴴ A) / 2^n`.
* `Papers.arxiv_2410_11957.vecState`: vectorized operator `|v(A)⟩ = (A ⊗ I) |Φ⁺⟩` built on
  `Cslib.Quantum.maxEntangled`.
* `Papers.arxiv_2410_11957.IsQuantumChannel`, `choiState`, `channelFourierCoeff`: completely
  positive trace-preserving (CPTP) superoperators, Choi density matrix `v(Φ)`, and channel Fourier
  coefficients `Φ̂(x, y)`.
* `Papers.arxiv_2410_11957.OpNormLE`, `IsKLocal`: operator-norm bound and `k`-local observables.
* `Papers.arxiv_2410_11957.frobeniusNorm`, `normalizedFrobeniusDist`: Frobenius norm and
  normalized Frobenius distance `d_F(A, B)`.
-/

public section

namespace Papers.arxiv_2410_11957

open Matrix Finset Cslib.Quantum
open scoped Kronecker BigOperators ComplexOrder

/-! ### Single-qubit and `n`-qubit Pauli operators -/

/-- The single-qubit Pauli alphabet `{I, X, Y, Z}`. -/
inductive Pauli1 : Type
  /-- The identity operator `I`. -/
  | I
  /-- The bit-flip Pauli operator `X`. -/
  | X
  /-- The combined bit/phase-flip Pauli operator `Y`. -/
  | Y
  /-- The phase-flip Pauli operator `Z`. -/
  | Z
  deriving DecidableEq, Repr

instance instFintypePauli1 : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := fun x => by cases x <;> simp

@[simp] theorem card_pauli1 : Fintype.card Pauli1 = 4 := rfl

/-- The `2 × 2` complex matrix of a single-qubit Pauli operator, reusing `Cslib.Quantum.pauliX`,
`Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`. -/
noncomputable def pauli1Matrix : Pauli1 → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => Cslib.Quantum.pauliY
  | .Z => Cslib.Quantum.pauliZ

@[simp] theorem pauli1Matrix_I : pauli1Matrix .I = 1 := by rfl
@[simp] theorem pauli1Matrix_X : pauli1Matrix .X = Cslib.Quantum.pauliX := by rfl
@[simp] theorem pauli1Matrix_Y : pauli1Matrix .Y = Cslib.Quantum.pauliY := by rfl
@[simp] theorem pauli1Matrix_Z : pauli1Matrix .Z = Cslib.Quantum.pauliZ := by rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauli1Matrix_isHermitian (p : Pauli1) : (pauli1Matrix p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
@[simp] theorem pauli1Matrix_mul_self (p : Pauli1) : pauli1Matrix p * pauli1Matrix p = 1 := by
  cases p
  · exact one_mul 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem pauli1Matrix_mem_unitaryGroup (p : Pauli1) : pauli1Matrix p ∈ unitaryGroup Bool ℂ :=
  (pauli1Matrix_isHermitian p).mem_unitaryGroup_of_mul_self (pauli1Matrix_mul_self p)

/-- Hilbert–Schmidt orthogonality of single-qubit Pauli matrices:
`Tr(σ_p σ_q) = 2` if `p = q` and `0` otherwise. -/
theorem trace_pauli1Matrix_mul (p q : Pauli1) :
    (pauli1Matrix p * pauli1Matrix q).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [pauli1Matrix, Matrix.trace, Matrix.diag, Matrix.mul_apply] <;>
    norm_num

/-- Entrywise completeness identity for single-qubit Pauli matrices:
`∑ p : Pauli1, σ_p c' b' * σ_p b c = 2` if `b = b' ∧ c = c'` and `0` otherwise. -/
theorem sum_pauli1Matrix_mul_entry (b c b' c' : Bool) :
    (∑ p : Pauli1, pauli1Matrix p c' b' * pauli1Matrix p b c) =
      if b = b' ∧ c = c' then 2 else 0 := by
  have hsum : ∀ f : Pauli1 → ℂ, (∑ p : Pauli1, f p) = f .I + f .X + f .Y + f .Z := by
    intro f
    change (Finset.sum {.I, .X, .Y, .Z} f) = _
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [pauli1Matrix] <;> ring

/-- An `n`-qubit Pauli string `x ∈ P_n = {I, X, Y, Z}^n`. -/
abbrev PauliString (n : ℕ) : Type := Fin n → Pauli1

/-- The identity `n`-qubit Pauli string `I^{⊗ n}`. -/
def pauliId (n : ℕ) : PauliString n := fun _ => .I

@[simp] theorem pauliId_apply (n : ℕ) (i : Fin n) : pauliId n i = .I := by rfl

/-- The support of an `n`-qubit Pauli string: qubits where the factor is non-identity. -/
def pauliSupport {n : ℕ} (x : PauliString n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ .I

/-- The weight (locality) of an `n`-qubit Pauli string. -/
def pauliWeight {n : ℕ} (x : PauliString n) : ℕ := (pauliSupport x).card

theorem pauliWeight_eq_card {n : ℕ} (x : PauliString n) :
    pauliWeight x = (pauliSupport x).card := by rfl

@[simp] theorem mem_pauliSupport {n : ℕ} {x : PauliString n} {i : Fin n} :
    i ∈ pauliSupport x ↔ x i ≠ .I := by
  simp [pauliSupport]

@[simp] theorem pauliSupport_pauliId (n : ℕ) : pauliSupport (pauliId n) = ∅ := by
  ext i
  simp [pauliSupport, pauliId]

@[simp] theorem pauliWeight_pauliId (n : ℕ) : pauliWeight (pauliId n) = 0 := by
  simp [pauliWeight]

/-- The `2^n × 2^n` matrix `σ_x = ⊗_{i=1}^n σ_{x_i}` of an `n`-qubit Pauli string `x`. -/
noncomputable def pauliStringMatrix {n : ℕ} (x : PauliString n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun b c => ∏ i : Fin n, pauli1Matrix (x i) (b i) (c i)

@[simp] theorem pauliStringMatrix_apply {n : ℕ} (x : PauliString n) (b c : Fin n → Bool) :
    pauliStringMatrix x b c = ∏ i : Fin n, pauli1Matrix (x i) (b i) (c i) := by rfl

private theorem exists_ne_of_fun_ne {α β : Type*} {f g : α → β} (h : f ≠ g) :
    ∃ i : α, f i ≠ g i := by
  by_contra hall
  push Not at hall
  exact h (funext hall)

@[simp] theorem pauliStringMatrix_pauliId (n : ℕ) :
    pauliStringMatrix (pauliId n) = 1 := by
  ext b c
  simp only [pauliStringMatrix_apply, pauliId_apply, pauli1Matrix_I, Matrix.one_apply]
  by_cases h : b = c
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
    obtain ⟨i, hi⟩ := exists_ne_of_fun_ne h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every `n`-qubit Pauli string matrix is Hermitian. -/
theorem pauliStringMatrix_isHermitian {n : ℕ} (x : PauliString n) :
    (pauliStringMatrix x).IsHermitian := by
  ext b c
  simp only [conjTranspose_apply, pauliStringMatrix_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1Matrix_isHermitian (x i)) (b i)) (c i)
  simpa only [conjTranspose_apply, Complex.star_def] using h

/-- The product of two `n`-qubit Pauli matrices factors coordinatewise. -/
theorem pauliStringMatrix_mul_apply {n : ℕ} (x y : PauliString n) (b c : Fin n → Bool) :
    (pauliStringMatrix x * pauliStringMatrix y) b c =
      ∏ i : Fin n, (pauli1Matrix (x i) * pauli1Matrix (y i)) (b i) (c i) := by
  simp only [Matrix.mul_apply, pauliStringMatrix_apply]
  trans ∑ d : Fin n → Bool, ∏ i : Fin n,
      (pauli1Matrix (x i) (b i) (d i) * pauli1Matrix (y i) (d i) (c i))
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.prod_mul_distrib]
  · exact (Fintype.prod_sum (fun i d =>
      pauli1Matrix (x i) (b i) d * pauli1Matrix (y i) d (c i))).symm

/-- Every `n`-qubit Pauli string matrix squares to the identity. -/
@[simp] theorem pauliStringMatrix_mul_self {n : ℕ} (x : PauliString n) :
    pauliStringMatrix x * pauliStringMatrix x = 1 := by
  ext b c
  rw [pauliStringMatrix_mul_apply]
  simp only [pauli1Matrix_mul_self, Matrix.one_apply]
  by_cases h : b = c
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
    obtain ⟨i, hi⟩ := exists_ne_of_fun_ne h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every `n`-qubit Pauli string matrix is unitary. -/
theorem pauliStringMatrix_mem_unitaryGroup {n : ℕ} (x : PauliString n) :
    pauliStringMatrix x ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (pauliStringMatrix_isHermitian x).mem_unitaryGroup_of_mul_self (pauliStringMatrix_mul_self x)

/-- Hilbert–Schmidt orthogonality of `n`-qubit Pauli matrices:
`Tr(σ_x σ_y) = 2^n` if `x = y` and `0` otherwise. -/
theorem trace_pauliStringMatrix_mul {n : ℕ} (x y : PauliString n) :
    (pauliStringMatrix x * pauliStringMatrix y).trace =
      if x = y then (2 ^ n : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliStringMatrix_mul_apply]
  have hprod : (∑ b : Fin n → Bool, ∏ i : Fin n,
      (pauli1Matrix (x i) * pauli1Matrix (y i)) (b i) (b i)) =
      ∏ i : Fin n, ∑ d : Bool, (pauli1Matrix (x i) * pauli1Matrix (y i)) d d :=
    (Fintype.prod_sum (fun i d => (pauli1Matrix (x i) * pauli1Matrix (y i)) d d)).symm
  rw [hprod]
  have htr : ∀ i : Fin n, (∑ b : Bool, (pauli1Matrix (x i) * pauli1Matrix (y i)) b b) =
      if x i = y i then (2 : ℂ) else 0 := fun i => trace_pauli1Matrix_mul (x i) (y i)
  simp_rw [htr]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
    obtain ⟨i, hi⟩ := exists_ne_of_fun_ne h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Trace of a single `n`-qubit Pauli matrix. -/
theorem trace_pauliStringMatrix {n : ℕ} (x : PauliString n) :
    (pauliStringMatrix x).trace = if x = pauliId n then (2 ^ n : ℂ) else 0 := by
  have h := trace_pauliStringMatrix_mul x (pauliId n)
  simpa only [pauliStringMatrix_pauliId, mul_one] using h

/-- Entrywise completeness identity for `n`-qubit Pauli matrices. -/
theorem sum_pauliStringMatrix_mul_entry {n : ℕ} (b c b' c' : Fin n → Bool) :
    (∑ x : PauliString n, pauliStringMatrix x c' b' * pauliStringMatrix x b c) =
      if b = b' ∧ c = c' then (2 ^ n : ℂ) else 0 := by
  trans ∑ x : PauliString n, ∏ i : Fin n,
      (pauli1Matrix (x i) (c' i) (b' i) * pauli1Matrix (x i) (b i) (c i))
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [pauliStringMatrix_apply, ← Finset.prod_mul_distrib]
  · have hprod : (∑ x : PauliString n, ∏ i : Fin n,
        (pauli1Matrix (x i) (c' i) (b' i) * pauli1Matrix (x i) (b i) (c i))) =
        ∏ i : Fin n, ∑ p : Pauli1,
          pauli1Matrix p (c' i) (b' i) * pauli1Matrix p (b i) (c i) :=
      (Fintype.prod_sum (fun i p =>
        pauli1Matrix p (c' i) (b' i) * pauli1Matrix p (b i) (c i))).symm
    rw [hprod]
    simp_rw [sum_pauli1Matrix_mul_entry]
    by_cases h : b = b' ∧ c = c'
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
      have hex : ∃ i : Fin n, ¬(b i = b' i ∧ c i = c' i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ### Pauli coefficients and Parseval identity -/

/-- The normalized Pauli coefficient `Â_x = Tr(σ_xᴴ A) / 2^n` of an `n`-qubit operator `A`. -/
noncomputable def pauliCoeff {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n) : ℂ :=
  ((pauliStringMatrix x)ᴴ * A).trace / (2 ^ n : ℂ)

theorem pauliCoeff_eq_trace_mul {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n) :
    pauliCoeff A x = (pauliStringMatrix x * A).trace / (2 ^ n : ℂ) := by
  rw [pauliCoeff, (pauliStringMatrix_isHermitian x).eq]

@[simp] theorem pauliCoeff_pauliStringMatrix {n : ℕ} (x y : PauliString n) :
    pauliCoeff (pauliStringMatrix y) x = if x = y then 1 else 0 := by
  rw [pauliCoeff_eq_trace_mul, trace_pauliStringMatrix_mul]
  have hne : (2 ^ n : ℂ) ≠ 0 := by positivity
  split_ifs <;> simp [hne]

theorem pauliCoeff_add {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n) :
    pauliCoeff (A + B) x = pauliCoeff A x + pauliCoeff B x := by
  simp only [pauliCoeff, mul_add, trace_add, add_div]

theorem pauliCoeff_smul {n : ℕ} (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n) :
    pauliCoeff (c • A) x = c * pauliCoeff A x := by
  simp only [pauliCoeff, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc]

theorem pauliCoeff_conjTranspose {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliString n) :
    pauliCoeff Aᴴ x = star (pauliCoeff A x) := by
  rw [pauliCoeff_eq_trace_mul, pauliCoeff_eq_trace_mul, Complex.star_def, map_div₀]
  have h2 : (starRingEnd ℂ) (2 ^ n : ℂ) = (2 ^ n : ℂ) := by rw [map_pow, map_ofNat]
  rw [h2]
  congr 1
  have htr : (starRingEnd ℂ) (pauliStringMatrix x * A).trace =
      (Aᴴ * (pauliStringMatrix x)ᴴ).trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
  rw [htr, (pauliStringMatrix_isHermitian x).eq, Matrix.trace_mul_comm]

/-- A Hermitian operator has real Pauli coefficients. -/
theorem pauliCoeff_im_eq_zero_of_isHermitian {n : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A.IsHermitian) (x : PauliString n) :
    (pauliCoeff A x).im = 0 := by
  have h := pauliCoeff_conjTranspose A x
  rw [hA.eq] at h
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Every `n`-qubit operator expands uniquely in the Pauli basis:
`A = ∑_{x ∈ P_n} Â_x σ_x`. -/
theorem pauli_expansion {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ x : PauliString n, pauliCoeff A x • pauliStringMatrix x := by
  ext b c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff_eq_trace_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hne : (2 ^ n : ℂ) ≠ 0 := by positivity
  calc
    A b c = (∑ b' : Fin n → Bool, ∑ c' : Fin n → Bool,
        A b' c' * (if b = b' ∧ c = c' then (2 ^ n : ℂ) else 0)) / (2 ^ n : ℂ) := by
      have hinner : ∀ b' : Fin n → Bool,
          (∑ c' : Fin n → Bool, A b' c' * (if b = b' ∧ c = c' then (2 ^ n : ℂ) else 0)) =
            if b = b' then A b c * (2 ^ n : ℂ) else 0 := by
        intro b'
        by_cases hb : b = b'
        · subst hb
          simp
        · simp [hb]
      simp_rw [hinner]
      simp [hne]
    _ = (∑ b' : Fin n → Bool, ∑ c' : Fin n → Bool,
        A b' c' * ∑ x : PauliString n,
          pauliStringMatrix x c' b' * pauliStringMatrix x b c) / (2 ^ n : ℂ) := by
      simp_rw [sum_pauliStringMatrix_mul_entry]
    _ = (∑ x : PauliString n, ∑ c' : Fin n → Bool, ∑ b' : Fin n → Bool,
        pauliStringMatrix x c' b' * A b' c' * pauliStringMatrix x b c) / (2 ^ n : ℂ) := by
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ c' : Fin n → Bool, ∑ x : PauliString n, ∑ b' : Fin n → Bool,
          A b' c' * (pauliStringMatrix x c' b' * pauliStringMatrix x b c)
      · refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c' _ =>
          Finset.sum_congr rfl fun b' _ => ?_
        ring
    _ = ∑ x : PauliString n,
        (∑ c' : Fin n → Bool, ∑ b' : Fin n → Bool,
          pauliStringMatrix x c' b' * A b' c') / (2 ^ n : ℂ) * pauliStringMatrix x b c := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_div_right_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_mul]

/-- Parseval's identity for the Pauli expansion:
`∑_{x ∈ P_n} |Â_x|² = Tr(Aᴴ A) / 2^n`. -/
theorem pauli_parseval {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∑ x : PauliString n, ‖pauliCoeff A x‖ ^ 2) = ((Aᴴ * A).trace).re / (2 ^ n : ℝ) := by
  have htr : (Aᴴ * A).trace =
      (2 ^ n : ℂ) * ∑ x : PauliString n, ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [pauli_expansion A]
    simp only [conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
    have hinner : ∀ x : PauliString n,
        (∑ y : PauliString n,
          pauliCoeff A x * (star (pauliCoeff A y) *
            ((pauliStringMatrix y)ᴴ * pauliStringMatrix x).trace)) =
          (2 ^ n : ℂ) * ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hterm : ∀ y : PauliString n,
          pauliCoeff A x * (star (pauliCoeff A y) *
            ((pauliStringMatrix y)ᴴ * pauliStringMatrix x).trace) =
            if y = x then (2 ^ n : ℂ) * ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro y
        rw [(pauliStringMatrix_isHermitian y).eq, trace_pauliStringMatrix_mul]
        by_cases hxy : y = x
        · subst hxy
          simp only [↓reduceIte]
          have hnorm : star (pauliCoeff A y) * pauliCoeff A y =
              ((‖pauliCoeff A y‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          calc
            pauliCoeff A y * (star (pauliCoeff A y) * (2 ^ n : ℂ))
                = (2 ^ n : ℂ) * (star (pauliCoeff A y) * pauliCoeff A y) := by ring
            _ = (2 ^ n : ℂ) * ((‖pauliCoeff A y‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
        · simp [hxy]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ x]
      simp only [Finset.mem_univ, ↓reduceIte]
    trans ∑ x : PauliString n, (2 ^ n : ℂ) * ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ)
    · exact Finset.sum_congr rfl fun x _ => hinner x
    · rw [← Finset.mul_sum]
  have hre := congrArg Complex.re htr
  have h2r : ((2 ^ n : ℂ) * ∑ x : PauliString n, ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ)).re =
      (2 ^ n : ℝ) * ∑ x : PauliString n, ‖pauliCoeff A x‖ ^ 2 := by
    have hcast : (2 ^ n : ℂ) * ∑ x : PauliString n, ((‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) =
        (((2 ^ n : ℝ) * ∑ x : PauliString n, ‖pauliCoeff A x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [h2r] at hre
  have hpos : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [hre, mul_div_cancel_left₀ _ hpos]

/-- For any `n`-qubit unitary `U`, the squared magnitudes of its Pauli coefficients sum to `1`. -/
theorem pauli_parseval_unitary {n : ℕ} {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ) :
    (∑ x : PauliString n, ‖pauliCoeff U x‖ ^ 2) = 1 := by
  rw [pauli_parseval]
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [hUU, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hre : ((2 ^ n : ℕ) : ℂ).re = (2 ^ n : ℝ) := by norm_cast
  have hpos : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [hre, div_self hpos]

/-! ### Vectorized / Choi state `|v(A)⟩ = (A ⊗ I) |Φ⁺⟩` -/

section VecState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vectorized (Choi) state `|v(A)⟩ = (A ⊗ I) |Φ⁺⟩ ∈ ℂ^{ι × ι}` of an operator `A`,
built on `Cslib.Quantum.maxEntangled`. -/
noncomputable def vecState (A : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp)

theorem vecState_ofLp_eq (A : Matrix ι ι ℂ) :
    (vecState A).ofLp = (A ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp := by rfl

theorem vecState_apply (A : Matrix ι ι ℂ) (i j : ι) :
    (vecState A).ofLp (i, j) = A i j * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
  simp only [vecState, WithLp.ofLp_toLp, mulVec, dotProduct, kroneckerMap_apply,
    Matrix.one_apply, maxEntangled_apply, Fintype.sum_prod_type]
  trans ∑ a : ι, if a = j then A i a * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ b : ι,
        A i a * (if j = b then (1 : ℂ) else 0) *
          (if a = b then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0) =
          if b = j then (if a = j then A i a * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0)
          else 0 := by
      intro b
      by_cases hbj : b = j
      · subst hbj
        by_cases hab : a = b <;> simp [hab]
      · have hjb : j ≠ b := Ne.symm hbj
        simp [hbj, hjb]
    simp_rw [hinner]
    simp
  · simp

/-- Inner product of vectorized operators equals the normalized Hilbert–Schmidt inner product:
`⟨v(A) | v(B)⟩ = Tr(Aᴴ B) / |ι|`. -/
theorem inner_vecState (A B : Matrix ι ι ℂ) :
    inner ℂ (vecState A) (vecState B) = (Aᴴ * B).trace / (Fintype.card ι : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  simp only [Pi.star_apply, vecState_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) = ((Fintype.card ι : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  calc
    ∑ x : ι, ∑ y : ι,
        B x y * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
          ((starRingEnd ℂ) (A x y) * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ))
        = (∑ i : ι, ∑ j : ι, (starRingEnd ℂ) (A i j) * B i j) *
            ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = (∑ j : ι, ∑ i : ι, (starRingEnd ℂ) (A i j) * B i j) / (Fintype.card ι : ℂ) := by
      rw [hsq, div_eq_mul_inv, Finset.sum_comm]
    _ = (Aᴴ * B).trace / (Fintype.card ι : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def]

/-- Norm squared of `|v(A)⟩` is `Tr(Aᴴ A) / |ι|`. -/
theorem norm_vecState_sq (A : Matrix ι ι ℂ) :
    ‖vecState A‖ ^ 2 = ((Aᴴ * A).trace).re / (Fintype.card ι : ℝ) := by
  have h := inner_vecState A A
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  have hnorm : ((RCLike.ofReal ‖vecState A‖ : ℂ) ^ 2).re = ‖vecState A‖ ^ 2 := by
    change (((‖vecState A‖ : ℂ) ^ 2)).re = ‖vecState A‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm] at hre
  have hdiv : ((Aᴴ * A).trace / (Fintype.card ι : ℂ)).re =
      ((Aᴴ * A).trace).re / (Fintype.card ι : ℝ) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  rw [hre, hdiv]

/-- For any unitary matrix `U`, `|v(U)⟩` is a unit vector. -/
theorem norm_vecState_of_unitary [Nonempty ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ‖vecState U‖ = 1 := by
  have hsq : ‖vecState U‖ ^ 2 = 1 := by
    rw [norm_vecState_sq]
    have hUU : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    rw [hUU, Matrix.trace_one]
    have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hpos]
  nlinarith [norm_nonneg (vecState U)]

end VecState

/-- The inner product `⟨v(σ_x) | v(A)⟩` equals the Pauli coefficient `Â_x`. -/
theorem inner_vecState_pauli {n : ℕ} (x : PauliString n)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    inner ℂ (vecState (pauliStringMatrix x)) (vecState A) = pauliCoeff A x := by
  rw [inner_vecState, pauliCoeff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

/-- The vectorized Pauli states `{|v(σ_x)⟩ : x ∈ P_n}` form an orthonormal family in
`ℂ^{2^n × 2^n}`. -/
theorem orthonormal_vecState_pauli (n : ℕ) :
    Orthonormal ℂ (fun x : PauliString n => vecState (pauliStringMatrix x)) := by
  rw [orthonormal_iff_ite]
  intro x y
  rw [inner_vecState_pauli, pauliCoeff_pauliStringMatrix]

/-! ### Quantum channels (CPTP superoperators), Choi state, and Fourier coefficients -/

section QuantumChannels

variable {ι : Type*}

/-- The tensor extension `(Φ ⊗ id_κ)` of a linear superoperator `Φ : M_ι(ℂ) →ₗ[ℂ] M_ι(ℂ)`
acting on bipartite matrices `M_{ι × κ}(ℂ)`. -/
def tensorRightMap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (κ : Type*) :
    Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun M p q := Φ (Matrix.of fun a b => M (a, p.2) (b, q.2)) p.1 q.1
  map_add' M N := by
    ext ⟨i, k⟩ ⟨j, l⟩
    let M' : Matrix ι ι ℂ := Matrix.of fun a b => M (a, k) (b, l)
    let N' : Matrix ι ι ℂ := Matrix.of fun a b => N (a, k) (b, l)
    have hMN : (Matrix.of fun a b => (M + N) (a, k) (b, l)) = M' + N' := rfl
    change Φ (Matrix.of fun a b => (M + N) (a, k) (b, l)) i j = (Φ M' + Φ N') i j
    rw [hMN, map_add]
  map_smul' c M := by
    ext ⟨i, k⟩ ⟨j, l⟩
    let M' : Matrix ι ι ℂ := Matrix.of fun a b => M (a, k) (b, l)
    have hcM : (Matrix.of fun a b => (c • M) (a, k) (b, l)) = c • M' := rfl
    change Φ (Matrix.of fun a b => (c • M) (a, k) (b, l)) i j = (c • Φ M') i j
    rw [hcM, map_smul]

@[simp] theorem tensorRightMap_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (κ : Type*)
    (M : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) (k l : κ) :
    tensorRightMap Φ κ M (i, k) (j, l) = Φ (Matrix.of fun a b => M (a, k) (b, l)) i j := by rfl

/-- A superoperator `Φ` is **completely positive** if `(Φ ⊗ id_{Fin m})` preserves positive
semidefiniteness for every auxiliary dimension `m`. -/
def IsCompletelyPositive (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∀ (m : ℕ) (ρ : Matrix (ι × Fin m) (ι × Fin m) ℂ),
    ρ.PosSemidef → (tensorRightMap Φ (Fin m) ρ).PosSemidef

/-- A superoperator `Φ` is **trace-preserving** if `Tr(Φ(A)) = Tr(A)` for all `A`. -/
def IsTracePreserving [Fintype ι] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∀ A : Matrix ι ι ℂ, (Φ A).trace = A.trace

/-- A **quantum channel** is a completely positive and trace-preserving (CPTP) superoperator
(Section 2, `main.tex:223`). -/
structure IsQuantumChannel [Fintype ι] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop where
  /-- Complete positivity. -/
  completelyPositive : IsCompletelyPositive Φ
  /-- Trace preservation. -/
  tracePreserving : IsTracePreserving Φ

/-- Complete positivity extends to any finite auxiliary index type `κ`. -/
theorem IsCompletelyPositive.posSemidef_of_finite {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hCP : IsCompletelyPositive Φ) {κ : Type*} [Finite κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    (tensorRightMap Φ κ ρ).PosSemidef := by
  let _ := Fintype.ofFinite κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let e' : ι × κ ≃ ι × Fin (Fintype.card κ) := Equiv.prodCongr (Equiv.refl ι) e
  have hρ' : (ρ.submatrix e'.symm e'.symm).PosSemidef := hρ.submatrix e'.symm
  have hmap := hCP (Fintype.card κ) _ hρ'
  have heq : tensorRightMap Φ κ ρ = (tensorRightMap Φ (Fin (Fintype.card κ))
      (ρ.submatrix e'.symm e'.symm)).submatrix e' e' := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [submatrix_apply, tensorRightMap_apply, e', Equiv.prodCongr_apply,
      Equiv.coe_refl, id_eq, Prod.map_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.symm_apply_apply]
  rw [heq]
  exact hmap.submatrix e'

/-- `(Φ ⊗ id_κ)` preserves trace when `Φ` is trace-preserving. -/
theorem IsTracePreserving.trace_tensorRightMap [Fintype ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hTP : IsTracePreserving Φ) {κ : Type*} [Fintype κ] (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (tensorRightMap Φ κ M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [Matrix.trace, Matrix.diag, tensorRightMap_apply, Matrix.of_apply] using
    hTP (Matrix.of fun a b => M (a, k) (b, k))

/-- The **Choi state** `v(Φ) = (Φ ⊗ id)(|Φ⁺⟩⟨Φ⁺|)` of a superoperator `Φ`. -/
noncomputable def choiState [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  tensorRightMap Φ ι (pureState (maxEntangled ι))

/-- The Choi state of any quantum channel is a valid density matrix. -/
theorem IsQuantumChannel.choiState_isDensityMatrix [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : IsQuantumChannel Φ) :
    IsDensityMatrix (choiState Φ) where
  posSemidef := hΦ.completelyPositive.posSemidef_of_finite (posSemidef_pureState _)
  trace_eq_one := by
    rw [choiState, hΦ.tracePreserving.trace_tensorRightMap, trace_pureState, norm_maxEntangled]
    norm_num

/-- The unitary quantum channel `ρ ↦ U ρ Uᴴ` associated with a unitary operator `U`
(Section 2, `main.tex:223`). -/
noncomputable def unitaryChannel [Fintype ι] (U : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := U * ρ * Uᴴ
  map_add' ρ σ := by simp [mul_add, add_mul]
  map_smul' c ρ := by simp

/-- Every unitary `U ∈ U(ι)` defines a valid CPTP quantum channel. -/
theorem isQuantumChannel_unitaryChannel [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsQuantumChannel (unitaryChannel U) where
  completelyPositive := fun m ρ hρ => by
    have heq : tensorRightMap (unitaryChannel U) (Fin m) ρ =
        (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ *
          (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ := by
      ext ⟨i, k⟩ ⟨j, l⟩
      have hlhs : tensorRightMap (unitaryChannel U) (Fin m) ρ (i, k) (j, l) =
          ∑ a : ι, ∑ b : ι, U i a * ρ (a, k) (b, l) * star (U j b) := by
        simp only [tensorRightMap_apply, unitaryChannel, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      have hrhs : ((U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ *
            (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ) (i, k) (j, l) =
          ∑ a : ι, ∑ b : ι, U i a * ρ (a, k) (b, l) * star (U j b) := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
          conjTranspose_apply, star_mul']
        trans ∑ b : ι, ∑ a : ι, U i a * ρ (a, k) (b, l) * star (U j b)
        · refine Finset.sum_congr rfl fun b _ => ?_
          have h1 : ∀ l' : Fin m,
              (∑ a : ι, ∑ k' : Fin m,
                U i a * (if k = k' then (1 : ℂ) else 0) * ρ (a, k') (b, l')) *
              (star (U j b) * star (if l = l' then (1 : ℂ) else 0)) =
                if l' = l then ∑ a : ι, U i a * ρ (a, k) (b, l) * star (U j b) else 0 := by
            intro l'
            by_cases hl : l' = l
            · subst hl
              simp only [↓reduceIte, star_one, mul_one]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hk : ∀ k' : Fin m,
                  U i a * (if k = k' then (1 : ℂ) else 0) * ρ (a, k') (b, l') =
                    if k' = k then U i a * ρ (a, k) (b, l') else 0 := by
                intro k'
                by_cases hkk : k' = k
                · subst hkk; simp
                · simp [hkk, Ne.symm hkk]
              simp_rw [hk]
              rw [Finset.sum_ite_eq' Finset.univ k]
              simp only [Finset.mem_univ, ↓reduceIte]
            · simp [hl, Ne.symm hl]
          trans ∑ l' : Fin m,
              if l' = l then ∑ a : ι, U i a * ρ (a, k) (b, l) * star (U j b) else 0
          · exact Finset.sum_congr rfl fun l' _ => h1 l'
          · rw [Finset.sum_ite_eq' Finset.univ l]
            simp only [Finset.mem_univ, ↓reduceIte]
        · rw [Finset.sum_comm]
      rw [hlhs, hrhs]
    rw [heq]
    exact hρ.mul_mul_conjTranspose_same _
  tracePreserving := fun A => by
    have hUU : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    change (U * A * Uᴴ).trace = A.trace
    rw [Matrix.trace_mul_cycle, hUU, one_mul]

/-- The Choi state of a unitary channel `U` is the pure state `|v(U)⟩⟨v(U)|`. -/
theorem choiState_unitaryChannel [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) :
    choiState (unitaryChannel U) = pureState (vecState U) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change ((U * (Matrix.of fun a b => pureState (maxEntangled ι) (a, k) (b, l))) * Uᴴ) i j =
    pureState (vecState U) (i, k) (j, l)
  simp only [Matrix.mul_apply, Matrix.of_apply, pureState_apply, maxEntangled_apply,
    vecState_apply, conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have h1 : ∀ b : ι,
      (∑ a : ι, U i a *
        ((if a = k then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0) *
          (starRingEnd ℂ) (if b = l then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0))) *
      (starRingEnd ℂ) (U j b) =
        if b = l then U i k * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
          ((starRingEnd ℂ) (U j l) * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) else 0 := by
    intro b
    by_cases hbl : b = l
    · subst hbl
      simp only [↓reduceIte, Complex.conj_ofReal]
      have h2 : ∀ a : ι,
          U i a * ((if a = k then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0) *
            (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) =
            if a = k then U i k * ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) else 0 := by
        intro a
        by_cases hak : a = k
        · subst hak; simp
        · simp [hak]
      simp_rw [h2]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    · simp [hbl]
  simp_rw [h1]
  rw [Finset.sum_ite_eq' Finset.univ l]
  simp only [Finset.mem_univ, ↓reduceIte]

end QuantumChannels

/-- The Fourier coefficient `Φ̂(x, y) = ⟨v(σ_x) | v(Φ) | v(σ_y)⟩` of an `n`-qubit superoperator
`Φ` (Section 3, `main.tex:324-328`). -/
noncomputable def channelFourierCoeff {n : ℕ}
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x y : PauliString n) : ℂ :=
  inner ℂ (vecState (pauliStringMatrix x))
    (WithLp.toLp 2 ((choiState Φ) *ᵥ (vecState (pauliStringMatrix y)).ofLp))

/-- Explicit double-sum formula for `channelFourierCoeff Φ x y`. -/
theorem channelFourierCoeff_eq_sum {n : ℕ}
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x y : PauliString n) :
    channelFourierCoeff Φ x y =
      ∑ i, ∑ j, star ((vecState (pauliStringMatrix x)).ofLp i) *
        choiState Φ i j * (vecState (pauliStringMatrix y)).ofLp j := by
  simp only [channelFourierCoeff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Hermitian symmetry of Fourier coefficients of a quantum channel:
`Φ̂(y, x) = Φ̂(x, y)*` (`main.tex:339`). -/
theorem channelFourierCoeff_conj_swap {n : ℕ}
    {Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hΦ : IsQuantumChannel Φ) (x y : PauliString n) :
    channelFourierCoeff Φ y x = star (channelFourierCoeff Φ x y) := by
  have hH : (choiState Φ).IsHermitian := hΦ.choiState_isDensityMatrix.posSemidef.isHermitian
  rw [channelFourierCoeff_eq_sum, channelFourierCoeff_eq_sum]
  simp only [star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij := congrFun (congrFun hH i) j
  simp only [conjTranspose_apply] at hij
  rw [← hij, star_star]
  ring

/-- The Choi state expands in the Pauli-vectorized basis via its Fourier coefficients
(`main.tex:324`, eq. (3.5)):
`v(Φ) = ∑_{x, y ∈ P_n} Φ̂(x, y) |v(σ_x)⟩⟨v(σ_y)|`. -/
theorem choiState_fourier_expansion {n : ℕ}
    (Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    choiState Φ = ∑ x : PauliString n, ∑ y : PauliString n,
      channelFourierCoeff Φ x y •
        vecMulVec (vecState (pauliStringMatrix x)).ofLp
          (star (vecState (pauliStringMatrix y)).ofLp) := by
  have hcomp : ∀ p q : (Fin n → Bool) × (Fin n → Bool),
      (∑ x : PauliString n, (vecState (pauliStringMatrix x)).ofLp p *
        star ((vecState (pauliStringMatrix x)).ofLp q)) = if p = q then 1 else 0 := by
    intro ⟨b, c⟩ ⟨b', c'⟩
    simp only [vecState_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsq : (((Real.sqrt (Fintype.card (Fin n → Bool)))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card (Fin n → Bool)))⁻¹ : ℝ) : ℂ) = ((2 ^ n : ℂ))⁻¹ := by
      rw [hcard, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity),
        Complex.ofReal_inv]
      push_cast
      rfl
    trans (∑ x : PauliString n,
        pauliStringMatrix x c' b' * pauliStringMatrix x b c) *
        ((((Real.sqrt (Fintype.card (Fin n → Bool)))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card (Fin n → Bool)))⁻¹ : ℝ) : ℂ))
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hH := congrFun (congrFun (pauliStringMatrix_isHermitian x) c') b'
      simp only [conjTranspose_apply, Complex.star_def] at hH
      rw [← hH]
      ring
    · rw [sum_pauliStringMatrix_mul_entry, hsq]
      have hne : (2 ^ n : ℂ) ≠ 0 := by positivity
      by_cases h : b = b' ∧ c = c'
      · rcases h with ⟨rfl, rfl⟩
        simp [hne]
      · have hpq : (b, c) ≠ (b', c') := fun heq => h (Prod.mk.inj heq)
        simp [h, hpq]
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply,
    channelFourierCoeff_eq_sum]
  calc
    choiState Φ p q = ∑ r, ∑ s, (if p = r then (1 : ℂ) else 0) * choiState Φ r s *
        (if s = q then 1 else 0) := by
      have h1 : ∀ r, (∑ s, (if p = r then (1 : ℂ) else 0) * choiState Φ r s *
          (if s = q then 1 else 0)) = if r = p then choiState Φ p q else 0 := by
        intro r
        by_cases hr : r = p
        · subst hr; simp
        · simp [hr, Ne.symm hr]
      simp_rw [h1]
      simp
    _ = ∑ r, ∑ s,
        (∑ x : PauliString n, (vecState (pauliStringMatrix x)).ofLp p *
          star ((vecState (pauliStringMatrix x)).ofLp r)) *
        choiState Φ r s *
        (∑ y : PauliString n, (vecState (pauliStringMatrix y)).ofLp s *
          star ((vecState (pauliStringMatrix y)).ofLp q)) := by
      simp_rw [hcomp]
    _ = ∑ x : PauliString n, ∑ y : PauliString n,
        (∑ r, ∑ s, star ((vecState (pauliStringMatrix x)).ofLp r) *
          choiState Φ r s * (vecState (pauliStringMatrix y)).ofLp s) *
        ((vecState (pauliStringMatrix x)).ofLp p *
          star ((vecState (pauliStringMatrix y)).ofLp q)) := by
      let f : ((Fin n → Bool) × (Fin n → Bool)) → ((Fin n → Bool) × (Fin n → Bool)) →
          PauliString n → PauliString n → ℂ := fun r s x y =>
        (vecState (pauliStringMatrix x)).ofLp p *
          star ((vecState (pauliStringMatrix x)).ofLp r) *
          choiState Φ r s *
          ((vecState (pauliStringMatrix y)).ofLp s *
            star ((vecState (pauliStringMatrix y)).ofLp q))
      trans ∑ r, ∑ s, ∑ x : PauliString n, ∑ y : PauliString n, f r s x y
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
      · trans ∑ x : PauliString n, ∑ y : PauliString n, ∑ r, ∑ s, f r s x y
        · rw [Finset.sum_comm]
          trans ∑ s, ∑ x : PauliString n, ∑ r, ∑ y : PauliString n, f r s x y
          · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            trans ∑ s, ∑ y : PauliString n, ∑ r, f r s x y
            · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [f]
          ring

/-- Diagonal Fourier coefficients of a quantum channel are real and lie in `[0, 1]`. -/
theorem channelFourierCoeff_diag_mem_Icc {n : ℕ}
    {Φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hΦ : IsQuantumChannel Φ) (x : PauliString n) :
    (channelFourierCoeff Φ x x).im = 0 ∧
      0 ≤ (channelFourierCoeff Φ x x).re ∧ (channelFourierCoeff Φ x x).re ≤ 1 := by
  have hρ : IsDensityMatrix (choiState Φ) := hΦ.choiState_isDensityMatrix
  set v := vecState (pauliStringMatrix x)
  have hv1 : ‖v‖ = 1 := norm_vecState_of_unitary (pauliStringMatrix_mem_unitaryGroup x)
  have him : (channelFourierCoeff Φ x x).im = 0 := by
    have h := channelFourierCoeff_conj_swap hΦ x x
    have h' := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at h'
    linarith
  have hnonneg : 0 ≤ (channelFourierCoeff Φ x x).re := by
    have hpsd := hρ.posSemidef.dotProduct_mulVec_nonneg v.ofLp
    have heq : channelFourierCoeff Φ x x = star v.ofLp ⬝ᵥ ((choiState Φ) *ᵥ v.ofLp) := by
      rw [channelFourierCoeff_eq_sum]
      simp only [dotProduct, mulVec, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact (Complex.nonneg_iff.mp hpsd).1
  have hle : (channelFourierCoeff Φ x x).re ≤ 1 := by
    have htr : ((choiState Φ) * pureState v).trace = channelFourierCoeff Φ x x := by
      rw [channelFourierCoeff_eq_sum]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp only [v]
        ring
    have hdiff_psd : (1 - pureState v).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_one.sub (posSemidef_pureState v).isHermitian, fun w => ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : star w ⬝ᵥ w = ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
          Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.conj_mul']
      have h2 : star w ⬝ᵥ (pureState v *ᵥ w) =
          ((‖inner ℂ v (WithLp.toLp 2 w)‖ ^ 2 : ℝ) : ℂ) := by
        have hin : inner ℂ v (WithLp.toLp 2 w) = ∑ i, star (v.ofLp i) * w i := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hmul : star w ⬝ᵥ (pureState v *ᵥ w) =
            star (inner ℂ v (WithLp.toLp 2 w)) * inner ℂ v (WithLp.toLp 2 w) := by
          rw [hin, star_sum, Finset.sum_mul]
          simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, star_mul', star_star]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, h2, ← Complex.ofReal_sub, Complex.nonneg_iff]
      refine ⟨?_, (Complex.ofReal_im _).symm⟩
      rw [Complex.ofReal_re]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) v (WithLp.toLp 2 w)
      rw [hv1, one_mul] at hcs
      nlinarith [norm_nonneg (inner ℂ v (WithLp.toLp 2 w)), norm_nonneg (WithLp.toLp 2 w)]
    have htr_nonneg : 0 ≤ ((choiState Φ) * (1 - pureState v)).trace.re :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hdiff_psd)).1
    rw [mul_sub, mul_one, Matrix.trace_sub, hρ.trace_eq_one, htr, Complex.sub_re,
      Complex.one_re] at htr_nonneg
    linarith
  exact ⟨him, hnonneg, hle⟩

/-! ### Operator norm bound and `k`-local observables -/

/-- Operator norm bound `‖O‖_∞ ≤ c` on `ℂ^ι` (Section 3, `main.tex:358`). -/
def OpNormLE {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ) (c : ℝ) : Prop :=
  ∀ ψ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O ψ‖ ≤ c * ‖ψ‖

theorem opNormLE_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Matrix ι ι ℂ} {c : ℝ} :
    OpNormLE O c ↔
      ∀ ψ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O ψ‖ ≤ c * ‖ψ‖ := by
  rfl

/-- A `k`-local `n`-qubit observable: its Pauli expansion is supported on at most `k` qubits
(Section 3, `main.tex:377`). -/
def IsKLocal {n : ℕ} (k : ℕ) (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ x : PauliString n, pauliCoeff O x ≠ 0 → pauliSupport x ⊆ S

theorem isKLocal_iff {n k : ℕ} {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsKLocal k O ↔
      ∃ S : Finset (Fin n), S.card ≤ k ∧
        ∀ x : PauliString n, pauliCoeff O x ≠ 0 → pauliSupport x ⊆ S := by
  rfl

/-- Every `n`-qubit Pauli string has operator norm at most `1`. -/
theorem opNormLE_pauliStringMatrix {n : ℕ} (x : PauliString n) :
    OpNormLE (pauliStringMatrix x) 1 := by
  intro ψ
  have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp
    (pauliStringMatrix_mem_unitaryGroup x) ψ
  rw [h, one_mul]

/-- A Pauli string of weight at most `k` is a `k`-local observable. -/
theorem isKLocal_pauliStringMatrix {n k : ℕ} {x : PauliString n} (hw : pauliWeight x ≤ k) :
    IsKLocal k (pauliStringMatrix x) := by
  refine ⟨pauliSupport x, hw, fun y hy => ?_⟩
  rw [pauliCoeff_pauliStringMatrix] at hy
  have hyx : y = x := by
    by_contra hne
    exact hy (ite_eq_right_iff.mpr fun h => (hne h).elim)
  subst hyx
  exact Finset.Subset.rfl

/-- For any operator `O` with `‖O‖_∞ ≤ c`, the Hilbert–Schmidt norm squared satisfies
`Tr(Oᴴ O) ≤ |ι| c²`. -/
theorem trace_conjTranspose_mul_le_card_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c) (hO : OpNormLE O c) :
    ((Oᴴ * O).trace).re ≤ (Fintype.card ι : ℝ) * c ^ 2 := by
  have htr : ((Oᴴ * O).trace).re =
      ∑ j : ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O (ket j)‖ ^ 2 := by
    have hnorm : ∀ j : ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O (ket j)‖ ^ 2 =
        ∑ i : ι, ‖O i j‖ ^ 2 := by
      intro j
      rw [Cslib.Quantum.toEuclideanCLM_ket, EuclideanSpace.norm_sq_eq]
    simp_rw [hnorm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  calc
    ∑ j : ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O (ket j)‖ ^ 2
        ≤ ∑ _j : ι, c ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := hO (ket j)
      rw [norm_ket, mul_one] at hj
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O (ket j))]
    _ = (Fintype.card ι : ℝ) * c ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For any `n`-qubit observable `O` with `‖O‖_∞ ≤ 1`, `∑_x |Ô_x|² ≤ 1`. -/
theorem sum_norm_pauliCoeff_sq_le_one {n : ℕ} {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hO : OpNormLE O 1) :
    (∑ x : PauliString n, ‖pauliCoeff O x‖ ^ 2) ≤ 1 := by
  rw [pauli_parseval]
  have h := trace_conjTranspose_mul_le_card_mul_sq zero_le_one hO
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [div_le_one hpos]
  simpa using h

/-! ### Frobenius norm and normalized Frobenius distance -/

section Frobenius

variable {ι : Type*} [Fintype ι]

/-- Squared Frobenius norm `‖A‖_F² = Re(Tr(Aᴴ A))`. -/
noncomputable def frobeniusNormSq (A : Matrix ι ι ℂ) : ℝ :=
  ((Aᴴ * A).trace).re

/-- Frobenius norm `‖A‖_F = √(Re(Tr(Aᴴ A)))`. -/
noncomputable def frobeniusNorm (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

/-- Normalized Frobenius distance `d_F(A, B) = ‖A - B‖_F / √|ι|` (`main.tex:407`). -/
noncomputable def normalizedFrobeniusDist (A B : Matrix ι ι ℂ) : ℝ :=
  frobeniusNorm (A - B) / Real.sqrt (Fintype.card ι)

theorem frobeniusNormSq_eq_trace_re (A : Matrix ι ι ℂ) :
    frobeniusNormSq A = ((Aᴴ * A).trace).re := by rfl

theorem frobeniusNormSq_eq_sum_norm_sq (A : Matrix ι ι ℂ) :
    frobeniusNormSq A = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  simp only [frobeniusNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem frobeniusNormSq_nonneg (A : Matrix ι ι ℂ) : 0 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusNormSq_eq_zero_iff (A : Matrix ι ι ℂ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_eq_sum_norm_sq]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : ι, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp

theorem frobeniusNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_eq_sqrt (A : Matrix ι ι ℂ) :
    frobeniusNorm A = Real.sqrt (frobeniusNormSq A) := by rfl

theorem normalizedFrobeniusDist_eq (A B : Matrix ι ι ℂ) :
    normalizedFrobeniusDist A B =
      Real.sqrt (frobeniusNormSq (A - B)) / Real.sqrt (Fintype.card ι) := by rfl

@[simp] theorem normalizedFrobeniusDist_self (A : Matrix ι ι ℂ) :
    normalizedFrobeniusDist A A = 0 := by
  rw [normalizedFrobeniusDist_eq, sub_self, (frobeniusNormSq_eq_zero_iff 0).mpr rfl,
    Real.sqrt_zero, zero_div]

theorem normalizedFrobeniusDist_nonneg (A B : Matrix ι ι ℂ) :
    0 ≤ normalizedFrobeniusDist A B := by
  rw [normalizedFrobeniusDist_eq]
  positivity

theorem normalizedFrobeniusDist_eq_zero_iff [Nonempty ι] (A B : Matrix ι ι ℂ) :
    normalizedFrobeniusDist A B = 0 ↔ A = B := by
  rw [normalizedFrobeniusDist_eq]
  have hcard : Real.sqrt (Fintype.card ι) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  rw [div_eq_zero_iff, or_iff_left hcard, Real.sqrt_eq_zero (frobeniusNormSq_nonneg _),
    frobeniusNormSq_eq_zero_iff, sub_eq_zero]

theorem normalizedFrobeniusDist_le_of_sq_le {A B C D : Matrix ι ι ℂ}
    (h : frobeniusNormSq (A - B) ≤ frobeniusNormSq (C - D)) :
    normalizedFrobeniusDist A B ≤ normalizedFrobeniusDist C D := by
  rw [normalizedFrobeniusDist_eq, normalizedFrobeniusDist_eq]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)

theorem frobeniusNormSq_unitary_mul [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    frobeniusNormSq (U * A) = frobeniusNormSq A := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  simp only [frobeniusNormSq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U A, hUU, one_mul]

theorem frobeniusNormSq_mul_unitary [DecidableEq ι] {V : Matrix ι ι ℂ}
    (hV : V ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    frobeniusNormSq (A * V) = frobeniusNormSq A := by
  have hVV : V * Vᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  simp only [frobeniusNormSq, Matrix.conjTranspose_mul]
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc V Vᴴ, hVV, one_mul, Matrix.trace_mul_comm]

end Frobenius

end Papers.arxiv_2410_11957
