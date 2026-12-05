module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boniface Yogendran, Daniel Charlton, Miriam
   Beddig, Ioannis Kolotouros, Petros Wallden, "Big data applications on small quantum
   computers", arXiv:2402.01529, https://arxiv.org/abs/2402.01529. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finset.Max

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Quantum Algorithms, Pauli Hamiltonians, and the VQE Ansatz

This module formalizes Section 2.2 (`main.tex:143-160`) and the parameterized quantum circuit of
Figure 2 (`fig:qcircuit`, `main.tex:202-216`) of Yogendran, Charlton, Beddig, Kolotouros, and
Wallden, *"Big data applications on small quantum computers"* (`arXiv:2402.01529`).

## Main definitions

* `Papers.arxiv_2402_01529.PauliOp`, `Papers.arxiv_2402_01529.pauliY`,
  `Papers.arxiv_2402_01529.pauliMatrix`: single-qubit Pauli operators `{I, X, Y, Z}` reusing
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.
* `Papers.arxiv_2402_01529.pauliStringMatrix`: `n`-qubit Pauli string tensor product
  `P_l = ⊗_{i} P_{l,i}` on `Fin n → Bool`.
* `Papers.arxiv_2402_01529.pauliHamiltonian`: Pauli-string Hamiltonian `H = ∑ l, c_l P_l`
  (Eq. 3, `main.tex:155`).
* `Papers.arxiv_2402_01529.expectationValue`: real part of `⟨ψ | H | ψ⟩`.
* `Papers.arxiv_2402_01529.ryGate`, `Papers.arxiv_2402_01529.rzGate`,
  `Papers.arxiv_2402_01529.vqeAnsatzCircuit`: exact 4-qubit, 16-parameter hardware-efficient
  VQE circuit from Figure 2 (`main.tex:202-216`) built on `Cslib.Quantum.Circuit`.

## Main results

* `Papers.arxiv_2402_01529.pauliStringMatrix_isHermitian`,
  `Papers.arxiv_2402_01529.pauliStringMatrix_mul_self`,
  `Papers.arxiv_2402_01529.pauliStringMatrix_opNorm_eq_one`: every Pauli string is Hermitian,
  involutive, unitary, and has operator norm `1` (`main.tex:157`).
* `Papers.arxiv_2402_01529.pauliHamiltonian_isHermitian`: real linear combinations of Pauli
  strings are Hermitian.
* `Papers.arxiv_2402_01529.expectationValue_isHermitian_spectral`,
  `Papers.arxiv_2402_01529.variational_lower_bound_hermitian`,
  `Papers.arxiv_2402_01529.vqe_circuit_variational_lower_bound`,
  `Papers.arxiv_2402_01529.groundState_attains_min`: Rayleigh–Ritz variational principle for
  VQE states prepared by arbitrary `Cslib.Quantum.Circuit` instances.
* `Papers.arxiv_2402_01529.expectationValue_diagonal`,
  `Papers.arxiv_2402_01529.expectationValue_diagonal_ket`: computational-basis expectation
  values of diagonal Hamiltonians.
* `Papers.arxiv_2402_01529.vqeAnsatzCircuit_length`,
  `Papers.arxiv_2402_01529.vqeAnsatzCircuit_variational_bound`: gate count and variational
  lower bound for the Figure 2 circuit.
-/

public section

namespace Papers.arxiv_2402_01529

open Cslib.Quantum Finset Matrix
open scoped BigOperators ComplexOrder

section PauliOperators

/-- Single-qubit Pauli operator labels `{I, X, Y, Z}`. -/
inductive PauliOp : Type
  /-- Identity operator `I`. -/
  | I
  /-- Pauli-`X` operator. -/
  | X
  /-- Pauli-`Y` operator. -/
  | Y
  /-- Pauli-`Z` operator. -/
  | Z
  deriving DecidableEq

/-- The single-qubit Pauli-`Y` matrix `[[0, -i], [i, 0]]` indexed by `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

/-- Evaluation of `pauliY` at matrix entries. -/
@[simp] theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rfl

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : Matrix.IsHermitian pauliY := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply, pauliY]

/-- `pauliY` squares to the identity matrix. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY]

/-- `pauliY` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ :=
  pauliY_isHermitian.mem_unitaryGroup_of_mul_self pauliY_mul_self

/-- Single-qubit `Bool × Bool` matrix realization of a `PauliOp`, reusing `Cslib.Quantum.pauliX`
and `Cslib.Quantum.pauliZ`. -/
noncomputable def pauliMatrix : PauliOp → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

/-- Constructor equation for `pauliMatrix .I`. -/
@[simp] theorem pauliMatrix_I : pauliMatrix .I = 1 := by rfl

/-- Constructor equation for `pauliMatrix .X`. -/
@[simp] theorem pauliMatrix_X : pauliMatrix .X = Cslib.Quantum.pauliX := by rfl

/-- Constructor equation for `pauliMatrix .Y`. -/
@[simp] theorem pauliMatrix_Y : pauliMatrix .Y = pauliY := by rfl

/-- Constructor equation for `pauliMatrix .Z`. -/
@[simp] theorem pauliMatrix_Z : pauliMatrix .Z = Cslib.Quantum.pauliZ := by rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMatrix_isHermitian (p : PauliOp) : Matrix.IsHermitian (pauliMatrix p) := by
  cases p
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
theorem pauliMatrix_mul_self (p : PauliOp) : pauliMatrix p * pauliMatrix p = 1 := by
  cases p
  · exact mul_one 1
  · exact Cslib.Quantum.pauliX_mul_self
  · exact pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem pauliMatrix_mem_unitaryGroup (p : PauliOp) :
    pauliMatrix p ∈ Matrix.unitaryGroup Bool ℂ :=
  (pauliMatrix_isHermitian p).mem_unitaryGroup_of_mul_self (pauliMatrix_mul_self p)

/-- An `n`-qubit Pauli string matrix `⊗_{i : Fin n} P_i` acting on `Fin n → Bool`
(`main.tex:153`). -/
noncomputable def pauliStringMatrix {n : ℕ} (P : Fin n → PauliOp) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x ↦ ∏ i : Fin n, pauliMatrix (P i) (y i) (x i)

/-- Matrix entry formula for `pauliStringMatrix`. -/
@[simp] theorem pauliStringMatrix_apply {n : ℕ} (P : Fin n → PauliOp) (y x : Fin n → Bool) :
    pauliStringMatrix P y x = ∏ i : Fin n, pauliMatrix (P i) (y i) (x i) := by
  rfl

/-- Every `n`-qubit Pauli string is Hermitian. -/
theorem pauliStringMatrix_isHermitian {n : ℕ} (P : Fin n → PauliOp) :
    Matrix.IsHermitian (pauliStringMatrix P) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliStringMatrix_apply, RCLike.star_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := congr_fun (congr_fun (pauliMatrix_isHermitian (P i)) (y i)) (x i)
  simpa [Matrix.conjTranspose_apply] using h

/-- Matrix multiplication of two Pauli strings factors coordinatewise. -/
theorem pauliStringMatrix_mul {n : ℕ} (P Q : Fin n → PauliOp) (y x : Fin n → Bool) :
    (pauliStringMatrix P * pauliStringMatrix Q) y x =
      ∏ i : Fin n, (pauliMatrix (P i) * pauliMatrix (Q i)) (y i) (x i) := by
  simp only [Matrix.mul_apply, pauliStringMatrix_apply]
  have hprod := Fintype.prod_sum
    (fun (i : Fin n) (b : Bool) ↦ pauliMatrix (P i) (y i) b * pauliMatrix (Q i) b (x i))
  rw [hprod]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Every `n`-qubit Pauli string squares to the identity matrix. -/
theorem pauliStringMatrix_mul_self {n : ℕ} (P : Fin n → PauliOp) :
    pauliStringMatrix P * pauliStringMatrix P = 1 := by
  ext y x
  rw [pauliStringMatrix_mul]
  simp_rw [pauliMatrix_mul_self]
  by_cases h : y = x
  · subst h
    simp
  · simp only [Matrix.one_apply, h, ↓reduceIte]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every `n`-qubit Pauli string is unitary. -/
theorem pauliStringMatrix_mem_unitaryGroup {n : ℕ} (P : Fin n → PauliOp) :
    pauliStringMatrix P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (pauliStringMatrix_isHermitian P).mem_unitaryGroup_of_mul_self (pauliStringMatrix_mul_self P)

/-- Applying an `n`-qubit Pauli string preserves the Euclidean norm of every quantum state. -/
theorem pauliStringMatrix_norm_apply {n : ℕ} (P : Fin n → PauliOp) (ψ : Qubits n) :
    ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliStringMatrix P) ψ‖ = ‖ψ‖ := by
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨pauliStringMatrix P, pauliStringMatrix_mem_unitaryGroup P⟩
  have heq : Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliStringMatrix P) ψ =
      Cslib.Quantum.unitaryEquiv U ψ := by
    ext y
    rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.unitaryEquiv_apply]
  rw [heq]
  exact (Cslib.Quantum.unitaryEquiv U).norm_map ψ

/-- Every `n`-qubit Pauli string has operator norm `‖P_l‖ = 1` on `Qubits n` (`main.tex:157`). -/
theorem pauliStringMatrix_opNorm_eq_one {n : ℕ} (P : Fin n → PauliOp) :
    ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliStringMatrix P)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
    rw [one_mul, pauliStringMatrix_norm_apply]
  · have hket := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (pauliStringMatrix P))
      (ket (fun _ : Fin n ↦ false))
    rw [pauliStringMatrix_norm_apply, norm_ket, mul_one] at hket
    exact hket

/-- Eq. 3 (`main.tex:155`): interacting-qubit Hamiltonian `H = ∑_{l=1}^L c_l P_l` with real
coefficients `c_l` and `n`-qubit Pauli strings `P_l`. -/
noncomputable def pauliHamiltonian {n L : ℕ} (c : Fin L → ℝ) (P : Fin L → Fin n → PauliOp) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ l : Fin L, (c l : ℂ) • pauliStringMatrix (P l)

/-- Every Pauli-string Hamiltonian with real coefficients is Hermitian. -/
theorem pauliHamiltonian_isHermitian {n L : ℕ} (c : Fin L → ℝ) (P : Fin L → Fin n → PauliOp) :
    Matrix.IsHermitian (pauliHamiltonian c P) := by
  unfold pauliHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    (pauliStringMatrix_isHermitian (P l)).eq]

end PauliOperators

section VariationalPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real expectation value `Re ⟨ψ | H | ψ⟩` of an observable `H` in state `ψ` (`main.tex:196`). -/
noncomputable def expectationValue (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  RCLike.re (dotProduct (star ψ.ofLp) (H *ᵥ ψ.ofLp))

/-- `expectationValue H ψ` equals `Re ⟪ψ, toEuclideanCLM H ψ⟫_ℂ`. -/
theorem expectationValue_eq_inner (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    expectationValue H ψ =
      RCLike.re (inner ℂ ψ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ)) := by
  unfold expectationValue
  congr 1
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hof : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ).ofLp i = (H *ᵥ ψ.ofLp) i :=
    congr_fun (Matrix.ofLp_toEuclideanCLM H ψ) i
  rw [hof, RCLike.inner_apply, Pi.star_apply, RCLike.star_def, mul_comm]

/-- For a diagonal real Hamiltonian `diag(E)`, the expectation value in state `ψ` is
`∑ s, E s * ‖ψ_s‖²`. -/
theorem expectationValue_diagonal (E : ι → ℝ) (ψ : EuclideanSpace ℂ ι) :
    expectationValue (Matrix.diagonal (fun s ↦ (E s : ℂ))) ψ =
      ∑ s : ι, E s * ‖ψ.ofLp s‖ ^ 2 := by
  unfold expectationValue
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
  have hmul : (starRingEnd ℂ) (ψ.ofLp s) * ((E s : ℂ) * ψ.ofLp s) =
      (E s : ℂ) * ((starRingEnd ℂ) (ψ.ofLp s) * ψ.ofLp s) := by ring
  rw [hmul, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

/-- On a computational basis state `|s⟩`, the expectation value of `diag(E)` is `E s`. -/
theorem expectationValue_diagonal_ket (E : ι → ℝ) (s : ι) :
    expectationValue (Matrix.diagonal (fun x ↦ (E x : ℂ))) (ket s) = E s := by
  rw [expectationValue_diagonal]
  rw [Finset.sum_eq_single s]
  · simp [ket_apply]
  · intro x _ hx
    simp [ket_apply, hx]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Spectral expansion of `expectationValue H ψ` in the eigenbasis of a Hermitian matrix `H`. -/
theorem expectationValue_isHermitian_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) :
    expectationValue H ψ =
      ∑ i : ι, hH.eigenvalues i * ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2 := by
  rw [expectationValue_eq_inner]
  have hexp : ψ = ∑ i : ι, inner ℂ (hH.eigenvectorBasis i) ψ • hH.eigenvectorBasis i :=
    (hH.eigenvectorBasis.sum_repr' ψ).symm
  have hact : ∀ i : ι,
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (hH.eigenvectorBasis i) =
        (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
    intro i
    ext y
    rw [Matrix.ofLp_toEuclideanCLM]
    have hmul := congr_fun (hH.mulVec_eigenvectorBasis i) y
    simpa [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul] using hmul
  have hHψ :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ =
        ∑ i : ι, (inner ℂ (hH.eigenvectorBasis i) ψ * (hH.eigenvalues i : ℂ)) •
          hH.eigenvectorBasis i := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hact i, smul_smul]
  rw [hHψ, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right]
  have hconj : inner ℂ ψ (hH.eigenvectorBasis i) =
      (starRingEnd ℂ) (inner ℂ (hH.eigenvectorBasis i) ψ) :=
    (inner_conj_symm ψ (hH.eigenvectorBasis i)).symm
  rw [hconj]
  have hmul :
      inner ℂ (hH.eigenvectorBasis i) ψ * (hH.eigenvalues i : ℂ) *
        (starRingEnd ℂ) (inner ℂ (hH.eigenvectorBasis i) ψ) =
      (hH.eigenvalues i : ℂ) *
        ((starRingEnd ℂ) (inner ℂ (hH.eigenvectorBasis i) ψ) *
          inner ℂ (hH.eigenvectorBasis i) ψ) := by ring
  rw [hmul, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

/-- Parseval identity for the squared projections of `ψ` onto `hH.eigenvectorBasis`. -/
private lemma sum_sq_norm_inner_eigenvectorBasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) :
    ∑ i : ι, ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hnorm := hH.eigenvectorBasis.repr.norm_map ψ
  rw [← hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hH.eigenvectorBasis.repr_apply_apply]

/-- **Rayleigh–Ritz variational lower bound** (§2.2, `main.tex:157`): every unit state `ψ` has
expectation value at least the ground-state eigenvalue `min_i λ_i(H)`. -/
theorem variational_lower_bound_hermitian [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues ≤ expectationValue H ψ := by
  rw [expectationValue_isHermitian_spectral hH ψ]
  set eMin := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
  calc eMin
      = eMin * 1 := (mul_one eMin).symm
    _ = eMin * ∑ i : ι, ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2 := by
        rw [sum_sq_norm_inner_eigenvectorBasis hH ψ, hψ, one_pow]
    _ = ∑ i : ι, eMin * ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : ι, hH.eigenvalues i * ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- **Rayleigh–Ritz variational upper bound**: every unit state `ψ` has expectation value at most
the maximum eigenvalue `max_i λ_i(H)`. -/
theorem variational_upper_bound_hermitian [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    expectationValue H ψ ≤ Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues := by
  rw [expectationValue_isHermitian_spectral hH ψ]
  set eMax := Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues
  calc ∑ i : ι, hH.eigenvalues i * ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2
      ≤ ∑ i : ι, eMax * ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)
    _ = eMax * ∑ i : ι, ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = eMax := by rw [sum_sq_norm_inner_eigenvectorBasis hH ψ, hψ, one_pow, mul_one]

/-- Exact attainability of the ground-state energy by a normalized eigenvector of `H`. -/
theorem groundState_attains_min [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ ψ₀ : EuclideanSpace ℂ ι, ‖ψ₀‖ = 1 ∧
      expectationValue H ψ₀ = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
  rw [hi₀, expectationValue, hH.eigenvalues_eq i₀]

/-- **VQE variational lower bound** (§2.2, `main.tex:157`): for any parameterized quantum circuit
`C : Cslib.Quantum.Circuit n`, the prepared state `U(θ)|0⟩ = C.run (fun _ ↦ false)` has energy at
least the ground-state eigenvalue of `H`. -/
theorem vqe_circuit_variational_lower_bound {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    (C : Cslib.Quantum.Circuit n) :
    Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues ≤
      expectationValue H (C.run fun _ ↦ false) :=
  variational_lower_bound_hermitian hH (C.norm_run _)

/-- Energy envelope of a Pauli-string Hamiltonian `H = ∑ c_l P_l` (`main.tex:155-157`): for every
unit state `ψ`, `|⟨ψ | H | ψ⟩| ≤ ∑ |c_l|`. -/
theorem abs_expectationValue_pauliHamiltonian_le {n L : ℕ}
    (c : Fin L → ℝ) (P : Fin L → Fin n → PauliOp) {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    |expectationValue (pauliHamiltonian c P) ψ| ≤ ∑ l : Fin L, |c l| := by
  rw [expectationValue_eq_inner]
  unfold pauliHamiltonian
  rw [map_sum, sum_apply, inner_sum, map_sum]
  calc |∑ l : Fin L, RCLike.re (inner ℂ ψ
          (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
            ((c l : ℂ) • pauliStringMatrix (P l)) ψ))|
      ≤ ∑ l : Fin L, |RCLike.re (inner ℂ ψ
          (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
            ((c l : ℂ) • pauliStringMatrix (P l)) ψ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin L, |c l| := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hre :
            |RCLike.re (inner ℂ ψ
              (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
                ((c l : ℂ) • pauliStringMatrix (P l)) ψ))| ≤
            ‖inner ℂ ψ
              (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
                ((c l : ℂ) • pauliStringMatrix (P l)) ψ)‖ :=
          Complex.abs_re_le_norm _
        have hcs :
            ‖inner ℂ ψ
              (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
                ((c l : ℂ) • pauliStringMatrix (P l)) ψ)‖ ≤
            ‖ψ‖ * ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
              ((c l : ℂ) • pauliStringMatrix (P l)) ψ‖ :=
          norm_inner_le_norm _ _
        have hsmul :
            ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
              ((c l : ℂ) • pauliStringMatrix (P l)) ψ‖ = |c l| := by
          rw [map_smul, smul_apply, norm_smul,
            pauliStringMatrix_norm_apply, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [hψ, one_mul, hsmul] at hcs
        exact hre.trans hcs

end VariationalPrinciple

section VQEAnsatzFigure2

/-- Single-qubit `R_y(θ)` rotation matrix `[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
used in Figure 2 (`main.tex:208-211`). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => (-Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

/-- `ryMatrix θ` is unitary for every `θ : ℝ`. -/
theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hcs :
      (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
        (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ryMatrix,
      Fintype.sum_bool, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      RCLike.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- Single-qubit `R_y(θ)` quantum gate on `Fin 1 → Bool`. -/
noncomputable def ryGate (θ : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨(ryMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (ryMatrix_mem_unitaryGroup θ)⟩

/-- Single-qubit `R_z(θ)` rotation matrix `diag(e^{-iθ/2}, e^{iθ/2})`
used in Figure 2 (`main.tex:208-211`). -/
noncomputable def rzMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦
    if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))

/-- `rzMatrix θ` is unitary for every `θ : ℝ`. -/
theorem rzMatrix_mem_unitaryGroup (θ : ℝ) : rzMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) = 1 := by
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    simp
  have h2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, rzMatrix,
      Matrix.diagonal_apply, Fintype.sum_bool, Matrix.one_apply, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, RCLike.star_def, map_zero, mul_zero, zero_mul, add_zero,
      zero_add]
  · exact h1
  · exact h2

/-- Single-qubit `R_z(θ)` quantum gate on `Fin 1 → Bool`. -/
noncomputable def rzGate (θ : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨(rzMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rzMatrix_mem_unitaryGroup θ)⟩

/-- Place a 1-qubit gate on wire `q : Fin n`. -/
noncomputable def place1 {n : ℕ} (q : Fin n) (g : Cslib.Quantum.Gate 1) :
    Cslib.Quantum.PlacedGate n :=
  ⟨1, g, ⟨fun _ ↦ q, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- Place a 2-qubit gate on distinct wires `(q₀, q₁)` of an `n`-qubit register. -/
noncomputable def place2 {n : ℕ} (q₀ q₁ : Fin n) (hne : q₀ ≠ q₁) (g : Cslib.Quantum.Gate 2) :
    Cslib.Quantum.PlacedGate n :=
  ⟨2, g, ⟨fun i ↦ if i = 0 then q₀ else q₁, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩⟩

/-- Exact 4-qubit, 16-parameter hardware-efficient VQE ansatz circuit from Figure 2
(`fig:qcircuit`, `main.tex:202-216`): initial `R_y` and `R_z` layer on qubits `0..3`,
nearest-neighbor CNOT ladder `(0→1), (1→2), (2→3)`, and final `R_y` and `R_z` layer on
qubits `0..3`. -/
noncomputable def vqeAnsatzCircuit (θ : Fin 16 → ℝ) : Cslib.Quantum.Circuit 4 :=
  [ place1 0 (ryGate (θ 0)), place1 0 (rzGate (θ 1)),
    place1 1 (ryGate (θ 4)), place1 1 (rzGate (θ 5)),
    place1 2 (ryGate (θ 8)), place1 2 (rzGate (θ 9)),
    place1 3 (ryGate (θ 12)), place1 3 (rzGate (θ 13)),
    place2 0 1 (by decide) Cslib.Quantum.Gate.cnot,
    place2 1 2 (by decide) Cslib.Quantum.Gate.cnot,
    place2 2 3 (by decide) Cslib.Quantum.Gate.cnot,
    place1 0 (ryGate (θ 2)), place1 0 (rzGate (θ 3)),
    place1 1 (ryGate (θ 6)), place1 1 (rzGate (θ 7)),
    place1 2 (ryGate (θ 10)), place1 2 (rzGate (θ 11)),
    place1 3 (ryGate (θ 14)), place1 3 (rzGate (θ 15)) ]

/-- The Figure 2 VQE ansatz consists of 19 elementary gates (16 rotations and 3 CNOTs). -/
theorem vqeAnsatzCircuit_length (θ : Fin 16 → ℝ) :
    (vqeAnsatzCircuit θ).length = 19 := by
  rfl

/-- The Figure 2 VQE ansatz prepares a normalized 4-qubit quantum state for all parameter vectors
`θ : Fin 16 → ℝ`. -/
theorem vqeAnsatzCircuit_norm_run (θ : Fin 16 → ℝ) :
    ‖(vqeAnsatzCircuit θ).run (fun _ ↦ false)‖ = 1 :=
  (vqeAnsatzCircuit θ).norm_run _

/-- Variational energy lower bound for the Figure 2 VQE ansatz on any 4-qubit Hermitian
Hamiltonian `H`. -/
theorem vqeAnsatzCircuit_variational_bound
    {H : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ} (hH : H.IsHermitian) (θ : Fin 16 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues ≤
      expectationValue H ((vqeAnsatzCircuit θ).run fun _ ↦ false) :=
  vqe_circuit_variational_lower_bound hH (vqeAnsatzCircuit θ)

end VQEAnsatzFigure2

end Papers.arxiv_2402_01529
