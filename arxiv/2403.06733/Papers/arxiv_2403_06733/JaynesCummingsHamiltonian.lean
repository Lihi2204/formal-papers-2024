module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "On the construction of a quantum channel corresponding to non-commutative graph for a qubit
   interacting with quantum oscillator", arXiv:2403.06733 (v1),
   https://arxiv.org/abs/2403.06733v1, DOI: https://doi.org/10.1134/S1995080221100036. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2403_06733.JaynesCummingsSpectrum
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Jaynes–Cummings Hamiltonian, Pauli Representation, Eigenvalues, and Schrödinger Generator

This module formalizes Eq. `\label{HAM}` of Section 3 of G. G. Amosov, A. S. Mokeev, and
A. N. Pechen, *"On the construction of a quantum channel corresponding to non-commutative graph
for a qubit interacting with quantum oscillator"* (`arXiv:2403.06733v1`), directly from the
bosonic ladder operators `a⁺, a⁻` on the Fock core `fockDomain` and the qubit Pauli operators
via `TauCeti.pauli`.

## Main declarations

- `Papers.arxiv_2403_06733.fockDomain`, `Papers.arxiv_2403_06733.fockCreateEnd`,
  `Papers.arxiv_2403_06733.fockAnnihilateEnd`, `Papers.arxiv_2403_06733.fockNumberEnd`:
  dense Fock core and bosonic creation/annihilation/number operators (`[a⁻, a⁺] = I`).
- `Papers.arxiv_2403_06733.pauliZCLM`, `Papers.arxiv_2403_06733.pauliPlusCLM`,
  `Papers.arxiv_2403_06733.pauliMinusCLM`: qubit Pauli operator `σ_z` and raising/lowering
  operators `σ⁺, σ⁻` built from `TauCeti.pauli`.
- `Papers.arxiv_2403_06733.jcDomain`, `Papers.arxiv_2403_06733.JCParams.jcHamiltonian`:
  dense product core `span {|k, s⟩}` and the rotating-wave Jaynes–Cummings Hamiltonian
  `\label{HAM}`: `H = ω_f a⁺ a⁻ + (ω_s / 2) σ_z + (κ / 2)(σ⁻ a⁺ + σ⁺ a⁻)`.
- `Papers.arxiv_2403_06733.JCParams.jcHamiltonian_dressedVec`,
  `Papers.arxiv_2403_06733.JCParams.hasDerivAt_unitaryEvolution_of_mem_jcDomain`: exact
  eigenvalue/eigenstate verification across all regimes (`Δ < 0`, `Δ = 0`, `Δ > 0`) and exact
  Schrödinger generator equation `d/dt U_t ψ = -i U_t (H ψ)` on `jcDomain`.
- `Papers.arxiv_2403_06733.JCParams.paperGroundEnergy`,
  `Papers.arxiv_2403_06733.JCParams.paperDressedPlus`,
  `Papers.arxiv_2403_06733.JCParams.paperDressedMinus`: literal formulas from `main.tex` lines
  165–168 and 176, together with concrete counterexamples and exact comparison lemmas.

## Source correspondence

Corresponds to Section 3 (Hamiltonian `\label{HAM}`, eigenstates `\label{dressedstates}`, and
eigenenergies `E_{0, g}`, `E_{n, ±}`) of `main.tex`
(`arXiv:2403.06733v1`).

## Formalization Notes

See `README.md#formalization-notes` for two statement discrepancies in `main.tex`:
1. Line 176 states `E_{0, g} = (ω_f + Δ) / 2`, whereas `H |0, g⟩ = -(ω_s / 2) |0, g⟩`
   (`= (Δ - ω_f) / 2`, proved false for every `JCParams` in
   `paperGroundEnergy_ne_groundEnergy`).
2. Lines 163–168 state `θ_n = arctan(κ √n / Δ)` for `Δ ≠ 0`, which fails the eigenvector
   equation for `κ > 0, Δ ≠ 0` and swaps `E_{n, ±}` for `κ = 0, Δ > 0`; replacing `θ_n` by
   `α_n = arccos(-Δ / √(Δ² + κ² n))` (`-θ_n` for `Δ < 0`, `π - θ_n` for `Δ > 0`) restores exact
   eigenstates across all parameters.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Module Real Submodule
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2403_06733

section LadderAndPauliOperators

/-- Dense Fock core `span {|k⟩ : k ∈ ℕ}` inside `OscillatorSpace`. -/
def fockDomain : Submodule ℂ OscillatorSpace :=
  Submodule.span ℂ (Set.range fockVec)

/-- Every Fock vector `|k⟩` belongs to `fockDomain`. -/
lemma fockVec_mem_fockDomain (k : ℕ) : fockVec k ∈ fockDomain :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Algebraic basis `{|k⟩}` of `fockDomain`. -/
def fockDomainBasis : Basis ℕ ℂ fockDomain :=
  Basis.span fockVec_orthonormal.linearIndependent

@[simp]
lemma fockDomainBasis_apply (k : ℕ) :
    (fockDomainBasis k : OscillatorSpace) = fockVec k :=
  Basis.coe_span_apply _ k

/-- Bosonic creation operator `a⁺ : fockDomain → fockDomain`, `|k⟩ ↦ √(k + 1) |k + 1⟩`. -/
def fockCreateEnd : fockDomain →ₗ[ℂ] fockDomain :=
  fockDomainBasis.constr ℂ fun k ↦
    (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) •
      (⟨fockVec (k + 1), fockVec_mem_fockDomain (k + 1)⟩ : fockDomain)

/-- Bosonic annihilation operator `a⁻ : fockDomain → fockDomain`,
`|0⟩ ↦ 0`, `|k + 1⟩ ↦ √(k + 1) |k⟩`. -/
def fockAnnihilateEnd : fockDomain →ₗ[ℂ] fockDomain :=
  fockDomainBasis.constr ℂ fun k ↦
    if k = 0 then 0
    else (Real.sqrt (k : ℝ) : ℂ) •
      (⟨fockVec (k - 1), fockVec_mem_fockDomain (k - 1)⟩ : fockDomain)

/-- Number operator `N = a⁺ a⁻` on `fockDomain`, acting by `|k⟩ ↦ k |k⟩`. -/
def fockNumberEnd : fockDomain →ₗ[ℂ] fockDomain :=
  fockCreateEnd.comp fockAnnihilateEnd

@[simp]
theorem fockCreateEnd_basis (k : ℕ) :
    fockCreateEnd (fockDomainBasis k) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) •
        (⟨fockVec (k + 1), fockVec_mem_fockDomain (k + 1)⟩ : fockDomain) := by
  simp [fockCreateEnd]

@[simp]
theorem fockAnnihilateEnd_zero : fockAnnihilateEnd (fockDomainBasis 0) = 0 := by
  simp [fockAnnihilateEnd]

@[simp]
theorem fockAnnihilateEnd_succ (k : ℕ) :
    fockAnnihilateEnd (fockDomainBasis (k + 1)) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) •
        (⟨fockVec k, fockVec_mem_fockDomain k⟩ : fockDomain) := by
  simp [fockAnnihilateEnd]

/-- Exact number-operator eigenvalue equation `a⁺ a⁻ |k⟩ = k |k⟩`. -/
@[simp]
theorem fockNumberEnd_basis (k : ℕ) :
    fockNumberEnd (fockDomainBasis k) = (k : ℂ) • fockDomainBasis k := by
  rcases k with _ | k
  · simp [fockNumberEnd]
  · rw [fockNumberEnd, LinearMap.comp_apply, fockAnnihilateEnd_succ]
    have hmem : (⟨fockVec k, fockVec_mem_fockDomain k⟩ : fockDomain) = fockDomainBasis k := by
      ext; simp
    have hmem1 : (⟨fockVec (k + 1), fockVec_mem_fockDomain (k + 1)⟩ : fockDomain) =
        fockDomainBasis (k + 1) := by
      ext; simp
    rw [hmem, map_smul, fockCreateEnd_basis, smul_smul, ← Complex.ofReal_mul,
      ← sq, Real.sq_sqrt (Nat.cast_nonneg (k + 1)), hmem1]
    simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one]

/-- Canonical commutation relation `[a⁻, a⁺] = I` on `fockDomain`. -/
theorem fockAnnihilate_comp_create_sub :
    fockAnnihilateEnd.comp fockCreateEnd - fockNumberEnd = LinearMap.id := by
  apply fockDomainBasis.ext
  intro k
  rw [LinearMap.sub_apply, LinearMap.comp_apply, fockCreateEnd_basis]
  have hmem :
      (⟨fockVec (k + 1), fockVec_mem_fockDomain (k + 1)⟩ : fockDomain) =
        fockDomainBasis (k + 1) := by
    ext; simp
  rw [hmem, map_smul, fockAnnihilateEnd_succ, smul_smul, ← Complex.ofReal_mul, ← sq,
    Real.sq_sqrt (Nat.cast_nonneg (k + 1)), fockNumberEnd_basis, LinearMap.id_apply]
  have hmemk : (⟨fockVec k, fockVec_mem_fockDomain k⟩ : fockDomain) = fockDomainBasis k := by
    ext; simp
  rw [hmemk, ← sub_smul]
  push_cast
  simp

/-- Qubit Pauli `σ_z` operator on `QubitSpace` constructed from `TauCeti.pauli ![0, 0, -1]`,
satisfying `σ_z |g⟩ = -|g⟩` and `σ_z |e⟩ = +|e⟩`. -/
def pauliZCLM : QubitSpace →L[ℂ] QubitSpace :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (TauCeti.pauli ![0, 0, -1])

/-- Qubit raising operator `σ⁺ = (σ₁ - i σ₂) / 2` constructed from `TauCeti.pauli`. -/
def pauliPlusCLM : QubitSpace →L[ℂ] QubitSpace :=
  (1 / 2 : ℂ) •
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (TauCeti.pauli ![1, 0, 0]) -
      Complex.I • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (TauCeti.pauli ![0, 1, 0]))

/-- Qubit lowering operator `σ⁻ = (σ₁ + i σ₂) / 2` constructed from `TauCeti.pauli`. -/
def pauliMinusCLM : QubitSpace →L[ℂ] QubitSpace :=
  (1 / 2 : ℂ) •
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (TauCeti.pauli ![1, 0, 0]) +
      Complex.I • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (TauCeti.pauli ![0, 1, 0]))

private lemma qubitGround_eq_toLp :
    qubitGround = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
  ext i
  rw [qubitGround_def]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma qubitExcited_eq_toLp :
    qubitExcited = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0) := by
  ext i
  rw [qubitExcited_def]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

@[simp]
theorem pauliZCLM_ground : pauliZCLM qubitGround = -qubitGround := by
  rw [pauliZCLM, qubitGround_eq_toLp, Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [dotProduct, TauCeti.pauli_apply]

@[simp]
theorem pauliZCLM_excited : pauliZCLM qubitExcited = qubitExcited := by
  rw [pauliZCLM, qubitExcited_eq_toLp, Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [dotProduct, TauCeti.pauli_apply]

@[simp]
theorem pauliPlusCLM_ground : pauliPlusCLM qubitGround = qubitExcited := by
  rw [pauliPlusCLM, smul_apply, sub_apply, smul_apply, qubitGround_eq_toLp,
    qubitExcited_eq_toLp, Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [dotProduct, TauCeti.pauli_apply]
  ring

@[simp]
theorem pauliPlusCLM_excited : pauliPlusCLM qubitExcited = 0 := by
  rw [pauliPlusCLM, smul_apply, sub_apply, smul_apply, qubitExcited_eq_toLp,
    Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [dotProduct, TauCeti.pauli_apply]

@[simp]
theorem pauliMinusCLM_ground : pauliMinusCLM qubitGround = 0 := by
  rw [pauliMinusCLM, smul_apply, add_apply, smul_apply, qubitGround_eq_toLp,
    Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [dotProduct, TauCeti.pauli_apply]

@[simp]
theorem pauliMinusCLM_excited : pauliMinusCLM qubitExcited = qubitGround := by
  rw [pauliMinusCLM, smul_apply, add_apply, smul_apply, qubitExcited_eq_toLp,
    qubitGround_eq_toLp, Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [dotProduct, TauCeti.pauli_apply]
  ring

private lemma qubit_decomp (v : QubitSpace) :
    v = ⟪qubitGround, v⟫_ℂ • qubitGround + ⟪qubitExcited, v⟫_ℂ • qubitExcited := by
  have hrep := (hasSum_fintype _).unique (qubitBasis.hasSum_repr v)
  rw [Fin.sum_univ_two, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    qubitBasis_zero, qubitBasis_one] at hrep
  exact hrep.symm

/-- Exact adjoint relation `(σ⁺)† = σ⁻`. -/
theorem adjoint_pauliPlusCLM :
    ContinuousLinearMap.adjoint pauliPlusCLM = pauliMinusCLM := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  conv_lhs => rw [qubit_decomp x, qubit_decomp y]
  conv_rhs => rw [qubit_decomp x, qubit_decomp y]
  simp only [map_add, map_smul, pauliMinusCLM_ground, pauliMinusCLM_excited,
    pauliPlusCLM_ground, pauliPlusCLM_excited, smul_zero, zero_add, add_zero,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_qubitGround_self, inner_qubitExcited_self,
    inner_qubitGround_excited, mul_one, mul_zero]

end LadderAndPauliOperators

section HamiltonianAndDomain

/-- Dense core `span {|k, s⟩ : k ∈ ℕ, s ∈ {g, e}}` in `JCHilbertSpace` on which the
unbounded Jaynes–Cummings Hamiltonian acts. -/
def jcDomain : Submodule ℂ JCHilbertSpace :=
  Submodule.span ℂ (Set.range jcProdBasis)

/-- Density of `jcDomain`: its orthogonal complement is `⊥`. -/
theorem orthogonal_jcDomain_eq_bot : jcDomainᗮ = ⊥ := by
  have hrange : Set.range jcProdBasis = Set.range jcProdVec := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨k, i⟩, rfl⟩
      fin_cases i
      · exact ⟨(k, 0), by simp⟩
      · exact ⟨(k, 1), by simp⟩
    · rintro ⟨⟨k, i⟩, rfl⟩
      fin_cases i
      · exact ⟨(k, 0), by simp⟩
      · exact ⟨(k, 1), by simp⟩
  rw [jcDomain, hrange]
  exact jcProdVec_span_orthogonal_eq_bot

/-- Algebraic basis `{|k, s⟩}` of the dense core `jcDomain`. -/
def jcDomainBasis : Basis (ℕ × Fin 2) ℂ jcDomain :=
  Basis.span jcProdBasis.orthonormal.linearIndependent

@[simp]
lemma jcDomainBasis_apply (q : ℕ × Fin 2) :
    (jcDomainBasis q : JCHilbertSpace) = jcProdBasis q :=
  Basis.coe_span_apply _ q

/-- Membership `|k, g⟩ ∈ jcDomain`. -/
theorem stateGround_mem_jcDomain (k : ℕ) : stateGround k ∈ jcDomain :=
  Submodule.subset_span ⟨(k, 0), jcProdBasis_zero k⟩

/-- Membership `|k, e⟩ ∈ jcDomain`. -/
theorem stateExcited_mem_jcDomain (k : ℕ) : stateExcited k ∈ jcDomain :=
  Submodule.subset_span ⟨(k, 1), jcProdBasis_one k⟩

/-- Tensor operator `(T_f ⊗ T_s)` lifting a Fock-core operator `T_f : fockDomain → fockDomain`
and a qubit operator `T_s : QubitSpace →L[ℂ] QubitSpace` to `jcDomain →ₗ[ℂ] JCHilbertSpace`. -/
def tensorOpOnCore (Tf : fockDomain →ₗ[ℂ] fockDomain)
    (Ts : QubitSpace →L[ℂ] QubitSpace) : jcDomain →ₗ[ℂ] JCHilbertSpace :=
  jcDomainBasis.constr ℂ fun q ↦
    HilbertTensor.tmul ℂ (Tf (fockDomainBasis q.1) : OscillatorSpace) (Ts (qubitBasis q.2))

@[simp]
theorem tensorOpOnCore_ground (Tf : fockDomain →ₗ[ℂ] fockDomain)
    (Ts : QubitSpace →L[ℂ] QubitSpace) (k : ℕ) :
    tensorOpOnCore Tf Ts ⟨stateGround k, stateGround_mem_jcDomain k⟩ =
      HilbertTensor.tmul ℂ (Tf (fockDomainBasis k) : OscillatorSpace) (Ts qubitGround) := by
  have heq : (⟨stateGround k, stateGround_mem_jcDomain k⟩ : jcDomain) = jcDomainBasis (k, 0) := by
    ext; simp
  rw [heq, tensorOpOnCore, Basis.constr_basis, qubitBasis_zero]

@[simp]
theorem tensorOpOnCore_excited (Tf : fockDomain →ₗ[ℂ] fockDomain)
    (Ts : QubitSpace →L[ℂ] QubitSpace) (k : ℕ) :
    tensorOpOnCore Tf Ts ⟨stateExcited k, stateExcited_mem_jcDomain k⟩ =
      HilbertTensor.tmul ℂ (Tf (fockDomainBasis k) : OscillatorSpace) (Ts qubitExcited) := by
  have heq : (⟨stateExcited k, stateExcited_mem_jcDomain k⟩ : jcDomain) = jcDomainBasis (k, 1) := by
    ext; simp
  rw [heq, tensorOpOnCore, Basis.constr_basis, qubitBasis_one]

namespace JCParams

/-- Membership `|n, +⟩ ∈ jcDomain`. -/
theorem dressedPlus_mem_jcDomain (p : JCParams) (n : ℕ) : p.dressedPlus n ∈ jcDomain :=
  add_mem (Submodule.smul_mem _ _ (stateExcited_mem_jcDomain (n - 1)))
    (Submodule.smul_mem _ _ (stateGround_mem_jcDomain n))

/-- Membership `|n, -⟩ ∈ jcDomain`. -/
theorem dressedMinus_mem_jcDomain (p : JCParams) (n : ℕ) : p.dressedMinus n ∈ jcDomain :=
  sub_mem (Submodule.smul_mem _ _ (stateExcited_mem_jcDomain (n - 1)))
    (Submodule.smul_mem _ _ (stateGround_mem_jcDomain n))

/-- Membership `dressedVec idx ∈ jcDomain` for every dressed basis index `idx`. -/
theorem dressedVec_mem_jcDomain (p : JCParams) (idx : DressedIndex) :
    p.dressedVec idx ∈ jcDomain := by
  rcases idx with ⟨⟩ | k | k
  · exact stateGround_mem_jcDomain 0
  · exact p.dressedPlus_mem_jcDomain (k + 1)
  · exact p.dressedMinus_mem_jcDomain (k + 1)

/-- Rotating-wave Jaynes–Cummings Hamiltonian
`H = ω_f a⁺ a⁻ + (ω_s / 2) σ_z + (κ / 2) (σ⁻ a⁺ + σ⁺ a⁻)`
defined on the dense product core `jcDomain = span {|k, s⟩}`. -/
def jcHamiltonian (p : JCParams) : jcDomain →ₗ[ℂ] JCHilbertSpace :=
  (p.ωf : ℂ) • tensorOpOnCore fockNumberEnd (ContinuousLinearMap.id ℂ QubitSpace) +
    ((p.ωs / 2 : ℝ) : ℂ) • tensorOpOnCore LinearMap.id pauliZCLM +
    ((p.κ / 2 : ℝ) : ℂ) •
      (tensorOpOnCore fockCreateEnd pauliMinusCLM +
        tensorOpOnCore fockAnnihilateEnd pauliPlusCLM)

/-- Action of `jcHamiltonian` on separable state `|k, g⟩`. -/
theorem jcHamiltonian_stateGround (p : JCParams) (k : ℕ) :
    p.jcHamiltonian ⟨stateGround k, stateGround_mem_jcDomain k⟩ =
      ((p.ωf * (k : ℝ) - p.ωs / 2 : ℝ) : ℂ) • stateGround k +
        (if k = 0 then 0 else ((p.κ * Real.sqrt k / 2 : ℝ) : ℂ) • stateExcited (k - 1)) := by
  rw [jcHamiltonian]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, tensorOpOnCore_ground,
    ContinuousLinearMap.id_apply, LinearMap.id_apply, fockNumberEnd_basis, Submodule.coe_smul,
    fockDomainBasis_apply, HilbertTensor.smul_tmul', pauliZCLM_ground, pauliMinusCLM_ground,
    HilbertTensor.tmul_zero, pauliPlusCLM_ground, HilbertTensor.tmul_neg, zero_add, smul_neg]
  have hann : (fockAnnihilateEnd (fockDomainBasis k) : OscillatorSpace) =
      if k = 0 then 0 else (Real.sqrt k : ℂ) • fockVec (k - 1) := by
    rcases k with _ | k
    · simp
    · simp
  rw [hann]
  change (p.ωf : ℂ) • ((k : ℂ) • stateGround k) +
      (-(((p.ωs / 2 : ℝ) : ℂ) • stateGround k)) +
      ((p.κ / 2 : ℝ) : ℂ) • HilbertTensor.tmul ℂ
        (if k = 0 then 0 else (Real.sqrt k : ℂ) • fockVec (k - 1)) qubitExcited = _
  rw [smul_smul, ← sub_eq_add_neg, ← sub_smul]
  have h1 : (p.ωf : ℂ) * (k : ℂ) - ((p.ωs / 2 : ℝ) : ℂ) =
      ((p.ωf * (k : ℝ) - p.ωs / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1]
  congr 1
  rcases k with _ | k
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, HilbertTensor.smul_tmul',
      smul_smul, stateExcited_def]
    congr 1
    push_cast; ring

/-- Action of `jcHamiltonian` on separable state `|k, e⟩`. -/
theorem jcHamiltonian_stateExcited (p : JCParams) (k : ℕ) :
    p.jcHamiltonian ⟨stateExcited k, stateExcited_mem_jcDomain k⟩ =
      ((p.ωf * (k : ℝ) + p.ωs / 2 : ℝ) : ℂ) • stateExcited k +
        ((p.κ * Real.sqrt ((k + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) • stateGround (k + 1) := by
  rw [jcHamiltonian]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, tensorOpOnCore_excited,
    ContinuousLinearMap.id_apply, LinearMap.id_apply, fockNumberEnd_basis, Submodule.coe_smul,
    fockDomainBasis_apply, pauliZCLM_excited, fockCreateEnd_basis, pauliMinusCLM_excited,
    pauliPlusCLM_excited, HilbertTensor.tmul_zero, add_zero, HilbertTensor.smul_tmul', smul_smul]
  change ((p.ωf : ℂ) * (k : ℂ)) • stateExcited k +
      ((p.ωs / 2 : ℝ) : ℂ) • stateExcited k +
      (((p.κ / 2 : ℝ) : ℂ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ)) • stateGround (k + 1) = _
  rw [← add_smul]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Exact ground-state eigenvalue equation `H |0, g⟩ = -(ω_s / 2) |0, g⟩ = E_{0, g} |0, g⟩`. -/
theorem jcHamiltonian_stateGround_zero (p : JCParams) :
    p.jcHamiltonian ⟨stateGround 0, stateGround_mem_jcDomain 0⟩ =
      (p.groundEnergy : ℂ) • stateGround 0 := by
  rw [p.jcHamiltonian_stateGround 0]
  simp [groundEnergy_def]

/-- Exact upper-branch eigenvalue equation `H |n, +⟩ = E_{n, +} |n, +⟩` for all `n ≥ 1`
(across all detunings `Δ < 0`, `Δ = 0`, `Δ > 0` and couplings `κ ≥ 0`). -/
theorem jcHamiltonian_dressedPlus (p : JCParams) {n : ℕ} (hn : 1 ≤ n) :
    p.jcHamiltonian ⟨p.dressedPlus n, p.dressedPlus_mem_jcDomain n⟩ =
      (p.energyPlus n : ℂ) • p.dressedPlus n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  let c : ℝ := (p.mixingCoeffs (m + 1)).1
  let s : ℝ := (p.mixingCoeffs (m + 1)).2
  let R : ℝ := Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ))
  have hc2s2 : c ^ 2 + s ^ 2 = 1 := p.mixingCoeffs_norm_sq (m + 1)
  have hdiff : R * (c ^ 2 - s ^ 2) = -p.detuning := p.sqrt_mul_mixingCoeffs_sq_sub (m + 1)
  have hcross : R * (2 * c * s) = p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    p.sqrt_mul_two_mul_mixingCoeffs (m + 1)
  have hcs_alg1 : p.detuning * c + R * c - p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) * s = 0 := by
    linear_combination c * hdiff + s * hcross - R * c * hc2s2
  have hcs_alg2 : -p.detuning * s + R * s - p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) * c = 0 := by
    linear_combination -s * hdiff + c * hcross - R * s * hc2s2
  have hcoeff1 : (p.ωf * (m : ℝ) + p.ωs / 2) * c +
      (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) * s = p.energyPlus (m + 1) * c := by
    have hΔ : p.ωf * (m : ℝ) + p.ωs / 2 =
        p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) - p.detuning / 2 := by
      rw [detuning_def]; push_cast; ring
    have hE : p.energyPlus (m + 1) = p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) + R / 2 := by
      rw [energyPlus_def]; ring
    rw [hΔ, hE]
    linarith [hcs_alg1]
  have hcoeff2 : (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) * s +
      (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) * c = p.energyPlus (m + 1) * s := by
    have hΔ : p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2 =
        p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) + p.detuning / 2 := by
      rw [detuning_def]; push_cast; ring
    have hE : p.energyPlus (m + 1) = p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) + R / 2 := by
      rw [energyPlus_def]; ring
    rw [hΔ, hE]
    linarith [hcs_alg2]
  have hsub : (⟨p.dressedPlus (m + 1), p.dressedPlus_mem_jcDomain (m + 1)⟩ : jcDomain) =
      (c : ℂ) • ⟨stateExcited m, stateExcited_mem_jcDomain m⟩ +
        (s : ℂ) • ⟨stateGround (m + 1), stateGround_mem_jcDomain (m + 1)⟩ := by
    ext; simp [dressedPlus_def, c, s]
  rw [hsub, map_add, map_smul, map_smul, p.jcHamiltonian_stateExcited m,
    p.jcHamiltonian_stateGround (m + 1)]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [dressedPlus_def, Nat.add_sub_cancel, smul_add, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  change ((c * (p.ωf * (m : ℝ) + p.ωs / 2) : ℝ) : ℂ) • stateExcited m +
      ((c * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateGround (m + 1) +
    (((s * (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) : ℝ) : ℂ) • stateGround (m + 1) +
      ((s * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateExcited m) =
    ((p.energyPlus (m + 1) * c : ℝ) : ℂ) • stateExcited m +
      ((p.energyPlus (m + 1) * s : ℝ) : ℂ) • stateGround (m + 1)
  calc
    ((c * (p.ωf * (m : ℝ) + p.ωs / 2) : ℝ) : ℂ) • stateExcited m +
        ((c * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateGround (m + 1) +
      (((s * (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) : ℝ) : ℂ) • stateGround (m + 1) +
        ((s * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateExcited m)
      = ((c * (p.ωf * (m : ℝ) + p.ωs / 2) +
            s * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateExcited m +
          ((s * (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) +
            c * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateGround (m + 1) := by
        simp only [Complex.ofReal_add, add_smul]
        abel
    _ = ((p.energyPlus (m + 1) * c : ℝ) : ℂ) • stateExcited m +
          ((p.energyPlus (m + 1) * s : ℝ) : ℂ) • stateGround (m + 1) := by
        rw [show c * (p.ωf * (m : ℝ) + p.ωs / 2) +
            s * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) = p.energyPlus (m + 1) * c by
          linarith [hcoeff1],
          show s * (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) +
            c * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) = p.energyPlus (m + 1) * s by
          linarith [hcoeff2]]

/-- Exact lower-branch eigenvalue equation `H |n, -⟩ = E_{n, -} |n, -⟩` for all `n ≥ 1`
(across all detunings `Δ < 0`, `Δ = 0`, `Δ > 0` and couplings `κ ≥ 0`). -/
theorem jcHamiltonian_dressedMinus (p : JCParams) {n : ℕ} (hn : 1 ≤ n) :
    p.jcHamiltonian ⟨p.dressedMinus n, p.dressedMinus_mem_jcDomain n⟩ =
      (p.energyMinus n : ℂ) • p.dressedMinus n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  let c : ℝ := (p.mixingCoeffs (m + 1)).1
  let s : ℝ := (p.mixingCoeffs (m + 1)).2
  let R : ℝ := Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((m + 1 : ℕ) : ℝ))
  have hc2s2 : c ^ 2 + s ^ 2 = 1 := p.mixingCoeffs_norm_sq (m + 1)
  have hdiff : R * (c ^ 2 - s ^ 2) = -p.detuning := p.sqrt_mul_mixingCoeffs_sq_sub (m + 1)
  have hcross : R * (2 * c * s) = p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    p.sqrt_mul_two_mul_mixingCoeffs (m + 1)
  have hcs_alg1 : p.detuning * s - R * s + p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) * c = 0 := by
    linear_combination s * hdiff - c * hcross + R * s * hc2s2
  have hcs_alg2 : -p.detuning * c - R * c + p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) * s = 0 := by
    linear_combination -c * hdiff - s * hcross + R * c * hc2s2
  have hcoeff1 : (p.ωf * (m : ℝ) + p.ωs / 2) * s -
      (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) * c = p.energyMinus (m + 1) * s := by
    have hΔ : p.ωf * (m : ℝ) + p.ωs / 2 =
        p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) - p.detuning / 2 := by
      rw [detuning_def]; push_cast; ring
    have hE : p.energyMinus (m + 1) = p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) - R / 2 := by
      rw [energyMinus_def]; ring
    rw [hΔ, hE]
    linarith [hcs_alg1]
  have hcoeff2 : (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) * c -
      (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) * s = p.energyMinus (m + 1) * c := by
    have hΔ : p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2 =
        p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) + p.detuning / 2 := by
      rw [detuning_def]; push_cast; ring
    have hE : p.energyMinus (m + 1) = p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) - R / 2 := by
      rw [energyMinus_def]; ring
    rw [hΔ, hE]
    linarith [hcs_alg2]
  have hsub : (⟨p.dressedMinus (m + 1), p.dressedMinus_mem_jcDomain (m + 1)⟩ : jcDomain) =
      (s : ℂ) • ⟨stateExcited m, stateExcited_mem_jcDomain m⟩ -
        (c : ℂ) • ⟨stateGround (m + 1), stateGround_mem_jcDomain (m + 1)⟩ := by
    ext; simp [dressedMinus_def, c, s]
  rw [hsub, map_sub, map_smul, map_smul, p.jcHamiltonian_stateExcited m,
    p.jcHamiltonian_stateGround (m + 1)]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [dressedMinus_def, Nat.add_sub_cancel, smul_sub, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  change ((s * (p.ωf * (m : ℝ) + p.ωs / 2) : ℝ) : ℂ) • stateExcited m +
      ((s * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateGround (m + 1) -
    (((c * (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) : ℝ) : ℂ) • stateGround (m + 1) +
      ((c * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateExcited m) =
    ((p.energyMinus (m + 1) * s : ℝ) : ℂ) • stateExcited m -
      ((p.energyMinus (m + 1) * c : ℝ) : ℂ) • stateGround (m + 1)
  calc
    ((s * (p.ωf * (m : ℝ) + p.ωs / 2) : ℝ) : ℂ) • stateExcited m +
        ((s * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateGround (m + 1) -
      (((c * (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) : ℝ) : ℂ) • stateGround (m + 1) +
        ((c * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateExcited m)
      = ((s * (p.ωf * (m : ℝ) + p.ωs / 2) -
            c * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateExcited m -
          ((c * (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) -
            s * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) • stateGround (m + 1) := by
        simp only [Complex.ofReal_sub, sub_smul]
        abel
    _ = ((p.energyMinus (m + 1) * s : ℝ) : ℂ) • stateExcited m -
          ((p.energyMinus (m + 1) * c : ℝ) : ℂ) • stateGround (m + 1) := by
        rw [show s * (p.ωf * (m : ℝ) + p.ωs / 2) -
            c * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) = p.energyMinus (m + 1) * s by
          linarith [hcoeff1],
          show c * (p.ωf * ((m + 1 : ℕ) : ℝ) - p.ωs / 2) -
            s * (p.κ * Real.sqrt ((m + 1 : ℕ) : ℝ) / 2) = p.energyMinus (m + 1) * c by
          linarith [hcoeff2]]

/-- Unified eigenvalue equation `H |idx⟩ = dressedEnergy idx • |idx⟩` on `dressedVec`. -/
@[simp]
theorem jcHamiltonian_dressedVec (p : JCParams) (idx : DressedIndex) :
    p.jcHamiltonian ⟨p.dressedVec idx, p.dressedVec_mem_jcDomain idx⟩ =
      (p.dressedEnergy idx : ℂ) • p.dressedVec idx := by
  rcases idx with ⟨⟩ | k | k
  · exact p.jcHamiltonian_stateGround_zero
  · exact p.jcHamiltonian_dressedPlus (Nat.succ_pos k)
  · exact p.jcHamiltonian_dressedMinus (Nat.succ_pos k)

/-- **Schrödinger equation on the dense Fock-qubit core `jcDomain`**: for every `ψ ∈ jcDomain`
and every `t : ℝ`, `d/dt (U_t ψ) = -i U_t (H ψ)`. -/
theorem hasDerivAt_unitaryEvolution_of_mem_jcDomain (p : JCParams) {ψ : JCHilbertSpace}
    (hψ : ψ ∈ jcDomain) (t : ℝ) :
    HasDerivAt (fun s ↦ p.unitaryEvolution s ψ)
      (-Complex.I • p.unitaryEvolution t (p.jcHamiltonian ⟨ψ, hψ⟩)) t := by
  have hsingle : ∀ q : ℕ × Fin 2,
      HasDerivAt (fun s ↦ p.unitaryEvolution s (jcProdBasis q))
        (-Complex.I • p.unitaryEvolution t
          (p.jcHamiltonian ⟨jcProdBasis q, Submodule.subset_span ⟨q, rfl⟩⟩)) t := by
    rintro ⟨k, i⟩
    have hd_dressed : ∀ idx : DressedIndex,
        HasDerivAt (fun s ↦ p.unitaryEvolution s (p.dressedVec idx))
          (-Complex.I • p.unitaryEvolution t
            (p.jcHamiltonian ⟨p.dressedVec idx, p.dressedVec_mem_jcDomain idx⟩)) t := by
      intro idx
      have hfun : (fun s : ℝ ↦ p.unitaryEvolution s (p.dressedVec idx)) =
          fun s : ℝ ↦ Complex.exp ((-Complex.I * (p.dressedEnergy idx : ℂ)) * (s : ℂ)) •
            p.dressedVec idx := by
        ext s
        rw [p.unitaryEvolution_dressedVec]
      rw [hfun, p.jcHamiltonian_dressedVec, map_smul, p.unitaryEvolution_dressedVec,
        smul_smul, smul_smul]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (-Complex.I * (p.dressedEnergy idx : ℂ)) * (s : ℂ))
          (-Complex.I * (p.dressedEnergy idx : ℂ)) t := by
        have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        simpa using hid.const_mul (-Complex.I * (p.dressedEnergy idx : ℂ))
      have hd2 := (hd1.cexp).smul_const (p.dressedVec idx)
      refine hd2.congr_deriv ?_
      congr 1
      ring
    fin_cases i
    · have hdom_eq : (⟨jcProdBasis (k, 0), Submodule.subset_span ⟨(k, 0), rfl⟩⟩ : jcDomain) =
          ⟨stateGround k, stateGround_mem_jcDomain k⟩ := by
        ext; exact jcProdBasis_zero k
      change HasDerivAt (fun s ↦ p.unitaryEvolution s (jcProdBasis (k, 0)))
        (-Complex.I • p.unitaryEvolution t (p.jcHamiltonian
          ⟨jcProdBasis (k, 0), Submodule.subset_span ⟨(k, 0), rfl⟩⟩)) t
      rw [hdom_eq]
      simp only [jcProdBasis_zero]
      rcases k with _ | m
      · exact hd_dressed (.inl ())
      · let c := ((p.mixingCoeffs (m + 1)).1 : ℂ)
        let s := ((p.mixingCoeffs (m + 1)).2 : ℂ)
        have hlin : stateGround (m + 1) =
            s • p.dressedPlus (m + 1) - c • p.dressedMinus (m + 1) := by
          rw [dressedPlus_def, dressedMinus_def, Nat.add_sub_cancel, smul_add, smul_sub, smul_smul,
            smul_smul, smul_smul, smul_smul]
          have hnorm : c ^ 2 + s ^ 2 = 1 := by
            dsimp [c, s]; exact_mod_cast p.mixingCoeffs_norm_sq (m + 1)
          change stateGround (m + 1) =
            (s * c) • stateExcited m + (s * s) • stateGround (m + 1) -
              ((c * s) • stateExcited m - (c * c) • stateGround (m + 1))
          symm
          calc
            (s * c) • stateExcited m + (s * s) • stateGround (m + 1) -
                ((c * s) • stateExcited m - (c * c) • stateGround (m + 1))
              = (c ^ 2 + s ^ 2) • stateGround (m + 1) := by
                  rw [add_smul, show s * c = c * s by ring, show c ^ 2 = c * c by ring,
                    show s ^ 2 = s * s by ring]
                  abel
            _ = stateGround (m + 1) := by rw [hnorm, one_smul]
        have hsub_dom :
            (⟨stateGround (m + 1), stateGround_mem_jcDomain (m + 1)⟩ : jcDomain) =
              s • ⟨p.dressedPlus (m + 1), p.dressedPlus_mem_jcDomain (m + 1)⟩ -
                c • ⟨p.dressedMinus (m + 1), p.dressedMinus_mem_jcDomain (m + 1)⟩ := by
          ext; exact hlin
        have hfun : (fun r ↦ p.unitaryEvolution r (stateGround (m + 1))) =
            fun r ↦ s • p.unitaryEvolution r (p.dressedPlus (m + 1)) -
              c • p.unitaryEvolution r (p.dressedMinus (m + 1)) := by
          ext r; rw [hlin, map_sub, map_smul, map_smul]
        rw [hfun, hsub_dom, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
          smul_sub, smul_comm (-Complex.I) s, smul_comm (-Complex.I) c]
        exact ((hd_dressed (.inr (.inl m))).const_smul s).sub
          ((hd_dressed (.inr (.inr m))).const_smul c)
    · have hdom_eq : (⟨jcProdBasis (k, 1), Submodule.subset_span ⟨(k, 1), rfl⟩⟩ : jcDomain) =
          ⟨stateExcited k, stateExcited_mem_jcDomain k⟩ := by
        ext; exact jcProdBasis_one k
      change HasDerivAt (fun s ↦ p.unitaryEvolution s (jcProdBasis (k, 1)))
        (-Complex.I • p.unitaryEvolution t (p.jcHamiltonian
          ⟨jcProdBasis (k, 1), Submodule.subset_span ⟨(k, 1), rfl⟩⟩)) t
      rw [hdom_eq]
      simp only [jcProdBasis_one]
      let c := ((p.mixingCoeffs (k + 1)).1 : ℂ)
      let s := ((p.mixingCoeffs (k + 1)).2 : ℂ)
      have hlin : stateExcited k =
          c • p.dressedPlus (k + 1) + s • p.dressedMinus (k + 1) := by
        rw [dressedPlus_def, dressedMinus_def, Nat.add_sub_cancel, smul_add, smul_sub, smul_smul,
          smul_smul, smul_smul, smul_smul]
        have hnorm : c ^ 2 + s ^ 2 = 1 := by
          dsimp [c, s]; exact_mod_cast p.mixingCoeffs_norm_sq (k + 1)
        change stateExcited k =
          (c * c) • stateExcited k + (c * s) • stateGround (k + 1) +
            ((s * s) • stateExcited k - (s * c) • stateGround (k + 1))
        symm
        calc
          (c * c) • stateExcited k + (c * s) • stateGround (k + 1) +
              ((s * s) • stateExcited k - (s * c) • stateGround (k + 1))
            = (c ^ 2 + s ^ 2) • stateExcited k := by
                rw [add_smul, show s * c = c * s by ring, show c ^ 2 = c * c by ring,
                  show s ^ 2 = s * s by ring]
                abel
          _ = stateExcited k := by rw [hnorm, one_smul]
      have hsub_dom :
          (⟨stateExcited k, stateExcited_mem_jcDomain k⟩ : jcDomain) =
            c • ⟨p.dressedPlus (k + 1), p.dressedPlus_mem_jcDomain (k + 1)⟩ +
              s • ⟨p.dressedMinus (k + 1), p.dressedMinus_mem_jcDomain (k + 1)⟩ := by
        ext; exact hlin
      have hfun : (fun r ↦ p.unitaryEvolution r (stateExcited k)) =
          fun r ↦ c • p.unitaryEvolution r (p.dressedPlus (k + 1)) +
            s • p.unitaryEvolution r (p.dressedMinus (k + 1)) := by
        ext r; rw [hlin, map_add, map_smul, map_smul]
      rw [hfun, hsub_dom, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        smul_add, smul_comm (-Complex.I) c, smul_comm (-Complex.I) s]
      exact ((hd_dressed (.inr (.inl k))).const_smul c).add
        ((hd_dressed (.inr (.inr k))).const_smul s)
  let xDom : jcDomain := ⟨ψ, hψ⟩
  have hx : xDom = ∑ q ∈ (jcDomainBasis.repr xDom).support,
      jcDomainBasis.repr xDom q • jcDomainBasis q :=
    (jcDomainBasis.linearCombination_repr xDom).symm
  have hfun : (fun s ↦ p.unitaryEvolution s ψ) =
      fun s ↦ ∑ q ∈ (jcDomainBasis.repr xDom).support,
        jcDomainBasis.repr xDom q • p.unitaryEvolution s (jcProdBasis q) := by
    ext s
    have hψ_sum : ψ = ∑ q ∈ (jcDomainBasis.repr xDom).support,
        jcDomainBasis.repr xDom q • jcProdBasis q := by
      have := congrArg Subtype.val hx
      simpa using this
    conv_lhs => rw [hψ_sum]
    simp only [map_sum, map_smul]
  have hderiv :
      -Complex.I • p.unitaryEvolution t (p.jcHamiltonian ⟨ψ, hψ⟩) =
        ∑ q ∈ (jcDomainBasis.repr xDom).support,
          jcDomainBasis.repr xDom q • (-Complex.I • p.unitaryEvolution t
            (p.jcHamiltonian ⟨jcProdBasis q, Submodule.subset_span ⟨q, rfl⟩⟩)) := by
    have hx_rew : (⟨ψ, hψ⟩ : jcDomain) = ∑ q ∈ (jcDomainBasis.repr xDom).support,
        jcDomainBasis.repr xDom q •
          (⟨jcProdBasis q, Submodule.subset_span ⟨q, rfl⟩⟩ : jcDomain) := by
      change xDom = _
      conv_lhs => rw [hx]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      ext
      simp
    conv_lhs => rw [hx_rew, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul, smul_comm]
  rw [hfun, hderiv]
  exact HasDerivAt.fun_sum fun q _ ↦ (hsingle q).const_smul (jcDomainBasis.repr xDom q)

section ErrataAndComparisons

/-- Unadjusted ground-state energy quantity `(ω_f + Δ) / 2`. -/
def paperGroundEnergy (p : JCParams) : ℝ := (p.ωf + p.detuning) / 2

/-- Principal-branch arctangent angle `θ_n = arctan(κ √n / Δ)` on `(-π / 2, π / 2)`. -/
def paperMixingAngle (p : JCParams) (n : ℕ) : ℝ :=
  Real.arctan (p.κ * Real.sqrt n / p.detuning)

/-- Superposition `cos(θ_n / 2)|n - 1, e⟩ + sin(θ_n / 2)|n, g⟩` formed using `paperMixingAngle`. -/
def paperDressedPlus (p : JCParams) (n : ℕ) : JCHilbertSpace :=
  (Real.cos (p.paperMixingAngle n / 2) : ℂ) • stateExcited (n - 1) +
    (Real.sin (p.paperMixingAngle n / 2) : ℂ) • stateGround n

/-- Superposition `sin(θ_n / 2)|n - 1, e⟩ - cos(θ_n / 2)|n, g⟩` formed using `paperMixingAngle`. -/
def paperDressedMinus (p : JCParams) (n : ℕ) : JCHilbertSpace :=
  (Real.sin (p.paperMixingAngle n / 2) : ℂ) • stateExcited (n - 1) -
    (Real.cos (p.paperMixingAngle n / 2) : ℂ) • stateGround n

/-- Membership `paperDressedPlus n ∈ jcDomain`. -/
lemma paperDressedPlus_mem_jcDomain (p : JCParams) (n : ℕ) : p.paperDressedPlus n ∈ jcDomain :=
  add_mem (Submodule.smul_mem _ _ (stateExcited_mem_jcDomain (n - 1)))
    (Submodule.smul_mem _ _ (stateGround_mem_jcDomain n))

/-- Exact sign relation when `Δ < 0`: `mixingAngle n = -paperMixingAngle n` for `1 ≤ n` and
`0 < κ`. -/
theorem mixingAngle_eq_neg_paperMixingAngle_of_detuning_lt_zero (p : JCParams) {n : ℕ}
    (hn : 1 ≤ n) (hΔ : p.detuning < 0) (hκ : 0 < p.κ) :
    p.mixingAngle n = -p.paperMixingAngle n := by
  have hΔne : p.detuning ≠ 0 := hΔ.ne
  simp only [mixingAngle_def, hΔne, ↓reduceIte, paperMixingAngle]
  set R : ℝ := Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (-Real.arctan (p.κ * Real.sqrt n / p.detuning)) = -p.detuning / R := by
    rw [Real.cos_neg, Real.cos_arctan]
    have hrad : 1 + (p.κ * Real.sqrt n / p.detuning) ^ 2 = (R / (-p.detuning)) ^ 2 := by
      have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      field_simp [hΔne]
      nlinarith [hR2, hnsq]
    rw [hrad, Real.sqrt_sq (div_nonneg hRpos.le (neg_nonneg.mpr hΔ.le))]
    field_simp [hΔne, hRpos.ne']
  have hmem : -Real.arctan (p.κ * Real.sqrt n / p.detuning) ∈ Set.Icc 0 Real.pi := by
    have hneg : p.κ * Real.sqrt n / p.detuning < 0 :=
      div_neg_of_pos_of_neg (mul_pos hκ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) hΔ
    have ha := Real.arctan_lt_zero.mpr hneg
    have hlo := Real.neg_pi_div_two_lt_arctan (p.κ * Real.sqrt n / p.detuning)
    constructor <;> linarith [Real.pi_pos]
  rw [← hcos, Real.arccos_cos hmem.1 hmem.2]

/-- Exact sign relation when `Δ > 0`: `mixingAngle n = π - paperMixingAngle n` for `1 ≤ n` and
`0 < κ`. -/
theorem mixingAngle_eq_pi_sub_paperMixingAngle_of_detuning_gt_zero (p : JCParams) {n : ℕ}
    (hn : 1 ≤ n) (hΔ : 0 < p.detuning) (hκ : 0 < p.κ) :
    p.mixingAngle n = Real.pi - p.paperMixingAngle n := by
  have hΔne : p.detuning ≠ 0 := hΔ.ne'
  simp only [mixingAngle_def, hΔne, ↓reduceIte, paperMixingAngle]
  set R : ℝ := Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ))
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = p.detuning ^ 2 + p.κ ^ 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (Real.pi - Real.arctan (p.κ * Real.sqrt n / p.detuning)) =
      -p.detuning / R := by
    rw [Real.cos_pi_sub, Real.cos_arctan]
    have hrad : 1 + (p.κ * Real.sqrt n / p.detuning) ^ 2 = (R / p.detuning) ^ 2 := by
      have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      field_simp [hΔne]
      nlinarith [hR2, hnsq]
    rw [hrad, Real.sqrt_sq (div_nonneg hRpos.le hΔ.le)]
    field_simp [hΔne, hRpos.ne']
  have hmem : Real.pi - Real.arctan (p.κ * Real.sqrt n / p.detuning) ∈ Set.Icc 0 Real.pi := by
    have hpos : 0 < p.κ * Real.sqrt n / p.detuning :=
      div_pos (mul_pos hκ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) hΔ
    have ha := Real.arctan_pos.mpr hpos
    have hhi := Real.arctan_lt_pi_div_two (p.κ * Real.sqrt n / p.detuning)
    constructor <;> linarith [Real.pi_pos]
  rw [← hcos, Real.arccos_cos hmem.1 hmem.2]

/-- Strict inequality `paperGroundEnergy ≠ groundEnergy` for every `p : JCParams` (the two values
differ by `ω_f > 0`). -/
theorem paperGroundEnergy_ne_groundEnergy (p : JCParams) :
    p.paperGroundEnergy ≠ p.groundEnergy := by
  intro heq
  rw [paperGroundEnergy, groundEnergy_def, detuning_def] at heq
  linarith [p.hωf]

/-- Existence of valid parameters `p : JCParams` (`ω_f = 1, ω_s = 1, κ = 0`) for which
`H |0, g⟩ ≠ paperGroundEnergy • |0, g⟩`. -/
theorem exists_counterexample_groundEnergy :
    ∃ p : JCParams,
      p.jcHamiltonian ⟨stateGround 0, stateGround_mem_jcDomain 0⟩ ≠
        (p.paperGroundEnergy : ℂ) • stateGround 0 := by
  refine ⟨⟨1, 1, 0, zero_lt_one, zero_lt_one, le_rfl⟩, fun h ↦ ?_⟩
  rw [jcHamiltonian_stateGround_zero] at h
  have hinner := congrArg (fun v : JCHilbertSpace ↦ ⟪stateGround 0, v⟫_ℂ) h
  simp only [inner_smul_right, inner_stateGround_stateGround, ↓reduceIte, mul_one] at hinner
  have hre := congrArg Complex.re hinner
  simp only [Complex.ofReal_re] at hre
  exact paperGroundEnergy_ne_groundEnergy ⟨1, 1, 0, zero_lt_one, zero_lt_one, le_rfl⟩ hre.symm

/-- Existence of valid parameters `p : JCParams` with `0 < Δ` and `0 < κ` (`ω_f = 4, ω_s = 1,
κ = 4`) for which `paperDressedPlus 1` is not an eigenvector of `jcHamiltonian` for any scalar
`lam : ℂ`. -/
theorem exists_counterexample_paperDressedPlus_detuning_gt_zero :
    ∃ p : JCParams, 0 < p.detuning ∧ 0 < p.κ ∧
      ∀ lam : ℂ, p.jcHamiltonian ⟨p.paperDressedPlus 1, p.paperDressedPlus_mem_jcDomain 1⟩ ≠
        lam • p.paperDressedPlus 1 := by
  let p : JCParams := ⟨4, 1, 4, by norm_num, by norm_num, by norm_num⟩
  refine ⟨p, by norm_num [p, detuning_def], by norm_num [p], fun lam h ↦ ?_⟩
  have hsub : (⟨p.paperDressedPlus 1, p.paperDressedPlus_mem_jcDomain 1⟩ : jcDomain) =
      (Real.cos (p.paperMixingAngle 1 / 2) : ℂ) •
          ⟨stateExcited 0, stateExcited_mem_jcDomain 0⟩ +
        (Real.sin (p.paperMixingAngle 1 / 2) : ℂ) •
          ⟨stateGround 1, stateGround_mem_jcDomain 1⟩ := by
    ext; simp [paperDressedPlus]
  rw [hsub, map_add, map_smul, map_smul, p.jcHamiltonian_stateExcited 0,
    p.jcHamiltonian_stateGround 1] at h
  have h0 := congrArg (fun v : JCHilbertSpace ↦ ⟪stateExcited 0, v⟫_ℂ) h
  have h1 := congrArg (fun v : JCHilbertSpace ↦ ⟪stateGround 1, v⟫_ℂ) h
  simp only [p, paperDressedPlus, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one,
    Nat.add_one_ne_zero, ↓reduceIte, Real.sqrt_one,
    inner_add_right, inner_smul_right, inner_stateExcited_stateExcited,
    inner_stateExcited_stateGround, inner_stateGround_stateExcited,
    inner_stateGround_stateGround, mul_zero, add_zero, zero_add, mul_one] at h0 h1
  set c : ℂ := (Real.cos (p.paperMixingAngle 1 / 2) : ℂ)
  set s : ℂ := (Real.sin (p.paperMixingAngle 1 / 2) : ℂ)
  have h0' : c * ((1 / 2 : ℝ) : ℂ) + s * ((2 : ℝ) : ℂ) = lam * c := by
    push_cast at h0 ⊢; linear_combination h0
  have h1' : s * ((7 / 2 : ℝ) : ℂ) + c * ((2 : ℝ) : ℂ) = lam * s := by
    push_cast at h1 ⊢; linear_combination h1
  have helim : s * (c * ((1 / 2 : ℝ) : ℂ) + s * ((2 : ℝ) : ℂ)) =
      c * (s * ((7 / 2 : ℝ) : ℂ) + c * ((2 : ℝ) : ℂ)) := by
    calc
      s * (c * ((1 / 2 : ℝ) : ℂ) + s * ((2 : ℝ) : ℂ)) = s * (lam * c) := by rw [h0']
      _ = c * (lam * s) := by ring
      _ = c * (s * ((7 / 2 : ℝ) : ℂ) + c * ((2 : ℝ) : ℂ)) := by rw [h1']
  have hreal := congrArg Complex.re helim
  simp only [c, s, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hreal
  set θ : ℝ := p.paperMixingAngle 1
  have hcos_sq : Real.cos θ = 3 / 5 := by
    dsimp [θ, paperMixingAngle, p]
    rw [detuning_def, Real.cos_arctan, Nat.cast_one, Real.sqrt_one]
    have hsq : Real.sqrt (1 + (4 * 1 / (4 - 1 : ℝ)) ^ 2) = 5 / 3 := by
      rw [show (1 + (4 * 1 / (4 - 1 : ℝ)) ^ 2) = (5 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hsin_sq : Real.sin θ = 4 / 5 := by
    dsimp [θ, paperMixingAngle, p]
    rw [detuning_def, Real.sin_arctan, Nat.cast_one, Real.sqrt_one]
    have hsq : Real.sqrt (1 + (4 * 1 / (4 - 1 : ℝ)) ^ 2) = 5 / 3 := by
      rw [show (1 + (4 * 1 / (4 - 1 : ℝ)) ^ 2) = (5 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hcs2 : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = 3 / 5 := by
    have := Real.cos_two_mul (θ / 2)
    have := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos_sq] at *; linarith
  have h2cs : 2 * Real.cos (θ / 2) * Real.sin (θ / 2) = 4 / 5 := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hsin_sq] at *; linarith
  have hc2s2 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  nlinarith [hreal, hcs2, h2cs, hc2s2]

/-- Existence of valid parameters `p : JCParams` with `Δ < 0` and `0 < κ` (`ω_f = 1, ω_s = 4,
κ = 4`) for which `paperDressedPlus 1` is not an eigenvector of `jcHamiltonian` for any scalar
`lam : ℂ`. -/
theorem exists_counterexample_paperDressedPlus_detuning_lt_zero :
    ∃ p : JCParams, p.detuning < 0 ∧ 0 < p.κ ∧
      ∀ lam : ℂ, p.jcHamiltonian ⟨p.paperDressedPlus 1, p.paperDressedPlus_mem_jcDomain 1⟩ ≠
        lam • p.paperDressedPlus 1 := by
  let p : JCParams := ⟨1, 4, 4, by norm_num, by norm_num, by norm_num⟩
  refine ⟨p, by norm_num [p, detuning_def], by norm_num [p], fun lam h ↦ ?_⟩
  have hsub : (⟨p.paperDressedPlus 1, p.paperDressedPlus_mem_jcDomain 1⟩ : jcDomain) =
      (Real.cos (p.paperMixingAngle 1 / 2) : ℂ) •
          ⟨stateExcited 0, stateExcited_mem_jcDomain 0⟩ +
        (Real.sin (p.paperMixingAngle 1 / 2) : ℂ) •
          ⟨stateGround 1, stateGround_mem_jcDomain 1⟩ := by
    ext; simp [paperDressedPlus]
  rw [hsub, map_add, map_smul, map_smul, p.jcHamiltonian_stateExcited 0,
    p.jcHamiltonian_stateGround 1] at h
  have h0 := congrArg (fun v : JCHilbertSpace ↦ ⟪stateExcited 0, v⟫_ℂ) h
  have h1 := congrArg (fun v : JCHilbertSpace ↦ ⟪stateGround 1, v⟫_ℂ) h
  simp only [p, paperDressedPlus, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one,
    Nat.add_one_ne_zero, ↓reduceIte, Real.sqrt_one,
    inner_add_right, inner_smul_right, inner_stateExcited_stateExcited,
    inner_stateExcited_stateGround, inner_stateGround_stateExcited,
    inner_stateGround_stateGround, mul_zero, add_zero, zero_add, mul_one] at h0 h1
  set c : ℂ := (Real.cos (p.paperMixingAngle 1 / 2) : ℂ)
  set s : ℂ := (Real.sin (p.paperMixingAngle 1 / 2) : ℂ)
  have h0' : c * ((2 : ℝ) : ℂ) + s * ((2 : ℝ) : ℂ) = lam * c := by
    push_cast at h0 ⊢; linear_combination h0
  have h1' : s * ((-1 : ℝ) : ℂ) + c * ((2 : ℝ) : ℂ) = lam * s := by
    push_cast at h1 ⊢; linear_combination h1
  have helim : s * (c * ((2 : ℝ) : ℂ) + s * ((2 : ℝ) : ℂ)) =
      c * (s * ((-1 : ℝ) : ℂ) + c * ((2 : ℝ) : ℂ)) := by
    calc
      s * (c * ((2 : ℝ) : ℂ) + s * ((2 : ℝ) : ℂ)) = s * (lam * c) := by rw [h0']
      _ = c * (lam * s) := by ring
      _ = c * (s * ((-1 : ℝ) : ℂ) + c * ((2 : ℝ) : ℂ)) := by rw [h1']
  have hreal := congrArg Complex.re helim
  simp only [c, s, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hreal
  set θ : ℝ := p.paperMixingAngle 1
  have hcos_sq : Real.cos θ = 3 / 5 := by
    dsimp [θ, paperMixingAngle, p]
    rw [detuning_def, Real.cos_arctan, Nat.cast_one, Real.sqrt_one]
    have hsq : Real.sqrt (1 + (4 * 1 / (1 - 4 : ℝ)) ^ 2) = 5 / 3 := by
      rw [show (1 + (4 * 1 / (1 - 4 : ℝ)) ^ 2) = (5 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hsin_sq : Real.sin θ = -(4 / 5) := by
    dsimp [θ, paperMixingAngle, p]
    rw [detuning_def, Real.sin_arctan, Nat.cast_one, Real.sqrt_one]
    have hsq : Real.sqrt (1 + (4 * 1 / (1 - 4 : ℝ)) ^ 2) = 5 / 3 := by
      rw [show (1 + (4 * 1 / (1 - 4 : ℝ)) ^ 2) = (5 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hcs2 : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = 3 / 5 := by
    have := Real.cos_two_mul (θ / 2)
    have := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos_sq] at *; linarith
  have h2cs : 2 * Real.cos (θ / 2) * Real.sin (θ / 2) = -(4 / 5) := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hsin_sq] at *; linarith
  have hc2s2 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  nlinarith [hreal, hcs2, h2cs, hc2s2]

end ErrataAndComparisons

end JCParams

end HamiltonianAndDomain

end Papers.arxiv_2403_06733

end
