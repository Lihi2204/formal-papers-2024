module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Sykot, Md Shawmoon Azad, Wahida
   Rahman Tanha, BM Monjur Morshed, Syed Emad Uddin Shubha, M. R. C. Mahdy, "Multi-Layered
   Security System: Integrating Quantum Key Distribution with Classical Cryptography to Enhance
   Steganographic Security", arXiv:2408.06964, https://arxiv.org/abs/2408.06964, DOI:
   https://doi.org/10.1016/j.aej.2025.02.056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum States, Entanglement, Bell States, and Quantum Logic Gates

Formalizes the quantum-state, entanglement, Bell-state, and quantum-logic-gate foundations of
Sykot et al., *Multi-Layered Security System: Integrating Quantum Key Distribution with Classical
Cryptography to Enhance Steganographic Security* (`arXiv:2408.06964`, `main.tex` Sections 3.1,
7.1, 7.2, and 7.4) on top of `Cslib.Quantum` carriers.

## Main definitions

* `Papers.arxiv_2408_06964.qubitState`: single-qubit superposition `α|0⟩ + β|1⟩`.
* `Papers.arxiv_2408_06964.IsEntangledState`: non-factorizability of a pure bipartite state.
* `Papers.arxiv_2408_06964.IsNonProductDensity`: density-matrix non-factorizability
  `ρ ≠ ρ_A ⊗ ρ_B`.
* `Papers.arxiv_2408_06964.bellPhiPlus`, `bellPhiMinus`, `bellPsiPlus`, `bellPsiMinus`: the
  four Bell states, with `bellPhiPlus = Cslib.Quantum.bell` and `bellPsiMinus` the E91 singlet.
* `Papers.arxiv_2408_06964.phaseS`, `gateT`: the single-qubit `S` and `T` phase gates.
* `Papers.arxiv_2408_06964.singletCircuit`: the two-qubit `H` + `CNOT` Bell-state circuit.

## Main results

* `Papers.arxiv_2408_06964.norm_qubitState_eq_one_iff`: normalization `‖α|0⟩ + β|1⟩‖ = 1` iff
  `‖α‖ ^ 2 + ‖β‖ ^ 2 = 1` (Section 7.1, `main.tex:560-572`).
* `Papers.arxiv_2408_06964.isEntangledState_bellPsiMinus` (and all four Bell states): every Bell
  state is entangled as a vector and as a density matrix (Section 7.2, `main.tex:574-587`).
* `Papers.arxiv_2408_06964.partialTraceLeft_pureState_bellPsiMinus`: reduced single-qubit state
  of the singlet is maximally mixed `2⁻¹ • 1`.
* `Papers.arxiv_2408_06964.unitary_preserves_prob`, `unitary_reversible`,
  `phaseS_mem_unitaryGroup`, `gateT_mem_unitaryGroup`, `gateT_mul_self`, `phaseS_mul_self`:
  probability preservation, reversibility, unitarity, and algebraic identities of quantum gates
  (Section 7.4, `main.tex:624-682`).
* `Papers.arxiv_2408_06964.singletCircuit_run_zero`: running the `X, X, H, CNOT` circuit on
  `|00⟩` prepares the exact singlet state `bellPsiMinus` (Section 3.1, `main.tex:222-230`).
-/

public section

namespace Papers.arxiv_2408_06964

open Cslib.Quantum Matrix
open scoped Kronecker ComplexOrder

/-! ### Section 7.1: Single-qubit states and normalization -/

/-- The single-qubit superposition state `α|0⟩ + β|1⟩` in `EuclideanSpace ℂ Bool`
(`main.tex:560-563`). -/
noncomputable def qubitState (α β : ℂ) : EuclideanSpace ℂ Bool :=
  α • ket false + β • ket true

@[simp] theorem qubitState_apply_false (α β : ℂ) : (qubitState α β).ofLp false = α := by
  simp [qubitState, ket_apply]

@[simp] theorem qubitState_apply_true (α β : ℂ) : (qubitState α β).ofLp true = β := by
  simp [qubitState, ket_apply]

/-- Every single-qubit state decomposes as `ψ(0)|0⟩ + ψ(1)|1⟩` (`main.tex:562`). -/
theorem eq_qubitState (ψ : EuclideanSpace ℂ Bool) :
    ψ = qubitState (ψ.ofLp false) (ψ.ofLp true) := by
  ext b
  cases b <;> simp

/-- Squared norm identity `‖α|0⟩ + β|1⟩‖² = ‖α‖² + ‖β‖²` (`main.tex:566-571`). -/
theorem norm_sq_qubitState (α β : ℂ) :
    ‖qubitState α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
  simp [add_comm]

/-- Inner-product normalization `⟨ψ|ψ⟩ = 1` is equivalent to `‖ψ‖ = 1` (`main.tex:566`). -/
theorem inner_self_eq_one_iff {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    inner ℂ ψ ψ = 1 ↔ ‖ψ‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K]
  constructor
  · intro h
    have hsq : ‖ψ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
    nlinarith [norm_nonneg ψ]
  · intro h
    rw [h]
    norm_num

/-- Normalization of a single-qubit state `α|0⟩ + β|1⟩` holds iff `‖α‖² + ‖β‖² = 1`
(`main.tex:564-572`). -/
theorem norm_qubitState_eq_one_iff (α β : ℂ) :
    ‖qubitState α β‖ = 1 ↔ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_qubitState]

/-- A normalized qubit state has total computational-basis measurement probability `1`
(`main.tex:572`). -/
theorem measureProb_qubitState_univ {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    measureProb (qubitState α β) Finset.univ = 1 := by
  rw [measureProb_univ, norm_sq_qubitState, h]

/-! ### Section 7.2: Entanglement and the four Bell states -/

/-- A pure bipartite state `Ψ ∈ ℂ^ι ⊗ ℂ^κ` is entangled if it cannot be written as a product state
`ψ ⊗ φ` (`main.tex:575`). -/
def IsEntangledState {ι κ : Type*} (Ψ : EuclideanSpace ℂ (ι × κ)) : Prop :=
  ∀ (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ), Ψ ≠ prodState ψ φ

/-- A bipartite density matrix `ρ` is non-product if it cannot be written as `ρ_A ⊗ ρ_B`
(`main.tex:577-581`). -/
def IsNonProductDensity {ι κ : Type*} (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ∀ (ρA : Matrix ι ι ℂ) (ρB : Matrix κ κ ℂ), ρ ≠ ρA ⊗ₖ ρB

/-- A product pure state has a product density matrix: `|ψ⊗φ⟩⟨ψ⊗φ| = |ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|`. -/
theorem pureState_prodState {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    pureState (prodState ψ φ) = pureState ψ ⊗ₖ pureState φ := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
  ring

/-- Every bipartite state whose pure-state density matrix is non-product is entangled as a vector
(`main.tex:575-581`). -/
theorem isEntangledState_of_isNonProductDensity {ι κ : Type*}
    {Ψ : EuclideanSpace ℂ (ι × κ)} (h : IsNonProductDensity (pureState Ψ)) :
    IsEntangledState Ψ := by
  intro ψ φ hEq
  exact h (pureState ψ) (pureState φ) (by rw [hEq, pureState_prodState])

/-- The Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`, identical to `Cslib.Quantum.bell`
(`main.tex:586`). -/
noncomputable abbrev bellPhiPlus : EuclideanSpace ℂ (Bool × Bool) := Cslib.Quantum.bell

/-- The Bell state `|Φ⁻⟩ = (|00⟩ - |11⟩)/√2` (`main.tex:586`). -/
noncomputable def bellPhiMinus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, false) - ket (true, true))

/-- The Bell state `|Ψ⁺⟩ = (|01⟩ + |10⟩)/√2` (`main.tex:585`). -/
noncomputable def bellPsiPlus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))

/-- The singlet Bell state `|Ψ⁻⟩ = (|01⟩ - |10⟩)/√2` used in the E91 protocol
(`main.tex:180, 585, 594`). -/
noncomputable def bellPsiMinus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) - ket (true, false))

theorem bellPhiMinus_apply (b c : Bool) :
    bellPhiMinus.ofLp (b, c) =
      if b = c then (if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
  cases b <;> cases c <;> simp [bellPhiMinus, ket_apply]

theorem bellPsiPlus_apply (b c : Bool) :
    bellPsiPlus.ofLp (b, c) = if b ≠ c then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  cases b <;> cases c <;> simp [bellPsiPlus, ket_apply]

theorem bellPsiMinus_apply (b c : Bool) :
    bellPsiMinus.ofLp (b, c) =
      if b ≠ c then (if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
  cases b <;> cases c <;> simp [bellPsiMinus, ket_apply]

private theorem norm_inv_sqrt_two_sq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

theorem norm_bellPhiPlus : ‖bellPhiPlus‖ = 1 := norm_bell

@[simp] theorem norm_bellPhiMinus : ‖bellPhiMinus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, bellPhiMinus_apply]
  norm_num [norm_inv_sqrt_two_sq]

@[simp] theorem norm_bellPsiPlus : ‖bellPsiPlus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, bellPsiPlus_apply]
  norm_num [norm_inv_sqrt_two_sq]

@[simp] theorem norm_bellPsiMinus : ‖bellPsiMinus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, bellPsiMinus_apply]
  norm_num [norm_inv_sqrt_two_sq]

/-- All four Bell states yield valid density matrices `|Ψ⟩⟨Ψ|`. -/
theorem isDensityMatrix_pureState_bellPsiMinus : IsDensityMatrix (pureState bellPsiMinus) :=
  isDensityMatrix_pureState norm_bellPsiMinus

theorem isDensityMatrix_pureState_bellPsiPlus : IsDensityMatrix (pureState bellPsiPlus) :=
  isDensityMatrix_pureState norm_bellPsiPlus

theorem isDensityMatrix_pureState_bellPhiMinus : IsDensityMatrix (pureState bellPhiMinus) :=
  isDensityMatrix_pureState norm_bellPhiMinus

theorem isDensityMatrix_pureState_bellPhiPlus : IsDensityMatrix (pureState bellPhiPlus) :=
  isDensityMatrix_pureState norm_bellPhiPlus

/-- Pairwise indexing of the four Bell states (`Fin 4`). -/
noncomputable def bellBasisVec : Fin 4 → EuclideanSpace ℂ (Bool × Bool)
  | 0 => bellPhiPlus
  | 1 => bellPhiMinus
  | 2 => bellPsiPlus
  | 3 => bellPsiMinus

/-- The four Bell states form an orthonormal family in `EuclideanSpace ℂ (Bool × Bool)`. -/
theorem orthonormal_bellBasisVec : Orthonormal ℂ bellBasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  have hinner (u v : EuclideanSpace ℂ (Bool × Bool)) :
      inner ℂ u v = ∑ p : Bool × Bool, star (u.ofLp p) * v.ofLp p := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hinner, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;>
    simp only [bellBasisVec, bell_apply, bellPhiMinus_apply, bellPsiPlus_apply,
      bellPsiMinus_apply, Fintype.sum_bool, Complex.star_def] <;>
    norm_num [inv_sqrt_two_mul_self]

private theorem inv_sqrt_two_ne_zero : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))

private theorem isNonProductDensity_of_zero_diag {ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    {a b c d : Bool}
    (hzero : ρ (a, b) (a, b) = 0)
    (hne1 : ρ (a, d) (a, d) ≠ 0) (hne2 : ρ (c, b) (c, b) ≠ 0) :
    IsNonProductDensity ρ := by
  intro ρA ρB h
  have heq0 : ρA a a * ρB b b = 0 := by
    have := congr_fun (congr_fun h (a, b)) (a, b)
    rw [hzero, kroneckerMap_apply] at this
    exact this.symm
  have heq1 : ρA a a * ρB d d ≠ 0 := by
    have := congr_fun (congr_fun h (a, d)) (a, d)
    rw [kroneckerMap_apply] at this
    rwa [← this]
  have heq2 : ρA c c * ρB b b ≠ 0 := by
    have := congr_fun (congr_fun h (c, b)) (c, b)
    rw [kroneckerMap_apply] at this
    rwa [← this]
  rcases mul_eq_zero.mp heq0 with hA | hB
  · rw [hA, zero_mul] at heq1; exact heq1 rfl
  · rw [hB, mul_zero] at heq2; exact heq2 rfl

/-- The singlet density matrix `|Ψ⁻⟩⟨Ψ⁻|` cannot be factored as `ρ_A ⊗ ρ_B` (`main.tex:580`). -/
theorem isNonProductDensity_bellPsiMinus : IsNonProductDensity (pureState bellPsiMinus) := by
  refine isNonProductDensity_of_zero_diag (a := false) (b := false) (c := true) (d := true) ?_ ?_ ?_
  · simp [pureState_apply, bellPsiMinus_apply]
  · simp [pureState_apply, bellPsiMinus_apply]
  · simp [pureState_apply, bellPsiMinus_apply]

/-- The Bell state `|Ψ⁺⟩⟨Ψ⁺|` cannot be factored as `ρ_A ⊗ ρ_B`. -/
theorem isNonProductDensity_bellPsiPlus : IsNonProductDensity (pureState bellPsiPlus) := by
  refine isNonProductDensity_of_zero_diag (a := false) (b := false) (c := true) (d := true) ?_ ?_ ?_
  · simp [pureState_apply, bellPsiPlus_apply]
  · simp [pureState_apply, bellPsiPlus_apply]
  · simp [pureState_apply, bellPsiPlus_apply]

/-- The Bell state `|Φ⁺⟩⟨Φ⁺|` cannot be factored as `ρ_A ⊗ ρ_B`. -/
theorem isNonProductDensity_bellPhiPlus : IsNonProductDensity (pureState bellPhiPlus) := by
  refine isNonProductDensity_of_zero_diag (a := false) (b := true) (c := true) (d := false) ?_ ?_ ?_
  · simp [pureState_apply, bell_apply]
  · simp [pureState_apply, bell_apply]
  · simp [pureState_apply, bell_apply]

/-- The Bell state `|Φ⁻⟩⟨Φ⁻|` cannot be factored as `ρ_A ⊗ ρ_B`. -/
theorem isNonProductDensity_bellPhiMinus : IsNonProductDensity (pureState bellPhiMinus) := by
  refine isNonProductDensity_of_zero_diag (a := false) (b := true) (c := true) (d := false) ?_ ?_ ?_
  · simp [pureState_apply, bellPhiMinus_apply]
  · simp [pureState_apply, bellPhiMinus_apply]
  · simp [pureState_apply, bellPhiMinus_apply]

/-- Every Bell state is entangled as a pure bipartite vector (`main.tex:575, 584-587`). -/
theorem isEntangledState_bellPsiMinus : IsEntangledState bellPsiMinus :=
  isEntangledState_of_isNonProductDensity isNonProductDensity_bellPsiMinus

theorem isEntangledState_bellPsiPlus : IsEntangledState bellPsiPlus :=
  isEntangledState_of_isNonProductDensity isNonProductDensity_bellPsiPlus

theorem isEntangledState_bellPhiPlus : IsEntangledState bellPhiPlus :=
  isEntangledState_of_isNonProductDensity isNonProductDensity_bellPhiPlus

theorem isEntangledState_bellPhiMinus : IsEntangledState bellPhiMinus :=
  isEntangledState_of_isNonProductDensity isNonProductDensity_bellPhiMinus

/-- Tracing out Alice's qubit of the singlet state yields the maximally mixed state `½ I`. -/
theorem partialTraceLeft_pureState_bellPsiMinus :
    partialTraceLeft (pureState bellPsiMinus) = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  ext b c
  cases b <;> cases c <;>
    simp [partialTraceLeft_apply, pureState_apply, bellPsiMinus_apply, inv_sqrt_two_mul_self]

/-- Tracing out Bob's qubit of the singlet state yields the maximally mixed state `½ I`. -/
theorem partialTraceRight_pureState_bellPsiMinus :
    partialTraceRight (pureState bellPsiMinus) = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  ext b c
  cases b <;> cases c <;>
    simp [partialTraceRight_apply, pureState_apply, bellPsiMinus_apply, inv_sqrt_two_mul_self]

/-- Computational-basis measurement of the singlet state gives anti-correlated outcomes with
probability `1/2` each and equal outcomes with probability `0` (`main.tex:596`). -/
theorem measureProb_bellPsiMinus_singleton (b c : Bool) :
    measureProb bellPsiMinus {(b, c)} = if b ≠ c then (2 : ℝ)⁻¹ else 0 := by
  rw [measureProb, Finset.sum_singleton]
  cases b <;> cases c <;> simp [bellPsiMinus_apply]

/-! ### Section 7.4: Quantum logic gates and Section 3.1 singlet preparation circuit -/

/-- Unitary quantum gates preserve total state probability `‖U ψ‖² = ‖ψ‖²` (`main.tex:626-631`). -/
theorem unitary_preserves_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    measureProb (unitaryEquiv U ψ) Finset.univ = measureProb ψ Finset.univ := by
  rw [measureProb_univ, measureProb_univ, LinearIsometryEquiv.norm_map]

/-- Unitary gates are reversible: `Uᴴ * U = 1` and `U * Uᴴ = 1` (`main.tex:631`). -/
theorem unitary_reversible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 ∧
      (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
  ⟨by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2,
    by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2⟩

/-- The single-qubit Phase gate `S = diag(1, i)` (`main.tex:664-672`). -/
def phaseS : Matrix Bool Bool ℂ :=
  Matrix.of fun b c => if b = c then (if b then Complex.I else 1) else 0

@[simp] theorem phaseS_apply (b c : Bool) :
    phaseS b c = if b = c then (if b then Complex.I else 1) else 0 := by
  rfl

/-- The Phase gate `S` is unitary (`main.tex:664-672`). -/
theorem phaseS_mem_unitaryGroup : phaseS ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, star_eq_conjTranspose]

/-- `S² = Z`. -/
theorem phaseS_mul_self : phaseS * phaseS = pauliZ := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, pauliZ_apply]

/-- `S⁴ = I`. -/
theorem phaseS_pow_four : phaseS ^ 4 = 1 := by
  have h : phaseS ^ 4 = (phaseS * phaseS) * (phaseS * phaseS) := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [h, phaseS_mul_self, pauliZ_mul_self]

/-- The single-qubit `T` (`π/8`) gate `T = diag(1, exp(iπ/4))` (`main.tex:673-681`). -/
noncomputable def gateT : Matrix Bool Bool ℂ :=
  Matrix.of fun b c =>
    if b = c then (if b then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) else 0

@[simp] theorem gateT_apply (b c : Bool) :
    gateT b c =
      if b = c then (if b then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) else 0 := by
  rfl

/-- The `T` gate is unitary (`main.tex:673-681`). -/
theorem gateT_mem_unitaryGroup : gateT ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c
  · simp [Matrix.mul_apply, star_eq_conjTranspose]
  · simp [Matrix.mul_apply, star_eq_conjTranspose]
  · simp [Matrix.mul_apply, star_eq_conjTranspose]
  · simp only [Matrix.mul_apply, Fintype.sum_bool, gateT_apply, star_eq_conjTranspose,
      conjTranspose_apply, Matrix.one_apply, Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero

/-- `T² = S`, since `(exp(iπ/4))² = exp(iπ/2) = i`. -/
theorem gateT_mul_self : gateT * gateT = phaseS := by
  ext b c
  cases b <;> cases c
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp only [Matrix.mul_apply, Fintype.sum_bool, gateT_apply, phaseS_apply,
      Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero]
    rw [← Complex.exp_add]
    have harg : Complex.I * ↑(Real.pi / 4) + Complex.I * ↑(Real.pi / 4) =
        (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    have hc : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hs : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    push_cast at hc hs
    rw [hc, hs]
    ring

/-- `T⁸ = I`. -/
theorem gateT_pow_eight : gateT ^ 8 = 1 := by
  have h : gateT ^ 8 = (gateT * gateT) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [h, gateT_mul_self, phaseS_pow_four]

/-- Hadamard conjugates Pauli-`Z` to Pauli-`X`: `H Z H = X`. -/
theorem hadamard_conj_pauliZ :
    Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrix = pauliX := by
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Gate.hadamardMatrix, pauliZ_apply, pauliX_apply] <;>
    ring_nf <;> norm_num [hsq2]

/-- Hadamard conjugates Pauli-`X` to Pauli-`Z`: `H X H = Z`. -/
theorem hadamard_conj_pauliX :
    Gate.hadamardMatrix * pauliX * Gate.hadamardMatrix = pauliZ := by
  have hH2 : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have h := mem_unitaryGroup_iff.mp Gate.hadamardMatrix_mem_unitaryGroup
    rwa [Gate.star_hadamardMatrix] at h
  calc
    Gate.hadamardMatrix * pauliX * Gate.hadamardMatrix
      = Gate.hadamardMatrix * (Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrix) *
          Gate.hadamardMatrix := by rw [hadamard_conj_pauliZ]
    _ = (Gate.hadamardMatrix * Gate.hadamardMatrix) * pauliZ *
          (Gate.hadamardMatrix * Gate.hadamardMatrix) := by simp only [Matrix.mul_assoc]
    _ = pauliZ := by rw [hH2, one_mul, mul_one]

/-- The Bell-state entangling unitary `CNOT · (H ⊗ I)` on two qubits (`main.tex:223`). -/
noncomputable def bellEntanglingMatrix : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Gate.cnotMatrix * (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ))

/-- The Bell-state entangling operator `CNOT · (H ⊗ I)` is unitary. -/
theorem bellEntanglingMatrix_mem_unitaryGroup :
    bellEntanglingMatrix ∈ unitaryGroup (Bool × Bool) ℂ := by
  have hHI : (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) ∈ unitaryGroup (Bool × Bool) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have hct : (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ =
        Gate.hadamardMatrixᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)ᴴ := by
      ext ⟨a, b⟩ ⟨c, d⟩
      by_cases hbd : b = d <;>
        simp [conjTranspose_apply, kroneckerMap_apply, hbd, eq_comm]
    rw [hct, ← Matrix.mul_kronecker_mul, conjTranspose_one, one_mul]
    have hH : Gate.hadamardMatrix * Gate.hadamardMatrixᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using
        mem_unitaryGroup_iff.mp Gate.hadamardMatrix_mem_unitaryGroup
    rw [hH, one_kronecker_one]
  exact Submonoid.mul_mem _ Gate.cnotMatrix_mem_unitaryGroup hHI

/-- Applying `CNOT · (H ⊗ I)` to `|11⟩` prepares the exact singlet state `|Ψ⁻⟩`
(`main.tex:222-230`). -/
theorem bellEntanglingMatrix_mulVec_one_one :
    WithLp.toLp 2 (bellEntanglingMatrix *ᵥ (ket (true, true)).ofLp) = bellPsiMinus := by
  ext ⟨b, c⟩
  rw [WithLp.ofLp_toLp, bellEntanglingMatrix, ← mulVec_mulVec, Gate.cnotMatrix_mulVec]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, kroneckerMap_apply,
    ket_apply, Gate.hadamardMatrix, bellPsiMinus_apply]
  cases b <;> cases c <;> simp [Matrix.one_apply]

/-- Applying `CNOT · (H ⊗ I)` to `|00⟩` prepares `|Φ⁺⟩`. -/
theorem bellEntanglingMatrix_mulVec_zero_zero :
    WithLp.toLp 2 (bellEntanglingMatrix *ᵥ (ket (false, false)).ofLp) = bellPhiPlus := by
  ext ⟨b, c⟩
  rw [WithLp.ofLp_toLp, bellEntanglingMatrix, ← mulVec_mulVec, Gate.cnotMatrix_mulVec]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, kroneckerMap_apply,
    ket_apply, Gate.hadamardMatrix, bell_apply]
  cases b <;> cases c <;> simp [Matrix.one_apply]

/-- Applying `CNOT · (H ⊗ I)` to `|01⟩` prepares `|Ψ⁺⟩`. -/
theorem bellEntanglingMatrix_mulVec_zero_one :
    WithLp.toLp 2 (bellEntanglingMatrix *ᵥ (ket (false, true)).ofLp) = bellPsiPlus := by
  ext ⟨b, c⟩
  rw [WithLp.ofLp_toLp, bellEntanglingMatrix, ← mulVec_mulVec, Gate.cnotMatrix_mulVec]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, kroneckerMap_apply,
    ket_apply, Gate.hadamardMatrix, bellPsiPlus_apply]
  cases b <;> cases c <;> simp [Matrix.one_apply]

/-- Applying `CNOT · (H ⊗ I)` to `|10⟩` prepares `|Φ⁻⟩`. -/
theorem bellEntanglingMatrix_mulVec_one_zero :
    WithLp.toLp 2 (bellEntanglingMatrix *ᵥ (ket (true, false)).ofLp) = bellPhiMinus := by
  ext ⟨b, c⟩
  rw [WithLp.ofLp_toLp, bellEntanglingMatrix, ← mulVec_mulVec, Gate.cnotMatrix_mulVec]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, kroneckerMap_apply,
    ket_apply, Gate.hadamardMatrix, bellPhiMinus_apply]
  cases b <;> cases c <;> simp [Matrix.one_apply]

/-- Two-qubit `Cslib.Quantum.Circuit` implementing the paper's singlet preparation circuit
(`X` on both qubits, then `H` on qubit 0, then `CNOT` from qubit 0 to qubit 1; `main.tex:223`). -/
noncomputable def singletCircuit : Circuit 2 :=
  [⟨1, Gate.not, ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩⟩,
   ⟨1, Gate.not, ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩⟩,
   ⟨1, Gate.hadamard, ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩⟩,
   ⟨2, Gate.cnot, Function.Embedding.refl (Fin 2)⟩]

/-- Running `singletCircuit` on `|00⟩` produces the singlet state `|Ψ⁻⟩` (under the canonical
identification `Fin 2 → Bool ≃ Bool × Bool`; `main.tex:222-230`). -/
theorem singletCircuit_run_zero (b c : Bool) :
    (singletCircuit.run (fun _ => false)).ofLp (fun i => if i = 0 then b else c) =
      bellPsiMinus.ofLp (b, c) := by
  let e0 : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  let e1 : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
  have he0 : ∀ i : Fin 1, e0 i = 0 := fun _ => rfl
  have he1 : ∀ i : Fin 1, e1 i = 1 := fun _ => rfl
  let x00 : Fin 2 → Bool := fun _ => false
  let x10 : Fin 2 → Bool := fun i => if i = 0 then true else false
  let x11 : Fin 2 → Bool := fun _ => true
  have hnot0 : ∀ j : Fin 2, (¬∃ i : Fin 1, e0 i = j) ↔ j = 1 := by
    intro j; fin_cases j <;> decide
  have hnot1 : ∀ j : Fin 2, (¬∃ i : Fin 1, e1 i = j) ↔ j = 0 := by
    intro j; fin_cases j <;> decide
  have h1 : (PlacedGate.mk 1 Gate.not e0).eval (ket x00) = ket x10 := by
    ext y
    have hy : y = fun i => if i = 0 then y 0 else y 1 := by ext i; fin_cases i <;> rfl
    rw [hy]
    generalize y 0 = b0
    generalize y 1 = b1
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.not_apply, ket_apply]
    have hcomp : ∀ u v : Bool,
        ((fun i : Fin 2 => if i = 0 then u else v) ∘ e0 = fun _ => !(x00 ∘ e0) 0) ↔ u = true := by
      intro u v
      simp only [funext_iff, Function.comp_apply, he0, x00]
      constructor
      · intro h; simpa using h 0
      · intro h _; simp [h]
    have hxeq : ∀ u v : Bool,
        ((fun i : Fin 2 => if i = 0 then u else v) = x10) ↔ (u = true ∧ v = false) := by
      intro u v
      simp only [funext_iff, x10]
      constructor
      · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
      · rintro ⟨hu, hv⟩ i; fin_cases i <;> simp [hu, hv]
    simp only [hnot0, forall_eq, hcomp, hxeq]
    cases b0 <;> cases b1 <;> simp [x00]
  have h2 : (PlacedGate.mk 1 Gate.not e1).eval (ket x10) = ket x11 := by
    ext y
    have hy : y = fun i => if i = 0 then y 0 else y 1 := by ext i; fin_cases i <;> rfl
    rw [hy]
    generalize y 0 = b0
    generalize y 1 = b1
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.not_apply, ket_apply]
    have hcomp : ∀ u v : Bool,
        ((fun i : Fin 2 => if i = 0 then u else v) ∘ e1 = fun _ => !(x10 ∘ e1) 0) ↔ v = true := by
      intro u v
      simp only [funext_iff, Function.comp_apply, he1, x10]
      constructor
      · intro h; simpa using h 0
      · intro h _; simp [h]
    have hxeq : ∀ u v : Bool,
        ((fun i : Fin 2 => if i = 0 then u else v) = x11) ↔ (u = true ∧ v = true) := by
      intro u v
      simp only [funext_iff, x11]
      constructor
      · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
      · rintro ⟨hu, hv⟩ i; fin_cases i <;> simp [hu, hv]
    simp only [hnot1, forall_eq, hcomp, hxeq]
    cases b0 <;> cases b1 <;> simp [x10]
  have hcnot_inv :
      Function.Involutive (fun x : Fin 2 → Bool => Function.update x 1 (x 1 ^^ x 0)) := by
    intro x
    ext j
    fin_cases j <;> simp [Function.update]
  have hcnot_ket (x : Fin 2 → Bool) :
      (PlacedGate.mk 2 Gate.cnot (Function.Embedding.refl (Fin 2))).eval (ket x) =
        ket (Function.update x 1 (x 1 ^^ x 0)) := by
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.cnot_apply, ket_apply]
    rfl
  simp only [Circuit.run, singletCircuit, Circuit.eval_cons, Circuit.eval_nil]
  change ((PlacedGate.mk 2 Gate.cnot (Function.Embedding.refl (Fin 2))).eval
    ((PlacedGate.mk 1 Gate.hadamard e0).eval
      ((PlacedGate.mk 1 Gate.not e1).eval
        ((PlacedGate.mk 1 Gate.not e0).eval (ket x00))))).ofLp
      (fun i => if i = 0 then b else c) = _
  rw [h1, h2, PlacedGate.eval_apply_of_involutive _ hcnot_inv hcnot_ket,
    PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.hadamard_apply]
  simp only [Function.comp_apply, ne_eq, Fin.one_eq_zero_iff, ↓reduceIte, he0, x11,
    bellPsiMinus_apply]
  cases b <;> cases c <;> simp [Function.update]

end Papers.arxiv_2408_06964
