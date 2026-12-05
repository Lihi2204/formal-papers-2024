module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nöller, Nikolai Miklin, Martin Kliesch,
   Mariami Gachechiladze, "Classical certification of quantum gates under the dimension
   assumption", arXiv:2401.17006, https://arxiv.org/abs/2401.17006, DOI:
   https://doi.org/10.22331/q-2025-08-08-1825. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for classical certification of quantum gates under the dimension assumption

This module formalizes the foundational objects from Nöller, Miklin, Kliesch, and Gachechiladze,
*Classical certification of quantum gates under the dimension assumption* (`arXiv:2401.17006`,
Sections 2–3):

- Completely positive trace-preserving (CPTP) maps (`QuantumChannel`), their Choi–Jamiołkowski
  states (`QuantumChannel.choiState`), Hilbert–Schmidt adjoints (`QuantumChannel.adjoint`),
  unitary channels (`QuantumChannel.ofUnitary`), and average gate fidelity (`avgGateFidelity`).
- Quantum models (`QuantumModel`, Definition 1, `main.tex:330-332`), circuit execution
  (`QuantumModel.applySequence`), Protocol 1 (`QuantumModel.singleRoundPassProb`,
  `protocolAcceptProb`, `main.tex:310-323`), and correct implementation up to unitary or
  anti-unitary gauge (`ImplementsCorrectly`, Definition 2, `main.tex:337-346`).
- Single-qubit target states, POVM, gates (`sGate`, `tGate`, and upstream `pauliX`, `pauliZ`,
  `hadamardMatrix`), gate sequence sets (`sGateSequences`, `univGateSequences`), and deterministic
  outcomes (`sGateOutcome`, `univGateOutcome`).
-/

public section

namespace Papers.arxiv_2401_17006

open Matrix Finset
open scoped Kronecker ComplexOrder

/-! ### Internal matrix-basis helpers -/

private theorem matrix_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) :
    X = ∑ a : ι, ∑ b : ι, X a b • Matrix.single a b (1 : ℂ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs
      simp [hbs]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  · intro a _ har
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [har]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private theorem trace_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca
      simp [hca.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hca : a = c
    · subst hca
      simp [Ne.symm h]
    · simp [hca]

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ### Entrywise complex conjugation and optional conjugation -/

section Conjugation

variable {ι : Type*}

/-- Entrywise complex conjugation of a complex matrix in the computational basis. -/
def matConj (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A.map star

@[simp]
theorem matConj_apply (A : Matrix ι ι ℂ) (i j : ι) :
    matConj A i j = star (A i j) := by rfl

@[simp]
theorem matConj_matConj (A : Matrix ι ι ℂ) : matConj (matConj A) = A := by
  ext i j
  simp [matConj_apply]

@[simp]
theorem matConj_one [DecidableEq ι] : matConj (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matConj_apply, Matrix.one_apply, h]

theorem matConj_mul [Fintype ι] (A B : Matrix ι ι ℂ) :
    matConj (A * B) = matConj A * matConj B := by
  ext i j
  simp [matConj_apply, Matrix.mul_apply, star_sum]

theorem matConj_conjTranspose (A : Matrix ι ι ℂ) :
    matConj Aᴴ = (matConj A)ᴴ := by
  ext i j
  simp [matConj_apply, Matrix.conjTranspose_apply]

theorem matConj_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    matConj U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [← matConj_conjTranspose, ← matConj_mul, hU, matConj_one]

/-- Optional entrywise complex conjugation controlled by a Boolean flag `c` (`A` if `false`,
`matConj A` if `true`), formalizing the `^{(\ast)}` notation of Definition 2 (`main.tex:337-346`)
and Theorem 5 (`main.tex:534-555`). -/
def optConj (c : Bool) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if c then matConj A else A

@[simp]
theorem optConj_false (A : Matrix ι ι ℂ) : optConj false A = A := by rfl

@[simp]
theorem optConj_true (A : Matrix ι ι ℂ) : optConj true A = matConj A := by rfl

theorem optConj_conjTranspose (c : Bool) (A : Matrix ι ι ℂ) :
    optConj c Aᴴ = (optConj c A)ᴴ := by
  cases c
  · rfl
  · exact matConj_conjTranspose A

theorem optConj_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (c : Bool) :
    optConj c U ∈ Matrix.unitaryGroup ι ℂ := by
  cases c
  · exact hU
  · exact matConj_mem_unitaryGroup hU

/-- Conjugating a unitary matrix `V` by a unitary `U` produces a unitary matrix. -/
theorem unitaryGroup_conj [Fintype ι] [DecidableEq ι] {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    U * V * Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hU1 : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hV1 : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose]
  calc
    U * V * Uᴴ * (U * (Vᴴ * Uᴴ))
        = U * V * (Uᴴ * U) * Vᴴ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (V * Vᴴ) * Uᴴ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hV1, Matrix.mul_one, hU1]

theorem unitaryGroup_conj_optConj [Fintype ι] [DecidableEq ι] {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) (c : Bool) :
    U * optConj c V * Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
  unitaryGroup_conj hU (optConj_mem_unitaryGroup hV c)

theorem unitaryGroup_conjTranspose [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

theorem unitaryGroup_mul [Fintype ι] [DecidableEq ι] {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    U * V ∈ Matrix.unitaryGroup ι ℂ := by
  have hU1 : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hV1 : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_mul]
  calc
    U * V * (Vᴴ * Uᴴ) = U * (V * Vᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hV1, Matrix.mul_one, hU1]

end Conjugation

/-! ### Quantum channels (CPTP maps), Choi state, adjoint, and average gate fidelity -/

/-- A completely positive trace-preserving (CPTP) linear map (quantum channel) on `Matrix ι ι ℂ`. -/
@[ext]
structure QuantumChannel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The underlying `ℂ`-linear map on square complex matrices. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ
  /-- Complete positivity: for every ancilla dimension `k`, applying `Λ ⊗ id_k` to a positive
  semidefinite matrix on `ι × Fin k` produces a positive semidefinite matrix. -/
  completelyPositive : ∀ (k : ℕ) (M : Matrix (ι × Fin k) (ι × Fin k) ℂ),
    M.PosSemidef →
      (Matrix.of fun p q : ι × Fin k ↦
        toLinearMap (Matrix.of fun i j ↦ M (i, p.2) (j, q.2)) p.1 q.1).PosSemidef
  /-- Trace preservation: `Tr(Λ(X)) = Tr(X)` for all matrices `X`. -/
  tracePreserving : ∀ X : Matrix ι ι ℂ, (toLinearMap X).trace = X.trace

namespace QuantumChannel

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance : FunLike (QuantumChannel ι) (Matrix ι ι ℂ) (Matrix ι ι ℂ) where
  coe Λ := Λ.toLinearMap
  coe_injective Λ₁ Λ₂ h := by
    cases Λ₁
    cases Λ₂
    congr
    exact DFunLike.coe_injective h

instance : LinearMapClass (QuantumChannel ι) ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) where
  map_add Λ := map_add Λ.toLinearMap
  map_smulₛₗ Λ := map_smulₛₗ Λ.toLinearMap

/-- Applying a `QuantumChannel` agrees with its underlying linear map. -/
@[simp]
theorem coe_toLinearMap (Λ : QuantumChannel ι) (X : Matrix ι ι ℂ) :
    Λ.toLinearMap X = Λ X := by rfl

/-- Quantum channels preserve trace. -/
@[simp]
theorem trace_map (Λ : QuantumChannel ι) (X : Matrix ι ι ℂ) :
    (Λ X).trace = X.trace :=
  Λ.tracePreserving X

/-- Every quantum channel is positive: it maps positive semidefinite matrices to positive
semidefinite matrices. -/
theorem map_posSemidef (Λ : QuantumChannel ι) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (Λ X).PosSemidef := by
  let M : Matrix (ι × Fin 1) (ι × Fin 1) ℂ := Matrix.of fun p q ↦ X p.1 q.1
  have hM : M.PosSemidef := hX.submatrix Prod.fst
  have hcp := Λ.completelyPositive 1 M hM
  have hsub := hcp.submatrix (fun i : ι ↦ (i, (0 : Fin 1)))
  convert hsub using 1
  ext i j
  rfl

/-- Every quantum channel maps density matrices to density matrices. -/
theorem map_isDensityMatrix (Λ : QuantumChannel ι) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (Λ ρ) :=
  ⟨Λ.map_posSemidef hρ.posSemidef, by rw [Λ.trace_map, hρ.trace_eq_one]⟩

/-- The identity quantum channel. -/
def id : QuantumChannel ι where
  toLinearMap := LinearMap.id
  completelyPositive _ _ hM := hM
  tracePreserving _ := rfl

@[simp]
theorem id_apply (X : Matrix ι ι ℂ) : (QuantumChannel.id : QuantumChannel ι) X = X := by rfl

/-- Composition of two quantum channels. -/
def comp (Λ₂ Λ₁ : QuantumChannel ι) : QuantumChannel ι where
  toLinearMap := Λ₂.toLinearMap.comp Λ₁.toLinearMap
  completelyPositive k M hM := by
    have h1 := Λ₁.completelyPositive k M hM
    have h2 := Λ₂.completelyPositive k _ h1
    convert h2 using 1
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, LinearMap.comp_apply]
    rfl
  tracePreserving X := by
    simp only [LinearMap.comp_apply, coe_toLinearMap, trace_map]

@[simp]
theorem comp_apply (Λ₂ Λ₁ : QuantumChannel ι) (X : Matrix ι ι ℂ) :
    (Λ₂.comp Λ₁) X = Λ₂ (Λ₁ X) := by rfl

/-- A unitary quantum channel `X ↦ U * X * Uᴴ` (built on `Cslib.Quantum.densityConj`). -/
noncomputable def ofUnitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    QuantumChannel ι where
  toLinearMap := Cslib.Quantum.densityConj U
  completelyPositive k M hM := by
    let V : Matrix (ι × Fin k) (ι × Fin k) ℂ := U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
    have hVM : (V * M * Vᴴ).PosSemidef := hM.mul_mul_conjTranspose_same V
    convert hVM using 1
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, Cslib.Quantum.densityConj_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hright : ∀ x : ι,
        (∑ y : Fin k,
          (∑ z : ι, ∑ w : Fin k,
            (U i z * (if a = w then (1 : ℂ) else 0)) * M (z, w) (x, y)) *
            star (U j x * (if b = y then (1 : ℂ) else 0))) =
        (∑ z : ι, U i z * M (z, a) (x, b)) * star (U j x) := by
      intro x
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one]
        · intro w _ hwa
          simp [Ne.symm hwa]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      · intro y _ hyb
        simp [Ne.symm hyb]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    refine Finset.sum_congr rfl fun x _ ↦ (hright x).symm
  tracePreserving X := by
    have hU' : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Cslib.Quantum.densityConj_apply, Matrix.trace_mul_cycle, hU', Matrix.one_mul]

@[simp]
theorem ofUnitary_apply (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) :
    ofUnitary U hU X = U * X * Uᴴ := by
  exact Cslib.Quantum.densityConj_apply U X

theorem ofUnitary_congr {U V : Matrix ι ι ℂ} {hU : U ∈ Matrix.unitaryGroup ι ℂ}
    {hV : V ∈ Matrix.unitaryGroup ι ℂ} (h : U = V) :
    ofUnitary U hU = ofUnitary V hV := by
  subst h
  rfl

theorem ofUnitary_mul (U V : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    ofUnitary (U * V) (unitaryGroup_mul hU hV) = (ofUnitary U hU).comp (ofUnitary V hV) := by
  refine QuantumChannel.ext (LinearMap.ext fun X ↦ ?_)
  change ofUnitary (U * V) (unitaryGroup_mul hU hV) X = ((ofUnitary U hU).comp (ofUnitary V hV)) X
  simp only [ofUnitary_apply, comp_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- Multiplying a unitary matrix by a unit-modulus global phase yields the same unitary channel. -/
theorem ofUnitary_smul_phase {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ofUnitary (c • U) (by
      have hcc : c * star c = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
        norm_num
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul,
        smul_mul_smul_comm, hcc, one_smul]
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU) =
      ofUnitary U hU := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  refine QuantumChannel.ext (LinearMap.ext fun X ↦ ?_)
  change ofUnitary (c • U) _ X = ofUnitary U hU X
  simp only [ofUnitary_apply, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (star c) c, hcc, one_smul]

end Basic

/-! ### Choi–Jamiołkowski state and Hilbert–Schmidt adjoint -/

section ChoiVec

variable {ι : Type*} [Fintype ι]

/-- The Choi vector `|J(U)⟩ = (1 / √|ι|) (U ⊗ 1) ∑_i |i⟩|i⟩` associated with a matrix `U`. -/
noncomputable def choiVec (U : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p ↦ (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * U p.1 p.2

@[simp]
theorem choiVec_apply (U : Matrix ι ι ℂ) (p : ι × ι) :
    (choiVec U).ofLp p = (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * U p.1 p.2 := by rfl

end ChoiVec

section Choi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized Choi–Jamiołkowski state of a quantum channel `Λ`,
`J(Λ) = (1 / |ι|) ∑_{i,j} Λ(|i⟩⟨j|) ⊗ |i⟩⟨j|` (Eq. (3) and Appendix A, `main.tex:357, 715`). -/
noncomputable def choiState (Λ : QuantumChannel ι) : Matrix (ι × ι) (ι × ι) ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) •
    ∑ a : ι, ∑ b : ι, Λ (Matrix.single a b 1) ⊗ₖ Matrix.single a b (1 : ℂ)

theorem choiState_apply (Λ : QuantumChannel ι) (p q : ι × ι) :
    Λ.choiState p q = (Fintype.card ι : ℂ)⁻¹ * Λ (Matrix.single p.2 q.2 1) p.1 q.1 := by
  simp only [choiState, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kroneckerMap_apply]
  congr 1
  rw [Finset.sum_eq_single p.2]
  · rw [Finset.sum_eq_single q.2]
    · simp
    · intro b _ hbq
      simp [hbq]
    · intro hq
      exact absurd (Finset.mem_univ q.2) hq
  · intro a _ hap
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [hap]
  · intro hp
    exact absurd (Finset.mem_univ p.2) hp

/-- The Choi state of any quantum channel is positive semidefinite. -/
theorem choiState_posSemidef (Λ : QuantumChannel ι) : Λ.choiState.PosSemidef := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let v : ι × Fin (Fintype.card ι) → ℂ := fun p ↦ if e p.1 = p.2 then 1 else 0
  let M : Matrix (ι × Fin (Fintype.card ι)) (ι × Fin (Fintype.card ι)) ℂ :=
    ((Fintype.card ι : ℝ)⁻¹ : ℝ) • Matrix.vecMulVec v (star v)
  have hM : M.PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star v).smul (by positivity)
  have hcp := Λ.completelyPositive (Fintype.card ι) M hM
  have hsub := hcp.submatrix (fun p : ι × ι ↦ (p.1, e p.2))
  convert hsub using 1
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiState_apply, Matrix.submatrix_apply, Matrix.of_apply]
  have hblock :
      (Matrix.of fun r s : ι ↦ M (r, e a) (s, e b)) =
        ((Fintype.card ι : ℂ)⁻¹) • Matrix.single a b (1 : ℂ) := by
    ext r s
    simp only [M, v, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.single_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Equiv.apply_eq_iff_eq]
    by_cases hra : r = a <;> by_cases hsb : s = b
    · subst hra; subst hsb; simp
    · subst hra; simp [hsb, Ne.symm hsb]
    · subst hsb; simp [hra, Ne.symm hra]
    · simp [hra, hsb, Ne.symm hra, Ne.symm hsb]
  rw [hblock, map_smul, coe_toLinearMap, Matrix.smul_apply, smul_eq_mul]

/-- The Choi state of any quantum channel is Hermitian. -/
theorem choiState_isHermitian (Λ : QuantumChannel ι) : Λ.choiState.IsHermitian :=
  Λ.choiState_posSemidef.isHermitian

/-- Every quantum channel is Hermitian-preserving (`Λ(Xᴴ) = Λ(X)ᴴ`). -/
theorem map_conjTranspose (Λ : QuantumChannel ι) (X : Matrix ι ι ℂ) :
    Λ Xᴴ = (Λ X)ᴴ := by
  by_cases hne : IsEmpty ι
  · ext i; exact hne.elim i
  have : Nonempty ι := not_isEmpty_iff.mp hne
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsingle (a b : ι) : Λ (Matrix.single a b 1)ᴴ = (Λ (Matrix.single a b 1))ᴴ := by
    rw [Matrix.conjTranspose_single, star_one]
    ext i j
    have hh := congrFun (congrFun Λ.choiState_isHermitian.eq (i, b)) (j, a)
    simp only [Matrix.conjTranspose_apply, choiState_apply, star_mul', star_inv₀,
      Complex.star_def, Complex.conj_natCast] at hh
    have hinv : (Fintype.card ι : ℂ)⁻¹ ≠ 0 := inv_ne_zero hd
    exact mul_left_cancel₀ hinv hh.symm
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [conjTranspose_sum, conjTranspose_smul, map_sum, map_smul, hsingle]

/-- Every quantum channel maps Hermitian matrices to Hermitian matrices. -/
theorem map_isHermitian (Λ : QuantumChannel ι) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (Λ X).IsHermitian := by
  rw [Matrix.IsHermitian, ← Λ.map_conjTranspose, hX.eq]

/-- Partial trace over the first subsystem of the Choi state equals `(1 / |ι|) • 1`. -/
theorem partialTraceLeft_choiState (Λ : QuantumChannel ι) :
    Cslib.Quantum.partialTraceLeft Λ.choiState = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  ext a b
  simp only [Cslib.Quantum.partialTraceLeft_apply, choiState_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  change (Λ (Matrix.single a b 1)).trace = if a = b then 1 else 0
  rw [Λ.trace_map, trace_single_one]

/-- The Choi state of a quantum channel on a nonempty space is a density matrix. -/
theorem choiState_isDensityMatrix [Nonempty ι] (Λ : QuantumChannel ι) :
    Cslib.Quantum.IsDensityMatrix Λ.choiState := by
  refine ⟨Λ.choiState_posSemidef, ?_⟩
  rw [← Cslib.Quantum.trace_partialTraceLeft, Λ.partialTraceLeft_choiState, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The Choi map is injective on quantum channels over a nonempty space. -/
theorem choiState_injective [Nonempty ι] {Λ₁ Λ₂ : QuantumChannel ι}
    (h : Λ₁.choiState = Λ₂.choiState) : Λ₁ = Λ₂ := by
  have hd : (Fintype.card ι : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsingle (a b : ι) : Λ₁ (Matrix.single a b 1) = Λ₂ (Matrix.single a b 1) := by
    ext i j
    have hij := congrFun (congrFun h (i, a)) (j, b)
    simp only [choiState_apply] at hij
    exact mul_left_cancel₀ hd hij
  refine QuantumChannel.ext (LinearMap.ext fun X ↦ ?_)
  change Λ₁ X = Λ₂ X
  rw [matrix_eq_sum_single X, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, map_smul, hsingle]

/-- The Hilbert–Schmidt adjoint `Λ†` of a quantum channel `Λ`, defined by
`(Λ†(X))_{a b} = Tr(X · Λ(|b⟩⟨a|))`, which coincides with `|ι| (Tr₁[(X ⊗ 1) J(Λ)])ᵀ`
(`main.tex:715`). -/
noncomputable def adjoint (Λ : QuantumChannel ι) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := Matrix.of fun a b ↦ (X * Λ (Matrix.single b a 1)).trace
  map_add' X Y := by
    ext a b
    simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext a b
    simp [Matrix.trace_smul]

theorem adjoint_apply (Λ : QuantumChannel ι) (X : Matrix ι ι ℂ) (a b : ι) :
    Λ.adjoint X a b = (X * Λ (Matrix.single b a 1)).trace := by rfl

/-- The adjoint agrees with the inverse Choi formula `|ι| (Tr₁[(X ⊗ 1) J(Λ)])ᵀ` (`main.tex:715`). -/
theorem adjoint_eq_choi_inverse [Nonempty ι] (Λ : QuantumChannel ι) (X : Matrix ι ι ℂ) :
    Λ.adjoint X =
      ((Fintype.card ι : ℂ) •
        Cslib.Quantum.partialTraceLeft ((X ⊗ₖ (1 : Matrix ι ι ℂ)) * Λ.choiState))ᵀ := by
  have hd : (Fintype.card ι : ℂ) * (Fintype.card ι : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  ext a b
  simp only [adjoint_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Cslib.Quantum.partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, choiState_apply, Matrix.trace, Matrix.diag_apply]
  have hinner (i : ι) :
      (∑ k : ι, ∑ c : ι,
        (X i k * (if b = c then (1 : ℂ) else 0)) *
          ((Fintype.card ι : ℂ)⁻¹ * Λ (Matrix.single c a 1) k i)) =
      (Fintype.card ι : ℂ)⁻¹ * ∑ k : ι, X i k * Λ (Matrix.single b a 1) k i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one]; ring
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hsum :
      (∑ x : ι, ∑ k : ι, ∑ c : ι,
        (X x k * (if b = c then (1 : ℂ) else 0)) *
          ((Fintype.card ι : ℂ)⁻¹ * Λ (Matrix.single c a 1) k x)) =
      (Fintype.card ι : ℂ)⁻¹ * ∑ x : ι, ∑ k : ι, X x k * Λ (Matrix.single b a 1) k x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ hinner x
  rw [hsum, ← mul_assoc, hd, one_mul]

/-- Hilbert–Schmidt duality `Tr(Λ†(X) Y) = Tr(X Λ(Y))` for all `X, Y`. -/
theorem trace_adjoint_mul (Λ : QuantumChannel ι) (X Y : Matrix ι ι ℂ) :
    (Λ.adjoint X * Y).trace = (X * Λ Y).trace := by
  conv_rhs => rw [matrix_eq_sum_single Y]
  rw [map_sum, Finset.mul_sum, Matrix.trace_sum]
  have hrhs :
      (∑ a : ι, (X * Λ (∑ b : ι, Y a b • Matrix.single a b (1 : ℂ))).trace) =
        ∑ a : ι, ∑ b : ι, Y a b * (X * Λ (Matrix.single a b 1)).trace := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hrhs]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, adjoint_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm]

/-- The adjoint of a trace-preserving channel is unital: `Λ†(1) = 1`. -/
@[simp]
theorem adjoint_one (Λ : QuantumChannel ι) : Λ.adjoint 1 = 1 := by
  ext a b
  rw [adjoint_apply, Matrix.one_mul, Λ.trace_map, trace_single_one, Matrix.one_apply]
  by_cases h : a = b <;> simp [h, eq_comm]

/-- The adjoint of a quantum channel preserves conjugate transposes. -/
theorem adjoint_conjTranspose (Λ : QuantumChannel ι) (X : Matrix ι ι ℂ) :
    Λ.adjoint Xᴴ = (Λ.adjoint X)ᴴ := by
  ext a b
  rw [Matrix.conjTranspose_apply, adjoint_apply, adjoint_apply, ← Matrix.trace_conjTranspose,
    conjTranspose_mul, ← Λ.map_conjTranspose, conjTranspose_single, star_one,
    Matrix.trace_mul_comm]

/-- The adjoint of a quantum channel maps Hermitian matrices to Hermitian matrices. -/
theorem adjoint_isHermitian (Λ : QuantumChannel ι) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (Λ.adjoint X).IsHermitian := by
  rw [Matrix.IsHermitian, ← Λ.adjoint_conjTranspose, hX.eq]

/-- The adjoint of a quantum channel preserves positive semidefiniteness. -/
theorem adjoint_posSemidef (Λ : QuantumChannel ι) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (Λ.adjoint X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Λ.adjoint_isHermitian hX.isHermitian, fun v ↦ ?_⟩
  have htr : star v ⬝ᵥ (Λ.adjoint X *ᵥ v) = (Λ.adjoint X * Matrix.vecMulVec v (star v)).trace := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [htr, Λ.trace_adjoint_mul]
  exact hX.trace_mul_nonneg (Λ.map_posSemidef (Matrix.posSemidef_vecMulVec_self_star v))

/-- The adjoint of a quantum channel preserves operator inequalities `X ≤ 1`. -/
theorem adjoint_le_one (Λ : QuantumChannel ι) {X : Matrix ι ι ℂ} (hX : (1 - X).PosSemidef) :
    (1 - Λ.adjoint X).PosSemidef := by
  have h : 1 - Λ.adjoint X = Λ.adjoint (1 - X) := by
    rw [map_sub, Λ.adjoint_one]
  rw [h]
  exact Λ.adjoint_posSemidef hX

/-- The adjoint of a unitary channel `X ↦ U X Uᴴ` is `X ↦ Uᴴ X U`. -/
@[simp]
theorem adjoint_ofUnitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) :
    (ofUnitary U hU).adjoint X = Uᴴ * X * U := by
  ext a b
  rw [adjoint_apply, ofUnitary_apply]
  have hcyc : (X * (U * Matrix.single b a (1 : ℂ) * Uᴴ)).trace =
      ((Uᴴ * X * U) * Matrix.single b a (1 : ℂ)).trace := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X U, Matrix.trace_mul_cycle, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ X U, Matrix.trace_mul_comm]
  rw [hcyc, Matrix.trace_mul_single]
  simp

theorem norm_choiVec_of_unitary [Nonempty ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖choiVec U‖ = 1 := by
  have hU' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖choiVec U‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner (i : ι) :
        (∑ j : ι, ‖(choiVec U).ofLp (i, j)‖ ^ 2) =
          (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖U i j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [choiVec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp only [hinner, ← Finset.mul_sum]
    have hsum : (∑ i : ι, ∑ j : ι, ‖U i j‖ ^ 2) = (Fintype.card ι : ℝ) := by
      have htr : (Uᴴ * U).trace = (Fintype.card ι : ℂ) := by rw [hU', Matrix.trace_one]
      have hre := congrArg Complex.re htr
      rw [Complex.natCast_re] at hre
      rw [← hre, Matrix.trace, Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  nlinarith [norm_nonneg (choiVec U)]

/-- The Choi state of a unitary channel `ofUnitary U hU` is the rank-1 projector onto
`choiVec U`. -/
theorem choiState_ofUnitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (ofUnitary U hU).choiState = Cslib.Quantum.pureState (choiVec U) := by
  have hsqrt :
      (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) =
        (Fintype.card ι : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiState_apply, ofUnitary_apply, Cslib.Quantum.pureState_apply, choiVec_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have hmid : (U * Matrix.single a b (1 : ℂ) * Uᴴ) i j =
      U i a * (starRingEnd ℂ) (U j b) := by
    rw [Matrix.mul_apply]
    have hfirst (k : ι) : (U * Matrix.single a b (1 : ℂ)) i k = if b = k then U i a else 0 := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.single_apply, true_and]
        by_cases hbk : b = k <;> simp [hbk]
      · intro l _ hla
        simp [Ne.symm hla]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    simp only [hfirst, Matrix.conjTranspose_apply, Complex.star_def]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb
      simp [Ne.symm hkb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hmid]
  calc
    (Fintype.card ι : ℂ)⁻¹ * (U i a * (starRingEnd ℂ) (U j b))
        = ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)) *
          (U i a * (starRingEnd ℂ) (U j b)) := by rw [hsqrt]
    _ = (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * U i a *
          ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (U j b)) := by ring

/-- Average gate fidelity between a quantum channel `Λ₁` and a target unitary channel `Λ₂`,
`F_avg(Λ₁, Λ₂) = (d / (d + 1)) Re Tr(J(Λ₁) J(Λ₂)) + 1 / (d + 1)`. For a single qubit (`d = 2`),
this is `(2 / 3) Tr(J(Λ₁) J(Λ₂)) + 1 / 3` (Eq. (2), `main.tex:353`). -/
noncomputable def avgGateFidelity (Λ₁ Λ₂ : QuantumChannel ι) : ℝ :=
  ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) *
      (Λ₁.choiState * Λ₂.choiState).trace.re +
    1 / ((Fintype.card ι : ℝ) + 1)

theorem avgGateFidelity_qubit (Λ₁ Λ₂ : QuantumChannel Bool) :
    avgGateFidelity Λ₁ Λ₂ = (2 / 3 : ℝ) * (Λ₁.choiState * Λ₂.choiState).trace.re + 1 / 3 := by
  simp only [avgGateFidelity, Fintype.card_bool]
  norm_num

theorem avgGateFidelity_nonneg (Λ₁ Λ₂ : QuantumChannel ι) :
    0 ≤ avgGateFidelity Λ₁ Λ₂ := by
  have htr : 0 ≤ (Λ₁.choiState * Λ₂.choiState).trace.re :=
    (Complex.nonneg_iff.mp (Λ₁.choiState_posSemidef.trace_mul_nonneg Λ₂.choiState_posSemidef)).1
  unfold avgGateFidelity
  positivity

theorem avgGateFidelity_eq_one_iff_trace_choi_eq_one [Nonempty ι] (Λ₁ Λ₂ : QuantumChannel ι) :
    avgGateFidelity Λ₁ Λ₂ = 1 ↔ (Λ₁.choiState * Λ₂.choiState).trace.re = 1 := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by linarith
  unfold avgGateFidelity
  constructor
  · intro h
    have hmul := congrArg (fun x ↦ x * ((Fintype.card ι : ℝ) + 1)) h
    have hsimp :
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) *
            (Λ₁.choiState * Λ₂.choiState).trace.re +
          1 / ((Fintype.card ι : ℝ) + 1)) * ((Fintype.card ι : ℝ) + 1) =
        (Fintype.card ι : ℝ) * (Λ₁.choiState * Λ₂.choiState).trace.re + 1 := by
      field_simp [ne_of_gt hd1_pos]
    rw [hsimp] at hmul
    nlinarith
  · intro h
    rw [h, mul_one]
    field_simp [ne_of_gt hd1_pos]

end Choi

end QuantumChannel

/-! ### Quantum models, Protocol 1, and correct implementation (Definitions 1 & 2) -/

/-- **Definition 1** (`def:q_model`, `main.tex:330-332`): A quantum model
`(ρ, (Λ_x)_{x ∈ X}, (M_a)_{a ∈ A})` on `ℂ^ι` consisting of an initial density matrix `ρ`, a family
of CPTP quantum channels `(Λ_x)_{x ∈ X}`, and a POVM `(M_a)_{a ∈ A}`. -/
@[ext]
structure QuantumModel (X A ι : Type*) [Fintype A] [Fintype ι] [DecidableEq ι] where
  /-- Initial quantum state `ρ`. -/
  state : Matrix ι ι ℂ
  /-- Proof that `ρ` is a density matrix (`ρ ≥ 0`, `Tr(ρ) = 1`). -/
  state_isDensityMatrix : Cslib.Quantum.IsDensityMatrix state
  /-- Family of quantum channels `(Λ_x)_{x ∈ X}`. -/
  channel : X → QuantumChannel ι
  /-- Final POVM `(M_a)_{a ∈ A}`. -/
  povm : Cslib.Quantum.POVM A ι

/-- A target quantum model whose gates are unitary operators `(U_x)_{x ∈ X}`
(`main.tex:333, 338`). -/
structure UnitaryTargetModel (X A ι : Type*) [Fintype A] [Fintype ι] [DecidableEq ι] where
  /-- Ideal initial quantum state `ρ`. -/
  state : Matrix ι ι ℂ
  /-- Proof that `ρ` is a density matrix. -/
  state_isDensityMatrix : Cslib.Quantum.IsDensityMatrix state
  /-- Ideal unitary gate operators `(U_x)_{x ∈ X}`. -/
  gate : X → Matrix ι ι ℂ
  /-- Proof that each `U_x` is unitary. -/
  gate_mem_unitaryGroup : ∀ x : X, gate x ∈ Matrix.unitaryGroup ι ℂ
  /-- Ideal final POVM `(M_a)_{a ∈ A}`. -/
  povm : Cslib.Quantum.POVM A ι

section QuantumModels

variable {X A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

namespace QuantumModel

/-- Execute a gate sequence `xs = x₁ x₂ ... xₘ` from left to right starting from `m.state`,
producing `Λ_{xₘ} ∘ ... ∘ Λ_{x₁}(ρ)` (`main.tex:283, 522`). -/
noncomputable def applySequence (m : QuantumModel X A ι) (xs : List X) : Matrix ι ι ℂ :=
  xs.foldl (fun σ x ↦ m.channel x σ) m.state

@[simp]
theorem applySequence_nil (m : QuantumModel X A ι) : m.applySequence [] = m.state := by rfl

@[simp]
theorem applySequence_singleton (m : QuantumModel X A ι) (x : X) :
    m.applySequence [x] = m.channel x m.state := by rfl

@[simp]
theorem applySequence_pair (m : QuantumModel X A ι) (x y : X) :
    m.applySequence [x, y] = m.channel y (m.channel x m.state) := by rfl

@[simp]
theorem applySequence_triple (m : QuantumModel X A ι) (x y z : X) :
    m.applySequence [x, y, z] = m.channel z (m.channel y (m.channel x m.state)) := by rfl

theorem applySequence_append (m : QuantumModel X A ι) (xs ys : List X) :
    m.applySequence (xs ++ ys) = ys.foldl (fun σ y ↦ m.channel y σ) (m.applySequence xs) :=
  List.foldl_append

theorem applySequence_snoc (m : QuantumModel X A ι) (xs : List X) (x : X) :
    m.applySequence (xs ++ [x]) = m.channel x (m.applySequence xs) := by
  rw [applySequence_append, List.foldl_cons, List.foldl_nil]

/-- Applying any gate sequence preserves the density-matrix property. -/
theorem applySequence_isDensityMatrix (m : QuantumModel X A ι) (xs : List X) :
    Cslib.Quantum.IsDensityMatrix (m.applySequence xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact m.state_isDensityMatrix
  | append_singleton xs x ih =>
    rw [applySequence_snoc]
    exact (m.channel x).map_isDensityMatrix ih

/-- Outcome probability `Re Tr(M_a Λ_{xₘ} ⋯ Λ_{x₁}(ρ))` of observing outcome `a` after gate
sequence `xs`. -/
noncomputable def outcomeProb (m : QuantumModel X A ι) (xs : List X) (a : A) : ℝ :=
  m.povm.densityProb (m.applySequence xs) a

theorem outcomeProb_eq (m : QuantumModel X A ι) (xs : List X) (a : A) :
    m.outcomeProb xs a = (m.povm.effect a * m.applySequence xs).trace.re := by rfl

theorem outcomeProb_nonneg (m : QuantumModel X A ι) (xs : List X) (a : A) :
    0 ≤ m.outcomeProb xs a :=
  m.povm.densityProb_nonneg (m.applySequence_isDensityMatrix xs).posSemidef a

theorem outcomeProb_le_one (m : QuantumModel X A ι) (xs : List X) (a : A) :
    m.outcomeProb xs a ≤ 1 := by
  have hsum : ∑ b : A, m.outcomeProb xs b = 1 := by
    change ∑ b : A, m.povm.densityProb (m.applySequence xs) b = 1
    rw [m.povm.sum_densityProb, (m.applySequence_isDensityMatrix xs).trace_eq_one, Complex.one_re]
  have hle : m.outcomeProb xs a ≤ ∑ b : A, m.outcomeProb xs b :=
    Finset.single_le_sum (fun b _ ↦ m.outcomeProb_nonneg xs b) (Finset.mem_univ a)
  linarith

/-- Single-round passing probability of **Protocol 1** (`protocol`, `main.tex:310-323`) for
sequence set `S`, deterministic target outcomes `target`, and sampling distribution `μ`. -/
noncomputable def singleRoundPassProb (m : QuantumModel X A ι)
    (S : Finset (List X)) (target : List X → A) (μ : List X → ℝ) : ℝ :=
  ∑ xs ∈ S, μ xs * m.outcomeProb xs (target xs)

theorem singleRoundPassProb_eq (m : QuantumModel X A ι)
    (S : Finset (List X)) (target : List X → A) (μ : List X → ℝ) :
    m.singleRoundPassProb S target μ = ∑ xs ∈ S, μ xs * m.outcomeProb xs (target xs) := by rfl

theorem singleRoundPassProb_nonneg (m : QuantumModel X A ι)
    (S : Finset (List X)) (target : List X → A) {μ : List X → ℝ}
    (hμ : ∀ xs ∈ S, 0 ≤ μ xs) :
    0 ≤ m.singleRoundPassProb S target μ :=
  Finset.sum_nonneg fun xs hxs ↦ mul_nonneg (hμ xs hxs) (m.outcomeProb_nonneg xs (target xs))

theorem singleRoundPassProb_le_one (m : QuantumModel X A ι)
    (S : Finset (List X)) (target : List X → A) {μ : List X → ℝ}
    (hμ_nn : ∀ xs ∈ S, 0 ≤ μ xs) (hμ_sum : ∑ xs ∈ S, μ xs = 1) :
    m.singleRoundPassProb S target μ ≤ 1 := by
  calc
    m.singleRoundPassProb S target μ
        ≤ ∑ xs ∈ S, μ xs * 1 :=
          Finset.sum_le_sum fun xs hxs ↦
            mul_le_mul_of_nonneg_left (m.outcomeProb_le_one xs (target xs)) (hμ_nn xs hxs)
    _ = 1 := by simpa only [mul_one] using hμ_sum

/-- If every sequence in `S` has strictly positive weight under a probability distribution `μ`,
then passing a single repetition of Protocol 1 with probability `1` implies every sequence in `S`
produces its target outcome with probability `1`. -/
theorem outcomeProb_eq_one_of_singleRoundPassProb_eq_one (m : QuantumModel X A ι)
    (S : Finset (List X)) (target : List X → A) {μ : List X → ℝ}
    (hμ_pos : ∀ xs ∈ S, 0 < μ xs) (hμ_sum : ∑ xs ∈ S, μ xs = 1)
    (hpass : m.singleRoundPassProb S target μ = 1) :
    ∀ xs ∈ S, m.outcomeProb xs (target xs) = 1 := by
  intro xs hxs
  by_contra hne
  have hlt : m.outcomeProb xs (target xs) < 1 :=
    lt_of_le_of_ne (m.outcomeProb_le_one xs (target xs)) hne
  have hsum_lt : m.singleRoundPassProb S target μ < ∑ ys ∈ S, μ ys * 1 := by
    apply Finset.sum_lt_sum
    · intro ys hys
      exact mul_le_mul_of_nonneg_left (m.outcomeProb_le_one ys (target ys)) (hμ_pos ys hys).le
    · exact ⟨xs, hxs, mul_lt_mul_of_pos_left hlt (hμ_pos xs hxs)⟩
  simp only [mul_one, hμ_sum] at hsum_lt
  linarith

end QuantumModel

/-- Probability that **Protocol 1** (`protocol`, `main.tex:310-323`) outputs `"accept"` across `N`
independent (not necessarily identical, `main.tex:295-296`) repetitions. -/
noncomputable def protocolAcceptProb {N : ℕ} (models : Fin N → QuantumModel X A ι)
    (S : Finset (List X)) (target : List X → A) (μ : List X → ℝ) : ℝ :=
  ∏ i : Fin N, (models i).singleRoundPassProb S target μ

theorem protocolAcceptProb_eq {N : ℕ} (models : Fin N → QuantumModel X A ι)
    (S : Finset (List X)) (target : List X → A) (μ : List X → ℝ) :
    protocolAcceptProb models S target μ =
      ∏ i : Fin N, (models i).singleRoundPassProb S target μ := by rfl

theorem protocolAcceptProb_const (N : ℕ) (m : QuantumModel X A ι)
    (S : Finset (List X)) (target : List X → A) (μ : List X → ℝ) :
    protocolAcceptProb (fun _ : Fin N ↦ m) S target μ =
      (m.singleRoundPassProb S target μ) ^ N := by
  simp [protocolAcceptProb]

/-- View a `UnitaryTargetModel` as a `QuantumModel` via unitary conjugation channels. -/
noncomputable def UnitaryTargetModel.toQuantumModel (t : UnitaryTargetModel X A ι) :
    QuantumModel X A ι where
  state := t.state
  state_isDensityMatrix := t.state_isDensityMatrix
  channel x := QuantumChannel.ofUnitary (t.gate x) (t.gate_mem_unitaryGroup x)
  povm := t.povm

@[simp]
theorem UnitaryTargetModel.toQuantumModel_state (t : UnitaryTargetModel X A ι) :
    t.toQuantumModel.state = t.state := by rfl

@[simp]
theorem UnitaryTargetModel.toQuantumModel_channel (t : UnitaryTargetModel X A ι) (x : X) :
    t.toQuantumModel.channel x = QuantumChannel.ofUnitary (t.gate x) (t.gate_mem_unitaryGroup x) :=
  by rfl

@[simp]
theorem UnitaryTargetModel.toQuantumModel_povm (t : UnitaryTargetModel X A ι) :
    t.toQuantumModel.povm = t.povm := by rfl

/-- **Definition 2** (`def:correct_model`, `main.tex:337-346`): An implemented quantum model
implements a unitary target model correctly if they agree up to a unitary gauge `U ∈ U(ι)` and
an optional entrywise complex conjugation `conj : Bool` in the computational basis. -/
def ImplementsCorrectly (target : UnitaryTargetModel X A ι)
    (impl : QuantumModel X A ι) : Prop :=
  ∃ (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (conj : Bool),
    impl.state = U * optConj conj target.state * Uᴴ ∧
    (∀ x : X, impl.channel x = QuantumChannel.ofUnitary
      (U * optConj conj (target.gate x) * Uᴴ)
      (unitaryGroup_conj_optConj hU (target.gate_mem_unitaryGroup x) conj)) ∧
    (∀ a : A, impl.povm.effect a = U * optConj conj (target.povm.effect a) * Uᴴ)

theorem implementsCorrectly_iff (target : UnitaryTargetModel X A ι)
    (impl : QuantumModel X A ι) :
    ImplementsCorrectly target impl ↔
      ∃ (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (conj : Bool),
        impl.state = U * optConj conj target.state * Uᴴ ∧
        (∀ x : X, impl.channel x = QuantumChannel.ofUnitary
          (U * optConj conj (target.gate x) * Uᴴ)
          (unitaryGroup_conj_optConj hU (target.gate_mem_unitaryGroup x) conj)) ∧
        (∀ a : A, impl.povm.effect a = U * optConj conj (target.povm.effect a) * Uᴴ) := by
  rfl

end QuantumModels

/-! ### Single-qubit states, gates, measurement, and protocol instances -/

section SingleQubit

/-- Binary measurement outcomes `A = {+, -}` (`main.tex:386, 523`). -/
inductive Outcome : Type
  | plus
  | minus
  deriving DecidableEq, Repr

instance : Fintype Outcome where
  elems := {.plus, .minus}
  complete x := by cases x <;> simp

/-- Gate instruction labels `X = {s, s⁻¹}` for S-gate certification (`main.tex:379`). -/
inductive SGateLabel : Type
  | s
  | sInv
  deriving DecidableEq, Repr

instance : Fintype SGateLabel where
  elems := {.s, .sInv}
  complete x := by cases x <;> simp

/-- Gate instruction labels `X = {s, s⁻¹, h, t}` for universal single-qubit gate set
self-testing (`main.tex:521`). -/
inductive UnivGateLabel : Type
  | s
  | sInv
  | h
  | t
  deriving DecidableEq, Repr

instance : Fintype UnivGateLabel where
  elems := {.s, .sInv, .h, .t}
  complete x := by cases x <;> simp

/-- The `|+⟩ = (|0⟩ + |1⟩) / √2` single-qubit state vector in `EuclideanSpace ℂ Bool`. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The `|-⟩ = (|0⟩ - |1⟩) / √2` single-qubit state vector in `EuclideanSpace ℂ Bool`. -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ (if b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

@[simp]
theorem ketPlus_apply (b : Bool) : ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

@[simp]
theorem ketMinus_apply (b : Bool) :
    ketMinus.ofLp b = (if b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketPlus_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketPlus]

theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have hsq : ‖ketMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketMinus_apply, ↓reduceIte, Bool.false_eq_true, neg_one_mul, one_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketMinus]

theorem inner_ketPlus_ketMinus : inner ℂ ketPlus ketMinus = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp only [ketPlus_apply, ketMinus_apply, ↓reduceIte, Bool.false_eq_true, neg_one_mul, one_mul,
    RCLike.inner_apply]
  ring

/-- The rank-1 projector `|+⟩⟨+|`. -/
noncomputable def projPlus : Matrix Bool Bool ℂ :=
  Cslib.Quantum.pureState ketPlus

/-- The rank-1 projector `|-⟩⟨-|`. -/
noncomputable def projMinus : Matrix Bool Bool ℂ :=
  Cslib.Quantum.pureState ketMinus

theorem projPlus_eq_pureState : projPlus = Cslib.Quantum.pureState ketPlus := by rfl

theorem projMinus_eq_pureState : projMinus = Cslib.Quantum.pureState ketMinus := by rfl

theorem projPlus_apply (a b : Bool) : projPlus a b = (2 : ℂ)⁻¹ := by
  simp only [projPlus, Cslib.Quantum.pureState_apply, ketPlus_apply, Complex.star_def,
    Complex.conj_ofReal]
  exact inv_sqrt_two_mul_self

theorem projMinus_apply (a b : Bool) :
    projMinus a b = (if a = b then (1 : ℂ) else -1) * (2 : ℂ)⁻¹ := by
  cases a <;> cases b <;>
    simp only [projMinus, Cslib.Quantum.pureState_apply, ketMinus_apply, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, one_mul, star_neg, Complex.star_def,
      Complex.conj_ofReal, neg_mul, mul_neg, neg_neg, inv_sqrt_two_mul_self]

theorem projPlus_add_projMinus : projPlus + projMinus = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.add_apply, projPlus_apply, projMinus_apply, Matrix.one_apply] <;>
    norm_num

theorem isDensityMatrix_projPlus : Cslib.Quantum.IsDensityMatrix projPlus :=
  Cslib.Quantum.isDensityMatrix_pureState norm_ketPlus

theorem isDensityMatrix_projMinus : Cslib.Quantum.IsDensityMatrix projMinus :=
  Cslib.Quantum.isDensityMatrix_pureState norm_ketMinus

/-- The `{|+⟩⟨+|, |-⟩⟨-|}` projective measurement in the `X`-basis (`main.tex:368, 377`). -/
noncomputable def pmPOVM : Cslib.Quantum.POVM Outcome Bool where
  effect a := match a with
    | .plus => projPlus
    | .minus => projMinus
  posSemidef a := by
    cases a
    · exact Cslib.Quantum.posSemidef_pureState ketPlus
    · exact Cslib.Quantum.posSemidef_pureState ketMinus
  sum_effect := by
    change ∑ a ∈ ({.plus, .minus} : Finset Outcome), _ = 1
    rw [Finset.sum_pair (by decide)]
    exact projPlus_add_projMinus

@[simp]
theorem pmPOVM_effect_plus : pmPOVM.effect .plus = projPlus := by rfl

@[simp]
theorem pmPOVM_effect_minus : pmPOVM.effect .minus = projMinus := by rfl

/-- The phase gate `S = |0⟩⟨0| + i|1⟩⟨1|` (`main.tex:368`). -/
noncomputable def sGate : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.I else 1

@[simp]
theorem sGate_apply (a b : Bool) :
    sGate a b = if a = b then (if a then Complex.I else 1) else 0 := by
  simp [sGate, Matrix.diagonal_apply]

theorem sGate_mem_unitaryGroup : sGate ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The `T = |0⟩⟨0| + e^{i π / 4} |1⟩⟨1|` gate (`main.tex:511`). -/
noncomputable def tGate : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.exp (Complex.I * (Real.pi / 4)) else 1

@[simp]
theorem tGate_apply (a b : Bool) :
    tGate a b =
      if a = b then (if a then Complex.exp (Complex.I * (Real.pi / 4)) else 1) else 0 := by
  simp [tGate, Matrix.diagonal_apply]

theorem tGate_mem_unitaryGroup : tGate ∈ Matrix.unitaryGroup Bool ℂ := by
  have hexp :
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal,
      map_ofNat, ← Complex.exp_add]
    have hzero :
        Complex.I * ((Real.pi : ℂ) / 4) + -Complex.I * ((Real.pi : ℂ) / 4) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hexp

theorem tGate_mul_tGate : tGate * tGate = sGate := by
  have hsq : Complex.exp (Complex.I * (Real.pi / 4)) * Complex.exp (Complex.I * (Real.pi / 4)) =
      Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
        (Real.pi : ℂ) / 2 * Complex.I := by ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, hsq]

theorem sGate_mul_sGate : sGate * sGate = Cslib.Quantum.pauliZ := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- The Hadamard matrix `H`, directly referencing upstream `Cslib.Quantum.Gate.hadamardMatrix`. -/
public noncomputable abbrev hGate : Matrix Bool Bool ℂ := Cslib.Quantum.Gate.hadamardMatrix

/-- The Pauli `X` matrix, directly referencing upstream `Cslib.Quantum.pauliX`. -/
public noncomputable abbrev xGate : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX

/-- The Pauli `Z` matrix, directly referencing upstream `Cslib.Quantum.pauliZ`. -/
public noncomputable abbrev zGate : Matrix Bool Bool ℂ := Cslib.Quantum.pauliZ

/-- The five gate sequences `X_S = {ε, ss, ss⁻¹, s⁻¹s, s⁻¹s⁻¹}` of Eq. (5) (`main.tex:383`). -/
@[expose]
def sGateSequences : Finset (List SGateLabel) :=
  {[], [.s, .s], [.s, .sInv], [.sInv, .s], [.sInv, .sInv]}

/-- Deterministic target outcomes `a_x` for `X_S` (Eq. (6), `main.tex:388-393`). -/
@[expose]
def sGateOutcome : List SGateLabel → Outcome
  | [.s, .s] => .minus
  | [.sInv, .sInv] => .minus
  | _ => .plus

/-- Uniform sampling distribution `μ(x) = 1 / 5` over `sGateSequences`. -/
noncomputable def sGateUniformDist : List SGateLabel → ℝ := fun _ ↦ (1 : ℝ) / 5

theorem sum_sGateUniformDist : ∑ xs ∈ sGateSequences, sGateUniformDist xs = 1 := by
  simp only [sGateSequences, sGateUniformDist]
  norm_num

/-- Single-round passing probability of Protocol 1 for S-gate certification under uniform sampling
(Eq. (17), `main.tex:683-685`). -/
noncomputable def sGateSingleRoundPassProb (m : QuantumModel SGateLabel Outcome Bool) : ℝ :=
  m.singleRoundPassProb sGateSequences sGateOutcome sGateUniformDist

theorem sGateSingleRoundPassProb_eq_singleRound (m : QuantumModel SGateLabel Outcome Bool) :
    sGateSingleRoundPassProb m =
      m.singleRoundPassProb sGateSequences sGateOutcome sGateUniformDist := by rfl

theorem sGateSingleRoundPassProb_eq (m : QuantumModel SGateLabel Outcome Bool) :
    sGateSingleRoundPassProb m =
      (1 / 5 : ℝ) * (m.outcomeProb [] .plus +
        m.outcomeProb [.s, .sInv] .plus +
        m.outcomeProb [.sInv, .s] .plus +
        m.outcomeProb [.s, .s] .minus +
        m.outcomeProb [.sInv, .sInv] .minus) := by
  simp only [sGateSingleRoundPassProb, QuantumModel.singleRoundPassProb, sGateSequences,
    sGateUniformDist]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [sGateOutcome]
  ring

theorem sGateSingleRoundPassProb_nonneg (m : QuantumModel SGateLabel Outcome Bool) :
    0 ≤ sGateSingleRoundPassProb m :=
  m.singleRoundPassProb_nonneg sGateSequences sGateOutcome
    (fun _ _ ↦ by norm_num [sGateUniformDist])

theorem sGateSingleRoundPassProb_le_one (m : QuantumModel SGateLabel Outcome Bool) :
    sGateSingleRoundPassProb m ≤ 1 :=
  m.singleRoundPassProb_le_one sGateSequences sGateOutcome
    (fun _ _ ↦ by norm_num [sGateUniformDist]) sum_sGateUniformDist

/-- Target quantum model `(|+⟩⟨+|, (S, S†), (|+⟩⟨+|, |-⟩⟨-|))` of Eq. (4) (`main.tex:377`). -/
noncomputable def sGateTargetModel : UnitaryTargetModel SGateLabel Outcome Bool where
  state := projPlus
  state_isDensityMatrix := isDensityMatrix_projPlus
  gate x := match x with
    | .s => sGate
    | .sInv => sGateᴴ
  gate_mem_unitaryGroup x := by
    cases x
    · exact sGate_mem_unitaryGroup
    · exact unitaryGroup_conjTranspose sGate_mem_unitaryGroup
  povm := pmPOVM

@[simp]
theorem sGateTargetModel_state : sGateTargetModel.state = projPlus := by rfl

@[simp]
theorem sGateTargetModel_gate_s : sGateTargetModel.gate .s = sGate := by rfl

@[simp]
theorem sGateTargetModel_gate_sInv : sGateTargetModel.gate .sInv = sGateᴴ := by rfl

@[simp]
theorem sGateTargetModel_povm : sGateTargetModel.povm = pmPOVM := by rfl

/-- The twelve gate sequences `X_uni` of Eq. (10) (`main.tex:517-519`) for universal single-qubit
gate set self-testing. -/
@[expose]
def univGateSequences : Finset (List UnivGateLabel) :=
  {[], [.s, .sInv], [.sInv, .s], [.s, .s], [.sInv, .sInv],
    [.s, .h, .s], [.sInv, .h, .s], [.h, .h], [.h, .s, .h],
    [.h, .t, .h], [.s, .s, .h, .t, .h], [.t, .t, .s]}

/-- Deterministic target outcomes `a_x` for `X_uni` (Eq. (11), `main.tex:525-530`). -/
@[expose]
def univGateOutcome : List UnivGateLabel → Outcome
  | [.s, .s] => .minus
  | [.sInv, .sInv] => .minus
  | [.sInv, .h, .s] => .minus
  | [.s, .s, .h, .t, .h] => .minus
  | [.t, .t, .s] => .minus
  | _ => .plus

theorem mem_univGateSequences_iff (xs : List UnivGateLabel) :
    xs ∈ univGateSequences ↔
      xs = [] ∨ xs = [.s, .sInv] ∨ xs = [.sInv, .s] ∨ xs = [.s, .s] ∨
        xs = [.sInv, .sInv] ∨ xs = [.s, .h, .s] ∨ xs = [.sInv, .h, .s] ∨
        xs = [.h, .h] ∨ xs = [.h, .s, .h] ∨ xs = [.h, .t, .h] ∨
        xs = [.s, .s, .h, .t, .h] ∨ xs = [.t, .t, .s] := by
  simp [univGateSequences]

theorem univGateOutcome_nil : univGateOutcome [] = .plus := by rfl

theorem univGateOutcome_s_sInv : univGateOutcome [.s, .sInv] = .plus := by rfl

theorem univGateOutcome_sInv_s : univGateOutcome [.sInv, .s] = .plus := by rfl

theorem univGateOutcome_s_s : univGateOutcome [.s, .s] = .minus := by rfl

theorem univGateOutcome_sInv_sInv : univGateOutcome [.sInv, .sInv] = .minus := by rfl

theorem univGateOutcome_s_h_s : univGateOutcome [.s, .h, .s] = .plus := by rfl

theorem univGateOutcome_sInv_h_s : univGateOutcome [.sInv, .h, .s] = .minus := by rfl

theorem univGateOutcome_h_h : univGateOutcome [.h, .h] = .plus := by rfl

theorem univGateOutcome_h_s_h : univGateOutcome [.h, .s, .h] = .plus := by rfl

theorem univGateOutcome_h_t_h : univGateOutcome [.h, .t, .h] = .plus := by rfl

theorem univGateOutcome_s_s_h_t_h : univGateOutcome [.s, .s, .h, .t, .h] = .minus := by rfl

theorem univGateOutcome_t_t_s : univGateOutcome [.t, .t, .s] = .minus := by rfl

/-- Target universal single-qubit quantum model
`(|+⟩⟨+|, (S, S†, H, T), (|+⟩⟨+|, |-⟩⟨-|))` (`main.tex:372, 514`). -/
noncomputable def univTargetModel : UnitaryTargetModel UnivGateLabel Outcome Bool where
  state := projPlus
  state_isDensityMatrix := isDensityMatrix_projPlus
  gate x := match x with
    | .s => sGate
    | .sInv => sGateᴴ
    | .h => hGate
    | .t => tGate
  gate_mem_unitaryGroup x := by
    cases x
    · exact sGate_mem_unitaryGroup
    · exact unitaryGroup_conjTranspose sGate_mem_unitaryGroup
    · exact Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    · exact tGate_mem_unitaryGroup
  povm := pmPOVM

@[simp]
theorem univTargetModel_state : univTargetModel.state = projPlus := by rfl

@[simp]
theorem univTargetModel_gate_s : univTargetModel.gate .s = sGate := by rfl

@[simp]
theorem univTargetModel_gate_sInv : univTargetModel.gate .sInv = sGateᴴ := by rfl

@[simp]
theorem univTargetModel_gate_h : univTargetModel.gate .h = hGate := by rfl

@[simp]
theorem univTargetModel_gate_t : univTargetModel.gate .t = tGate := by rfl

@[simp]
theorem univTargetModel_povm : univTargetModel.povm = pmPOVM := by rfl

end SingleQubit

end Papers.arxiv_2401_17006
