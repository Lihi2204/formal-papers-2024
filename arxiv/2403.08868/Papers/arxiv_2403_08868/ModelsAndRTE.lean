module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom O'Leary, Lewis W. Anderson, Dieter
   Jaksch, Martin Kiffner, "Partitioned Quantum Subspace Expansion", arXiv:2403.08868,
   https://arxiv.org/abs/2403.08868, DOI: https://doi.org/10.22331/q-2025-05-05-1726. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Toeplitz
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2403_08868.Reconstruction

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Time Evolution Krylov Basis, Benchmark Quantum Hamiltonians, Error Metrics, and IQAE

Formalization of:
* Appendix B (`\label{app:rte}`, Eqs. (19)–(20)): Real-Time Evolution (RTE) Krylov subspace,
  unitarity, Toeplitz QSE matrices (reusing `Matrix.toeplitz` from `CslibFrontier`), spectral
  timestep bound `dt = π / ‖H‖`, and RTE-PQSE reconstruction.
* Section 3 (`\label{sec:num}`, Eqs. (13)–(16)): the disordered periodic Heisenberg spin ring
  (reusing `Cslib.Quantum.pauliXPow`/`pauliZPow`/`pauliString` from `CslibFrontier`) with its
  exact `J = 0` single-layer bit-flip ground state; the fermionic electronic structure Hamiltonian
  with canonical anticommutation relations (CAR) and a concrete `m`-qubit Jordan–Wigner
  realization; and the relative error metrics `ε_rel`, `ε̄_rel`, and `ξ`.
* Section 4 (`\label{sec:disc}`, Eqs. (17)–(18)): the IQAE multinomial unitary expansion of
  `H^k |φ_0⟩` and Krylov subspace containment.

## Main definitions

* `Papers.arxiv_2403_08868.rteOperator`: real-time evolution unitary `exp(-i dt H)`.
* `Papers.arxiv_2403_08868.rteQSEOverlapMatrix` and `rteQSEHamMatrix`: RTE QSE matrices.
* `Papers.arxiv_2403_08868.sitePauliX`, `sitePauliY`, `sitePauliZ`, and `heisenbergRingHam`:
  `n`-qubit Pauli operators and disordered periodic Heisenberg spin-ring Hamiltonian (Eq. (13)).
* `Papers.arxiv_2403_08868.IsFermionicCAR`, `electronicStructureHam`, `jwAnnihilate`, and
  `jwCreate`: fermionic CAR algebra, electronic structure Hamiltonian (Eq. (14)), and `m`-qubit
  Jordan–Wigner realization.
* `Papers.arxiv_2403_08868.relEnergyError`, `avgRelEnergyError`, and `minAvgRelEnergyError`:
  error metrics (Eqs. (15)–(16)).
* `Papers.arxiv_2403_08868.iqaeBasisSet`: IQAE unitary-product spanning set `ℬ_k` (Sec. 4).

## Main results

* `rteOperator_mem_unitaryGroup`, `rteOperator_pow`, `rteQSEOverlapMatrix_isToeplitz`,
  `rteQSEHamMatrix_isToeplitz`, and `rteOptimalTimestep_spectral_bound`: unitarity, Toeplitz
  structure, and no-aliasing timestep bound for RTE Krylov QSE (Appendix B).
* `heisenbergRingHam_isHermitian` and `heisenbergRingHam_zero_ground_state`: Hermiticity of
  `H_ring` and exact `J = 0` ground state prepared by a single layer of bit-flip gates (Sec. 3).
* `electronicStructureHam_isSymmetric` and `jw_isFermionicCAR`: Hermiticity of the electronic
  structure Hamiltonian and unconditional `m`-qubit Jordan–Wigner CAR realization (Sec. 3).
* `iqaePow_eq_sum` and `krylovSubspace_le_iqaeSpan`: exact multinomial unitary expansion of
  `H^k |φ_0⟩` and subspace inclusion `𝒦_R(H, |φ_0⟩) ⊆ span(ℬ_{R-1})` (Sec. 4).
-/

public section

namespace Papers.arxiv_2403_08868

open scoped ComplexOrder InnerProductSpace Matrix
open PaperLib Cslib.Quantum Cslib.BitString

section RealTimeEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_one :
    (1 : Matrix ι ι ℂ).toEuclideanLin = 1 := by
  ext x i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_mul (A B : Matrix ι ι ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin * B.toEuclideanLin := by
  ext x i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_apply_eq_comp, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_pow (A : Matrix ι ι ℂ) (k : ℕ) :
    (A ^ k).toEuclideanLin = A.toEuclideanLin ^ k := by
  induction k with
  | zero => exact toEuclideanLin_one
  | succ k ih => rw [pow_succ, pow_succ, toEuclideanLin_mul, ih]

private lemma inner_toEuclideanLin_left (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℂ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℂ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have h1 := LinearMap.adjoint_inner_right A.toEuclideanLin x y
  rw [← hadj] at h1
  exact h1.symm

/-- Real-time evolution operator `U(dt) = exp(-i dt H)` (Appendix B). -/
noncomputable def rteOperator (H : Matrix ι ι ℂ) (dt : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H)

/-- Zero-time evolution is the identity matrix `U(0) = I`. -/
@[simp]
theorem rteOperator_zero (H : Matrix ι ι ℂ) :
    rteOperator H 0 = 1 := by
  simp [rteOperator, NormedSpace.exp_zero]

/-- Group law `U(t₁ + t₂) = U(t₁) U(t₂)` for real-time evolution generated by `H`. -/
theorem rteOperator_add (H : Matrix ι ι ℂ) (t₁ t₂ : ℝ) :
    rteOperator H (t₁ + t₂) = rteOperator H t₁ * rteOperator H t₂ := by
  have hcomm : Commute ((-Complex.I * (t₁ : ℂ)) • H) ((-Complex.I * (t₂ : ℂ)) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  have hsum : (-Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) • H =
      (-Complex.I * (t₁ : ℂ)) • H + (-Complex.I * (t₂ : ℂ)) • H := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [rteOperator, hsum, Matrix.exp_add_of_commute _ _ hcomm, rteOperator, rteOperator]

/-- Power identity `U(dt)^j = U(j dt) = exp(-i j dt H)` (Appendix B, Eq. (19), `main.tex:705`). -/
theorem rteOperator_pow (H : Matrix ι ι ℂ) (dt : ℝ) (j : ℕ) :
    rteOperator H dt ^ j = rteOperator H ((j : ℝ) * dt) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, ← rteOperator_add]
    congr 1
    push_cast
    ring

/-- Conjugate transpose of real-time evolution: for Hermitian `H`, `U(dt)† = U(-dt)`. -/
theorem rteOperator_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (dt : ℝ) :
    (rteOperator H dt)ᴴ = rteOperator H (-dt) := by
  rw [rteOperator, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, rteOperator]
  congr 2
  simp

/-- Real-time evolution generated by a Hermitian Hamiltonian is unitary: `U(dt)† U(dt) = I` and
`U(dt) U(dt)† = I`. -/
theorem rteOperator_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (dt : ℝ) :
    rteOperator H dt ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  calc rteOperator H dt * (rteOperator H dt)ᴴ
      = rteOperator H dt * rteOperator H (-dt) := by rw [rteOperator_conjTranspose hH]
    _ = rteOperator H (dt + -dt) := (rteOperator_add H dt (-dt)).symm
    _ = 1 := by simp

/-- Real-time evolution commutes with its generating Hamiltonian: `U(dt) H = H U(dt)`. -/
theorem rteOperator_commute_ham (H : Matrix ι ι ℂ) (dt : ℝ) :
    Commute (rteOperator H dt) H := by
  have hcomm : Commute ((-Complex.I * (dt : ℂ)) • H) H := (Commute.refl H).smul_left _
  exact hcomm.exp_left

/-- RTE Krylov subspace `𝒦̃_R(H, |φ_0⟩) = span{exp(-i j dt H) |φ_0⟩}_{j=0}^{R-1}`
(Appendix B, Eq. (19)). -/
noncomputable def rteKrylovSubspace (H : Matrix ι ι ℂ) (dt : ℝ) (φ₀ : EuclideanSpace ℂ ι)
    (R : ℕ) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  krylovSubspace (rteOperator H dt).toEuclideanLin φ₀ R

/-- RTE QSE overlap matrix `S_{ij} = ⟨ψ_i | ψ_j⟩` with `|ψ_j⟩ = exp(-i j dt H)|φ_0⟩`
(Appendix B, Eq. (20b)). -/
noncomputable def rteQSEOverlapMatrix (H : Matrix ι ι ℂ) (dt : ℝ) (φ₀ : EuclideanSpace ℂ ι)
    (R : ℕ) : Matrix (Fin R) (Fin R) ℂ :=
  krylovQSEOverlapMatrix (rteOperator H dt).toEuclideanLin φ₀ R

/-- RTE QSE Hamiltonian matrix `H_{ij} = ⟨ψ_i | H | ψ_j⟩` with `|ψ_j⟩ = exp(-i j dt H)|φ_0⟩`
(Appendix B, Eq. (20a)). -/
noncomputable def rteQSEHamMatrix (H : Matrix ι ι ℂ) (dt : ℝ) (φ₀ : EuclideanSpace ℂ ι)
    (R : ℕ) : Matrix (Fin R) (Fin R) ℂ :=
  krylovQSEHamMatrix H.toEuclideanLin (rteOperator H dt).toEuclideanLin φ₀ R

/-- Entry formula showing `rteQSEOverlapMatrix` depends solely on `j - i`:
`S_{ij} = ⟨φ_0 | exp(-i (j - i) dt H) | φ_0⟩`. -/
theorem rteQSEOverlapMatrix_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (dt : ℝ)
    (φ₀ : EuclideanSpace ℂ ι) (R : ℕ) (i j : Fin R) :
    rteQSEOverlapMatrix H dt φ₀ R i j =
      ⟪φ₀, (rteOperator H (((j : ℤ) - (i : ℤ) : ℤ) * dt)).toEuclideanLin φ₀⟫_ℂ := by
  simp only [rteQSEOverlapMatrix, krylovQSEOverlapMatrix_apply,
    ← toEuclideanLin_pow, rteOperator_pow]
  rw [inner_toEuclideanLin_left, rteOperator_conjTranspose hH, ← mul_apply_eq_comp,
    ← toEuclideanLin_mul, ← rteOperator_add]
  have harg : -((i : ℝ) * dt) + (j : ℝ) * dt = (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) * dt := by
    push_cast
    ring
  rw [harg]

/-- Entry formula showing `rteQSEHamMatrix` depends solely on `j - i`:
`H_{ij} = ⟨φ_0 | H exp(-i (j - i) dt H) | φ_0⟩`. -/
theorem rteQSEHamMatrix_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (dt : ℝ)
    (φ₀ : EuclideanSpace ℂ ι) (R : ℕ) (i j : Fin R) :
    rteQSEHamMatrix H dt φ₀ R i j =
      ⟪φ₀, (H * rteOperator H (((j : ℤ) - (i : ℤ) : ℤ) * dt)).toEuclideanLin φ₀⟫_ℂ := by
  simp only [rteQSEHamMatrix, krylovQSEHamMatrix_apply,
    ← toEuclideanLin_pow, rteOperator_pow]
  rw [inner_toEuclideanLin_left, rteOperator_conjTranspose hH, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← toEuclideanLin_mul, ← toEuclideanLin_mul]
  have hcomm : rteOperator H (-((i : ℝ) * dt)) * H = H * rteOperator H (-((i : ℝ) * dt)) :=
    (rteOperator_commute_ham H (-((i : ℝ) * dt))).eq
  rw [hcomm, Matrix.mul_assoc, ← rteOperator_add]
  have harg : -((i : ℝ) * dt) + (j : ℝ) * dt = (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) * dt := by
    push_cast
    ring
  rw [harg]

/-- Toeplitz structure of `rteQSEOverlapMatrix` via `Matrix.toeplitz` from `CslibFrontier`
(Appendix B, Eq. (20b)). -/
theorem rteQSEOverlapMatrix_isToeplitz {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (dt : ℝ)
    (φ₀ : EuclideanSpace ℂ ι) {R : ℕ} (hR : R ≠ 0) :
    ∃ a : Fin (R + R - 1) → ℂ, Matrix.toeplitz a = rteQSEOverlapMatrix H dt φ₀ R := by
  rw [Matrix.exists_toeplitz_eq_iff hR hR]
  intro i i' j j' hij
  rw [rteQSEOverlapMatrix_apply hH, rteQSEOverlapMatrix_apply hH]
  have hdiff : (j : ℤ) - (i : ℤ) = (j' : ℤ) - (i' : ℤ) := by omega
  rw [hdiff]

/-- Toeplitz structure of `rteQSEHamMatrix` via `Matrix.toeplitz` from `CslibFrontier`
(Appendix B, Eq. (20a)). -/
theorem rteQSEHamMatrix_isToeplitz {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (dt : ℝ)
    (φ₀ : EuclideanSpace ℂ ι) {R : ℕ} (hR : R ≠ 0) :
    ∃ a : Fin (R + R - 1) → ℂ, Matrix.toeplitz a = rteQSEHamMatrix H dt φ₀ R := by
  rw [Matrix.exists_toeplitz_eq_iff hR hR]
  intro i i' j j' hij
  rw [rteQSEHamMatrix_apply hH, rteQSEHamMatrix_apply hH]
  have hdiff : (j : ℤ) - (i : ℤ) = (j' : ℤ) - (i' : ℤ) := by omega
  rw [hdiff]

/-- Constant diagonal entries of the RTE QSE matrices: `S_{ii} = ‖φ_0‖²` and
`H_{ii} = ⟨φ_0 | H | φ_0⟩` (Appendix B, Eq. (20)). -/
theorem rteQSE_diag_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (dt : ℝ)
    (φ₀ : EuclideanSpace ℂ ι) (R : ℕ) (i : Fin R) :
    rteQSEOverlapMatrix H dt φ₀ R i i = (‖φ₀‖ ^ 2 : ℝ) ∧
      rteQSEHamMatrix H dt φ₀ R i i = ⟪φ₀, H.toEuclideanLin φ₀⟫_ℂ := by
  constructor
  · rw [rteQSEOverlapMatrix_apply hH]
    simp [inner_self_eq_norm_sq_to_K]
  · rw [rteQSEHamMatrix_apply hH]
    simp

/-- Optimal RTE timestep spectral bound (Appendix B, `main.tex:710`):
with `dt = π / ‖H‖_op` (where `‖H‖_op = ‖H.toEuclideanLin.toContinuousLinearMap‖` is the spectral
norm of nonzero Hermitian `H`), every eigenvalue `λ_i` of `H` satisfies `|dt * λ_i| ≤ π`. -/
theorem rteOptimalTimestep_spectral_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hHne : H ≠ 0) (i : ι) :
    let opNorm := ‖H.toEuclideanLin.toContinuousLinearMap‖
    let dt := Real.pi / opNorm
    |dt * hH.eigenvalues i| ≤ Real.pi := by
  intro opNorm dt
  have hlin_ne : H.toEuclideanLin.toContinuousLinearMap ≠ 0 := by
    intro h0
    apply hHne
    apply Matrix.toEuclideanLin.injective
    exact LinearMap.ext fun x ↦ by simpa using DFunLike.congr_fun h0 x
  have hop_pos : 0 < opNorm := norm_pos_iff.mpr hlin_ne
  let v : EuclideanSpace ℂ ι := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have heig : H.toEuclideanLin v = (hH.eigenvalues i : ℂ) • v := by
    ext j
    have hm := congr_fun (hH.mulVec_eigenvectorBasis i) j
    simpa [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Pi.smul_apply] using hm
  have hbound : |hH.eigenvalues i| ≤ opNorm := by
    have h1 := H.toEuclideanLin.toContinuousLinearMap.le_opNorm v
    have h2 : ‖H.toEuclideanLin.toContinuousLinearMap v‖ = |hH.eigenvalues i| := by
      change ‖H.toEuclideanLin v‖ = |hH.eigenvalues i|
      rw [heig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one]
    rw [h2, hv_norm, mul_one] at h1
    exact h1
  have hdt_nonneg : 0 ≤ dt := div_nonneg Real.pi_pos.le hop_pos.le
  rw [abs_mul, abs_of_nonneg hdt_nonneg]
  calc dt * |hH.eigenvalues i|
      ≤ dt * opNorm := mul_le_mul_of_nonneg_left hbound hdt_nonneg
    _ = Real.pi := div_mul_cancel₀ Real.pi hop_pos.ne'

/-- PQSE observable reconstruction specialized to an RTE Krylov basis (Appendix B & C.3). -/
theorem rte_pqse_observable_reconstruction (H : Matrix ι ι ℂ) (dt : ℝ)
    (O : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (φ₀ : EuclideanSpace ℂ ι)
    (steps : List PQSEStep) :
    let U := (rteOperator H dt).toEuclideanLin
    ⟪pqseState U φ₀ steps, O (pqseState U φ₀ steps)⟫_ℂ =
      ∑ m ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
        ∑ m' ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
          star (accumulatedCoeffs steps m) * accumulatedCoeffs steps m' *
            ⟪(rteOperator H ((m : ℝ) * dt)).toEuclideanLin φ₀,
              O ((rteOperator H ((m' : ℝ) * dt)).toEuclideanLin φ₀)⟫_ℂ := by
  intro U
  rw [pqse_observable_reconstruction U O φ₀ steps]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  simp only [U, ← toEuclideanLin_pow, rteOperator_pow]

end RealTimeEvolution

section HeisenbergSpinRing

private lemma ite_of_true {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

private lemma ite_of_false {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : ¬ p) :
    (if p then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

private lemma bool_zero : (0 : Bool) = false := rfl
private lemma bool_add_false (a : Bool) : a + false = a := by cases a <;> rfl
private lemma bool_false_add (a : Bool) : false + a = a := by cases a <;> rfl
private lemma bool_add_true (a : Bool) : a + true = !a := by cases a <;> rfl
private lemma bool_true_add (a : Bool) : true + a = !a := by cases a <;> rfl
private lemma bool_true_mul (a : Bool) : true * a = a := by cases a <;> rfl
private lemma bool_false_mul (a : Bool) : false * a = 0 := by cases a <;> rfl
private lemma signVal_bool_add (a b : Bool) : signVal (a + b) = signVal a * signVal b :=
  signVal_xor a b

/-- Single-site bit mask `e_i : Fin n → Bool` equal to `true` only at qubit `i`. -/
def siteBit (n : ℕ) (i : Fin n) : Fin n → Bool :=
  fun k ↦ decide (k = i)

/-- Coordinate evaluation of `siteBit`. -/
theorem siteBit_apply (n : ℕ) (i k : Fin n) : siteBit n i k = decide (k = i) := by
  rfl

private lemma siteBit_dotProduct (n : ℕ) (i : Fin n) (z : Fin n → Bool) :
    siteBit n i ⬝ᵥ z = z i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp [siteBit, bool_true_mul]
  · intro k _ hki
    simp [siteBit, hki, bool_false_mul]
  · intro h
    exact (h (Finset.mem_univ i)).elim

private lemma siteBit_dotProduct_siteBit (n : ℕ) (i j : Fin n) :
    siteBit n i ⬝ᵥ siteBit n j = decide (i = j) := by
  rw [siteBit_dotProduct, siteBit, eq_comm]

/-- Single-qubit Pauli `σ^x_i` on `n` qubits, built directly from `Cslib.Quantum.pauliXPow`. -/
def sitePauliX (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (siteBit n i)

/-- Matrix entry formula for `sitePauliX`. -/
theorem sitePauliX_apply (n : ℕ) (i : Fin n) (y z : Fin n → Bool) :
    sitePauliX n i y z = if z = y + siteBit n i then 1 else 0 :=
  pauliXPow_apply (siteBit n i) y z

/-- Single-qubit Pauli `σ^z_i` on `n` qubits, built directly from `Cslib.Quantum.pauliZPow`. -/
noncomputable def sitePauliZ (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (siteBit n i)

/-- Matrix entry formula for `sitePauliZ`. -/
theorem sitePauliZ_apply (n : ℕ) (i : Fin n) (y z : Fin n → Bool) :
    sitePauliZ n i y z = if y = z then (signVal (z i) : ℂ) else 0 := by
  rw [sitePauliZ, pauliZPow_apply, siteBit_dotProduct]

/-- Single-qubit Pauli `σ^y_i = i · pauliString e_i e_i` on `n` qubits, built directly from
`Cslib.Quantum.pauliString`. -/
noncomputable def sitePauliY (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Complex.I • pauliString (siteBit n i) (siteBit n i)

/-- Matrix entry formula for `sitePauliY`. -/
theorem sitePauliY_apply (n : ℕ) (i : Fin n) (y z : Fin n → Bool) :
    sitePauliY n i y z =
      if z = y + siteBit n i then Complex.I * (signVal (z i) : ℂ) else 0 := by
  rw [sitePauliY, Matrix.smul_apply, smul_eq_mul, pauliString_apply, siteBit_dotProduct]
  split_ifs <;> simp

/-- `σ^x_i` is Hermitian. -/
theorem sitePauliX_isHermitian (n : ℕ) (i : Fin n) : (sitePauliX n i).IsHermitian :=
  pauliXPow_isHermitian (siteBit n i)

/-- `σ^z_i` is Hermitian. -/
theorem sitePauliZ_isHermitian (n : ℕ) (i : Fin n) : (sitePauliZ n i).IsHermitian :=
  pauliZPow_isHermitian (siteBit n i)

/-- `σ^y_i` is Hermitian. -/
theorem sitePauliY_isHermitian (n : ℕ) (i : Fin n) : (sitePauliY n i).IsHermitian := by
  ext y z
  rw [Matrix.conjTranspose_apply, sitePauliY, Matrix.smul_apply, Matrix.smul_apply,
    pauliString_apply, pauliString_apply, star_smul, Complex.star_def, Complex.conj_I, smul_eq_mul,
    smul_eq_mul]
  by_cases hyz : z = y + siteBit n i
  · have hzy : y = z + siteBit n i := by
      rw [hyz, Cslib.BitString.add_cancel_right]
    rw [ite_of_true hzy, ite_of_true hyz, siteBit_dotProduct, siteBit_dotProduct]
    have hflip : y i = !(z i) := by
      have h1 := congr_fun hyz i
      simp only [Pi.add_apply, siteBit, decide_true, bool_add_true] at h1
      rw [h1, Bool.not_not]
    rw [hflip, signVal_not, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
    ring
  · have hzy : y ≠ z + siteBit n i := by
      intro h
      apply hyz
      rw [h, Cslib.BitString.add_cancel_right]
    simp only [hyz, hzy, ↓reduceIte, map_zero, mul_zero]

/-- `σ^x_i` and `σ^x_j` commute for all qubit indices `i, j`. -/
theorem sitePauliX_commute (n : ℕ) (i j : Fin n) :
    Commute (sitePauliX n i) (sitePauliX n j) := by
  rw [Commute, SemiconjBy, sitePauliX, sitePauliX, pauliXPow_mul, pauliXPow_mul, add_comm]

/-- `σ^z_i` and `σ^z_j` commute for all qubit indices `i, j`. -/
theorem sitePauliZ_commute (n : ℕ) (i j : Fin n) :
    Commute (sitePauliZ n i) (sitePauliZ n j) := by
  rw [Commute, SemiconjBy, sitePauliZ, sitePauliZ, pauliZPow_mul, pauliZPow_mul, add_comm]

/-- `σ^y_i` and `σ^y_j` commute for all qubit indices `i, j`. -/
theorem sitePauliY_commute (n : ℕ) (i j : Fin n) :
    Commute (sitePauliY n i) (sitePauliY n j) := by
  by_cases hij : i = j
  · subst hij
    exact Commute.refl _
  · rw [Commute, SemiconjBy, sitePauliY, sitePauliY, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul]
    congr 2
    ext y z
    simp only [Matrix.mul_apply, pauliString_apply]
    have h1 : ∀ a b : Fin n → Bool,
        ∑ w : Fin n → Bool,
          (if w = y + a then (signVal (a ⬝ᵥ w) : ℂ) else 0) *
          (if z = w + b then (signVal (b ⬝ᵥ z) : ℂ) else 0) =
        if z = y + a + b then (signVal (a ⬝ᵥ (y + a)) : ℂ) * (signVal (b ⬝ᵥ z) : ℂ) else 0 := by
      intro a b
      rw [Finset.sum_eq_single (y + a)]
      · simp only [↓reduceIte]
        split_ifs <;> simp
      · intro w _ hne
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [h1, h1]
    have hadd : y + siteBit n i + siteBit n j = y + siteBit n j + siteBit n i := by
      rw [add_assoc, add_comm (siteBit n i), ← add_assoc]
    rw [hadd]
    split_ifs with hz
    · rw [siteBit_dotProduct, siteBit_dotProduct, siteBit_dotProduct, siteBit_dotProduct]
      have hzi : z i = (y + siteBit n i) i := by
        have h2 := congr_fun hz i
        simp only [Pi.add_apply, siteBit, decide_true, hij, decide_false, bool_add_false] at h2 ⊢
        exact h2
      have hzj : z j = (y + siteBit n j) j := by
        have h2 := congr_fun hz j
        have hji : j ≠ i := Ne.symm hij
        simp only [Pi.add_apply, siteBit, decide_true, hji, decide_false, bool_add_false] at h2 ⊢
        exact h2
      rw [hzi, hzj, mul_comm]
    · rfl

/-- Periodic ring neighbor `(i + 1) mod n` on `Fin n` (`[NeZero n]`). -/
def ringNext {n : ℕ} [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Value formula for `ringNext`. -/
theorem ringNext_val {n : ℕ} [NeZero n] (i : Fin n) : (ringNext i).1 = (i.1 + 1) % n := by
  rfl

/-- Disordered `n`-qubit periodic Heisenberg spin-ring Hamiltonian
`H_ring = ∑_{i=1}^n (J (σ^x_i σ^x_{i+1} + σ^y_i σ^y_{i+1} + σ^z_i σ^z_{i+1}) + h_i σ^z_i)`
(Sec. 3, Eq. (13), `main.tex:401–405`). -/
noncomputable def heisenbergRingHam (n : ℕ) [NeZero n] (J : ℝ) (h : Fin n → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n,
    ((J : ℂ) • (sitePauliX n i * sitePauliX n (ringNext i) +
      sitePauliY n i * sitePauliY n (ringNext i) +
      sitePauliZ n i * sitePauliZ n (ringNext i)) +
      (h i : ℂ) • sitePauliZ n i)

/-- Matrix entry formula for `heisenbergRingHam`. -/
theorem heisenbergRingHam_apply (n : ℕ) [NeZero n] (J : ℝ) (h : Fin n → ℝ)
    (x y : Fin n → Bool) :
    heisenbergRingHam n J h x y =
      ∑ i : Fin n,
        ((J : ℂ) * ((sitePauliX n i * sitePauliX n (ringNext i)) x y +
          (sitePauliY n i * sitePauliY n (ringNext i)) x y +
          (sitePauliZ n i * sitePauliZ n (ringNext i)) x y) +
          (h i : ℂ) * sitePauliZ n i x y) := by
  simp only [heisenbergRingHam, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma isHermitian_mul_of_commute {α : Type*} [Fintype α] {A B : Matrix α α ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : Commute A B) :
    (A * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, hB.eq, hcomm.eq]

private lemma isHermitian_real_smul {α : Type*} {A : Matrix α α ℂ} (r : ℝ)
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- The disordered periodic Heisenberg spin-ring Hamiltonian `H_ring` is Hermitian for all
`n ≥ 1`, `J ∈ ℝ`, and `h : Fin n → ℝ`. -/
theorem heisenbergRingHam_isHermitian (n : ℕ) [NeZero n] (J : ℝ) (h : Fin n → ℝ) :
    (heisenbergRingHam n J h).IsHermitian := by
  rw [heisenbergRingHam, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx := isHermitian_mul_of_commute (sitePauliX_isHermitian n i)
    (sitePauliX_isHermitian n (ringNext i)) (sitePauliX_commute n i (ringNext i))
  have hy := isHermitian_mul_of_commute (sitePauliY_isHermitian n i)
    (sitePauliY_isHermitian n (ringNext i)) (sitePauliY_commute n i (ringNext i))
  have hz := isHermitian_mul_of_commute (sitePauliZ_isHermitian n i)
    (sitePauliZ_isHermitian n (ringNext i)) (sitePauliZ_commute n i (ringNext i))
  have h1 := isHermitian_real_smul J ((hx.add hy).add hz)
  have h2 := isHermitian_real_smul (h i) (sitePauliZ_isHermitian n i)
  exact (h1.add h2).eq

/-- At `J = 0`, `H_ring` is diagonal in the computational basis with diagonal eigenvalues
`∑_i signVal(x_i) h_i` (Sec. 3, `main.tex:407–409`). -/
theorem heisenbergRingHam_zero_eq_diagonal (n : ℕ) [NeZero n] (h : Fin n → ℝ) :
    heisenbergRingHam n 0 h =
      Matrix.diagonal (fun x : Fin n → Bool ↦ ((∑ i : Fin n, signVal (x i) * h i : ℝ) : ℂ)) := by
  ext x y
  simp only [heisenbergRingHam, Complex.ofReal_zero, zero_smul, zero_add, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, sitePauliZ, pauliZPow_apply, siteBit_dotProduct,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · simp [hxy]

/-- Optimal bit-flip configuration for the `J = 0` spin ring: flip qubit `i` iff `h_i > 0`
(Sec. 3, `main.tex:407–409`). -/
noncomputable def heisenbergZeroCouplingConfig {n : ℕ} (h : Fin n → ℝ) : Fin n → Bool :=
  fun i ↦ decide (0 < h i)

/-- Coordinate evaluation of `heisenbergZeroCouplingConfig`. -/
theorem heisenbergZeroCouplingConfig_apply {n : ℕ} (h : Fin n → ℝ) (i : Fin n) :
    heisenbergZeroCouplingConfig h i = decide (0 < h i) := by
  rfl

/-- Reference state `|φ_0⟩` prepared from `|0⟩^{⊗ n}` by a single layer of bit-flip (`X`) gates
`pauliXPow (heisenbergZeroCouplingConfig h)` (Sec. 3, `main.tex:407–409`). -/
noncomputable def heisenbergZeroCouplingInit {n : ℕ} (h : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  (pauliXPow (heisenbergZeroCouplingConfig h)).toEuclideanLin
    (EuclideanSpace.single (0 : Fin n → Bool) 1)

/-- The bit-flip layer prepares the computational basis state `|x*⟩` where
`x*_i = decide (0 < h_i)`. -/
theorem heisenbergZeroCouplingInit_eq_single {n : ℕ} (h : Fin n → ℝ) :
    heisenbergZeroCouplingInit h = EuclideanSpace.single (heisenbergZeroCouplingConfig h) 1 := by
  ext x
  simp only [heisenbergZeroCouplingInit, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, pauliXPow_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single (0 : Fin n → Bool)]
  · simp only [↓reduceIte, mul_one]
    have hiff : (0 : Fin n → Bool) = x + heisenbergZeroCouplingConfig h ↔
        x = heisenbergZeroCouplingConfig h := by
      constructor
      · intro h0
        have := congr_arg (· + heisenbergZeroCouplingConfig h) h0
        simpa [Cslib.BitString.add_cancel_right] using this.symm
      · rintro rfl
        exact (Cslib.BitString.add_self _).symm
    by_cases hx : x = heisenbergZeroCouplingConfig h
    · rw [ite_of_true (hiff.mpr hx)]
      simp only [hx, ↓reduceIte]
    · have hne : (0 : Fin n → Bool) ≠ x + heisenbergZeroCouplingConfig h :=
        fun h0 ↦ hx (hiff.mp h0)
      rw [ite_of_false hne]
      simp only [hx, ↓reduceIte]
  · intro y _ hy
    simp [hy]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- The `J = 0` bit-flip reference state is unit-normalized (`‖φ_0‖ = 1`). -/
theorem heisenbergZeroCouplingInit_norm {n : ℕ} (h : Fin n → ℝ) :
    ‖heisenbergZeroCouplingInit h‖ = 1 := by
  rw [heisenbergZeroCouplingInit_eq_single]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 (heisenbergZeroCouplingConfig h)

/-- Exact eigenvector and ground-state energy theorem for the `J = 0` Heisenberg spin ring
(Sec. 3, `main.tex:407–409`):
`heisenbergZeroCouplingInit h` is an exact ground state of `heisenbergRingHam n 0 h` with energy
`-∑_i |h_i| = minEigenval`. -/
theorem heisenbergRingHam_zero_ground_state (n : ℕ) [NeZero n] (h : Fin n → ℝ) :
    (heisenbergRingHam n 0 h).toEuclideanLin (heisenbergZeroCouplingInit h) =
        ((-∑ i : Fin n, |h i| : ℝ) : ℂ) • heisenbergZeroCouplingInit h ∧
      PaperLib.Matrix.IsHermitian.minEigenval (heisenbergRingHam_isHermitian n 0 h) =
        -∑ i : Fin n, |h i| := by
  have heig_val : ∀ i : Fin n,
      signVal (heisenbergZeroCouplingConfig h i) * h i = -|h i| := by
    intro i
    simp only [heisenbergZeroCouplingConfig]
    by_cases hi : 0 < h i
    · simp [hi, signVal_true, abs_of_pos hi]
    · simp [hi, signVal_false, abs_of_nonpos (not_lt.mp hi)]
  have heig : (heisenbergRingHam n 0 h).toEuclideanLin (heisenbergZeroCouplingInit h) =
      ((-∑ i : Fin n, |h i| : ℝ) : ℂ) • heisenbergZeroCouplingInit h := by
    rw [heisenbergRingHam_zero_eq_diagonal, heisenbergZeroCouplingInit_eq_single]
    ext x
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hx : x = heisenbergZeroCouplingConfig h
    · subst hx
      simp [heig_val]
    · simp [hx]
  refine ⟨heig, ?_⟩
  have hle : PaperLib.Matrix.IsHermitian.minEigenval (heisenbergRingHam_isHermitian n 0 h) ≤
      -∑ i : Fin n, |h i| := by
    have hne : heisenbergZeroCouplingInit h ≠ 0 := by
      intro h0
      have := heisenbergZeroCouplingInit_norm h
      rw [h0, norm_zero] at this
      norm_num at this
    have h1 := minEigenval_le_ritzQuotient (heisenbergRingHam_isHermitian n 0 h) hne
    rw [ritzQuotient_of_eigenvector hne heig] at h1
    exact h1
  have hge : -∑ i : Fin n, |h i| ≤
      PaperLib.Matrix.IsHermitian.minEigenval (heisenbergRingHam_isHermitian n 0 h) := by
    obtain ⟨v, hv_norm, _, hv_ray⟩ :=
      PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_minEigenval
        (heisenbergRingHam_isHermitian n 0 h)
    rw [← hv_ray, ← ritzQuotient_toEuclideanLin_eq_rayleighQuot, ritzQuotient_eq, hv_norm, one_pow,
      div_one, heisenbergRingHam_zero_eq_diagonal]
    have hinner_eq : (⟪v, (Matrix.diagonal fun x : Fin n → Bool ↦
          ((∑ i : Fin n, signVal (x i) * h i : ℝ) : ℂ)).toEuclideanLin v⟫_ℂ).re =
        ∑ x : Fin n → Bool, (∑ i : Fin n, signVal (x i) * h i) * ‖v x‖ ^ 2 := by
      rw [PiLp.inner_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hmul : ((Matrix.diagonal fun x : Fin n → Bool ↦
            ((∑ i : Fin n, signVal (x i) * h i : ℝ) : ℂ)).toEuclideanLin v) x =
          ((∑ i : Fin n, signVal (x i) * h i : ℝ) : ℂ) * v x := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      rw [hmul, RCLike.inner_apply]
      have hterm : (((∑ i : Fin n, signVal (x i) * h i : ℝ) : ℂ) * v x) *
            starRingEnd ℂ (v x) =
          (((∑ i : Fin n, signVal (x i) * h i) * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
        ring
      rw [hterm, Complex.ofReal_re]
    rw [hinner_eq]
    have hnorm_sum : ∑ x : Fin n → Bool, ‖v x‖ ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      exact hsq
    calc -∑ i : Fin n, |h i|
        = (-∑ i : Fin n, |h i|) * ∑ x : Fin n → Bool, ‖v x‖ ^ 2 := by
            rw [hnorm_sum, mul_one]
      _ = ∑ x : Fin n → Bool, (-∑ i : Fin n, |h i|) * ‖v x‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ x : Fin n → Bool, (∑ i : Fin n, signVal (x i) * h i) * ‖v x‖ ^ 2 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := signVal_mul_le_abs (!x i) (h i)
            rw [signVal_not, neg_mul] at h1
            linarith
  exact le_antisymm hle hge

end HeisenbergSpinRing

section FermionicAndJordanWigner

/-- Canonical anticommutation relations (CAR) for `m` fermionic spin orbitals:
`a_i†` is the Hilbert-space adjoint of `a_i`, `{a_i, a_j} = 0`, `{a_i†, a_j†} = 0`, and
`{a_i, a_j†} = δ_{ij} I` (Sec. 3, `main.tex:422`). -/
def IsFermionicCAR {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (a adag : Fin m → E →ₗ[ℂ] E) : Prop :=
  (∀ i x y, ⟪adag i x, y⟫_ℂ = ⟪x, a i y⟫_ℂ) ∧
  (∀ i j, a i * a j + a j * a i = 0) ∧
  (∀ i j, adag i * adag j + adag j * adag i = 0) ∧
  (∀ i j, a i * adag j + adag j * a i = if i = j then 1 else 0)

/-- Characterization of `IsFermionicCAR`. -/
theorem isFermionicCAR_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (a adag : Fin m → E →ₗ[ℂ] E) :
    IsFermionicCAR a adag ↔
      (∀ i x y, ⟪adag i x, y⟫_ℂ = ⟪x, a i y⟫_ℂ) ∧
      (∀ i j, a i * a j + a j * a i = 0) ∧
      (∀ i j, adag i * adag j + adag j * adag i = 0) ∧
      (∀ i j, a i * adag j + adag j * a i = if i = j then 1 else 0) := by
  rfl

/-- Electronic structure Hamiltonian in second quantization
`H_elec = ∑_{i, j} h_{ij} a_i† a_j + (1/2) ∑_{i, j, k, l} h_{ijkl} a_i† a_j† a_k a_l`
(Sec. 3, Eq. (14), `main.tex:419–421`). -/
noncomputable def electronicStructureHam {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ℕ} (a adag : Fin m → E →ₗ[ℂ] E)
    (h1 : Fin m → Fin m → ℂ) (h2 : Fin m → Fin m → Fin m → Fin m → ℂ) : E →ₗ[ℂ] E :=
  (∑ i : Fin m, ∑ j : Fin m, h1 i j • (adag i * a j)) +
    ((1 / 2 : ℂ) • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      h2 i j k l • (adag i * adag j * a k * a l))

/-- Action of `electronicStructureHam` on a state `ψ`. -/
theorem electronicStructureHam_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (a adag : Fin m → E →ₗ[ℂ] E) (h1 : Fin m → Fin m → ℂ)
    (h2 : Fin m → Fin m → Fin m → Fin m → ℂ) (ψ : E) :
    electronicStructureHam a adag h1 h2 ψ =
      (∑ i : Fin m, ∑ j : Fin m, h1 i j • adag i (a j ψ)) +
        (1 / 2 : ℂ) • ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          h2 i j k l • (adag i * adag j * a k * a l) ψ := by
  simp [electronicStructureHam, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    mul_apply_eq_comp]

/-- Symmetry (Hermiticity) of `electronicStructureHam` under the standard molecular integral
symmetries `h1 j i = star (h1 i j)` and `h2 l k j i = star (h2 i j k l)`. -/
theorem electronicStructureHam_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {m : ℕ} {a adag : Fin m → E →ₗ[ℂ] E}
    (hcar : IsFermionicCAR a adag)
    {h1 : Fin m → Fin m → ℂ} {h2 : Fin m → Fin m → Fin m → Fin m → ℂ}
    (hh1 : ∀ i j, h1 j i = star (h1 i j))
    (hh2 : ∀ i j k l, h2 l k j i = star (h2 i j k l)) :
    (electronicStructureHam a adag h1 h2).IsSymmetric := by
  have hadj := hcar.1
  have hadj' : ∀ i x y, ⟪a i x, y⟫_ℂ = ⟪x, adag i y⟫_ℂ := fun i x y ↦ by
    have := congr_arg (starRingEnd ℂ) (hadj i y x)
    simpa [inner_conj_symm] using this.symm
  intro x y
  simp only [electronicStructureHam, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, mul_apply_eq_comp, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, sum_inner, inner_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hadj j, hadj' i, hh1 i j, ← Complex.star_def, star_star]
  · have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp only [one_div, map_inv₀, map_ofNat]
    rw [hhalf]
    congr 1
    have h4 : ∀ f : Fin m → Fin m → Fin m → Fin m → ℂ,
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, f i j k l =
        ∑ l : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ i : Fin m, f i j k l := by
      intro f
      calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l
          = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                Finset.sum_comm
        _ = ∑ i, ∑ l, ∑ j, ∑ k, f i j k l := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ k, ∑ j, f i j k l := by
              refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
                Finset.sum_comm
        _ = ∑ l, ∑ k, ∑ i, ∑ j, f i j k l := by
              refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
        _ = ∑ l, ∑ k, ∑ j, ∑ i, f i j k l := by
              refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
                Finset.sum_comm
    rw [h4]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hadj l, hadj k, hadj' j, hadj' i, hh2 i j k l, ← Complex.star_def, star_star]

/-- Jordan–Wigner Z-string mask `k < i` on `m` qubits. -/
def jwPrefix (m : ℕ) (i : Fin m) : Fin m → Bool :=
  fun k ↦ decide (k < i)

/-- Coordinate evaluation of `jwPrefix`. -/
theorem jwPrefix_apply (m : ℕ) (i k : Fin m) : jwPrefix m i k = decide (k < i) := by
  rfl

/-- Jordan–Wigner fermionic annihilation matrix `a_i = ½ (σ^x_i + i σ^y_i) ∏_{k < i} σ^z_k`
on `m` qubits. -/
noncomputable def jwAnnihilateMat (m : ℕ) (i : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ((1 / 2 : ℂ) • (sitePauliX m i + Complex.I • sitePauliY m i)) * pauliZPow (jwPrefix m i)

/-- Jordan–Wigner fermionic creation matrix `a_i† = (a_i)ᴴ` on `m` qubits. -/
noncomputable def jwCreateMat (m : ℕ) (i : Fin m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  (jwAnnihilateMat m i)ᴴ

/-- Jordan–Wigner annihilation operator `a_i` on `EuclideanSpace ℂ (Fin m → Bool)`. -/
noncomputable def jwAnnihilate (m : ℕ) (i : Fin m) :
    EuclideanSpace ℂ (Fin m → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin m → Bool) :=
  (jwAnnihilateMat m i).toEuclideanLin

/-- Jordan–Wigner creation operator `a_i†` on `EuclideanSpace ℂ (Fin m → Bool)`. -/
noncomputable def jwCreate (m : ℕ) (i : Fin m) :
    EuclideanSpace ℂ (Fin m → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin m → Bool) :=
  (jwCreateMat m i).toEuclideanLin

private lemma jwPrefix_dotProduct_siteBit (m : ℕ) (i j : Fin m) :
    jwPrefix m i ⬝ᵥ siteBit m j = decide (j < i) := by
  rw [dotProduct_comm, siteBit_dotProduct, jwPrefix]

private lemma jwPrefix_dotProduct_add (m : ℕ) (i : Fin m) (x y : Fin m → Bool) :
    jwPrefix m i ⬝ᵥ (x + y) = jwPrefix m i ⬝ᵥ x + jwPrefix m i ⬝ᵥ y := by
  rw [dotProduct_add]

/-- Entry formula for the Jordan–Wigner annihilation matrix `jwAnnihilateMat`. -/
theorem jwAnnihilateMat_apply (m : ℕ) (i : Fin m) (y z : Fin m → Bool) :
    jwAnnihilateMat m i y z =
      if z = y + siteBit m i ∧ z i = true then (signVal (jwPrefix m i ⬝ᵥ z) : ℂ) else 0 := by
  rw [jwAnnihilateMat, Matrix.mul_apply]
  rw [Finset.sum_eq_single z]
  · simp only [Matrix.smul_apply, Matrix.add_apply, sitePauliX, sitePauliY, pauliXPow_apply,
      pauliString_apply, pauliZPow_apply, ↓reduceIte, smul_eq_mul, siteBit_dotProduct]
    by_cases hyz : z = y + siteBit m i
    · subst hyz
      simp only [↓reduceIte]
      cases hzi : (y + siteBit m i) i
      · simp only [Bool.false_eq_true, and_false, ↓reduceIte, signVal_false, Complex.ofReal_one,
          mul_one]
        have hzero : (1 : ℂ) + Complex.I * Complex.I = 0 := by
          rw [Complex.I_mul_I]
          ring
        rw [hzero, mul_zero, zero_mul]
      · simp only [and_self, ↓reduceIte, signVal_true, Complex.ofReal_neg, Complex.ofReal_one]
        have hcalc : (1 / 2 : ℂ) * (1 + Complex.I * (Complex.I * -1)) = 1 := by
          have : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -((1 / 2 : ℂ) * this)
        rw [hcalc, one_mul]
    · simp [hyz]
  · intro w _ hw
    simp [pauliZPow_apply, hw]
  · intro h
    exact (h (Finset.mem_univ z)).elim

/-- Entry formula for the Jordan–Wigner creation matrix `jwCreateMat`. -/
theorem jwCreateMat_apply (m : ℕ) (i : Fin m) (y z : Fin m → Bool) :
    jwCreateMat m i y z =
      if y = z + siteBit m i ∧ y i = true then (signVal (jwPrefix m i ⬝ᵥ y) : ℂ) else 0 := by
  rw [jwCreateMat, Matrix.conjTranspose_apply, jwAnnihilateMat_apply]
  split_ifs <;> simp

/-- Fock-space action of the Jordan–Wigner annihilation operator on a computational basis state:
`a_i |z⟩ = (-1)^{∑_{k < i} z_k} |z ⊕ e_i⟩` if `z_i = true`, and `0` if `z_i = false`. -/
theorem jwAnnihilate_single (m : ℕ) (i : Fin m) (z : Fin m → Bool) :
    jwAnnihilate m i (EuclideanSpace.single z 1) =
      if z i = true then
        (signVal (jwPrefix m i ⬝ᵥ z) : ℂ) • EuclideanSpace.single (z + siteBit m i) 1
      else 0 := by
  ext x
  simp only [jwAnnihilate, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.single_apply]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, mul_one, jwAnnihilateMat_apply]
    have hiff : z = x + siteBit m i ↔ x = z + siteBit m i := by
      constructor
      · intro h
        rw [h, Cslib.BitString.add_cancel_right]
      · intro h
        rw [h, Cslib.BitString.add_cancel_right]
    by_cases hzi : z i = true
    · rw [ite_of_true hzi]
      simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      by_cases hx : x = z + siteBit m i
      · rw [ite_of_true ⟨hiff.mpr hx, hzi⟩, ite_of_true hx, mul_one]
        rfl
      · rw [ite_of_false (fun h ↦ hx (hiff.mp h.1)), ite_of_false hx, mul_zero]
    · rw [ite_of_false hzi, ite_of_false (fun h ↦ hzi h.2)]
      simp
  · intro y _ hy
    simp [hy]
  · intro h
    exact (h (Finset.mem_univ z)).elim

private lemma signVal_mul_add_opposite {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (x : Fin m → Bool) :
    signVal (jwPrefix m i ⬝ᵥ (x + siteBit m i)) *
        signVal (jwPrefix m j ⬝ᵥ (x + siteBit m i + siteBit m j)) +
      signVal (jwPrefix m j ⬝ᵥ (x + siteBit m j)) *
        signVal (jwPrefix m i ⬝ᵥ (x + siteBit m j + siteBit m i)) = 0 := by
  have h1 : jwPrefix m i ⬝ᵥ (x + siteBit m i) = jwPrefix m i ⬝ᵥ x := by
    rw [jwPrefix_dotProduct_add, jwPrefix_dotProduct_siteBit]
    simp [bool_add_false]
  have h2 : jwPrefix m j ⬝ᵥ (x + siteBit m j) = jwPrefix m j ⬝ᵥ x := by
    rw [jwPrefix_dotProduct_add, jwPrefix_dotProduct_siteBit]
    simp [bool_add_false]
  have h3 : jwPrefix m j ⬝ᵥ (x + siteBit m i + siteBit m j) =
      jwPrefix m j ⬝ᵥ x + decide (i < j) := by
    rw [jwPrefix_dotProduct_add, jwPrefix_dotProduct_add, jwPrefix_dotProduct_siteBit,
      jwPrefix_dotProduct_siteBit]
    simp [bool_add_false]
  have h4 : jwPrefix m i ⬝ᵥ (x + siteBit m j + siteBit m i) =
      jwPrefix m i ⬝ᵥ x + decide (j < i) := by
    rw [jwPrefix_dotProduct_add, jwPrefix_dotProduct_add, jwPrefix_dotProduct_siteBit,
      jwPrefix_dotProduct_siteBit]
    simp [bool_add_false]
  rw [h1, h2, h3, h4, signVal_bool_add, signVal_bool_add]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hnot : ¬ j < i := not_lt.mpr hlt.le
    simp only [hlt, decide_true, hnot, decide_false, signVal_true, signVal_false]
    ring
  · have hnot : ¬ i < j := not_lt.mpr hgt.le
    simp only [hgt, decide_true, hnot, decide_false, signVal_true, signVal_false]
    ring

private lemma jwAnnihilateMat_anticomm (m : ℕ) (i j : Fin m) :
    jwAnnihilateMat m i * jwAnnihilateMat m j + jwAnnihilateMat m j * jwAnnihilateMat m i = 0 := by
  ext x z
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, jwAnnihilateMat_apply]
  have hmul : ∀ a b : Fin m,
      ∑ y : Fin m → Bool,
        (if y = x + siteBit m a ∧ y a = true then (signVal (jwPrefix m a ⬝ᵥ y) : ℂ) else 0) *
        (if z = y + siteBit m b ∧ z b = true then (signVal (jwPrefix m b ⬝ᵥ z) : ℂ) else 0) =
      if z = x + siteBit m a + siteBit m b ∧ (x + siteBit m a) a = true ∧ z b = true then
        ((signVal (jwPrefix m a ⬝ᵥ (x + siteBit m a)) *
          signVal (jwPrefix m b ⬝ᵥ (x + siteBit m a + siteBit m b)) : ℝ) : ℂ)
      else 0 := by
    intro a b
    rw [Finset.sum_eq_single (x + siteBit m a)]
    · by_cases hcond : z = x + siteBit m a + siteBit m b ∧ (x + siteBit m a) a = true ∧ z b = true
      · rcases hcond with ⟨hz, ha, hb⟩
        rw [ite_of_true ⟨rfl, ha⟩, ite_of_true ⟨hz, hb⟩, ite_of_true ⟨hz, ha, hb⟩, hz,
          Complex.ofReal_mul]
      · simp only [hcond, ↓reduceIte]
        split_ifs with h1 h2
        · exfalso
          exact hcond ⟨h2.1, h1.2, h2.2⟩
        · simp
        · simp
        · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hmul i j, hmul j i]
  by_cases hij : i = j
  · subst hij
    have hcontra : ¬ (z = x + siteBit m i + siteBit m i ∧
        (x + siteBit m i) i = true ∧ z i = true) := by
      rintro ⟨hz, hxi, hzi⟩
      have hzx : z = x := by simpa [Cslib.BitString.add_cancel_right] using hz
      rw [hzx] at hzi
      simp only [Pi.add_apply, siteBit, decide_true, bool_add_true, hzi] at hxi
      cases hxi
    simp only [hcontra, ↓reduceIte, add_zero]
  · have hadd : x + siteBit m j + siteBit m i = x + siteBit m i + siteBit m j := by
      rw [add_assoc, add_comm (siteBit m j), ← add_assoc]
    have hcond_iff :
        (z = x + siteBit m i + siteBit m j ∧ (x + siteBit m i) i = true ∧ z j = true) ↔
        (z = x + siteBit m j + siteBit m i ∧ (x + siteBit m j) j = true ∧ z i = true) := by
      rw [hadd]
      constructor
      · rintro ⟨hz, h1, h2⟩
        refine ⟨hz, ?_, ?_⟩
        · have hz_j := congr_fun hz j
          have hji : j ≠ i := Ne.symm hij
          simp only [Pi.add_apply, siteBit, decide_true, hji, decide_false, bool_add_false,
            bool_add_true] at hz_j ⊢
          rw [← hz_j]
          exact h2
        · have hz_i := congr_fun hz i
          simp only [Pi.add_apply, siteBit, decide_true, hij, decide_false, bool_add_false,
            bool_add_true] at hz_i h1 ⊢
          rw [hz_i]
          exact h1
      · rintro ⟨hz, h1, h2⟩
        refine ⟨hz, ?_, ?_⟩
        · have hz_i := congr_fun hz i
          simp only [Pi.add_apply, siteBit, decide_true, hij, decide_false, bool_add_false,
            bool_add_true] at hz_i ⊢
          rw [← hz_i]
          exact h2
        · have hz_j := congr_fun hz j
          have hji : j ≠ i := Ne.symm hij
          simp only [Pi.add_apply, siteBit, decide_true, hji, decide_false, bool_add_false,
            bool_add_true] at hz_j h1 ⊢
          rw [hz_j]
          exact h1
    by_cases hc : z = x + siteBit m i + siteBit m j ∧ (x + siteBit m i) i = true ∧ z j = true
    · have hc' := hcond_iff.mp hc
      rw [ite_of_true hc, ite_of_true hc', ← Complex.ofReal_add, signVal_mul_add_opposite hij x,
        Complex.ofReal_zero]
    · have hc' : ¬ (z = x + siteBit m j + siteBit m i ∧ (x + siteBit m j) j = true ∧
          z i = true) := fun h ↦ hc (hcond_iff.mpr h)
      rw [ite_of_false hc, ite_of_false hc', add_zero]

private lemma jwAnnihilateMat_create_anticomm (m : ℕ) (i j : Fin m) :
    jwAnnihilateMat m i * jwCreateMat m j + jwCreateMat m j * jwAnnihilateMat m i =
      if i = j then 1 else 0 := by
  ext x z
  simp only [Matrix.add_apply, Matrix.mul_apply, jwAnnihilateMat_apply, jwCreateMat_apply]
  have h1 :
      ∑ y : Fin m → Bool,
        (if y = x + siteBit m i ∧ y i = true then (signVal (jwPrefix m i ⬝ᵥ y) : ℂ) else 0) *
        (if y = z + siteBit m j ∧ y j = true then (signVal (jwPrefix m j ⬝ᵥ y) : ℂ) else 0) =
      if x + siteBit m i = z + siteBit m j ∧ (x + siteBit m i) i = true ∧
          (x + siteBit m i) j = true then
        ((signVal (jwPrefix m i ⬝ᵥ (x + siteBit m i)) *
          signVal (jwPrefix m j ⬝ᵥ (x + siteBit m i)) : ℝ) : ℂ)
      else 0 := by
    rw [Finset.sum_eq_single (x + siteBit m i)]
    · split_ifs with h1 h2 h3 <;> simp_all [Complex.ofReal_mul]
    · intro y _ hy
      simp [hy]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have h2 :
      ∑ y : Fin m → Bool,
        (if x = y + siteBit m j ∧ x j = true then (signVal (jwPrefix m j ⬝ᵥ x) : ℂ) else 0) *
        (if z = y + siteBit m i ∧ z i = true then (signVal (jwPrefix m i ⬝ᵥ z) : ℂ) else 0) =
      if z = x + siteBit m j + siteBit m i ∧ x j = true ∧ z i = true then
        ((signVal (jwPrefix m j ⬝ᵥ x) *
          signVal (jwPrefix m i ⬝ᵥ (x + siteBit m j + siteBit m i)) : ℝ) : ℂ)
      else 0 := by
    rw [Finset.sum_eq_single (x + siteBit m j)]
    · have hxeq : x = x + siteBit m j + siteBit m j :=
        (Cslib.BitString.add_cancel_right x (siteBit m j)).symm
      by_cases hc : z = x + siteBit m j + siteBit m i ∧ x j = true ∧ z i = true
      · rcases hc with ⟨hz, hxj, hzi⟩
        rw [ite_of_true ⟨hxeq, hxj⟩, ite_of_true ⟨hz, hzi⟩, ite_of_true ⟨hz, hxj, hzi⟩, hz,
          Complex.ofReal_mul]
      · simp only [hc, ↓reduceIte]
        split_ifs with ha hb
        · exfalso
          exact hc ⟨hb.1, ha.2, hb.2⟩
        · simp
        · simp
        · simp
    · intro y _ hy
      have hne : x ≠ y + siteBit m j := by
        intro heq
        apply hy
        rw [heq, Cslib.BitString.add_cancel_right]
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply]
    have hxz1 : x + siteBit m i = z + siteBit m i ↔ x = z := by
      constructor
      · intro h
        have := congr_arg (· + siteBit m i) h
        simpa [Cslib.BitString.add_cancel_right] using this
      · rintro rfl
        rfl
    have hxz2 : z = x + siteBit m i + siteBit m i ↔ x = z := by
      rw [Cslib.BitString.add_cancel_right, eq_comm]
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      cases hxi : x i
      · have htrue : (x + siteBit m i) i = true := by
          simp [Pi.add_apply, siteBit, hxi, bool_false_add]
        simp only [htrue, Bool.false_eq_true, and_self, and_false, ↓reduceIte, add_zero,
          signVal_mul_self, Complex.ofReal_one]
      · have hfalse : (x + siteBit m i) i = false := by
          simp [Pi.add_apply, siteBit, hxi, bool_add_true]
        have hself : x = x + siteBit m i + siteBit m i :=
          (Cslib.BitString.add_cancel_right x (siteBit m i)).symm
        have hnot : ¬ (True ∧ (x + siteBit m i) i = true ∧ (x + siteBit m i) i = true) := by
          simp [hfalse]
        rw [ite_of_false hnot, ite_of_true ⟨hself, rfl, rfl⟩, zero_add, ← hself, signVal_mul_self,
          Complex.ofReal_one]
    · have hc1 : ¬ (x + siteBit m i = z + siteBit m i ∧ (x + siteBit m i) i = true ∧
          (x + siteBit m i) i = true) := fun h ↦ hxz (hxz1.mp h.1)
      have hc2 : ¬ (z = x + siteBit m i + siteBit m i ∧ x i = true ∧ z i = true) :=
        fun h ↦ hxz (hxz2.mp h.1)
      simp only [hxz, hc1, hc2, ↓reduceIte, add_zero]
  · simp only [hij, ↓reduceIte, Matrix.zero_apply]
    have hxz_iff : x + siteBit m i = z + siteBit m j ↔ z = x + siteBit m j + siteBit m i := by
      constructor
      · intro h
        have := congr_arg (· + siteBit m j) h
        simpa [Cslib.BitString.add_cancel_right, add_assoc, add_comm (siteBit m i)] using this.symm
      · intro h
        rw [h, add_assoc, add_assoc, add_comm (siteBit m i) (siteBit m j),
          ← add_assoc (siteBit m j),
          Cslib.BitString.add_self, zero_add]
    have hcond_iff :
        (x + siteBit m i = z + siteBit m j ∧ (x + siteBit m i) i = true ∧
          (x + siteBit m i) j = true) ↔
        (z = x + siteBit m j + siteBit m i ∧ x j = true ∧ z i = true) := by
      rw [hxz_iff]
      constructor
      · rintro ⟨hz, hi1, hj1⟩
        refine ⟨hz, ?_, ?_⟩
        · have hji : j ≠ i := Ne.symm hij
          simp only [Pi.add_apply, siteBit, hji, decide_false, bool_add_false] at hj1
          exact hj1
        · have hz_i := congr_fun hz i
          simp only [Pi.add_apply, siteBit, decide_true, hij, decide_false, bool_add_false,
            bool_add_true] at hz_i hi1 ⊢
          rw [hz_i]
          exact hi1
      · rintro ⟨hz, hj1, hi1⟩
        refine ⟨hz, ?_, ?_⟩
        · have hz_i := congr_fun hz i
          simp only [Pi.add_apply, siteBit, decide_true, hij, decide_false, bool_add_false,
            bool_add_true] at hz_i hi1 ⊢
          rw [← hz_i]
          exact hi1
        · have hji : j ≠ i := Ne.symm hij
          simp only [Pi.add_apply, siteBit, hji, decide_false, bool_add_false]
          exact hj1
    by_cases hc : x + siteBit m i = z + siteBit m j ∧ (x + siteBit m i) i = true ∧
        (x + siteBit m i) j = true
    · have hc' := hcond_iff.mp hc
      rw [ite_of_true hc, ite_of_true hc', ← Complex.ofReal_add]
      have h1_s : jwPrefix m i ⬝ᵥ (x + siteBit m i) = jwPrefix m i ⬝ᵥ x := by
        rw [jwPrefix_dotProduct_add, jwPrefix_dotProduct_siteBit]
        simp [bool_add_false]
      have h2_s : jwPrefix m j ⬝ᵥ (x + siteBit m i) = jwPrefix m j ⬝ᵥ x + decide (i < j) := by
        rw [jwPrefix_dotProduct_add, jwPrefix_dotProduct_siteBit]
      have h3_s : jwPrefix m i ⬝ᵥ (x + siteBit m j + siteBit m i) =
          jwPrefix m i ⬝ᵥ x + decide (j < i) := by
        rw [jwPrefix_dotProduct_add, jwPrefix_dotProduct_add, jwPrefix_dotProduct_siteBit,
          jwPrefix_dotProduct_siteBit]
        simp [bool_add_false]
      rw [h1_s, h2_s, h3_s, signVal_bool_add, signVal_bool_add]
      have hzero :
          signVal (jwPrefix m i ⬝ᵥ x) * (signVal (jwPrefix m j ⬝ᵥ x) * signVal (decide (i < j))) +
            signVal (jwPrefix m j ⬝ᵥ x) * (signVal (jwPrefix m i ⬝ᵥ x) * signVal (decide (j < i))) =
            0 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hnot : ¬ j < i := not_lt.mpr hlt.le
          simp only [hlt, decide_true, hnot, decide_false, signVal_true, signVal_false]
          ring
        · have hnot : ¬ i < j := not_lt.mpr hgt.le
          simp only [hgt, decide_true, hnot, decide_false, signVal_true, signVal_false]
          ring
      rw [hzero, Complex.ofReal_zero]
    · have hc' : ¬ (z = x + siteBit m j + siteBit m i ∧ x j = true ∧ z i = true) :=
        fun h ↦ hc (hcond_iff.mpr h)
      simp only [hc, hc', ↓reduceIte, add_zero]

/-- **Unconditional `m`-qubit Jordan–Wigner realization of the fermionic CAR algebra**
(Sec. 3, `main.tex:422`): for every `m : ℕ` (including `m = 10` for the `H_6` STO-3G chain),
`jwAnnihilate m` and `jwCreate m` satisfy `IsFermionicCAR`. -/
theorem jw_isFermionicCAR (m : ℕ) :
    IsFermionicCAR (jwAnnihilate m) (jwCreate m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x y
    rw [jwCreate, jwCreateMat, jwAnnihilate, inner_toEuclideanLin_left,
      Matrix.conjTranspose_conjTranspose]
  · intro i j
    simp only [jwAnnihilate, ← toEuclideanLin_mul, ← map_add, jwAnnihilateMat_anticomm, map_zero]
  · intro i j
    have hconj : jwCreateMat m i * jwCreateMat m j + jwCreateMat m j * jwCreateMat m i = 0 := by
      have h := congr_arg Matrix.conjTranspose (jwAnnihilateMat_anticomm m j i)
      simpa [jwCreateMat, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm] using h
    simp only [jwCreate, ← toEuclideanLin_mul, ← map_add, hconj, map_zero]
  · intro i j
    simp only [jwAnnihilate, jwCreate, ← toEuclideanLin_mul, ← map_add,
      jwAnnihilateMat_create_anticomm]
    split_ifs with hij
    · exact toEuclideanLin_one
    · simp

end FermionicAndJordanWigner

section ErrorMetrics

/-- Relative error `ε_rel = |(E_g - Ẽ_g) / Ẽ_g|` in the ground-state energy estimate
(Sec. 3, Eq. (15), `main.tex:439`). -/
noncomputable def relEnergyError (Eg Eexact : ℝ) : ℝ :=
  |(Eg - Eexact) / Eexact|

/-- `relEnergyError` is always nonnegative. -/
theorem relEnergyError_nonneg (Eg Eexact : ℝ) : 0 ≤ relEnergyError Eg Eexact :=
  abs_nonneg _

/-- For nonzero exact ground-state energy `Ẽ_g ≠ 0`, `ε_rel = 0` iff `E_g = Ẽ_g`. -/
theorem relEnergyError_eq_zero_iff (Eg : ℝ) {Eexact : ℝ} (hE : Eexact ≠ 0) :
    relEnergyError Eg Eexact = 0 ↔ Eg = Eexact := by
  rw [relEnergyError, abs_eq_zero, div_eq_zero_iff]
  simp [hE, sub_eq_zero]

/-- Average relative error `ε̄_rel` over `N` noise instances (Sec. 3, `main.tex:447–448`). -/
noncomputable def avgRelEnergyError {N : ℕ} (samples : Fin N → ℝ) (Eexact : ℝ) : ℝ :=
  (∑ k : Fin N, relEnergyError (samples k) Eexact) / (N : ℝ)

/-- `avgRelEnergyError` is always nonnegative. -/
theorem avgRelEnergyError_nonneg {N : ℕ} (samples : Fin N → ℝ) (Eexact : ℝ) :
    0 ≤ avgRelEnergyError samples Eexact :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ relEnergyError_nonneg (samples k) Eexact)
    (Nat.cast_nonneg N)

/-- Minimum average relative error `ξ = min_{R ∈ s} ε̄_rel(R)` over a nonempty finite set `s` of
Krylov orders (Sec. 3, Eq. (16), `main.tex:456`). -/
noncomputable def minAvgRelEnergyError (s : Finset ℕ) (hs : s.Nonempty)
    (err : ℕ → ℝ) : ℝ :=
  s.inf' hs err

/-- `ξ ≤ ε̄_rel(R)` for every `R ∈ s`, and `0 ≤ ξ` whenever `err` is nonnegative. -/
theorem minAvgRelEnergyError_spec (s : Finset ℕ) (hs : s.Nonempty) (err : ℕ → ℝ) :
    (∀ R ∈ s, minAvgRelEnergyError s hs err ≤ err R) ∧
      ((∀ R ∈ s, 0 ≤ err R) → 0 ≤ minAvgRelEnergyError s hs err) := by
  refine ⟨fun R hR ↦ Finset.inf'_le err hR, fun hnn ↦ ?_⟩
  exact (Finset.le_inf'_iff hs err).mpr hnn

end ErrorMetrics

section IQAEComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Product of `k` operators selected by `f : Fin k → Fin M`. -/
def opTupleProd {M k : ℕ} (U : Fin M → E →ₗ[ℂ] E) (f : Fin k → Fin M) : E →ₗ[ℂ] E :=
  (List.ofFn fun j : Fin k ↦ U (f j)).prod

/-- **IQAE Multinomial Unitary Expansion (Sec. 4, Eqs. (17)–(18), `main.tex:597–600`)**:
If `H = ∑_{i=1}^M c_i U_i`, then for every `k : ℕ`,
`H^k |φ_0⟩ = ∑_{f : Fin k → Fin M} (∏_j c_{f(j)}) (U_{f(0)} ⋯ U_{f(k-1)}) |φ_0⟩`. -/
theorem iqaePow_eq_sum {M : ℕ} (c : Fin M → ℂ) (U : Fin M → E →ₗ[ℂ] E) (φ₀ : E) (k : ℕ) :
    ((∑ i : Fin M, c i • U i) ^ k) φ₀ =
      ∑ f : Fin k → Fin M, (∏ j : Fin k, c (f j)) • opTupleProd U f φ₀ := by
  induction k with
  | zero =>
    simp [opTupleProd]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    let e : (Fin M × (Fin k → Fin M)) ≃ (Fin (k + 1) → Fin M) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        left_inv := fun ⟨a, g⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ by
          ext j
          refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, opTupleProd,
      List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, smul_smul]
    rw [mul_comm]

/-- IQAE spanning set `ℬ_k = ⋃_{r ≤ k} {U_{i_1} ⋯ U_{i_r} |φ_0⟩}` (Sec. 4, `main.tex:602`). -/
def iqaeBasisSet {M : ℕ} (U : Fin M → E →ₗ[ℂ] E) (φ₀ : E) (k : ℕ) : Set E :=
  { ψ | ∃ (r : ℕ) (_hr : r ≤ k) (f : Fin r → Fin M), opTupleProd U f φ₀ = ψ }

/-- Every order-`R` Krylov subspace of `H = ∑_i c_i U_i` is contained in the span of the IQAE
unitary-product basis `ℬ_{R - 1}` (Sec. 4, `main.tex:601–603`). -/
theorem krylovSubspace_le_iqaeSpan {M : ℕ} (c : Fin M → ℂ) (U : Fin M → E →ₗ[ℂ] E) (φ₀ : E)
    (R : ℕ) :
    krylovSubspace (∑ i : Fin M, c i • U i) φ₀ R ≤
      Submodule.span ℂ (iqaeBasisSet U φ₀ (R - 1)) := by
  intro ψ hψ
  obtain ⟨coeffs, rfl⟩ := (mem_krylovSubspace_iff_exists_trialState _ φ₀ R ψ).mp hψ
  rw [trialState_eq_sum]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (coeffs j) ?_
  rw [krylovBasis_apply, iqaePow_eq_sum]
  refine Submodule.sum_mem _ fun f _ ↦ ?_
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨j.1, by omega, f, rfl⟩

end IQAEComparison

end Papers.arxiv_2403_08868
