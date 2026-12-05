module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2411_01420.QuantumOps

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Algorithm 1 Unitary, Exact Quantum Channels, and Joint Measurement Distribution

Formalizes the exact quantum circuit unitary of Algorithm 1 (`main.tex:403-497`), its eigenbasis
block-diagonalization and two-stage Bernoulli factorization (Section 3.2), its Hadamard-basis
phase-kickback mixture identity (Sections 3.4–3.5), and the exact $m$-round sequential measurement
PMF (`Algorithm 1`, `main.tex:450-464`) of Pulkit Sinha, *Dimension Independent and
Computationally Efficient Shadow Tomography* (`arXiv:2411.01420`).

## Main definitions

- `rademacherSum`: sum of Rademacher $\pm 1$ signs $\lambda(x) = \sum_{s=1}^k (-1)^{x_s}$
  (`main.tex:500`).
- `algoUnitary`: Algorithm 1 joint unitary
  $\exp(-i \frac{\pi}{6n} (\sum_{r=1}^n M_{(r)}) \otimes (\sum_{s=1}^k X_{(s)}))$
  (`main.tex:422,478`).
- `psiZeroPow`, `phaseKickbackUnitary`, `phaseKickback`, `perturbedState`: ancilla product state
  and Hadamard-basis phase-kickback evolution (`main.tex:457,490,555-556`).
- `roundInstrument`, `roundChannel`, `seqInstrument`, `seqChannel`: per-round and sequential
  $m$-round quantum instruments and reduced channels (`main.tex:457-460,481`).
- `eigenProb`, `eigenPMF`, `thetaOfEigen`, `rotXBernoulliPMF`: eigenbasis readout primitives.
- `algorithm1SinglePMF`, `algorithm1PMF`, `fracOnes`, `algorithm1Estimate`: exact single-round and
  sequential $m$-round measurement PMFs and shadow estimator $\frac{6}{\pi}\arcsin(\sqrt{\mu}) - 1$
  (`main.tex:428,450-464`).

## Main results

- `algoUnitary_eq_conj_diagonal`, `algoUnitary_hadamard_block`, `algoUnitary_eigen_block`:
  exact spectral, Hadamard-basis, and $M$-eigenbasis block-diagonalizations of `algoUnitary`.
- `roundChannel_tensorPow`: exact Hadamard-basis phase-kickback mixture identity
  (`main.tex:481-491`).
- `algorithm1SinglePMF_eq_bind_eigen`: exact two-stage eigenbasis + Bernoulli factorization for
  single-POVM estimation (`main.tex:436-442`).
- `algorithm1PMF_map_eval`: exact $i$-th marginal of sequential Algorithm 1 equals the uniform
  phase-kickback mixture of single-POVM estimations (`main.tex:472-496,553-557`).
-/

public section

noncomputable section

open Cslib.Quantum Matrix
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder

namespace Papers.arxiv_2411_01420

section Algorithm1Basic

/-- Sum of Rademacher $\pm 1$ signs of a bitstring $x \in \{0, 1\}^k$
(`false` $\mapsto +1$, `true` $\mapsto -1$, matching eigenvalues of Pauli $X$ on
$|+\rangle, |-\rangle$, `main.tex:245,500`). -/
def rademacherSum {k : ℕ} (x : Fin k → Bool) : ℝ :=
  ∑ s : Fin k, if x s then (-1 : ℝ) else 1

theorem rademacherSum_eq_sum {k : ℕ} (x : Fin k → Bool) :
    rademacherSum x = ∑ s : Fin k, if x s then (-1 : ℝ) else 1 := by
  rw [rademacherSum]

theorem rademacherSum_zero (x : Fin 0 → Bool) : rademacherSum x = 0 := by
  simp [rademacherSum]

/-- Initial $k$-qubit ancilla density matrix $|\psi_0\rangle\langle\psi_0|^{\otimes k}$
(`main.tex:457`). -/
def psiZeroPow (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  tensorPow k (Cslib.Quantum.pureState psiZero)

theorem psiZeroPow_eq_tensorPow (k : ℕ) :
    psiZeroPow k = tensorPow k (Cslib.Quantum.pureState psiZero) := by
  rw [psiZeroPow]

theorem isDensityMatrix_psiZeroPow (k : ℕ) : IsDensityMatrix (psiZeroPow k) :=
  isDensityMatrix_tensorPow k (Cslib.Quantum.isDensityMatrix_pureState norm_psiZero)

/-- Single-qubit computational-basis outcome PMF for $R_X(\theta)|0\rangle$ (`main.tex:442`). -/
def rotXBernoulliPMF (θ : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then Real.sin (θ / 2) ^ 2 else Real.cos (θ / 2) ^ 2))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Real.sin_sq_add_cos_sq,
        ENNReal.ofReal_one])

theorem rotXBernoulliPMF_apply (θ : ℝ) (b : Bool) :
    rotXBernoulliPMF θ b =
      ENNReal.ofReal (if b then Real.sin (θ / 2) ^ 2 else Real.cos (θ / 2) ^ 2) := by
  rw [rotXBernoulliPMF, PMF.ofFintype_apply]

/-- Fraction $\mu \in [0, 1]$ of `true` (`1`) outcomes in a $k$-bit measurement (`main.tex:428`). -/
def fracOnes {k : ℕ} (b : Fin k → Bool) : ℝ :=
  (∑ s : Fin k, if b s then (1 : ℝ) else 0) / (k : ℝ)

theorem fracOnes_eq_sum_div {k : ℕ} (b : Fin k → Bool) :
    fracOnes b = (∑ s : Fin k, if b s then (1 : ℝ) else 0) / (k : ℝ) := by
  rw [fracOnes]

/-- Algorithm 1 classical shadow estimator $\frac{6}{\pi}\arcsin(\sqrt{\mu}) - 1$
(`main.tex:428,461`). -/
def algorithm1Estimate {k : ℕ} (b : Fin k → Bool) : ℝ :=
  (6 / Real.pi) * Real.arcsin (Real.sqrt (fracOnes b)) - 1

theorem algorithm1Estimate_eq_arcsin {k : ℕ} (b : Fin k → Bool) :
    algorithm1Estimate b = (6 / Real.pi) * Real.arcsin (Real.sqrt (fracOnes b)) - 1 := by
  rw [algorithm1Estimate]

end Algorithm1Basic

section Algorithm1Channel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Algorithm 1 joint unitary on $n$ copies of $\rho$ and $k$ ancilla qubits (`main.tex:422,478`):
$U(M, n, k) = \exp(-i \frac{\pi}{6n} (\sum_{r=1}^n M_{(r)}) \otimes (\sum_{s=1}^k X_{(s)}))$. -/
def algoUnitary (M : Matrix ι ι ℂ) (n k : ℕ) :
    Matrix ((Fin n → ι) × (Fin k → Bool)) ((Fin n → ι) × (Fin k → Bool)) ℂ :=
  NormedSpace.exp
    ((-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ)) •
      (sumSingleFactor n M ⊗ₖ sumSingleFactor k pauliX))

/-- Phase-kickback unitary on a single copy of $\rho$:
$V_{M, n}(\lambda) = \exp(-i \frac{\pi \lambda}{6n} M)$ (`main.tex:488-490`). -/
def phaseKickbackUnitary (M : Matrix ι ι ℂ) (n : ℕ) (lam : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * ((Real.pi * lam / (6 * (n : ℝ)) : ℝ) : ℂ)) • M)

theorem phaseKickbackUnitary_eq_exp (M : Matrix ι ι ℂ) (n : ℕ) (lam : ℝ) :
    phaseKickbackUnitary M n lam =
      NormedSpace.exp ((-Complex.I * ((Real.pi * lam / (6 * (n : ℝ)) : ℝ) : ℂ)) • M) := by
  rw [phaseKickbackUnitary]

/-- Phase-kickback single-copy state update
$\rho \mapsto e^{-i \frac{\pi\lambda}{6n} M} \rho e^{i \frac{\pi\lambda}{6n} M}$
(`main.tex:490,556`). -/
def phaseKickback (M : Matrix ι ι ℂ) (n : ℕ) (lam : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  phaseKickbackUnitary M n lam * ρ * (phaseKickbackUnitary M n lam)ᴴ

theorem phaseKickback_eq_conj (M : Matrix ι ι ℂ) (n : ℕ) (lam : ℝ) (ρ : Matrix ι ι ℂ) :
    phaseKickback M n lam ρ =
      phaseKickbackUnitary M n lam * ρ * (phaseKickbackUnitary M n lam)ᴴ := by
  rw [phaseKickback]

theorem phaseKickbackUnitary_mem_unitaryGroup {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (n : ℕ) (lam : ℝ) :
    phaseKickbackUnitary M n lam ∈ Matrix.unitaryGroup ι ℂ := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseKickbackUnitary,
    ← Matrix.exp_conjTranspose, conjTranspose_smul, hM.eq]
  have hstar : star (-Complex.I * ((Real.pi * lam / (6 * (n : ℝ)) : ℝ) : ℂ)) =
      -(-Complex.I * ((Real.pi * lam / (6 * (n : ℝ)) : ℝ) : ℂ)) := by
    simp
  rw [hstar, neg_smul, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
    add_neg_cancel, NormedSpace.exp_zero]

theorem isDensityMatrix_phaseKickback {ρ M : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hM : M.IsHermitian) (n : ℕ) (lam : ℝ) :
    IsDensityMatrix (phaseKickback M n lam ρ) :=
  hρ.conj_unitary (phaseKickbackUnitary_mem_unitaryGroup hM n lam)

/-- Full diagonalization of `algoUnitary M n k` in the eigenbasis of $M^{\otimes n}$ tensored
with the $k$-qubit Hadamard basis. -/
theorem algoUnitary_eq_conj_diagonal {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n k : ℕ) :
    let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
    let U_B := tensorPow k hadamardMat
    let U := U_A ⊗ₖ U_B
    algoUnitary M n k = U * Matrix.diagonal (fun p : (Fin n → ι) × (Fin k → Bool) ↦
      Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
        ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ))) * Uᴴ := by
  intro U_A U_B U
  have hUA : U_A ∈ Matrix.unitaryGroup (Fin n → ι) ℂ :=
    tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2
  have hUB : U_B ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ :=
    tensorPow_mem_unitaryGroup k hadamardMat_mem_unitaryGroup
  have hUA_mul : U_A * U_Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUA
  have hUB_mul : U_B * U_Bᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUB
  have hU_mul : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hUA_mul, hUB_mul, Matrix.one_kronecker_one]
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨Uᴴ, hU_mul⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul
  have hM_spec : M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun a ↦ (hM.eigenvalues a : ℂ)) *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hA_conj : sumSingleFactor n M =
      U_A * Matrix.diagonal (fun f : Fin n → ι ↦
        ((∑ r : Fin n, hM.eigenvalues (f r) : ℝ) : ℂ)) * U_Aᴴ := by
    conv_lhs => rw [hM_spec]
    rw [← sumSingleFactor_conj_tensorPow n hM.eigenvectorUnitary.2, sumSingleFactor_diagonal]
    congr 2; ext f g; by_cases hfg : f = g <;> simp [hfg]
  have hB_conj : sumSingleFactor k pauliX =
      U_B * Matrix.diagonal (fun x : Fin k → Bool ↦ (rademacherSum x : ℂ)) * U_Bᴴ := by
    have hX : pauliX = hadamardMat * pauliZ * hadamardMatᴴ := by
      rw [isHermitian_hadamardMat.eq]; exact pauliX_eq_hadamard_conj_pauliZ
    conv_lhs => rw [hX]
    rw [← sumSingleFactor_conj_tensorPow k hadamardMat_mem_unitaryGroup, pauliZ_eq_diagonal,
      sumSingleFactor_diagonal]
    congr 2
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq, rademacherSum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by cases x s <;> simp
    · simp [hxy]
  have hkron : (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ)) •
      (sumSingleFactor n M ⊗ₖ sumSingleFactor k pauliX) =
      U * Matrix.diagonal (fun p : (Fin n → ι) × (Fin k → Bool) ↦
        -Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
          ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ)) * U⁻¹ := by
    rw [hU_inv, hA_conj, hB_conj]
    have h1 : ((U_A * Matrix.diagonal (fun f : Fin n → ι ↦
          ((∑ r : Fin n, hM.eigenvalues (f r) : ℝ) : ℂ)) * U_Aᴴ) ⊗ₖ
        (U_B * Matrix.diagonal (fun x : Fin k → Bool ↦ (rademacherSum x : ℂ)) * U_Bᴴ)) =
      U * (Matrix.diagonal (fun f : Fin n → ι ↦
          ((∑ r : Fin n, hM.eigenvalues (f r) : ℝ) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun x : Fin k → Bool ↦ (rademacherSum x : ℂ))) * Uᴴ := by
      simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [h1, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
    by_cases h1 : f₁ = f₂ <;> by_cases h2 : x₁ = x₂ <;>
      simp [h1, h2, Matrix.kroneckerMap_apply, mul_assoc]
  rw [algoUnitary, hkron, Matrix.exp_conj _ _ hU_unit, hU_inv, Matrix.exp_diagonal]
  congr 2
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
    exact (Complex.exp_eq_exp_ℂ).symm ▸ rfl
  · simp [hpq]

theorem algoUnitary_mem_unitaryGroup {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n k : ℕ) :
    algoUnitary M n k ∈ Matrix.unitaryGroup ((Fin n → ι) × (Fin k → Bool)) ℂ := by
  rw [algoUnitary_eq_conj_diagonal hM n k]
  let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  let U_B := tensorPow k hadamardMat
  let U := U_A ⊗ₖ U_B
  have hUA_mul : U_A * U_Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2)
  have hUB_mul : U_B * U_Bᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (tensorPow_mem_unitaryGroup k hadamardMat_mem_unitaryGroup)
  have hU : U ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hUA_mul, hUB_mul, Matrix.one_kronecker_one]
  have hD : Matrix.diagonal (fun p : (Fin n → ι) × (Fin k → Bool) ↦
      Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
        ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ))) ∈
      Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have hre : -Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ) +
          (starRingEnd ℂ) (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ)) = 0 := by
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hre, Complex.exp_zero]
    · simp [hpq]
  have hUh : Uᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hD) hUh

/-- Hadamard block-diagonalization of `algoUnitary M n k` (`main.tex:483-489`):
conjugating register $B$ by `H^⊗k` turns `algoUnitary M n k` into the block-diagonal operator
with `x`-block equal to `(phaseKickbackUnitary M n (rademacherSum x))^⊗n`. -/
theorem algoUnitary_hadamard_block {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n k : ℕ)
    (f g : Fin n → ι) (x y : Fin k → Bool) :
    (((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ tensorPow k hadamardMat) *
        algoUnitary M n k *
        ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ tensorPow k hadamardMat)) (f, x) (g, y) =
      if x = y then tensorPow n (phaseKickbackUnitary M n (rademacherSum x)) f g else 0 := by
  let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  let U_B := tensorPow k hadamardMat
  have hUB_herm : U_Bᴴ = U_B := by
    rw [tensorPow_conjTranspose, isHermitian_hadamardMat.eq]
  have hUB_sq : U_B * U_B = 1 := by
    rw [tensorPow_mul, hadamardMat_mul_self, tensorPow_one]
  rw [algoUnitary_eq_conj_diagonal hM n k]
  have hconj : ((1 ⊗ₖ U_B) * ((U_A ⊗ₖ U_B) *
      Matrix.diagonal (fun p : (Fin n → ι) × (Fin k → Bool) ↦
        Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
          ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ))) *
      (U_A ⊗ₖ U_B)ᴴ) * (1 ⊗ₖ U_B)) =
      (U_A ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
        Matrix.diagonal (fun p : (Fin n → ι) × (Fin k → Bool) ↦
          Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ))) *
      (U_Aᴴ ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, hUB_herm]
    have hL : (1 ⊗ₖ U_B) * (U_A ⊗ₖ U_B) = U_A ⊗ₖ 1 := by
      rw [← Matrix.mul_kronecker_mul, one_mul, hUB_sq]
    have hR : (U_Aᴴ ⊗ₖ U_B) * (1 ⊗ₖ U_B) = U_Aᴴ ⊗ₖ 1 := by
      rw [← Matrix.mul_kronecker_mul, mul_one, hUB_sq]
    simp only [Matrix.mul_assoc]
    rw [hR]
    simp only [← Matrix.mul_assoc]
    rw [hL]
  rw [hconj, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hsum : (∑ p : (Fin n → ι) × (Fin k → Bool),
        U_A f p.1 * (if x = p.2 then 1 else 0) *
          Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ)) *
          (U_Aᴴ p.1 g * (if p.2 = x then 1 else 0))) =
        (U_A * Matrix.diagonal (fun a : Fin n → ι ↦
          Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (a r) : ℝ) : ℂ) * (rademacherSum x : ℂ))) * U_Aᴴ)
          f g := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.mul_diagonal]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [hzx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    have hpk : tensorPow n (phaseKickbackUnitary M n (rademacherSum x)) =
        U_A * Matrix.diagonal (fun a : Fin n → ι ↦
          Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (a r) : ℝ) : ℂ) * (rademacherSum x : ℂ))) * U_Aᴴ := by
      let c : ℂ := -Complex.I * ((Real.pi * rademacherSum x / (6 * (n : ℝ)) : ℝ) : ℂ)
      rw [phaseKickbackUnitary, ← exp_smul_sumSingleFactor n hM c]
      have hUA_mul : U_A * U_Aᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2)
      have hUA_unit : IsUnit U_A := isUnit_iff_exists_inv.mpr ⟨U_Aᴴ, hUA_mul⟩
      have hUA_inv : U_A⁻¹ = U_Aᴴ := Matrix.inv_eq_right_inv hUA_mul
      have hM_spec : M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun a ↦ (hM.eigenvalues a : ℂ)) *
          (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        have h := hM.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h
        exact h
      have hcM : c • sumSingleFactor n M =
          U_A * Matrix.diagonal (fun a : Fin n → ι ↦
            -Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
              ((∑ r : Fin n, hM.eigenvalues (a r) : ℝ) : ℂ) * (rademacherSum x : ℂ)) *
            U_A⁻¹ := by
        rw [hUA_inv]
        conv_lhs => rw [hM_spec]
        rw [← sumSingleFactor_conj_tensorPow n hM.eigenvectorUnitary.2, sumSingleFactor_diagonal,
          ← smul_mul_assoc, ← mul_smul_comm]
        congr 2
        ext a₁ a₂
        by_cases ha : a₁ = a₂
        · subst ha
          simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, c,
            Complex.ofReal_sum]
          push_cast
          ring
        · simp [ha]
      rw [hcM, Matrix.exp_conj _ _ hUA_unit, hUA_inv, Matrix.exp_diagonal]
      congr 2
      ext a₁ a₂
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
        exact (Complex.exp_eq_exp_ℂ).symm ▸ rfl
      · simp [ha]
    rw [hpk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases h1 : x = p.2
    · have h2 : p.2 ≠ y := h1 ▸ hxy
      simp [h2]
    · simp [h1]

/-- $M$-eigenbasis block-diagonalization of `algoUnitary M n k` (`main.tex:436-439`):
conjugating register $A$ by `U_M^⊗n` turns `algoUnitary M n k` into the block-diagonal operator
with `a`-block equal to `(rotX (π / (3n) * ∑ r, α (a r)))^⊗k`. -/
theorem algoUnitary_eigen_block {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n k : ℕ)
    (a a' : Fin n → ι) (b b' : Fin k → Bool) :
    (((tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ ⊗ₖ
          (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
        algoUnitary M n k *
        (tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ) ⊗ₖ
          (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))) (a, b) (a', b') =
      if a = a' then
        tensorPow k (rotX (Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (a r))) b b'
      else 0 := by
  let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  let U_B := tensorPow k hadamardMat
  have hUA : U_A ∈ Matrix.unitaryGroup (Fin n → ι) ℂ :=
    tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2
  have hUAh_mul : U_Aᴴ * U_A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUA
  rw [algoUnitary_eq_conj_diagonal hM n k]
  have hconj : ((U_Aᴴ ⊗ₖ 1) * ((U_A ⊗ₖ U_B) *
      Matrix.diagonal (fun p : (Fin n → ι) × (Fin k → Bool) ↦
        Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
          ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ))) *
      (U_A ⊗ₖ U_B)ᴴ) * (U_A ⊗ₖ 1)) =
      ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ U_B) *
        Matrix.diagonal (fun p : (Fin n → ι) × (Fin k → Bool) ↦
          Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ))) *
      ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ U_Bᴴ) := by
    rw [Matrix.conjTranspose_kronecker]
    have hL : (U_Aᴴ ⊗ₖ 1) * (U_A ⊗ₖ U_B) = 1 ⊗ₖ U_B := by
      rw [← Matrix.mul_kronecker_mul, hUAh_mul, one_mul]
    have hR : (U_Aᴴ ⊗ₖ U_Bᴴ) * (U_A ⊗ₖ 1) = 1 ⊗ₖ U_Bᴴ := by
      rw [← Matrix.mul_kronecker_mul, hUAh_mul, mul_one]
    simp only [Matrix.mul_assoc]
    rw [hR]
    simp only [← Matrix.mul_assoc]
    rw [hL]
  rw [hconj, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases haa' : a = a'
  · subst haa'
    simp only [↓reduceIte]
    have hsum : (∑ p : (Fin n → ι) × (Fin k → Bool),
        (if a = p.1 then 1 else 0) * U_B b p.2 *
          Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) * (rademacherSum p.2 : ℂ)) *
          ((if p.1 = a then 1 else 0) * U_Bᴴ p.2 b')) =
        (U_B * Matrix.diagonal (fun x : Fin k → Bool ↦
          Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (a r) : ℝ) : ℂ) * (rademacherSum x : ℂ))) * U_Bᴴ)
          b b' := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
      simp_rw [Matrix.mul_diagonal]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    set θ : ℝ := Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (a r)
    have hrot : tensorPow k (rotX θ) =
        U_B * Matrix.diagonal (fun x : Fin k → Bool ↦
          Complex.exp (-Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
            ((∑ r : Fin n, hM.eigenvalues (a r) : ℝ) : ℂ) * (rademacherSum x : ℂ))) * U_Bᴴ := by
      rw [rotX_eq_exp, ← exp_smul_sumSingleFactor k isHermitian_pauliX]
      have hUB_mul : U_B * U_Bᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (tensorPow_mem_unitaryGroup k hadamardMat_mem_unitaryGroup)
      have hUB_unit : IsUnit U_B := isUnit_iff_exists_inv.mpr ⟨U_Bᴴ, hUB_mul⟩
      have hUB_inv : U_B⁻¹ = U_Bᴴ := Matrix.inv_eq_right_inv hUB_mul
      have hX_spec : pauliX = hadamardMat * pauliZ * hadamardMatᴴ := by
        rw [isHermitian_hadamardMat.eq]; exact pauliX_eq_hadamard_conj_pauliZ
      have hcX : (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • sumSingleFactor k pauliX =
          U_B * Matrix.diagonal (fun x : Fin k → Bool ↦
            -Complex.I * ((Real.pi / (6 * (n : ℝ)) : ℝ) : ℂ) *
              ((∑ r : Fin n, hM.eigenvalues (a r) : ℝ) : ℂ) * (rademacherSum x : ℂ)) * U_B⁻¹ := by
        rw [hUB_inv]
        conv_lhs => rw [hX_spec]
        rw [← sumSingleFactor_conj_tensorPow k hadamardMat_mem_unitaryGroup, pauliZ_eq_diagonal,
          sumSingleFactor_diagonal, ← smul_mul_assoc, ← mul_smul_comm]
        congr 2
        ext x₁ x₂
        by_cases hx : x₁ = x₂
        · subst hx
          simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, θ, rademacherSum]
          have hsum_cast : (∑ s : Fin k, if x₁ s then (-1 : ℂ) else 1) =
              ((∑ s : Fin k, if x₁ s then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun s _ ↦ by cases x₁ s <;> simp
          rw [hsum_cast]
          push_cast
          ring
        · simp [hx]
      rw [hcX, Matrix.exp_conj _ _ hUB_unit, hUB_inv, Matrix.exp_diagonal]
      congr 2
      ext x₁ x₂
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
        exact (Complex.exp_eq_exp_ℂ).symm ▸ rfl
      · simp [hx]
    rw [hrot]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (haa' h).elim)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases h1 : a = p.1
    · have h2 : p.1 ≠ a' := h1 ▸ haa'
      simp [h2]
    · simp [h1]

/-- Exact unnormalized post-measurement state of register $A$ in one round of Algorithm 1
upon measuring the $k$ ancilla qubits in the computational basis and obtaining bitstring `b`
(`main.tex:457-460`). -/
def roundInstrument (M : Matrix ι ι ℂ) (n k : ℕ) (b : Fin k → Bool)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ((algoUnitary M n k * (σ ⊗ₖ psiZeroPow k) * (algoUnitary M n k)ᴴ).submatrix
    (fun f ↦ (f, b)) (fun g ↦ (g, b)))

theorem roundInstrument_eq_submatrix (M : Matrix ι ι ℂ) (n k : ℕ) (b : Fin k → Bool)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    roundInstrument M n k b σ =
      ((algoUnitary M n k * (σ ⊗ₖ psiZeroPow k) * (algoUnitary M n k)ᴴ).submatrix
        (fun f ↦ (f, b)) (fun g ↦ (g, b))) := by
  rw [roundInstrument]

/-- Exact reduced quantum channel on register $A$ for one round of Algorithm 1 when the $k$
ancilla qubits are traced out (`main.tex:481`). -/
def roundChannel (M : Matrix ι ι ℂ) (n k : ℕ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Cslib.Quantum.partialTraceRight (algoUnitary M n k * (σ ⊗ₖ psiZeroPow k) * (algoUnitary M n k)ᴴ)

theorem sum_roundInstrument_eq_roundChannel (M : Matrix ι ι ℂ) (n k : ℕ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    ∑ b : Fin k → Bool, roundInstrument M n k b σ = roundChannel M n k σ := by
  rw [roundChannel, Cslib.Quantum.partialTraceRight_eq_sum_submatrix]
  rfl

theorem roundInstrument_add (M : Matrix ι ι ℂ) (n k : ℕ) (b : Fin k → Bool)
    (σ₁ σ₂ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    roundInstrument M n k b (σ₁ + σ₂) =
      roundInstrument M n k b σ₁ + roundInstrument M n k b σ₂ := by
  ext f g
  simp [roundInstrument, Matrix.add_kronecker, mul_add, add_mul]

theorem roundInstrument_smul (M : Matrix ι ι ℂ) (n k : ℕ) (b : Fin k → Bool) (c : ℂ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    roundInstrument M n k b (c • σ) = c • roundInstrument M n k b σ := by
  ext f g
  simp [roundInstrument, Matrix.smul_kronecker]

theorem roundInstrument_sum {α : Type*} (s : Finset α) (M : Matrix ι ι ℂ) (n k : ℕ)
    (b : Fin k → Bool) (σ : α → Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    roundInstrument M n k b (∑ a ∈ s, σ a) = ∑ a ∈ s, roundInstrument M n k b (σ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext f g; simp [roundInstrument]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, roundInstrument_add, ih, Finset.sum_insert ha]

theorem roundChannel_add (M : Matrix ι ι ℂ) (n k : ℕ)
    (σ₁ σ₂ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    roundChannel M n k (σ₁ + σ₂) = roundChannel M n k σ₁ + roundChannel M n k σ₂ := by
  simp only [← sum_roundInstrument_eq_roundChannel, roundInstrument_add, Finset.sum_add_distrib]

theorem roundChannel_smul (M : Matrix ι ι ℂ) (n k : ℕ) (c : ℂ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    roundChannel M n k (c • σ) = c • roundChannel M n k σ := by
  simp only [← sum_roundInstrument_eq_roundChannel, roundInstrument_smul, Finset.smul_sum]

theorem roundChannel_sum {α : Type*} (s : Finset α) (M : Matrix ι ι ℂ) (n k : ℕ)
    (σ : α → Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    roundChannel M n k (∑ a ∈ s, σ a) = ∑ a ∈ s, roundChannel M n k (σ a) := by
  rw [← sum_roundInstrument_eq_roundChannel]
  simp_rw [roundInstrument_sum]
  rw [Finset.sum_comm]
  simp only [sum_roundInstrument_eq_roundChannel]

theorem posSemidef_roundInstrument (M : Matrix ι ι ℂ) (n k : ℕ) (b : Fin k → Bool)
    {σ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hσ : σ.PosSemidef) :
    (roundInstrument M n k b σ).PosSemidef := by
  have hprod : (σ ⊗ₖ psiZeroPow k).PosSemidef :=
    hσ.kronecker (isDensityMatrix_psiZeroPow k).posSemidef
  have hconj : (algoUnitary M n k * (σ ⊗ₖ psiZeroPow k) * (algoUnitary M n k)ᴴ).PosSemidef :=
    hprod.mul_mul_conjTranspose_same (algoUnitary M n k)
  exact hconj.submatrix (fun f ↦ (f, b))

theorem trace_roundChannel {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n k : ℕ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (roundChannel M n k σ).trace = σ.trace := by
  have hUhU : (algoUnitary M n k)ᴴ * algoUnitary M n k = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (algoUnitary_mem_unitaryGroup hM n k)
  rw [roundChannel, Cslib.Quantum.trace_partialTraceRight, Matrix.trace_mul_cycle,
    hUhU, one_mul, Matrix.trace_kronecker, (isDensityMatrix_psiZeroPow k).trace_eq_one, mul_one]

theorem trace_roundInstrument_nonneg (M : Matrix ι ι ℂ) (n k : ℕ) (b : Fin k → Bool)
    {σ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hσ : σ.PosSemidef) :
    0 ≤ ((roundInstrument M n k b σ).trace).re := by
  have hpsd := posSemidef_roundInstrument M n k b hσ
  have htr : 0 ≤ (roundInstrument M n k b σ).trace := by
    simpa [Matrix.mul_one] using
      Matrix.PosSemidef.trace_mul_nonneg hpsd Matrix.PosSemidef.one
  exact (Complex.le_def.mp htr).1

/-- Key Quantum Identity 2 (`sec_perturbation` + `sec_eigen_dist`, `main.tex:481-500`):
for any density matrix `ρ`, the reduced state of $n$ copies after one Algorithm 1 round equals
the uniform mixture over $x \in \{0, 1\}^k$ of the phase-kickback $n$-copy product states
$(e^{-i \frac{\pi\lambda(x)}{6n} M} \rho e^{i \frac{\pi\lambda(x)}{6n} M})^{\otimes n}$. -/
theorem roundChannel_tensorPow {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n k : ℕ)
    (ρ : Matrix ι ι ℂ) :
    roundChannel M n k (tensorPow n ρ) =
      (((2 : ℝ) ^ k)⁻¹ : ℂ) •
        ∑ x : Fin k → Bool, tensorPow n (phaseKickback M n (rademacherSum x) ρ) := by
  let U_B : Matrix (Fin k → Bool) (Fin k → Bool) ℂ := tensorPow k hadamardMat
  have hUB_herm : U_Bᴴ = U_B := by
    rw [tensorPow_conjTranspose, isHermitian_hadamardMat.eq]
  have hUB_sq : U_B * U_B = 1 := by
    rw [tensorPow_mul, hadamardMat_mul_self, tensorPow_one]
  let W : Matrix ((Fin n → ι) × (Fin k → Bool)) ((Fin n → ι) × (Fin k → Bool)) ℂ :=
    (1 ⊗ₖ U_B) * algoUnitary M n k * (1 ⊗ₖ U_B)
  have hpt_inv : ∀ X : Matrix ((Fin n → ι) × (Fin k → Bool)) ((Fin n → ι) × (Fin k → Bool)) ℂ,
      Cslib.Quantum.partialTraceRight ((1 ⊗ₖ U_B) * X * (1 ⊗ₖ U_B)) =
        Cslib.Quantum.partialTraceRight X := fun X ↦ by
    ext f g
    simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hL : ∀ x : Fin k → Bool,
        (∑ p : (Fin n → ι) × (Fin k → Bool),
          (∑ q : (Fin n → ι) × (Fin k → Bool),
            (if f = q.1 then 1 else 0) * U_B x q.2 * X q p) *
            ((if p.1 = g then 1 else 0) * U_B p.2 x)) =
        ∑ y : Fin k → Bool, ∑ z : Fin k → Bool,
          U_B x y * X (f, y) (g, z) * U_B z x := fun x ↦ by
      rw [Fintype.sum_prod_type_right]
      simp_rw [Fintype.sum_prod_type_right]
      have hcollapse : ∀ z : Fin k → Bool,
          (∑ a : Fin n → ι,
            (∑ y : Fin k → Bool, ∑ c : Fin n → ι,
              (if f = c then 1 else 0) * U_B x y * X (c, y) (a, z)) *
              ((if a = g then 1 else 0) * U_B z x)) =
          ∑ y : Fin k → Bool, U_B x y * X (f, y) (g, z) * U_B z x := fun z ↦ by
        rw [Finset.sum_eq_single g]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single f]
          · simp
          · intro c _ hcf; simp [Ne.symm hcf]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ hag; simp [hag]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hcollapse]
      rw [Finset.sum_comm]
    simp_rw [hL]
    rw [Finset.sum_comm]
    have h_inner : ∀ y : Fin k → Bool,
        (∑ x : Fin k → Bool, ∑ z : Fin k → Bool, U_B x y * X (f, y) (g, z) * U_B z x) =
        X (f, y) (g, y) := fun y ↦ by
      rw [Finset.sum_comm]
      have hz : ∀ z : Fin k → Bool,
          (∑ x : Fin k → Bool, U_B x y * X (f, y) (g, z) * U_B z x) =
          X (f, y) (g, z) * (U_B * U_B) z y := fun z ↦ by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      simp_rw [hz, hUB_sq, Matrix.one_apply]
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hzy; simp [hzy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h_inner]
  rw [roundChannel, ← hpt_inv]
  have hstate : (1 ⊗ₖ U_B) *
      (algoUnitary M n k * (tensorPow n ρ ⊗ₖ psiZeroPow k) * (algoUnitary M n k)ᴴ) * (1 ⊗ₖ U_B) =
      W * (tensorPow n ρ ⊗ₖ (U_B * psiZeroPow k * U_B)) * Wᴴ := by
    have h1 : (1 ⊗ₖ U_B) * (1 ⊗ₖ U_B) =
        (1 : Matrix ((Fin n → ι) × (Fin k → Bool)) ((Fin n → ι) × (Fin k → Bool)) ℂ) := by
      rw [← Matrix.mul_kronecker_mul, one_mul, hUB_sq, Matrix.one_kronecker_one]
    have hWh : Wᴴ = (1 ⊗ₖ U_B) * (algoUnitary M n k)ᴴ * (1 ⊗ₖ U_B) := by
      simp only [W, conjTranspose_mul, Matrix.conjTranspose_kronecker, conjTranspose_one, hUB_herm,
        Matrix.mul_assoc]
    have hmid : tensorPow n ρ ⊗ₖ (U_B * psiZeroPow k * U_B) =
        (1 ⊗ₖ U_B) * (tensorPow n ρ ⊗ₖ psiZeroPow k) * (1 ⊗ₖ U_B) := by
      simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one]
    rw [hWh, hmid]
    have h1' : (1 ⊗ₖ U_B) * ((1 ⊗ₖ U_B) * (tensorPow n ρ ⊗ₖ psiZeroPow k)) =
        tensorPow n ρ ⊗ₖ psiZeroPow k := by
      rw [← Matrix.mul_assoc, h1, one_mul]
    have h2' : (1 ⊗ₖ U_B) * ((1 ⊗ₖ U_B) * (algoUnitary M n k)ᴴ) = (algoUnitary M n k)ᴴ := by
      rw [← Matrix.mul_assoc, h1, one_mul]
    calc
      (1 ⊗ₖ U_B) * (algoUnitary M n k * (tensorPow n ρ ⊗ₖ psiZeroPow k) * (algoUnitary M n k)ᴴ) *
          (1 ⊗ₖ U_B)
        = (1 ⊗ₖ U_B) * algoUnitary M n k *
            ((1 ⊗ₖ U_B) * ((1 ⊗ₖ U_B) * (tensorPow n ρ ⊗ₖ psiZeroPow k))) *
            ((1 ⊗ₖ U_B) * ((1 ⊗ₖ U_B) * (algoUnitary M n k)ᴴ)) * (1 ⊗ₖ U_B) := by
          rw [h1', h2']
          simp only [Matrix.mul_assoc]
      _ = W * ((1 ⊗ₖ U_B) * (tensorPow n ρ ⊗ₖ psiZeroPow k) * (1 ⊗ₖ U_B)) *
            ((1 ⊗ₖ U_B) * (algoUnitary M n k)ᴴ * (1 ⊗ₖ U_B)) := by
          simp only [W, Matrix.mul_assoc]
  rw [hstate]
  let P_B : Matrix (Fin k → Bool) (Fin k → Bool) ℂ := U_B * psiZeroPow k * U_B
  change Cslib.Quantum.partialTraceRight (W * (tensorPow n ρ ⊗ₖ P_B) * Wᴴ) = _
  have hdiag_psi : ∀ x : Fin k → Bool,
      P_B x x = (((2 : ℝ) ^ k)⁻¹ : ℂ) := fun x ↦ by
    have hfactor : P_B =
        tensorPow k (hadamardMat * Cslib.Quantum.pureState psiZero * hadamardMat) := by
      simp only [P_B, U_B, psiZeroPow, tensorPow_mul]
    rw [hfactor, tensorPow_apply]
    simp_rw [hadamard_pureState_psiZero_hadamard_diag]
    simp [Finset.prod_const]
  ext f g
  simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hW_apply : ∀ (a c : Fin n → ι) (y z : Fin k → Bool),
      W (a, y) (c, z) =
        if y = z then tensorPow n (phaseKickbackUnitary M n (rademacherSum y)) a c else 0 :=
    fun a c y z ↦ algoUnitary_hadamard_block hM n k a c y z
  have hWh_apply : ∀ (a c : Fin n → ι) (y z : Fin k → Bool),
      Wᴴ (a, y) (c, z) =
        if y = z then (tensorPow n (phaseKickbackUnitary M n (rademacherSum y)))ᴴ a c else 0 :=
    fun a c y z ↦ by
      rw [Matrix.conjTranspose_apply, hW_apply]
      by_cases hyz : y = z
      · subst hyz; simp [Matrix.conjTranspose_apply]
      · simp [hyz, Ne.symm hyz]
  have hcol : (W * (tensorPow n ρ ⊗ₖ P_B) * Wᴴ) (f, x) (g, x) =
      P_B x x *
        (tensorPow n (phaseKickbackUnitary M n (rademacherSum x)) * tensorPow n ρ *
          (tensorPow n (phaseKickbackUnitary M n (rademacherSum x)))ᴴ) f g := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type_right]
    simp_rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp only [hW_apply, hWh_apply, ↓reduceIte]
        rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      · intro y _ hyx
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [hW_apply, ite_eq_right_iff.mpr (fun h ↦ (hyx h.symm).elim)]
        simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hzx
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hWh_apply, ite_eq_right_iff.mpr (fun h ↦ (hzx h).elim)]
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcol, hdiag_psi x, tensorPow_conjTranspose, tensorPow_mul, tensorPow_mul, phaseKickback]

/-- Eigenbasis measurement probability of state `ρ` on the $a$-th eigenvector of Hermitian `M`. -/
def eigenProb {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ρ : Matrix ι ι ℂ) (a : ι) : ℝ :=
  (((hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ * (hM.eigenvectorUnitary : Matrix ι ι ℂ)) a a).re

theorem eigenProb_eq {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ρ : Matrix ι ι ℂ) (a : ι) :
    eigenProb hM ρ a =
      (((hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ *
        (hM.eigenvectorUnitary : Matrix ι ι ℂ)) a a).re := by
  rw [eigenProb]

theorem eigenProb_nonneg {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (a : ι) : 0 ≤ eigenProb hM ρ a := by
  have hpsd := hρ.mul_mul_conjTranspose_same (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
  simp only [conjTranspose_conjTranspose] at hpsd
  have hdiag := hpsd.re_dotProduct_nonneg (Pi.single a (1 : ℂ))
  have hval : star (Pi.single a (1 : ℂ)) ⬝ᵥ
      ((((hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ *
        (hM.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ Pi.single a (1 : ℂ))) =
      ((hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ *
        (hM.eigenvectorUnitary : Matrix ι ι ℂ)) a a := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, star_one, one_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Pi.single_eq_of_ne hba]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hval] at hdiag
  exact hdiag

theorem sum_eigenProb {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ∑ a : ι, eigenProb hM ρ a = 1 := by
  have hUUh : (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have htr : (((hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ))).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hUUh, one_mul, hρ.trace_eq_one]
  have hre := congrArg Complex.re htr
  simpa [eigenProb, Matrix.trace] using hre

theorem sum_eigenProb_mul_eigenvalues {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {ρ : Matrix ι ι ℂ} :
    ∑ a : ι, eigenProb hM ρ a * hM.eigenvalues a = expectVal ρ M := by
  have hspec := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let U : Matrix ι ι ℂ := hM.eigenvectorUnitary
  have htr : (M * ρ).trace =
      (Matrix.diagonal (fun a ↦ (hM.eigenvalues a : ℂ)) * (Uᴴ * ρ * U)).trace := by
    conv_lhs => rw [hspec]
    change (U * Matrix.diagonal (fun a ↦ (hM.eigenvalues a : ℂ)) * Uᴴ * ρ).trace = _
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hre := congrArg Complex.re htr
  rw [← expectVal_eq_re_trace] at hre
  rw [hre, Matrix.trace]
  simp only [Complex.re_sum, Matrix.diag_apply, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [eigenProb, U, mul_comm]

/-- Eigenbasis measurement PMF on `ι` for state `ρ` and observable `M`. -/
def eigenPMF {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ρ : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) : PMF ι :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (eigenProb hM ρ a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ eigenProb_nonneg hM hρ.posSemidef a),
      sum_eigenProb hM hρ, ENNReal.ofReal_one])

theorem eigenPMF_apply {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ρ : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) (a : ι) :
    eigenPMF hM ρ hρ a = ENNReal.ofReal (eigenProb hM ρ a) := by
  rw [eigenPMF, PMF.ofFintype_apply]

/-- Rotation angle $\theta(a) = \frac{\pi}{3} + \frac{\pi}{3n}\sum_{r=1}^n \alpha_{a_r}$
(`main.tex:438`). -/
def thetaOfEigen {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n : ℕ) (a : Fin n → ι) : ℝ :=
  Real.pi / 3 + Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (a r)

theorem thetaOfEigen_eq_add {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n : ℕ) (a : Fin n → ι) :
    thetaOfEigen hM n a =
      Real.pi / 3 + Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.eigenvalues (a r) := by
  rw [thetaOfEigen]

/-- Single-POVM ($m=1$) measurement PMF of Algorithm 1 (`main.tex:403-434`). -/
def algorithm1SinglePMF (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Matrix ι ι ℂ) (hM : IsPOVMElement M) (n k : ℕ) : PMF (Fin k → Bool) :=
  PMF.ofFintype
    (fun b ↦ ENNReal.ofReal ((roundInstrument M n k b (tensorPow n ρ)).trace).re)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦
            trace_roundInstrument_nonneg M n k b (isDensityMatrix_tensorPow n hρ).posSemidef),
        ← Complex.re_sum, ← Matrix.trace_sum, sum_roundInstrument_eq_roundChannel,
        trace_roundChannel hM.isHermitian, (isDensityMatrix_tensorPow n hρ).trace_eq_one,
        Complex.one_re, ENNReal.ofReal_one])

/-- Key Quantum Identity 1 (`main.tex:436-442`): the exact single-round Algorithm 1 outcome
distribution equals sampling `a : Fin n → ι` i.i.d. from `eigenPMF hM ρ hρ`, then sampling
`k` i.i.d. Bernoulli bits with success probability `sin²(θ(a) / 2)`. -/
theorem algorithm1SinglePMF_eq_bind_eigen (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Matrix ι ι ℂ) (hM : IsPOVMElement M) (n k : ℕ) :
    algorithm1SinglePMF ρ hρ M hM n k =
      (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ eigenPMF hM.isHermitian ρ hρ)).bind
        (fun a ↦ Cslib.Probability.PMF.pi (fun _ : Fin k ↦
          rotXBernoulliPMF (thetaOfEigen hM.isHermitian n a))) := by
  let U_A := tensorPow n (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUA : U_A ∈ Matrix.unitaryGroup (Fin n → ι) ℂ :=
    tensorPow_mem_unitaryGroup n hM.isHermitian.eigenvectorUnitary.2
  have hUA_mul : U_A * U_Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUA
  let W : Matrix ((Fin n → ι) × (Fin k → Bool)) ((Fin n → ι) × (Fin k → Bool)) ℂ :=
    (U_Aᴴ ⊗ₖ 1) * algoUnitary M n k * (U_A ⊗ₖ 1)
  let D_A : Matrix (Fin n → ι) (Fin n → ι) ℂ := U_Aᴴ * tensorPow n ρ * U_A
  ext b
  simp only [algorithm1SinglePMF, PMF.ofFintype_apply, PMF.bind_apply, tsum_fintype,
    Cslib.Probability.PMF.pi_apply, eigenPMF, rotXBernoulliPMF]
  have htr : (roundInstrument M n k b (tensorPow n ρ)).trace =
      ((W * (D_A ⊗ₖ psiZeroPow k) * Wᴴ).submatrix
        (fun a ↦ (a, b)) (fun a ↦ (a, b))).trace := by
    have hconj : U_Aᴴ * roundInstrument M n k b (tensorPow n ρ) * U_A =
        (W * (D_A ⊗ₖ psiZeroPow k) * Wᴴ).submatrix
          (fun a ↦ (a, b)) (fun a ↦ (a, b)) := by
      have h1 : (U_A ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
          (U_Aᴴ ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) = 1 := by
        rw [← Matrix.mul_kronecker_mul, hUA_mul, one_mul, Matrix.one_kronecker_one]
      have hWh : Wᴴ = (U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k)ᴴ * (U_A ⊗ₖ 1) := by
        simp [W, conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
      have hmid : D_A ⊗ₖ psiZeroPow k =
          (U_Aᴴ ⊗ₖ 1) * (tensorPow n ρ ⊗ₖ psiZeroPow k) * (U_A ⊗ₖ 1) := by
        simp [D_A, ← Matrix.mul_kronecker_mul]
      have hbig : W * (D_A ⊗ₖ psiZeroPow k) * Wᴴ =
          (U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k * (tensorPow n ρ ⊗ₖ psiZeroPow k) *
            (algoUnitary M n k)ᴴ) * (U_A ⊗ₖ 1) := by
        rw [hWh, hmid]
        have hL : (U_A ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
            ((U_Aᴴ ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
              (tensorPow n ρ ⊗ₖ psiZeroPow k)) =
            tensorPow n ρ ⊗ₖ psiZeroPow k := by
          rw [← Matrix.mul_assoc, h1, one_mul]
        have hR : (U_A ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
            ((U_Aᴴ ⊗ₖ (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) *
              (algoUnitary M n k)ᴴ) =
            (algoUnitary M n k)ᴴ := by
          rw [← Matrix.mul_assoc, h1, one_mul]
        calc
          W * ((U_Aᴴ ⊗ₖ 1) * (tensorPow n ρ ⊗ₖ psiZeroPow k) * (U_A ⊗ₖ 1)) *
              ((U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k)ᴴ * (U_A ⊗ₖ 1))
            = (U_Aᴴ ⊗ₖ 1) * algoUnitary M n k *
                ((U_A ⊗ₖ 1) * ((U_Aᴴ ⊗ₖ 1) * (tensorPow n ρ ⊗ₖ psiZeroPow k))) *
                ((U_A ⊗ₖ 1) * ((U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k)ᴴ)) * (U_A ⊗ₖ 1) := by
              simp only [W, Matrix.mul_assoc]
          _ = (U_Aᴴ ⊗ₖ 1) * (algoUnitary M n k * (tensorPow n ρ ⊗ₖ psiZeroPow k) *
                (algoUnitary M n k)ᴴ) * (U_A ⊗ₖ 1) := by
              rw [hL, hR]; simp only [Matrix.mul_assoc]
      rw [hbig]
      ext a₁ a₂
      simp only [roundInstrument, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hyb; refine Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hyb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro z _ hzb; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hzb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hconj, Matrix.trace_mul_cycle, hUA_mul, one_mul]
  have hW_apply : ∀ a a' b₁ b₂,
      W (a, b₁) (a', b₂) =
        if a = a' then
          tensorPow k (rotX (Real.pi / (3 * (n : ℝ)) *
            ∑ r : Fin n, hM.isHermitian.eigenvalues (a r))) b₁ b₂
        else 0 :=
    fun a a' b₁ b₂ ↦ algoUnitary_eigen_block hM.isHermitian n k a a' b₁ b₂
  have hWh_apply : ∀ a a' b₁ b₂,
      Wᴴ (a, b₁) (a', b₂) =
        if a = a' then
          (tensorPow k (rotX (Real.pi / (3 * (n : ℝ)) *
            ∑ r : Fin n, hM.isHermitian.eigenvalues (a r))))ᴴ b₁ b₂
        else 0 := fun a a' b₁ b₂ ↦ by
    rw [Matrix.conjTranspose_apply, hW_apply]
    by_cases ha : a = a'
    · subst ha; simp [Matrix.conjTranspose_apply]
    · simp [ha, Ne.symm ha]
  have htr_re : ((roundInstrument M n k b (tensorPow n ρ)).trace).re =
      ∑ a : Fin n → ι,
        (∏ r : Fin n, eigenProb hM.isHermitian ρ (a r)) *
        (∏ s : Fin k, if b s then Real.sin (thetaOfEigen hM.isHermitian n a / 2) ^ 2
          else Real.cos (thetaOfEigen hM.isHermitian n a / 2) ^ 2) := by
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let R_a := tensorPow k (rotX (Real.pi / (3 * (n : ℝ)) *
      ∑ r : Fin n, hM.isHermitian.eigenvalues (a r)))
    have hcell : ((W * (D_A ⊗ₖ psiZeroPow k) * Wᴴ).submatrix
        (fun a ↦ (a, b)) (fun a ↦ (a, b))).diag a =
        D_A a a * (R_a * psiZeroPow k * R_aᴴ) b b := by
      simp only [Matrix.diag_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · simp only [hW_apply, hWh_apply, ↓reduceIte]
          rw [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          dsimp only [R_a]
          ring
        · intro c _ hca
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          rw [hW_apply, ite_eq_right_iff.mpr (fun h ↦ (hca h.symm).elim)]
          simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hca
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [hWh_apply, ite_eq_right_iff.mpr (fun h ↦ (hca h).elim)]
        simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcell]
    have hA_val : D_A a a =
        ((∏ r : Fin n, eigenProb hM.isHermitian ρ (a r) : ℝ) : ℂ) := by
      have hDA_eq : D_A =
          tensorPow n ((hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ *
            (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) := by
        simp only [D_A, U_A, tensorPow_conjTranspose, tensorPow_mul]
      rw [hDA_eq, tensorPow_apply, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hpsd := hρ.posSemidef.mul_mul_conjTranspose_same
        (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
      simp only [conjTranspose_conjTranspose] at hpsd
      have him : (((hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ *
          (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) (a r) (a r)).im = 0 := by
        have hdiag := congrArg (fun M ↦ M (a r) (a r)) hpsd.isHermitian.eq
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
        exact Complex.conj_eq_iff_im.mp hdiag
      apply Complex.ext
      · simp [eigenProb]
      · simp [him]
    have hB_val : (R_a * psiZeroPow k * R_aᴴ) b b =
        ((∏ s : Fin k, if b s then Real.sin (thetaOfEigen hM.isHermitian n a / 2) ^ 2
          else Real.cos (thetaOfEigen hM.isHermitian n a / 2) ^ 2 : ℝ) : ℂ) := by
      set α : ℝ := Real.pi / (3 * (n : ℝ)) * ∑ r : Fin n, hM.isHermitian.eigenvalues (a r)
      have hfactor : R_a * psiZeroPow k * R_aᴴ =
          tensorPow k (rotX α * Cslib.Quantum.pureState psiZero * (rotX α)ᴴ) := by
        simp only [R_a, psiZeroPow, tensorPow_conjTranspose, tensorPow_mul, α]
      rw [hfactor, tensorPow_apply, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hv : (rotX α * Cslib.Quantum.pureState psiZero * (rotX α)ᴴ) (b s) (b s) =
          ((rotX α *ᵥ psiZero.ofLp) (b s)) * star ((rotX α *ᵥ psiZero.ofLp) (b s)) := by
        simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.conjTranspose_apply,
          Matrix.mulVec, dotProduct, Fintype.sum_bool, map_add, map_mul, Complex.star_def]
        ring
      rw [hv, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        rotX_mulVec_psiZero_prob α (b s)]
      rfl
    rw [hA_val, hB_val, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [htr_re, ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg
    (Finset.prod_nonneg fun r _ ↦ eigenProb_nonneg hM.isHermitian hρ.posSemidef (a r))
    (Finset.prod_nonneg fun s _ ↦ by split_ifs <;> positivity))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun r _ ↦
      eigenProb_nonneg hM.isHermitian hρ.posSemidef (a r)),
    ENNReal.ofReal_prod_of_nonneg (fun r _ ↦
      eigenProb_nonneg hM.isHermitian hρ.posSemidef (a r)),
    ENNReal.ofReal_prod_of_nonneg (fun s _ ↦ by split_ifs <;> positivity)]

/-- Sequential composition of Algorithm 1 quantum instruments for rounds `0, ..., m - 1`
(`Algorithm 1`, `main.tex:450-464`). -/
def seqInstrument {m : ℕ} (M : Fin m → Matrix ι ι ℂ) (n k : ℕ)
    (b : Fin m → Fin k → Bool) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  match m with
  | 0 => σ
  | m' + 1 =>
    roundInstrument (M (Fin.last m')) n k (b (Fin.last m'))
      (seqInstrument (fun j : Fin m' ↦ M j.castSucc) n k (fun j : Fin m' ↦ b j.castSucc) σ)

theorem posSemidef_seqInstrument {m : ℕ} (M : Fin m → Matrix ι ι ℂ) (n k : ℕ)
    (b : Fin m → Fin k → Bool) {σ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hσ : σ.PosSemidef) :
    (seqInstrument M n k b σ).PosSemidef := by
  induction m with
  | zero => exact hσ
  | succ m ih =>
    exact posSemidef_roundInstrument _ n k _ (ih _ _)

/-- Exact sequential $m$-round reduced channel `E_{m-1} ∘ ... ∘ E_0`. -/
def seqChannel {m : ℕ} (M : Fin m → Matrix ι ι ℂ) (n k : ℕ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  match m with
  | 0 => σ
  | m' + 1 =>
    roundChannel (M (Fin.last m')) n k
      (seqChannel (fun j : Fin m' ↦ M j.castSucc) n k σ)

theorem sum_seqInstrument_eq_seqChannel {m : ℕ} (M : Fin m → Matrix ι ι ℂ) (n k : ℕ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    ∑ b : Fin m → Fin k → Bool, seqInstrument M n k b σ = seqChannel M n k σ := by
  induction m with
  | zero => simp [seqInstrument, seqChannel]
  | succ m' ih =>
    let e : (Fin (m' + 1) → Fin k → Bool) ≃ (Fin m' → Fin k → Bool) × (Fin k → Bool) :=
      { toFun := fun b ↦ (fun j ↦ b j.castSucc, b (Fin.last m'))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun b ↦ by
          ext j; refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun ⟨b', bm⟩ ↦ by
          ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hstep : ∀ (b' : Fin m' → Fin k → Bool) (bm : Fin k → Bool),
        seqInstrument M n k (e.symm (b', bm)) σ =
          roundInstrument (M (Fin.last m')) n k bm
            (seqInstrument (fun j : Fin m' ↦ M j.castSucc) n k b' σ) := fun b' bm ↦ by
      simp [e, seqInstrument]
    simp_rw [hstep, sum_roundInstrument_eq_roundChannel, ← roundChannel_sum, ih]
    rfl

theorem trace_seqChannel {m : ℕ} {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, (M j).IsHermitian)
    (n k : ℕ) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (seqChannel M n k σ).trace = σ.trace := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    rw [seqChannel, trace_roundChannel (hM (Fin.last m')), ih (fun j ↦ hM j.castSucc)]

/-- Exact joint measurement PMF of Algorithm 1 (`main.tex:450-464`) over all $m$ rounds. -/
def algorithm1PMF {m : ℕ} (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsPOVMElement (M j)) (n k : ℕ) :
    PMF (Fin m → Fin k → Bool) :=
  PMF.ofFintype
    (fun b ↦ ENNReal.ofReal ((seqInstrument M n k b (tensorPow n ρ)).trace).re)
    (by
      have hnonneg : ∀ b, 0 ≤ ((seqInstrument M n k b (tensorPow n ρ)).trace).re := fun b ↦ by
        have hpsd := posSemidef_seqInstrument M n k b (isDensityMatrix_tensorPow n hρ).posSemidef
        have htr : 0 ≤ (seqInstrument M n k b (tensorPow n ρ)).trace := by
          simpa [Matrix.mul_one] using
            Matrix.PosSemidef.trace_mul_nonneg hpsd Matrix.PosSemidef.one
        exact (Complex.le_def.mp htr).1
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hnonneg b), ← Complex.re_sum,
        ← Matrix.trace_sum, sum_seqInstrument_eq_seqChannel,
        trace_seqChannel (fun j ↦ (hM j).isHermitian),
        (isDensityMatrix_tensorPow n hρ).trace_eq_one, Complex.one_re, ENNReal.ofReal_one])

/-- Intermediate state
$\rho_{j+1} = e^{-i\frac{\pi\lambda_j}{6n} M_j} \rho_j e^{i\frac{\pi\lambda_j}{6n} M_j}$
evolving over prior Hadamard outcomes `x : Fin t → Fin k → Bool` (`main.tex:555-556`). -/
def perturbedState {m : ℕ} (ρ : Matrix ι ι ℂ) (M : Fin m → Matrix ι ι ℂ) (n k : ℕ) :
    ∀ {t : ℕ} (_ht : t ≤ m), (Fin t → Fin k → Bool) → Matrix ι ι ℂ
  | 0, _, _ => ρ
  | t + 1, ht, x =>
    phaseKickback (M ⟨t, ht⟩) n (rademacherSum (x (Fin.last t)))
      (perturbedState ρ M n k (Nat.le_of_succ_le ht) (fun j : Fin t ↦ x j.castSucc))

theorem perturbedState_zero {m : ℕ} (ρ : Matrix ι ι ℂ) (M : Fin m → Matrix ι ι ℂ) (n k : ℕ)
    (h0 : 0 ≤ m) (x : Fin 0 → Fin k → Bool) :
    perturbedState ρ M n k h0 x = ρ := by
  rw [perturbedState]

theorem perturbedState_succ {m : ℕ} (ρ : Matrix ι ι ℂ) (M : Fin m → Matrix ι ι ℂ) (n k : ℕ)
    {t : ℕ} (ht : t + 1 ≤ m) (x : Fin (t + 1) → Fin k → Bool) :
    perturbedState ρ M n k ht x =
      phaseKickback (M ⟨t, ht⟩) n (rademacherSum (x (Fin.last t)))
        (perturbedState ρ M n k (Nat.le_of_succ_le ht) (fun j : Fin t ↦ x j.castSucc)) := by
  rw [perturbedState]

theorem isDensityMatrix_perturbedState {m : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, (M j).IsHermitian) (n k : ℕ) :
    ∀ {t : ℕ} (ht : t ≤ m) (x : Fin t → Fin k → Bool),
      IsDensityMatrix (perturbedState ρ M n k ht x)
  | 0, _, _ => hρ
  | t + 1, ht, _ =>
    isDensityMatrix_phaseKickback
      (isDensityMatrix_perturbedState hρ hM n k (Nat.le_of_succ_le ht) _)
      (hM ⟨t, ht⟩) n _

/-- Inductive phase-kickback mixture identity for `seqChannel`: after `t` rounds, the reduced
state on register $A$ is the uniform mixture over `x : Fin t → Fin k → Bool` of
`(perturbedState ρ M n k ht x)^⊗n` (`main.tex:490-496,553-557`). -/
theorem seqChannel_tensorPow {m : ℕ} (ρ : Matrix ι ι ℂ) {M : Fin m → Matrix ι ι ℂ}
    (hM : ∀ j, (M j).IsHermitian) (n k : ℕ) :
    ∀ {t : ℕ} (ht : t ≤ m),
      seqChannel (fun j : Fin t ↦ M ⟨j.1, lt_of_lt_of_le j.2 ht⟩) n k (tensorPow n ρ) =
        (((2 : ℝ) ^ (t * k))⁻¹ : ℂ) •
          ∑ x : Fin t → Fin k → Bool, tensorPow n (perturbedState ρ M n k ht x)
  | 0, _ => by
    have huniq : ∀ x : Fin 0 → Fin k → Bool, x = Fin.elim0 := fun x ↦ funext fun i ↦ Fin.elim0 i
    rw [seqChannel, Finset.sum_eq_single Fin.elim0]
    · simp only [perturbedState, Nat.zero_mul, pow_zero, inv_one, one_smul]
    · intro x _ hx; exact (hx (huniq x)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | t + 1, ht => by
    have ih := seqChannel_tensorPow ρ hM n k (Nat.le_of_succ_le ht)
    rw [seqChannel]
    have hfn : (fun j : Fin t ↦ M ⟨(j.castSucc).1, lt_of_lt_of_le j.castSucc.2 ht⟩) =
        (fun j : Fin t ↦ M ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le ht)⟩) := rfl
    have hlast : M ⟨(Fin.last t).1, lt_of_lt_of_le (Fin.last t).2 ht⟩ = M ⟨t, ht⟩ := rfl
    rw [hfn, hlast, ih, roundChannel_smul, roundChannel_sum]
    simp_rw [roundChannel_tensorPow (hM ⟨t, ht⟩) n k]
    rw [← Finset.smul_sum, smul_smul]
    let e : (Fin (t + 1) → Fin k → Bool) ≃ (Fin t → Fin k → Bool) × (Fin k → Bool) :=
      { toFun := fun x ↦ (fun j ↦ x j.castSucc, x (Fin.last t))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun x ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun ⟨x', xt⟩ ↦ by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hcoeff : (((2 : ℝ) ^ (t * k))⁻¹ : ℂ) * (((2 : ℝ) ^ k)⁻¹ : ℂ) =
        (((2 : ℝ) ^ ((t + 1) * k))⁻¹ : ℂ) := by
      rw [add_mul, one_mul, pow_add, mul_inv]
    rw [hcoeff]
    congr 1
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun xt _ ↦ ?_
    simp [e, perturbedState]

/-- Marginal trace lemma: summing `seqInstrument` over all rounds except index `i` yields the
single-round instrument at `i` applied to the reduced state after the first `i` rounds. -/
theorem sum_seqInstrument_marginal {m : ℕ} {M : Fin m → Matrix ι ι ℂ}
    (hM : ∀ j, (M j).IsHermitian) (n k : ℕ) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (i : Fin m) (bi : Fin k → Bool) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin m → Fin k → Bool ↦ b i = bi),
      (seqInstrument M n k b σ).trace) =
    (roundInstrument (M i) n k bi
      (seqChannel (fun j : Fin i.1 ↦ M ⟨j.1, lt_trans j.2 i.2⟩) n k σ)).trace := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m' ih =>
    let e : (Fin (m' + 1) → Fin k → Bool) ≃ (Fin m' → Fin k → Bool) × (Fin k → Bool) :=
      { toFun := fun b ↦ (fun j ↦ b j.castSucc, b (Fin.last m'))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun b ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun ⟨b', bm⟩ ↦ by ext <;> simp }
    have hfilter : (∑ b ∈ Finset.univ.filter (fun b : Fin (m' + 1) → Fin k → Bool ↦ b i = bi),
        (seqInstrument M n k b σ).trace) =
      ∑ p : (Fin m' → Fin k → Bool) × (Fin k → Bool),
        if e.symm p i = bi then (seqInstrument M n k (e.symm p) σ).trace else 0 := by
      rw [Finset.sum_filter, ← Equiv.sum_comp e.symm]
    rw [hfilter, Fintype.sum_prod_type]
    have hstep : ∀ (b' : Fin m' → Fin k → Bool) (bm : Fin k → Bool),
        seqInstrument M n k (e.symm (b', bm)) σ =
          roundInstrument (M (Fin.last m')) n k bm
            (seqInstrument (fun j : Fin m' ↦ M j.castSucc) n k b' σ) := fun b' bm ↦ by
      simp [e, seqInstrument]
    refine Fin.lastCases ?_ ?_ i
    · have hcond : ∀ (b' : Fin m' → Fin k → Bool) (bm : Fin k → Bool),
          e.symm (b', bm) (Fin.last m') = bm := fun _ _ ↦ by simp [e]
      simp_rw [hcond, hstep]
      have hinner : ∀ b' : Fin m' → Fin k → Bool,
          (∑ bm : Fin k → Bool, if bm = bi then
            (roundInstrument (M (Fin.last m')) n k bm
              (seqInstrument (fun j : Fin m' ↦ M j.castSucc) n k b' σ)).trace else 0) =
          (roundInstrument (M (Fin.last m')) n k bi
            (seqInstrument (fun j : Fin m' ↦ M j.castSucc) n k b' σ)).trace := fun b' ↦ by
        rw [Finset.sum_eq_single bi]
        · simp
        · intro bm _ hbm; simp [hbm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner, ← Matrix.trace_sum, ← roundInstrument_sum, sum_seqInstrument_eq_seqChannel]
      rfl
    · intro i'
      have hcond : ∀ (b' : Fin m' → Fin k → Bool) (bm : Fin k → Bool),
          e.symm (b', bm) i'.castSucc = b' i' := fun _ _ ↦ by simp [e]
      simp_rw [hcond, hstep]
      have hinner : ∀ b' : Fin m' → Fin k → Bool,
          (∑ bm : Fin k → Bool, if b' i' = bi then
            (roundInstrument (M (Fin.last m')) n k bm
              (seqInstrument (fun j : Fin m' ↦ M j.castSucc) n k b' σ)).trace else 0) =
          if b' i' = bi then
            (seqInstrument (fun j : Fin m' ↦ M j.castSucc) n k b' σ).trace else 0 := fun b' ↦ by
        by_cases hb : b' i' = bi
        · simp only [hb, ↓reduceIte, ← Matrix.trace_sum, sum_roundInstrument_eq_roundChannel,
            trace_roundChannel (hM (Fin.last m'))]
        · simp [hb]
      simp_rw [hinner, ← Finset.sum_filter]
      exact ih (fun j ↦ hM j.castSucc) i'

/-- Exact $i$-th marginal theorem for Algorithm 1 (`main.tex:472-496,553-557`):
for every `i : Fin m`, the $i$-th measurement outcome of Algorithm 1 on $\rho^{\otimes n}$ has
the exact distribution of uniformly sampling prior Hadamard outcomes `x : Fin i.1 → Fin k → Bool`
and then running the single-POVM ($m=1$) procedure on `(perturbedState ρ M n k i.2.le x)^⊗n`. -/
theorem algorithm1PMF_map_eval {m : ℕ} (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsPOVMElement (M j)) (n k : ℕ) (i : Fin m) :
    (algorithm1PMF ρ hρ M hM n k).map (fun b ↦ b i) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin i.1 → Fin k → Bool)).bind fun x ↦
        algorithm1SinglePMF
          (perturbedState ρ M n k i.2.le x)
          (isDensityMatrix_perturbedState hρ (fun j ↦ (hM j).isHermitian) n k i.2.le x)
          (M i) (hM i) n k := by
  ext bi
  have hL : ((algorithm1PMF ρ hρ M hM n k).map (fun b ↦ b i)) bi =
      ENNReal.ofReal ((roundInstrument (M i) n k bi
        (seqChannel (fun j : Fin i.1 ↦ M ⟨j.1, lt_trans j.2 i.2⟩) n k
          (tensorPow n ρ))).trace).re := by
    rw [PMF.map_apply, tsum_fintype]
    trans (∑ b ∈ Finset.univ.filter (fun b : Fin m → Fin k → Bool ↦ b i = bi),
        ENNReal.ofReal ((seqInstrument M n k b (tensorPow n ρ)).trace).re)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h : b i = bi
      · simp [algorithm1PMF, h]
      · simp [h, Ne.symm h]
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ by
        have hpsd := posSemidef_seqInstrument M n k b (isDensityMatrix_tensorPow n hρ).posSemidef
        have htr : 0 ≤ (seqInstrument M n k b (tensorPow n ρ)).trace := by
          simpa [Matrix.mul_one] using
            Matrix.PosSemidef.trace_mul_nonneg hpsd Matrix.PosSemidef.one
        exact (Complex.le_def.mp htr).1), ← Complex.re_sum,
        sum_seqInstrument_marginal (fun j ↦ (hM j).isHermitian)]
  rw [hL, PMF.bind_apply, tsum_fintype,
    seqChannel_tensorPow ρ (fun j ↦ (hM j).isHermitian) n k i.2.le,
    roundInstrument_smul, roundInstrument_sum, Matrix.trace_smul, Matrix.trace_sum]
  have hcard : (Fintype.card (Fin i.1 → Fin k → Bool) : ℝ≥0∞) =
      ENNReal.ofReal ((2 : ℝ) ^ (i.1 * k)) := by
    simp [pow_mul, mul_comm]
  have hR : (∑ x : Fin i.1 → Fin k → Bool,
      (Cslib.Probability.PMF.uniformOfFintype (Fin i.1 → Fin k → Bool)) x *
        algorithm1SinglePMF (perturbedState ρ M n k i.2.le x)
          (isDensityMatrix_perturbedState hρ (fun j ↦ (hM j).isHermitian) n k i.2.le x)
          (M i) (hM i) n k bi) =
      ENNReal.ofReal ((((2 : ℝ) ^ (i.1 * k))⁻¹) *
        ∑ x : Fin i.1 → Fin k → Bool,
          ((roundInstrument (M i) n k bi
            (tensorPow n (perturbedState ρ M n k i.2.le x))).trace).re) := by
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, algorithm1SinglePMF,
      PMF.ofFintype_apply, ← Finset.mul_sum, hcard]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
        trace_roundInstrument_nonneg (M i) n k bi
          (isDensityMatrix_tensorPow n
            (isDensityMatrix_perturbedState hρ (fun j ↦ (hM j).isHermitian)
              n k i.2.le x)).posSemidef)]
  rw [hR]
  congr 1
  have hcast : (((2 : ℝ) ^ (i.1 * k))⁻¹ : ℂ) = (((((2 : ℝ) ^ (i.1 * k))⁻¹ : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]

end Algorithm1Channel

end Papers.arxiv_2411_01420
