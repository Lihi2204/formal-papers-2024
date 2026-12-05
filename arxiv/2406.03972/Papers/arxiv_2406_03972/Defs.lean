module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Core Definitions for Eigenpath Traversal by Poisson-Distributed Phase Randomisation

This module defines the foundational objects for the formalization of Cunningham and Roland,
*Eigenpath traversal by Poisson-distributed phase randomisation* (`arXiv:2406.03972`):

* Orthogonal eigenprojectors `eigenprojector` and their complements `eigenprojectorCompl` for
  Hermitian matrices on a finite-dimensional Hilbert space.
* `SpectralAssumptions`: the technical assumptions on a `C²` path of Hermitian Hamiltonians
  `H : ℝ → Matrix ι ι ℂ`, continuous eigenvalue `ω₀`, and isolated spectral gap `Δ ≥ Δ_m > 0`
  (Section 1.1.2 of the paper).
* `pathDeriv` and `pathDeriv₂`: first and second derivatives along the unit interval `[0, 1]`.
* Operator-norm, trace-norm, density-matrix, and unitary matrix-exponential inequalities used
  throughout the analysis of exact and noisy Poisson-distributed phase randomisation.
-/

public section

namespace Papers.arxiv_2406_03972

open Matrix Cslib.Quantum Set Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

section BasicMatrixAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm, avoiding
any global instance leak. -/
noncomputable local instance instL2OpNormedAlgebraReal : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- A complex square matrix is an orthogonal projector if it is Hermitian and idempotent. -/
structure IsOrthogonalProjector (P : Matrix ι ι ℂ) : Prop where
  /-- An orthogonal projector is Hermitian (`Pᴴ = P`). -/
  isHermitian : P.IsHermitian
  /-- An orthogonal projector is idempotent (`P * P = P`). -/
  mul_self : P * P = P

/-- The complement `1 - P` of an orthogonal projector is an orthogonal projector. -/
theorem IsOrthogonalProjector.complement {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) :
    IsOrthogonalProjector (1 - P) where
  isHermitian := isHermitian_one.sub hP.isHermitian
  mul_self := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP.mul_self]
    abel

/-- `P * (1 - P) = 0` for an orthogonal projector `P`. -/
theorem IsOrthogonalProjector.mul_complement {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) :
    P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.mul_self, sub_self]

/-- `(1 - P) * P = 0` for an orthogonal projector `P`. -/
theorem IsOrthogonalProjector.complement_mul {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) :
    (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.mul_self, sub_self]

omit [DecidableEq ι] in
/-- An orthogonal projector is positive semidefinite. -/
theorem IsOrthogonalProjector.posSemidef {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) :
    P.PosSemidef := by
  have h : Pᴴ * P = P := by rw [hP.isHermitian.eq, hP.mul_self]
  rw [← h]
  exact posSemidef_conjTranspose_mul_self P

/-- Every eigenvalue of an orthogonal projector is `0` or `1`. -/
theorem IsOrthogonalProjector.eigenvalues_eq_zero_or_one {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) (i : ι) :
    hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
  have hv := hP.isHermitian.mulVec_eigenvectorBasis i
  have hv2 : P *ᵥ (P *ᵥ ⇑(hP.isHermitian.eigenvectorBasis i)) =
      (hP.isHermitian.eigenvalues i * hP.isHermitian.eigenvalues i) •
        ⇑(hP.isHermitian.eigenvectorBasis i) := by
    rw [hv, mulVec_smul, hv, smul_smul]
  rw [mulVec_mulVec, hP.mul_self, hv] at hv2
  have hne : (⇑(hP.isHermitian.eigenvectorBasis i) : ι → ℂ) ≠ 0 := by
    intro h0
    have h1 := hP.isHermitian.eigenvectorBasis.orthonormal.1 i
    have h2 : hP.isHermitian.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun h0 j
    rw [h2, norm_zero] at h1
    norm_num at h1
  have hsub : (hP.isHermitian.eigenvalues i -
      hP.isHermitian.eigenvalues i * hP.isHermitian.eigenvalues i) •
      (⇑(hP.isHermitian.eigenvectorBasis i) : ι → ℂ) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact hv2
  have hsqR : hP.isHermitian.eigenvalues i * (hP.isHermitian.eigenvalues i - 1) = 0 := by
    have h0 : hP.isHermitian.eigenvalues i -
        hP.isHermitian.eigenvalues i * hP.isHermitian.eigenvalues i = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hne
    linarith
  rcases mul_eq_zero.mp hsqR with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Conjugation by a unitary matrix preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_conj_unitary (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖U * A * Uᴴ‖ = ‖A‖ := by
  have hUU' : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hU)
  have hU'U : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hU)
  have hUnorm : ‖U‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hU'U] at h
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    rw [h] at h1
    nlinarith [norm_nonneg U]
  have hU'norm : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hUnorm
  apply le_antisymm
  · calc
      ‖U * A * Uᴴ‖ ≤ ‖U * A‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖A‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  · have hA : A = Uᴴ * (U * A * Uᴴ) * U := by
      calc
        A = 1 * A * 1 := by simp
        _ = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU'U]
        _ = Uᴴ * (U * A * Uᴴ) * U := by simp [Matrix.mul_assoc]
    conv_lhs => rw [hA]
    calc
      ‖Uᴴ * (U * A * Uᴴ) * U‖ ≤ ‖Uᴴ * (U * A * Uᴴ)‖ * ‖U‖ := norm_mul_le _ _
      _ ≤ (‖Uᴴ‖ * ‖U * A * Uᴴ‖) * ‖U‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖U * A * Uᴴ‖) * 1 := by gcongr
      _ = ‖U * A * Uᴴ‖ := by ring

/-- Left multiplication by a unitary matrix preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_unitary_mul (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖U * A‖ = ‖A‖ := by
  have hU'U : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hU)
  have hUnorm : ‖U‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hU'U] at h
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    rw [h] at h1
    nlinarith [norm_nonneg U]
  have hU'norm : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUnorm
  apply le_antisymm
  · exact (norm_mul_le U A).trans (by nlinarith [norm_nonneg A])
  · conv_lhs => rw [show A = Uᴴ * (U * A) by rw [← Matrix.mul_assoc, hU'U, one_mul]]
    exact (norm_mul_le Uᴴ (U * A)).trans (by nlinarith [norm_nonneg (U * A)])

/-- Right multiplication by a unitary matrix preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_unitary (A U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    ‖A * U‖ = ‖A‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, conjTranspose_mul]
  have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  rw [l2_opNorm_unitary_mul Uᴴ hU' Aᴴ, Matrix.l2_opNorm_conjTranspose]

/-- The `ℓ²` operator norm of a Hermitian matrix is bounded by `M ≥ 0` iff every eigenvalue has
absolute value at most `M`. -/
theorem l2_opNorm_hermitian_le_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {M : ℝ} (hM : 0 ≤ M) :
    ‖H‖ ≤ M ↔ ∀ i, |hH.eigenvalues i| ≤ M := by
  have hspec := hH.spectral_theorem
  have hU : (hH.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hH_eq : H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hspec
  have hnorm : ‖H‖ = ‖diagonal (RCLike.ofReal ∘ hH.eigenvalues : ι → ℂ)‖ := by
    conv_lhs => rw [hH_eq]
    exact l2_opNorm_conj_unitary _ hU _
  rw [hnorm, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hM]
  simp [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]

/-- An orthogonal projector has `ℓ²` operator norm at most `1`. -/
theorem IsOrthogonalProjector.l2_opNorm_le_one {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) : ‖P‖ ≤ 1 := by
  rw [l2_opNorm_hermitian_le_iff hP.isHermitian zero_le_one]
  intro i
  rcases hP.eigenvalues_eq_zero_or_one i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a Hermitian matrix `H` and any `t : ℝ`, `exp (-i t H)` is unitary. -/
theorem matrixExp_hermitian_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    conjTranspose_smul, hH.eq]
  have hstar : star (-Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) := by
    simp
  rw [hstar]
  have hneg : (Complex.I * (t : ℂ)) • H = -((-Complex.I * (t : ℂ)) • H) := by
    rw [← neg_smul, neg_mul, neg_neg]
  rw [hneg]
  exact Matrix.exp_mul_exp_neg _

/-- The `ℓ²` operator norm of `exp (-i t H)` for Hermitian `H` is at most `1`. -/
theorem l2_opNorm_matrixExp_hermitian_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)‖ ≤ 1 := by
  have hU := matrixExp_hermitian_mem_unitaryGroup hH t
  have h := l2_opNorm_unitary_mul _ hU (1 : Matrix ι ι ℂ)
  rw [mul_one] at h
  rw [h]
  exact Matrix.l2_opNorm_one_le

/-- The `ℓ²` operator norm of `exp (-i t H)` for Hermitian `H` on a nonempty space equals `1`. -/
theorem l2_opNorm_matrixExp_hermitian_eq_one [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)‖ = 1 := by
  have hU := matrixExp_hermitian_mem_unitaryGroup hH t
  have h := l2_opNorm_unitary_mul _ hU (1 : Matrix ι ι ℂ)
  rw [mul_one] at h
  rw [h, norm_one]

/-- Diagonalization of `exp (-i t H)` in the eigenbasis of a Hermitian matrix `H`. -/
theorem matrixExp_hermitian_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU : IsUnit U := by
    have hUU' : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
    have hU'U : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    exact ⟨⟨U, Uᴴ, hUU', hU'U⟩, rfl⟩
  have hUinv : U⁻¹ = Uᴴ := by
    have hU'U : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    exact Matrix.inv_eq_left_inv hU'U
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U⁻¹ := by
    rw [hUinv]
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  have hsmul : (-Complex.I * (t : ℂ)) • H =
      U * diagonal (fun i => -Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ)) * U⁻¹ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    rw [← Matrix.diagonal_smul]
    rfl
  rw [hsmul, Matrix.exp_conj U _ hU, Matrix.exp_diagonal, Pi.exp_def, hUinv]
  congr 2
  apply congrArg Matrix.diagonal
  ext i
  exact congrFun Complex.exp_eq_exp_ℂ.symm _

/-- For any matrix `X` and positive semidefinite `ρ`, `‖Tr(X ρ)‖ ≤ ‖X‖ * (Tr ρ).re`. -/
theorem norm_trace_mul_le_of_posSemidef (X : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : ‖(X * ρ).trace‖ ≤ ‖X‖ * ρ.trace.re := by
  let U : Matrix ι ι ℂ := hρ.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hρ.isHermitian.eigenvectorUnitary.2
  have hspec : ρ = U * diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  have htr : (X * ρ).trace =
      ∑ i : ι, ((Uᴴ * X * U) i i) * (hρ.isHermitian.eigenvalues i : ℂ) := by
    conv_lhs => rw [hspec]
    have hcyc : (X * (U * diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ)).trace =
        ((Uᴴ * X * U) * diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp [Matrix.mul_assoc]
    rw [hcyc]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
  have htr_ρ : ρ.trace.re = ∑ i : ι, hρ.isHermitian.eigenvalues i := by
    rw [hρ.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [htr, htr_ρ]
  calc
    ‖∑ i : ι, (Uᴴ * X * U) i i * (hρ.isHermitian.eigenvalues i : ℂ)‖
        ≤ ∑ i : ι, ‖(Uᴴ * X * U) i i * (hρ.isHermitian.eigenvalues i : ℂ)‖ :=
          norm_sum_le _ _
    _ = ∑ i : ι, ‖(Uᴴ * X * U) i i‖ * hρ.isHermitian.eigenvalues i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hρ.eigenvalues_nonneg i)]
    _ ≤ ∑ i : ι, ‖Uᴴ * X * U‖ * hρ.isHermitian.eigenvalues i := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_l2_opNorm _ i i)
            (hρ.eigenvalues_nonneg i)
    _ = ‖Uᴴ * X * U‖ * ∑ i : ι, hρ.isHermitian.eigenvalues i := by
          rw [Finset.mul_sum]
    _ = ‖X‖ * ∑ i : ι, hρ.isHermitian.eigenvalues i := by
          have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
            rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
            exact (mem_unitaryGroup_iff').mp hU
          have hc := l2_opNorm_conj_unitary Uᴴ hU' X
          rw [conjTranspose_conjTranspose] at hc
          rw [hc]

/-- For any matrix `X` and density matrix `ρ`, `‖Tr(X ρ)‖ ≤ ‖X‖`. -/
theorem norm_trace_mul_le_of_isDensityMatrix (X : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ‖(X * ρ).trace‖ ≤ ‖X‖ := by
  have h := norm_trace_mul_le_of_posSemidef X hρ.posSemidef
  rw [hρ.trace_eq_one, Complex.one_re, mul_one] at h
  exact h

/-- For positive semidefinite `ρ`, the trace norm equals `(Tr ρ).re`. -/
theorem traceNorm_eq_trace_of_posSemidef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ρ.traceNorm = ρ.trace.re := by
  rw [hρ.isHermitian.traceNorm_eq_sum_abs_eigenvalues, hρ.isHermitian.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => abs_of_nonneg (hρ.eigenvalues_nonneg i)

/-- Hölder inequality for matrix trace pairing: `‖Tr(X * E)‖ ≤ ‖X‖ * E.traceNorm`. -/
theorem norm_trace_mul_le_opNorm_mul_traceNorm (X E : Matrix ι ι ℂ) :
    ‖(X * E).trace‖ ≤ ‖X‖ * E.traceNorm := by
  obtain ⟨U, hU, hpolar⟩ := Matrix.exists_unitary_polar E
  let M : Matrix ι ι ℂ := CFC.sqrt (Eᴴ * E)
  have hM_pos : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Eᴴ * E))
  have hM_tr : M.trace.re = E.traceNorm := rfl
  have hE : X * E = (X * U) * M := by rw [← hpolar, Matrix.mul_assoc]
  rw [hE]
  calc
    ‖(X * U * M).trace‖ ≤ ‖X * U‖ * M.trace.re := norm_trace_mul_le_of_posSemidef (X * U) hM_pos
    _ = ‖X‖ * E.traceNorm := by rw [l2_opNorm_mul_unitary X U hU, hM_tr]

/-- Left submultiplicativity of trace norm with operator norm:
`(A * B).traceNorm ≤ ‖A‖ * B.traceNorm`. -/
theorem traceNorm_mul_le_opNorm_mul_traceNorm (A B : Matrix ι ι ℂ) :
    (A * B).traceNorm ≤ ‖A‖ * B.traceNorm := by
  obtain ⟨U, hU, hU_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace (A * B)
  rw [← hU_eq]
  calc
    (Uᴴ * (A * B)).trace.re ≤ ‖(Uᴴ * (A * B)).trace‖ := Complex.re_le_norm _
    _ = ‖((Uᴴ * A) * B).trace‖ := by rw [Matrix.mul_assoc]
    _ ≤ ‖Uᴴ * A‖ * B.traceNorm := norm_trace_mul_le_opNorm_mul_traceNorm (Uᴴ * A) B
    _ = ‖A‖ * B.traceNorm := by
      have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
        exact (mem_unitaryGroup_iff').mp hU
      rw [l2_opNorm_unitary_mul Uᴴ hU' A]

/-- Right submultiplicativity of trace norm with operator norm:
`(A * B).traceNorm ≤ A.traceNorm * ‖B‖`. -/
theorem traceNorm_mul_le_traceNorm_mul_opNorm (A B : Matrix ι ι ℂ) :
    (A * B).traceNorm ≤ A.traceNorm * ‖B‖ := by
  rw [← Matrix.traceNorm_conjTranspose (A * B), conjTranspose_mul]
  calc
    (Bᴴ * Aᴴ).traceNorm ≤ ‖Bᴴ‖ * Aᴴ.traceNorm :=
      traceNorm_mul_le_opNorm_mul_traceNorm Bᴴ Aᴴ
    _ = A.traceNorm * ‖B‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, Matrix.traceNorm_conjTranspose, mul_comm]

omit [DecidableEq ι] in
/-- For an orthogonal projector `P` and density matrix `ρ`, `0 ≤ (Tr(P ρ)).re ≤ 1` and
`(Tr(P ρ)).im = 0`. -/
theorem trace_mul_projector_isReal_and_bounds {P ρ : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) (hρ : IsDensityMatrix ρ) :
    (P * ρ).trace.im = 0 ∧ 0 ≤ (P * ρ).trace.re ∧ (P * ρ).trace.re ≤ 1 := by
  classical
  have hnonneg : 0 ≤ (P * ρ).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hP.posSemidef hρ.posSemidef
  have him : (P * ρ).trace.im = 0 := (Complex.nonneg_iff.mp hnonneg).2.symm
  have hre_nn : 0 ≤ (P * ρ).trace.re := (Complex.nonneg_iff.mp hnonneg).1
  have hre_le : (P * ρ).trace.re ≤ 1 := by
    calc
      (P * ρ).trace.re ≤ ‖(P * ρ).trace‖ := Complex.re_le_norm _
      _ ≤ ‖P‖ := norm_trace_mul_le_of_isDensityMatrix P hρ
      _ ≤ 1 := hP.l2_opNorm_le_one
  exact ⟨him, hre_nn, hre_le⟩

/-- For a positive semidefinite matrix `ρ` with `Tr(P ρ) = Tr(ρ)` where `P` is an orthogonal
projector, the off-diagonal block `P * ρ * (1 - P)` vanishes. -/
theorem projector_mul_density_mul_compl_eq_zero {P ρ : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) (hρ : ρ.PosSemidef) (hfull : (P * ρ).trace = ρ.trace) :
    P * ρ * (1 - P) = 0 := by
  set Q := 1 - P
  have hQ : IsOrthogonalProjector Q := hP.complement
  have hQρQ_pos : (Q * ρ * Q).PosSemidef := by
    have h := hρ.mul_mul_conjTranspose_same Q
    rwa [hQ.isHermitian.eq] at h
  have hQρQ_tr : (Q * ρ * Q).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hQ.mul_self, sub_mul, one_mul, Matrix.trace_sub, hfull, sub_self]
  have hQρQ_zero : Q * ρ * Q = 0 := by
    have hsum : ∑ i : ι, hQρQ_pos.isHermitian.eigenvalues i = 0 := by
      have h := congrArg Complex.re
        (hQρQ_pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans hQρQ_tr)
      simpa using h
    have heig : hQρQ_pos.isHermitian.eigenvalues = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hQρQ_pos.eigenvalues_nonneg j)).mp
        hsum i (Finset.mem_univ i)
    exact hQρQ_pos.isHermitian.eigenvalues_eq_zero_iff.mp heig
  let M : Matrix ι ι ℂ := CFC.sqrt ρ
  have hM_pos : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hMM : M * M = ρ := CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
  have hMQ_zero : M * Q = 0 := by
    have hMQ_sq : (M * Q)ᴴ * (M * Q) = 0 := by
      rw [conjTranspose_mul, hM_pos.isHermitian.eq, hQ.isHermitian.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc M M Q, hMM, ← Matrix.mul_assoc, hQρQ_zero]
    have hnorm : ‖M * Q‖ ^ 2 = 0 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hMQ_sq, norm_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  calc
    P * ρ * Q = P * (M * M) * Q := by rw [hMM]
    _ = P * M * (M * Q) := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hMQ_zero, mul_zero]

end BasicMatrixAPI

section Eigenprojectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orthogonal projector onto the `ω`-eigenspace of a Hermitian matrix `H`. -/
noncomputable def eigenprojector (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ) :
    Matrix ι ι ℂ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
    diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) *
    (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

/-- The complementary orthogonal projector `Q = 1 - P` to `eigenprojector H hH ω`. -/
noncomputable def eigenprojectorCompl (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ) :
    Matrix ι ι ℂ :=
  1 - eigenprojector H hH ω

/-- Spectral diagonalization formula for `eigenprojector H hH ω`. -/
theorem eigenprojector_eq_conj_diagonal (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ) :
    eigenprojector H hH ω =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rfl

/-- `eigenprojectorCompl H hH ω` equals `1 - eigenprojector H hH ω`. -/
theorem eigenprojectorCompl_eq_one_sub (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ) :
    eigenprojectorCompl H hH ω = 1 - eigenprojector H hH ω := by
  rfl

/-- `eigenprojector H hH ω` is an orthogonal projector. -/
theorem isOrthogonalProjector_eigenprojector (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ) :
    IsOrthogonalProjector (eigenprojector H hH ω) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0)
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    by_cases hi : hH.eigenvalues i = ω <;> simp [hi]
  have hD_idem : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : hH.eigenvalues i = ω <;> simp [hi]
  refine ⟨?_, ?_⟩
  · change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD_herm.eq,
      Matrix.mul_assoc]
  · change (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * Uᴴ
    calc
      (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU'U, mul_one]; simp [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hD_idem]

/-- `eigenprojectorCompl H hH ω` is an orthogonal projector. -/
theorem isOrthogonalProjector_eigenprojectorCompl (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ω : ℝ) : IsOrthogonalProjector (eigenprojectorCompl H hH ω) :=
  (isOrthogonalProjector_eigenprojector H hH ω).complement

/-- `H * P = ω • P` for the `ω`-eigenprojector `P` of `H`. -/
theorem mul_eigenprojector (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ) :
    H * eigenprojector H hH ω = (ω : ℂ) • eigenprojector H hH ω := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  unfold eigenprojector
  conv_lhs => arg 1; rw [hspec]
  calc
    U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ *
        (U * diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) * Uᴴ)
      = U * (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
          diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU'U, one_mul]
    _ = U * diagonal (fun i => (ω : ℂ) *
          (if hH.eigenvalues i = ω then (1 : ℂ) else 0)) * Uᴴ := by
        rw [diagonal_mul_diagonal]
        congr 2
        apply congrArg Matrix.diagonal
        ext i
        by_cases hi : hH.eigenvalues i = ω <;> simp [hi]
    _ = (ω : ℂ) •
          (U * diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) * Uᴴ) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
        rfl

/-- `P * H = ω • P` for the `ω`-eigenprojector `P` of `H`. -/
theorem eigenprojector_mul (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ) :
    eigenprojector H hH ω * H = (ω : ℂ) • eigenprojector H hH ω := by
  have h := congrArg Matrix.conjTranspose (mul_eigenprojector H hH ω)
  have hP := (isOrthogonalProjector_eigenprojector H hH ω).isHermitian.eq
  rw [conjTranspose_mul, hP, hH.eq, conjTranspose_smul, hP] at h
  simpa [Complex.star_def] using h

/-- `eigenprojectorCompl` diagonalization formula. -/
theorem eigenprojectorCompl_eq_conj_diagonal (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ) :
    eigenprojectorCompl H hH ω =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => if hH.eigenvalues i = ω then (0 : ℂ) else 1) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  unfold eigenprojectorCompl eigenprojector
  have h1 : (1 : Matrix ι ι ℂ) = U * diagonal (fun _ : ι => (1 : ℂ)) * Uᴴ := by
    rw [diagonal_one, mul_one, hUU']
  conv_lhs => rw [h1]
  rw [← sub_mul, ← mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : hH.eigenvalues i = ω <;> simp [hi]
  · simp [hij]

/-- `exp (-i t H) * P = exp (-i t ω) • P` for the `ω`-eigenprojector `P` of `H`. -/
theorem matrixExp_mul_eigenprojector (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * eigenprojector H hH ω =
      Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) • eigenprojector H hH ω := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  rw [matrixExp_hermitian_spectral hH t]
  unfold eigenprojector
  calc
    U * diagonal (fun i => Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) * Uᴴ *
        (U * diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) * Uᴴ)
      = U * (diagonal (fun i => Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) *
          diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU'U, one_mul]
    _ = U * diagonal (fun i =>
          Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) *
            (if hH.eigenvalues i = ω then (1 : ℂ) else 0)) * Uᴴ := by
        rw [diagonal_mul_diagonal]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hi : hH.eigenvalues i = ω <;> simp [hi]
        · simp [hij]
    _ = Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) •
          (U * diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) * Uᴴ) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
        rfl

/-- `P * exp (-i t H) = exp (-i t ω) • P` for the `ω`-eigenprojector `P` of `H`. -/
theorem eigenprojector_mul_matrixExp (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω t : ℝ) :
    eigenprojector H hH ω * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) =
      Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) • eigenprojector H hH ω := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  rw [matrixExp_hermitian_spectral hH t]
  unfold eigenprojector
  calc
    U * diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) * Uᴴ *
        (U * diagonal (fun i =>
          Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) * Uᴴ)
      = U * (diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) *
          diagonal (fun i =>
            Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ)))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU'U, one_mul]
    _ = U * diagonal (fun i =>
          Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) *
            (if hH.eigenvalues i = ω then (1 : ℂ) else 0)) * Uᴴ := by
        rw [diagonal_mul_diagonal]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hi : hH.eigenvalues i = ω <;> simp [hi]
        · simp [hij]
    _ = Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) •
          (U * diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) * Uᴴ) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
        rfl

/-- `eigenprojectorCompl H hH ω` commutes with `exp (-i t H)`. -/
theorem eigenprojectorCompl_commute_matrixExp (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω t : ℝ) :
    Commute (eigenprojectorCompl H hH ω)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) := by
  unfold Commute SemiconjBy eigenprojectorCompl
  rw [sub_mul, mul_sub, one_mul, mul_one, eigenprojector_mul_matrixExp,
    matrixExp_mul_eigenprojector]

/-- Characterisation of `eigenprojector`: a vector is fixed by `eigenprojector H hH ω` iff it is
an `ω`-eigenvector of `H`. -/
theorem eigenprojector_mulVec_eq_self_iff (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (v : ι → ℂ) :
    eigenprojector H hH ω *ᵥ v = v ↔ H *ᵥ v = (ω : ℂ) • v := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hv : v = U *ᵥ w := by simp [w, Matrix.mulVec_mulVec, hUU']
  have hUinj : Function.Injective (Matrix.mulVec U) := by
    intro x y hxy
    have := congrArg (Matrix.mulVec Uᴴ) hxy
    simpa [Matrix.mulVec_mulVec, hU'U] using this
  have hP_apply : eigenprojector H hH ω *ᵥ v =
      U *ᵥ (diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) *ᵥ w) := by
    unfold eigenprojector
    change (U * diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) * Uᴴ) *ᵥ v = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hH_apply : H *ᵥ v = U *ᵥ (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor
  · intro hp
    rw [hP_apply, hv] at hp
    have hw : diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) *ᵥ w = w :=
      hUinj hp
    have hdiag : diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w = (ω : ℂ) • w := by
      ext i
      have hwi := congrFun hw i
      simp only [mulVec_diagonal] at hwi ⊢
      by_cases hi : hH.eigenvalues i = ω
      · simp [hi]
      · simp only [hi, ↓reduceIte, zero_mul] at hwi
        simp [← hwi]
    rw [hH_apply, hdiag, Matrix.mulVec_smul, ← hv]
  · intro heig
    rw [hH_apply, hv, ← Matrix.mulVec_smul] at heig
    have hw : diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w = (ω : ℂ) • w := hUinj heig
    have hproj : diagonal (fun i => if hH.eigenvalues i = ω then (1 : ℂ) else 0) *ᵥ w = w := by
      ext i
      have hwi := congrFun hw i
      simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hwi ⊢
      by_cases hi : hH.eigenvalues i = ω
      · simp [hi]
      · have hne : (hH.eigenvalues i : ℂ) - (ω : ℂ) ≠ 0 := by
          intro h0
          apply hi
          exact_mod_cast sub_eq_zero.mp h0
        have hzero : ((hH.eigenvalues i : ℂ) - (ω : ℂ)) * w i = 0 := by
          rw [sub_mul]
          exact sub_eq_zero.mpr (by simpa using hwi)
        have hw0 : w i = 0 := (mul_eq_zero.mp hzero).resolve_left hne
        simp [hi, hw0]
    rw [hP_apply, hproj, ← hv]

end Eigenprojectors

section PathDerivativesAndAssumptions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealPath : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- First derivative along the unit interval `[0, 1]`. -/
@[expose] noncomputable def pathDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (s : ℝ) : E :=
  derivWithin f (Set.Icc (0 : ℝ) 1) s

/-- Second derivative along the unit interval `[0, 1]`. -/
@[expose] noncomputable def pathDeriv₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (s : ℝ) : E :=
  derivWithin (pathDeriv f) (Set.Icc (0 : ℝ) 1) s

/-- The path derivative of a constant function vanishes everywhere. -/
lemma pathDeriv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (s : ℝ) : pathDeriv (fun _ : ℝ => c) s = 0 := by
  simp [pathDeriv]

/-- On `[0, 1]`, `pathDeriv f s` equals `f'` whenever `HasDerivAt f f' s`. -/
lemma pathDeriv_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hd : HasDerivAt f f' s) :
    pathDeriv f s = f' :=
  hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)

/-- On `[0, 1]`, `pathDeriv₂ f s` equals `f''` whenever
`HasDerivWithinAt (pathDeriv f) f'' (Set.Icc 0 1) s`. -/
lemma pathDeriv₂_eq_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f'' : E} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hd : HasDerivWithinAt (pathDeriv f) f'' (Set.Icc (0 : ℝ) 1) s) :
    pathDeriv₂ f s = f'' :=
  hd.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)

/-- Technical assumptions on the Hamiltonian path `H(s)`, eigenvalue path `ω₀(s)`, and spectral
gap lower bound `Δ(s) ≥ Δ_m > 0` on `[0, 1]` (Section 1.1.2, `\label{assumptions}` of
`arXiv:2406.03972`). -/
structure SpectralAssumptions (H : ℝ → Matrix ι ι ℂ) (ω₀ Δ : ℝ → ℝ) (Δ_m : ℝ) : Prop where
  /-- `H(s)` is Hermitian for every `s ∈ [0, 1]`. -/
  hermitian : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian
  /-- `H` is twice continuously differentiable on `[0, 1]`. -/
  contDiff_H : ContDiffOn ℝ 2 H (Set.Icc (0 : ℝ) 1)
  /-- `ω₀` is continuous on `[0, 1]`. -/
  continuous_ω₀ : ContinuousOn ω₀ (Set.Icc (0 : ℝ) 1)
  /-- The minimum gap lower bound `Δ_m` is strictly positive. -/
  Δ_m_pos : 0 < Δ_m
  /-- `Δ(s) ≥ Δ_m` for every `s ∈ [0, 1]`. -/
  Δ_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1, Δ_m ≤ Δ s
  /-- `Δ(s) ≤ 1` for every `s ∈ [0, 1]`. -/
  Δ_le_one : ∀ s ∈ Set.Icc (0 : ℝ) 1, Δ s ≤ 1
  /-- `ω₀(s)` belongs to the spectrum of `H(s)` for every `s ∈ [0, 1]`. -/
  isEigenvalue : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), ∃ i, (hermitian s hs).eigenvalues i = ω₀ s
  /-- Every eigenvalue of `H(s)` distinct from `ω₀(s)` lies at distance at least `Δ(s)` from
  `ω₀(s)` (i.e. `Δ(s)` is a lower bound on the spectral gap). -/
  gap_isolated : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), ∀ i,
    |(hermitian s hs).eigenvalues i - ω₀ s| < Δ s → (hermitian s hs).eigenvalues i = ω₀ s

/-- `Δ(s) > 0` on `[0, 1]` under `SpectralAssumptions`. -/
theorem SpectralAssumptions.Δ_pos {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < Δ s :=
  lt_of_lt_of_le hA.Δ_m_pos (hA.Δ_ge s hs)

/-- The eigenprojector path `P(s)` associated to `SpectralAssumptions` (zero outside `[0, 1]`). -/
noncomputable def SpectralAssumptions.projector {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) (s : ℝ) : Matrix ι ι ℂ :=
  if hs : s ∈ Set.Icc (0 : ℝ) 1 then eigenprojector (H s) (hA.hermitian s hs) (ω₀ s) else 0

/-- The complementary projector path `Q(s) = 1 - P(s)`. -/
noncomputable def SpectralAssumptions.complProjector {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ}
    {Δ_m : ℝ} (hA : SpectralAssumptions H ω₀ Δ Δ_m) (s : ℝ) : Matrix ι ι ℂ :=
  1 - hA.projector s

/-- On `[0, 1]`, `hA.projector s` equals `eigenprojector (H s) (hA.hermitian s hs) (ω₀ s)`. -/
theorem SpectralAssumptions.projector_of_mem {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    hA.projector s = eigenprojector (H s) (hA.hermitian s hs) (ω₀ s) := by
  simp [SpectralAssumptions.projector, hs]

/-- `hA.complProjector s` equals `1 - hA.projector s`. -/
theorem SpectralAssumptions.complProjector_eq_one_sub {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ}
    {Δ_m : ℝ} (hA : SpectralAssumptions H ω₀ Δ Δ_m) (s : ℝ) :
    hA.complProjector s = 1 - hA.projector s := by
  rfl

/-- `hA.projector s + hA.complProjector s = 1`. -/
theorem SpectralAssumptions.projector_add_complProjector {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ}
    {Δ_m : ℝ} (hA : SpectralAssumptions H ω₀ Δ Δ_m) (s : ℝ) :
    hA.projector s + hA.complProjector s = 1 := by
  rw [hA.complProjector_eq_one_sub, add_sub_cancel]

/-- On `[0, 1]`, `hA.projector s` is an orthogonal projector. -/
theorem SpectralAssumptions.isOrthogonalProjector {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsOrthogonalProjector (hA.projector s) := by
  simp only [SpectralAssumptions.projector, hs, ↓reduceDIte]
  exact isOrthogonalProjector_eigenprojector _ _ _

/-- On `[0, 1]`, `hA.complProjector s` is an orthogonal projector. -/
theorem SpectralAssumptions.isOrthogonalProjector_compl {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ}
    {Δ_m : ℝ} (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsOrthogonalProjector (hA.complProjector s) :=
  (hA.isOrthogonalProjector hs).complement

/-- For any differentiable path `P` of idempotent matrices on `[0, 1]`, `P(s) P'(s) P(s) = 0`. -/
theorem projector_mul_deriv_mul_projector {P : ℝ → Matrix ι ι ℂ}
    (hP_idem : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s * P s = P s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hdiff : DifferentiableWithinAt ℝ P (Set.Icc (0 : ℝ) 1) s) :
    P s * pathDeriv P s * P s = 0 := by
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) s :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs
  have h1 : HasDerivWithinAt P (pathDeriv P s) (Set.Icc (0 : ℝ) 1) s :=
    hdiff.hasDerivWithinAt
  have hprod : HasDerivWithinAt (fun t => P t * P t)
      (pathDeriv P s * P s + P s * pathDeriv P s) (Set.Icc (0 : ℝ) 1) s :=
    h1.mul h1
  have hprod' : HasDerivWithinAt (fun t => P t * P t) (pathDeriv P s) (Set.Icc (0 : ℝ) 1) s :=
    h1.congr hP_idem (hP_idem s hs)
  have heq : pathDeriv P s = pathDeriv P s * P s + P s * pathDeriv P s :=
    (hprod'.derivWithin hu).symm.trans (hprod.derivWithin hu)
  have hP2 : P s * P s = P s := hP_idem s hs
  have hmul : P s * pathDeriv P s * P s =
      P s * pathDeriv P s * P s + P s * pathDeriv P s * P s := by
    calc
      P s * pathDeriv P s * P s
          = P s * (pathDeriv P s * P s + P s * pathDeriv P s) * P s := by rw [← heq]
      _ = P s * pathDeriv P s * (P s * P s) + (P s * P s) * pathDeriv P s * P s := by
            simp [mul_add, add_mul, Matrix.mul_assoc]
      _ = P s * pathDeriv P s * P s + P s * pathDeriv P s * P s := by rw [hP2]
  have hsub := congrArg (fun M => M - P s * pathDeriv P s * P s) hmul
  simpa using hsub.symm

/-- For any differentiable path `P` of idempotent matrices on `[0, 1]`,
`(1 - P(s)) P'(s) (1 - P(s)) = 0`. -/
theorem complProjector_mul_deriv_mul_complProjector {P : ℝ → Matrix ι ι ℂ}
    (hP_idem : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s * P s = P s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hdiff : DifferentiableWithinAt ℝ P (Set.Icc (0 : ℝ) 1) s) :
    (1 - P s) * pathDeriv P s * (1 - P s) = 0 := by
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) s :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs
  have h1 : HasDerivWithinAt P (pathDeriv P s) (Set.Icc (0 : ℝ) 1) s := hdiff.hasDerivWithinAt
  have hprod : HasDerivWithinAt (fun t => P t * P t)
      (pathDeriv P s * P s + P s * pathDeriv P s) (Set.Icc (0 : ℝ) 1) s := h1.mul h1
  have hprod' : HasDerivWithinAt (fun t => P t * P t) (pathDeriv P s) (Set.Icc (0 : ℝ) 1) s :=
    h1.congr hP_idem (hP_idem s hs)
  have heq : pathDeriv P s = pathDeriv P s * P s + P s * pathDeriv P s :=
    (hprod'.derivWithin hu).symm.trans (hprod.derivWithin hu)
  have hP2 : P s * P s = P s := hP_idem s hs
  have hPQ : P s * (1 - P s) = 0 := by rw [mul_sub, mul_one, hP2, sub_self]
  have hQP : (1 - P s) * P s = 0 := by rw [sub_mul, one_mul, hP2, sub_self]
  calc
    (1 - P s) * pathDeriv P s * (1 - P s)
        = (1 - P s) * (pathDeriv P s * P s + P s * pathDeriv P s) * (1 - P s) := by rw [← heq]
    _ = (1 - P s) * pathDeriv P s * (P s * (1 - P s)) +
        ((1 - P s) * P s) * pathDeriv P s * (1 - P s) := by
          simp [mul_add, add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hPQ, hQP, mul_zero, zero_mul, zero_mul, add_zero]

/-- Normalized expected time complexity `T = ∫₀¹ λ(s) / Δ(s) ds` as written in Section 2
(`main.tex:168`, Theorems 2–3). -/
@[expose] noncomputable def expectedTime (lam Δ : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, lam s / Δ s

/-- Integral formula for `expectedTime`. -/
lemma expectedTime_eq_integral (lam Δ : ℝ → ℝ) :
    expectedTime lam Δ = ∫ s in (0 : ℝ)..1, lam s / Δ s := rfl

/-- Constant-rate evaluation of `expectedTime`. -/
lemma expectedTime_const (lam : ℝ) (Δ : ℝ → ℝ) :
    expectedTime (fun _ => lam) Δ = lam * ∫ s in (0 : ℝ)..1, (Δ s)⁻¹ := by
  unfold expectedTime
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]

/-- The constant `t₀ = 2.32132` from Proposition 1 (`main.tex:149`). -/
@[expose] def phaseRandomisationConst : ℝ := 2.32132

/-- Exact numerical value `t₀ = 2.32132`. -/
lemma phaseRandomisationConst_eq_val : phaseRandomisationConst = 2.32132 := rfl

/-- Positivity of `t₀ = 2.32132`. -/
lemma phaseRandomisationConst_pos : 0 < phaseRandomisationConst := by
  rw [phaseRandomisationConst_eq_val]; norm_num

/-- Unnormalized expected evolution time `t₀ * ∫₀¹ λ(s) / Δ(s) ds` incorporating `t₀` from
Proposition 1. -/
@[expose] noncomputable def expectedEvolutionTime (lam Δ : ℝ → ℝ) : ℝ :=
  phaseRandomisationConst * expectedTime lam Δ

end PathDerivativesAndAssumptions

end Papers.arxiv_2406_03972
