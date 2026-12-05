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
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2411_01420.Preliminaries

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum Operators, Single-Qubit Gates, and Tensor Powers

Formalizes the quantum information primitives, POVM elements, orthogonal projectors, operator and
trace norm inequalities, Pauli-$X$ / Hadamard / $R_X(\theta)$ single-qubit gates, initial ancilla
state $|\psi_0\rangle = R_X(\pi/3)|0\rangle$, and $n$-copy tensor powers and local operator sums
$\sum_{r=1}^n A_{(r)}$ used in Pulkit Sinha, *Dimension Independent and Computationally Efficient
Shadow Tomography* (`arXiv:2411.01420`).

## Main definitions

- `IsPOVMElement` and `IsProjector`: POVM effects $0 \le M \le I$ and orthogonal projectors
  (`main.tex:164,254-260`).
- `expectVal`: shadow expectation $\mathbb{E}_\rho[M] = \mathrm{Tr}[M\rho]$ (`main.tex:259`).
- `pauliX`, `hadamardMat`, `pauliZ`, `rotX`, `psiZero`: single-qubit gates and initial ancilla
  state $|\psi_0\rangle = R_X(\pi/3)|0\rangle$ (`main.tex:240-250,409`).
- `tensorPow`, `singleFactor`, `sumSingleFactor`: $n$-copy tensor powers and local sums
  $\sum_{r=1}^n A_{(r)}$ (`main.tex:422-425`).

## Main results

- `expectVal_mem_Icc`, `l2_opNorm_le_one_of_isPOVMElement`,
  `l2_opNorm_commutator_le_half_of_isPOVMElement`, `norm_trace_mul_le_of_isDensityMatrix`:
  operator-norm and expectation-value bounds for POVM elements and density matrices.
- `rotX_eq_cos_sub_I_sin`, `hadamard_mulVec_psiZero_norm_sq`, `rotX_mulVec_psiZero_prob`:
  exact single-qubit gate and ancilla statistics.
- `exp_smul_sumSingleFactor`: $\exp(c \sum_{r=1}^n A_{(r)}) = \exp(c A)^{\otimes n}$ for
  Hermitian $A$ (`main.tex:488`).
-/

public section

noncomputable section

open Cslib.Quantum Matrix
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder

namespace Papers.arxiv_2411_01420

/-! ### POVM Elements, Projectors, and Expectation Values -/

section POVMDefs

variable {ι : Type*} [DecidableEq ι]

/-- A POVM element is a positive semidefinite operator `M` satisfying `0 ≤ M ≤ I`
(`main.tex:164,259`). -/
def IsPOVMElement (M : Matrix ι ι ℂ) : Prop :=
  M.PosSemidef ∧ (1 - M).PosSemidef

theorem isPOVMElement_iff {M : Matrix ι ι ℂ} :
    IsPOVMElement M ↔ M.PosSemidef ∧ (1 - M).PosSemidef := by
  rw [IsPOVMElement]

theorem IsPOVMElement.isHermitian {M : Matrix ι ι ℂ} (hM : IsPOVMElement M) :
    M.IsHermitian :=
  hM.1.isHermitian

theorem IsPOVMElement.posSemidef {M : Matrix ι ι ℂ} (hM : IsPOVMElement M) :
    M.PosSemidef :=
  hM.1

theorem IsPOVMElement.one_sub_posSemidef {M : Matrix ι ι ℂ} (hM : IsPOVMElement M) :
    (1 - M).PosSemidef :=
  hM.2

end POVMDefs

section POVMElements

variable {ι : Type*} [Fintype ι]

/-- An orthogonal projector is a Hermitian idempotent operator (`main.tex:610,654`). -/
def IsProjector (M : Matrix ι ι ℂ) : Prop :=
  M.IsHermitian ∧ M * M = M

theorem isProjector_iff {M : Matrix ι ι ℂ} :
    IsProjector M ↔ M.IsHermitian ∧ M * M = M := by
  rw [IsProjector]

theorem IsProjector.isHermitian {M : Matrix ι ι ℂ} (hM : IsProjector M) :
    M.IsHermitian :=
  hM.1

theorem IsProjector.mul_self {M : Matrix ι ι ℂ} (hM : IsProjector M) :
    M * M = M :=
  hM.2

theorem IsProjector.eigenvalues_eq_zero_or_one [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : IsProjector M) (a : ι) :
    hM.isHermitian.eigenvalues a = 0 ∨ hM.isHermitian.eigenvalues a = 1 := by
  let U : Matrix ι ι ℂ := (hM.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i : ℂ))
  have hspec : M = U * D * Uᴴ := by
    have h := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hM.1.eigenvectorUnitary.2
  have hU_r : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hM.1.eigenvectorUnitary.2
  have hdiag : Uᴴ * M * U = D := by
    calc
      Uᴴ * M * U = Uᴴ * (U * D * Uᴴ) * U := congrArg (fun X ↦ Uᴴ * X * U) hspec
      _ = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hU_mul, one_mul, mul_one]
  have hsq : D * D = D := by
    rw [← hdiag]
    calc
      (Uᴴ * M * U) * (Uᴴ * M * U)
        = Uᴴ * M * (U * Uᴴ) * M * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (M * M) * U := by rw [hU_r, mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * M * U := congrArg (fun X ↦ Uᴴ * X * U) hM.2
  have hent := congrFun (congrFun hsq a) a
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hent
  have hre : hM.1.eigenvalues a * hM.1.eigenvalues a = hM.1.eigenvalues a := by
    exact_mod_cast hent
  have hfac : hM.1.eigenvalues a * (hM.1.eigenvalues a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The shadow expectation $\mathbb{E}_\rho[M] = \mathrm{Tr}[M \rho]$ (`main.tex:259`),
taken as a real number (which equals the full complex trace for Hermitian `M` and `ρ`). -/
def expectVal (ρ M : Matrix ι ι ℂ) : ℝ :=
  (M * ρ).trace.re

theorem expectVal_eq_re_trace (ρ M : Matrix ι ι ℂ) :
    expectVal ρ M = (M * ρ).trace.re := by
  rw [expectVal]

/-- For Hermitian `M` and Hermitian `ρ`, `Tr(M ρ)` is real (`(M * ρ).trace.im = 0`). -/
theorem trace_mul_im_eq_zero {M ρ : Matrix ι ι ℂ} (hM : M.IsHermitian) (hρ : ρ.IsHermitian) :
    (M * ρ).trace.im = 0 := by
  have hstar : star (M * ρ).trace = (M * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hM.eq, hρ.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hstar

theorem trace_mul_eq_ofReal_expectVal {ρ M : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (hM : M.IsHermitian) :
    (M * ρ).trace = (expectVal ρ M : ℂ) := by
  apply Complex.ext
  · simp [expectVal]
  · simp [trace_mul_im_eq_zero hM hρ]

variable [DecidableEq ι]

theorem isHermitian_I_smul_commutator {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (Complex.I • commutator A B).IsHermitian := by
  rw [Matrix.IsHermitian, commutator_eq, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.eq, hB.eq,
    neg_smul, ← smul_neg, neg_sub]

theorem IsProjector.isPOVMElement {M : Matrix ι ι ℂ} (hM : IsProjector M) :
    IsPOVMElement M := by
  refine ⟨?_, ?_⟩
  · have h1 : M = Mᴴ * M := by rw [hM.1.eq, hM.2]
    rw [h1]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  · have h1 : 1 - M = (1 - M)ᴴ * (1 - M) := by
      rw [conjTranspose_sub, conjTranspose_one, hM.1.eq]
      simp [sub_mul, mul_sub, hM.2]
    rw [h1]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - M)

theorem expectVal_mem_Icc {ρ M : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hM : IsPOVMElement M) :
    expectVal ρ M ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ (M * ρ).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hM.1 hρ.posSemidef
  have h2 : 0 ≤ ((1 - M) * ρ).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hM.2 hρ.posSemidef
  rw [Complex.le_def] at h1 h2
  have hre1 : 0 ≤ expectVal ρ M := by simpa [expectVal] using h1.1
  have hre2 : expectVal ρ M ≤ 1 := by
    have hsub : ((1 - M) * ρ).trace = 1 - (M * ρ).trace := by
      rw [sub_mul, one_mul, Matrix.trace_sub, hρ.trace_eq_one]
    rw [hsub] at h2
    have h2re : 0 ≤ 1 - expectVal ρ M := by
      simpa [expectVal] using h2.1
    linarith
  exact ⟨hre1, hre2⟩

theorem l2_opNorm_conj_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) :
    ‖U * A * Uᴴ‖ = ‖A‖ := by
  have hU_mul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_norm : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
    rw [hU_mul] at hsq
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ ↦ by simp)
    nlinarith [norm_nonneg U]
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  refine le_antisymm ?_ ?_
  · calc
      ‖U * A * Uᴴ‖ ≤ ‖U * A‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖A‖) * ‖Uᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  · calc
      ‖A‖ = ‖Uᴴ * (U * A * Uᴴ) * U‖ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_mul, one_mul,
          Matrix.mul_assoc, hU_mul, mul_one]
      _ ≤ ‖Uᴴ * (U * A * Uᴴ)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖U * A * Uᴴ‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖U * A * Uᴴ‖) * 1 := by gcongr
      _ = ‖U * A * Uᴴ‖ := by ring

theorem isHermitian_eigenvalues_mem_Icc_of_isPOVMElement {M : Matrix ι ι ℂ}
    (hM : IsPOVMElement M) (a : ι) :
    hM.isHermitian.eigenvalues a ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hM.1.eigenvalues_nonneg a, ?_⟩
  have h_eig := hM.isHermitian.eigenvalues_eq a
  have h_pos := hM.2.re_dotProduct_nonneg (hM.isHermitian.eigenvectorBasis a).ofLp
  simp only [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h_pos
  have h_norm : RCLike.re (star (hM.isHermitian.eigenvectorBasis a).ofLp ⬝ᵥ
      (hM.isHermitian.eigenvectorBasis a).ofLp) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hM.isHermitian.eigenvectorBasis.orthonormal.1 a]
    simp
  rw [h_norm] at h_pos
  simpa [h_eig] using h_pos

theorem l2_opNorm_eq_sup_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ‖A‖ = ‖fun a : ι ↦ (hA.eigenvalues a : ℂ)‖ := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  conv_lhs => rw [hspec]
  have hU : (hA.eigenvectorUnitary : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    hA.eigenvectorUnitary.2
  rw [show (star hA.eigenvectorUnitary : Matrix ι ι ℂ) =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ from rfl,
    l2_opNorm_conj_unitary hU, Matrix.l2_opNorm_diagonal]
  rfl

theorem l2_opNorm_le_one_of_isPOVMElement {M : Matrix ι ι ℂ} (hM : IsPOVMElement M) :
    ‖M‖ ≤ 1 := by
  rw [l2_opNorm_eq_sup_eigenvalues hM.isHermitian]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ ?_
  have ha := isHermitian_eigenvalues_mem_Icc_of_isPOVMElement hM a
  rw [Complex.norm_real, Real.norm_of_nonneg ha.1]
  exact ha.2

theorem l2_opNorm_sub_half_le_of_isPOVMElement {M : Matrix ι ι ℂ} (hM : IsPOVMElement M) :
    ‖M - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)‖ ≤ 1 / 2 := by
  have hspec := hM.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let U : Matrix ι ι ℂ := hM.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hM.isHermitian.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hsub : M - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      U * Matrix.diagonal (fun a ↦ ((hM.isHermitian.eigenvalues a - 1 / 2 : ℝ) : ℂ)) * Uᴴ := by
    have hdiag_const : Matrix.diagonal (fun _ : ι ↦ ((1 / 2 : ℝ) : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    have h1 : ((1 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        U * Matrix.diagonal (fun _ : ι ↦ ((1 / 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiag_const, mul_smul_comm, smul_mul_assoc, mul_one, hUUh]
    conv_lhs => rw [hspec, h1]
    change U * Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * Uᴴ -
        U * Matrix.diagonal (fun _ : ι ↦ ((1 / 2 : ℝ) : ℂ)) * Uᴴ = _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [hab, Matrix.diagonal]
  rw [hsub, l2_opNorm_conj_unitary hU, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun a ↦ ?_
  have ha := isHermitian_eigenvalues_mem_Icc_of_isPOVMElement hM a
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ha.1, ha.2]

theorem commutator_sub_scalar_left {A B : Matrix ι ι ℂ} (c : ℂ) :
    commutator (A - c • (1 : Matrix ι ι ℂ)) B = commutator A B := by
  simp [commutator_eq, sub_mul, mul_sub]

theorem commutator_sub_scalar_right {A B : Matrix ι ι ℂ} (c : ℂ) :
    commutator A (B - c • (1 : Matrix ι ι ℂ)) = commutator A B := by
  simp [commutator_eq, sub_mul, mul_sub]

theorem l2_opNorm_commutator_le_half_of_isPOVMElement {M₁ M₂ : Matrix ι ι ℂ}
    (hM₁ : IsPOVMElement M₁) (hM₂ : IsPOVMElement M₂) :
    ‖commutator M₁ M₂‖ ≤ 1 / 2 := by
  let A := M₁ - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  let B := M₂ - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  have hA : ‖A‖ ≤ 1 / 2 := l2_opNorm_sub_half_le_of_isPOVMElement hM₁
  have hB : ‖B‖ ≤ 1 / 2 := l2_opNorm_sub_half_le_of_isPOVMElement hM₂
  have hEq : commutator M₁ M₂ = commutator A B := by
    rw [← commutator_sub_scalar_left ((1 / 2 : ℝ) : ℂ),
      ← commutator_sub_scalar_right ((1 / 2 : ℝ) : ℂ)]
  rw [hEq, commutator_eq]
  calc
    ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ (1 / 2) * (1 / 2) + (1 / 2) * (1 / 2) := by gcongr
    _ = 1 / 2 := by ring

theorem l2_opNorm_commutator_commutator_le_of_isPOVMElement {M₁ M₂ : Matrix ι ι ℂ}
    (hM₁ : IsPOVMElement M₁) :
    ‖commutator M₁ (commutator M₁ M₂)‖ ≤ ‖commutator M₁ M₂‖ := by
  let A := M₁ - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  have hA : ‖A‖ ≤ 1 / 2 := l2_opNorm_sub_half_le_of_isPOVMElement hM₁
  have hEq : commutator M₁ (commutator M₁ M₂) = commutator A (commutator M₁ M₂) :=
    (commutator_sub_scalar_left ((1 / 2 : ℝ) : ℂ)).symm
  rw [hEq, commutator_eq]
  calc
    ‖A * commutator M₁ M₂ - commutator M₁ M₂ * A‖
      ≤ ‖A * commutator M₁ M₂‖ + ‖commutator M₁ M₂ * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖commutator M₁ M₂‖ + ‖commutator M₁ M₂‖ * ‖A‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ (1 / 2) * ‖commutator M₁ M₂‖ + ‖commutator M₁ M₂‖ * (1 / 2) := by gcongr
    _ = ‖commutator M₁ M₂‖ := by ring

/-- For any density matrix `ρ` and any operator `X`, `‖Tr(X ρ)‖ ≤ ‖X‖` (Euclidean operator norm). -/
theorem norm_trace_mul_le_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (X : Matrix ι ι ℂ) :
    ‖(X * ρ).trace‖ ≤ ‖X‖ := by
  have hspec := hρ.posSemidef.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let U : Matrix ι ι ℂ := hρ.posSemidef.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hρ.posSemidef.isHermitian.eigenvectorUnitary.2
  let p : ι → ℝ := hρ.posSemidef.isHermitian.eigenvalues
  have hp_nonneg : ∀ a, 0 ≤ p a := fun a ↦ hρ.posSemidef.eigenvalues_nonneg a
  have hp_sum : ∑ a : ι, p a = 1 := by
    have htr := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr.symm
    simpa [p] using hre
  let Y : Matrix ι ι ℂ := Uᴴ * X * U
  have htr_eq : (X * ρ).trace = ∑ a : ι, (p a : ℂ) * Y a a := by
    have h1 : (X * ρ).trace = (Y * Matrix.diagonal (fun a ↦ (p a : ℂ))).trace := by
      conv_lhs => rw [hspec]
      change (X * (U * Matrix.diagonal (fun a ↦ (p a : ℂ)) * Uᴴ)).trace = _
      rw [← mul_assoc, Matrix.trace_mul_cycle, mul_assoc]
      simp [Y, mul_assoc]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Matrix.mul_diagonal, mul_comm]
  have hY_diag : ∀ a : ι, ‖Y a a‖ ≤ ‖X‖ := fun a ↦ by
    have hU' : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hY_norm : ‖Y‖ = ‖X‖ := by
      have := l2_opNorm_conj_unitary hU' X
      simpa [Y, conjTranspose_conjTranspose] using this
    rw [← hY_norm]
    let e : EuclideanSpace ℂ ι := Cslib.Quantum.ket a
    have he_norm : ‖e‖ = 1 := Cslib.Quantum.norm_ket a
    have hmul : ‖(WithLp.toLp 2 (Y *ᵥ e.ofLp) : EuclideanSpace ℂ ι)‖ ≤ ‖Y‖ := by
      have h := Matrix.l2_opNorm_mulVec Y e
      simpa [he_norm] using h
    have hcomp : ‖Y a a‖ ≤ ‖(WithLp.toLp 2 (Y *ᵥ e.ofLp) : EuclideanSpace ℂ ι)‖ := by
      have hle := PiLp.norm_apply_le (WithLp.toLp 2 (Y *ᵥ e.ofLp) : EuclideanSpace ℂ ι) a
      have hval : (Y *ᵥ e.ofLp) a = Y a a := by
        simp [e, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
      simpa [hval] using hle
    exact hcomp.trans hmul
  rw [htr_eq]
  calc
    ‖∑ a : ι, (p a : ℂ) * Y a a‖
      ≤ ∑ a : ι, ‖(p a : ℂ) * Y a a‖ := norm_sum_le _ _
    _ = ∑ a : ι, p a * ‖Y a a‖ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg a)]
    _ ≤ ∑ a : ι, p a * ‖X‖ :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hY_diag a) (hp_nonneg a)
    _ = (∑ a : ι, p a) * ‖X‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖X‖ := by rw [hp_sum, one_mul]

end POVMElements

/-! ### Pauli $X$, Hadamard Basis, $R_X(\theta)$, and Initial Ancilla State $|\psi_0\rangle$ -/

section SingleQubit

/-- Pauli $X$ matrix on `Bool` (`false` = $|0\rangle$, `true` = $|1\rangle$, `main.tex:240-243`). -/
def pauliX : Matrix Bool Bool ℂ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

theorem pauliX_apply (i j : Bool) : pauliX i j = if i ≠ j then 1 else 0 := by
  rw [pauliX]; rfl

/-- Single-qubit Hadamard matrix (`H |0⟩ = |+⟩`, `H |1⟩ = |-⟩`, `main.tex:245`). -/
def hadamardMat : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j ↦ if i && j then -1 else 1

/-- Pauli $Z$ matrix `diag(1, -1)`. -/
def pauliZ : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b : Bool ↦ if b then (-1 : ℂ) else 1

theorem pauliZ_eq_diagonal :
    pauliZ = Matrix.diagonal (fun b : Bool ↦ if b then (-1 : ℂ) else 1) := by
  rw [pauliZ]

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  cases i <;> cases j <;> simp [pauliX, Matrix.mul_apply]

theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [pauliX]

theorem isHermitian_hadamardMat : hadamardMat.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [hadamardMat]

private lemma sqrt2_sq_inv_mul_two : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ * 2 = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [h2]
  norm_num

theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [hadamardMat, Matrix.mul_apply] <;> ring_nf <;> simp [sqrt2_sq_inv_mul_two]

theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_hadamardMat.eq,
    hadamardMat_mul_self]

/-- Hadamard diagonalization of Pauli $X$: `X = H Z H` (`main.tex:245`). -/
theorem pauliX_eq_hadamard_conj_pauliZ :
    pauliX = hadamardMat * pauliZ * hadamardMat := by
  ext i j
  cases i <;> cases j <;>
    simp [pauliX, pauliZ, hadamardMat, Matrix.mul_apply] <;> ring_nf <;>
    simp [sqrt2_sq_inv_mul_two]

/-- Single-qubit $X$-rotation gate $R_X(\theta) = \exp(-i \frac{\theta}{2} X)$
(`main.tex:247-250`). -/
def rotX (θ : ℝ) : Matrix Bool Bool ℂ :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliX)

theorem rotX_eq_exp (θ : ℝ) :
    rotX θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliX) := by
  rw [rotX]

/-- Closed-form matrix identity for $R_X(\theta)$ (`main.tex:248-250`):
$R_X(\theta) = \cos(\theta/2) I - i \sin(\theta/2) X$. -/
theorem rotX_eq_cos_sub_I_sin (θ : ℝ) :
    rotX θ = (Real.cos (θ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliX := by
  let z : ℂ := -Complex.I * ((θ / 2 : ℝ) : ℂ)
  let c : ℂ := (Real.cos (θ / 2) : ℂ)
  let s : ℂ := (Real.sin (θ / 2) : ℂ)
  change rotX θ = c • (1 : Matrix Bool Bool ℂ) - (Complex.I * s) • pauliX
  have hH_unit : IsUnit hadamardMat :=
    isUnit_iff_exists_inv.mpr ⟨hadamardMat, hadamardMat_mul_self⟩
  have hH_inv : hadamardMat⁻¹ = hadamardMat := Matrix.inv_eq_right_inv hadamardMat_mul_self
  have hconj : z • pauliX = hadamardMat * (z • pauliZ) * hadamardMat⁻¹ := by
    rw [hH_inv, pauliX_eq_hadamard_conj_pauliZ, mul_smul_comm, smul_mul_assoc]
  have hdiag : z • pauliZ = Matrix.diagonal (fun b : Bool ↦ if b then -z else z) := by
    ext i j
    cases i <;> cases j <;> simp [pauliZ]
  rw [rotX, hconj, Matrix.exp_conj _ _ hH_unit, hH_inv, hdiag, Matrix.exp_diagonal]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, h2]
  have hexp_pos : NormedSpace.exp z = Complex.exp z := (Complex.exp_eq_exp_ℂ).symm ▸ rfl
  have hexp_neg : NormedSpace.exp (-z) = Complex.exp (-z) := (Complex.exp_eq_exp_ℂ).symm ▸ rfl
  have hz1 : z = -((θ / 2 : ℝ) : ℂ) * Complex.I := by simp [z]; ring
  have hz2 : -z = ((θ / 2 : ℝ) : ℂ) * Complex.I := by simp [z]; ring
  have hcos : (Complex.exp z + Complex.exp (-z)) / 2 = c := by
    dsimp only [c]
    rw [Complex.ofReal_cos, Complex.cos, hz2, hz1, add_comm]
  have hsin : (Complex.exp z - Complex.exp (-z)) / 2 = -Complex.I * s := by
    dsimp only [s]
    rw [Complex.ofReal_sin, Complex.sin, hz2, hz1]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    simp [Complex.I_sq]
    ring
  ext i j
  cases i <;> cases j
  · suffices
        (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-z) * (Real.sqrt 2 : ℂ)⁻¹ +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp z * (Real.sqrt 2 : ℂ)⁻¹ = c by
      simpa [Matrix.mul_apply, hadamardMat, pauliX, hexp_pos, hexp_neg] using this
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-z) * (Real.sqrt 2 : ℂ)⁻¹ +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp z * (Real.sqrt 2 : ℂ)⁻¹
        = (Complex.exp z + Complex.exp (-z)) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
            ring
      _ = (Complex.exp z + Complex.exp (-z)) / 2 := by rw [hinv, div_eq_mul_inv]
      _ = c := hcos
  · suffices
        -((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-z) * (Real.sqrt 2 : ℂ)⁻¹) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp z * (Real.sqrt 2 : ℂ)⁻¹ = -(Complex.I * s) by
      simpa [Matrix.mul_apply, hadamardMat, pauliX, hexp_pos, hexp_neg] using this
    calc
      -((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-z) * (Real.sqrt 2 : ℂ)⁻¹) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp z * (Real.sqrt 2 : ℂ)⁻¹
        = (Complex.exp z - Complex.exp (-z)) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
            ring
      _ = (Complex.exp z - Complex.exp (-z)) / 2 := by rw [hinv, div_eq_mul_inv]
      _ = -(Complex.I * s) := by rw [hsin]; ring
  · suffices
        -((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-z) * (Real.sqrt 2 : ℂ)⁻¹) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp z * (Real.sqrt 2 : ℂ)⁻¹ = -(Complex.I * s) by
      simpa [Matrix.mul_apply, hadamardMat, pauliX, hexp_pos, hexp_neg] using this
    calc
      -((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-z) * (Real.sqrt 2 : ℂ)⁻¹) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp z * (Real.sqrt 2 : ℂ)⁻¹
        = (Complex.exp z - Complex.exp (-z)) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
            ring
      _ = (Complex.exp z - Complex.exp (-z)) / 2 := by rw [hinv, div_eq_mul_inv]
      _ = -(Complex.I * s) := by rw [hsin]; ring
  · suffices
        (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-z) * (Real.sqrt 2 : ℂ)⁻¹ +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp z * (Real.sqrt 2 : ℂ)⁻¹ = c by
      simpa [Matrix.mul_apply, hadamardMat, pauliX, hexp_pos, hexp_neg] using this
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-z) * (Real.sqrt 2 : ℂ)⁻¹ +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp z * (Real.sqrt 2 : ℂ)⁻¹
        = (Complex.exp z + Complex.exp (-z)) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
            ring
      _ = (Complex.exp z + Complex.exp (-z)) / 2 := by rw [hinv, div_eq_mul_inv]
      _ = c := hcos

theorem rotX_add (θ₁ θ₂ : ℝ) : rotX (θ₁ + θ₂) = rotX θ₁ * rotX θ₂ := by
  rw [rotX_eq_cos_sub_I_sin, rotX_eq_cos_sub_I_sin, rotX_eq_cos_sub_I_sin]
  rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.cos_add, Real.sin_add]
  simp only [sub_mul, mul_sub, smul_mul_smul_comm, mul_one, one_mul, pauliX_mul_self]
  ext i j
  cases i <;> cases j <;> simp [pauliX] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem rotX_mem_unitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hstar : (rotX θ)ᴴ = rotX (-θ) := by
    rw [rotX_eq_cos_sub_I_sin, rotX_eq_cos_sub_I_sin, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_smul, conjTranspose_one, isHermitian_pauliX.eq]
    simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    ext i j
    cases i <;> cases j <;> simp [pauliX]
  rw [hstar, ← rotX_add, add_neg_cancel, rotX_eq_cos_sub_I_sin]
  simp

/-- Initial ancilla qubit state $|\psi_0\rangle = R_X(\pi/3)|0\rangle =
\frac{\sqrt{3}|0\rangle - i|1\rangle}{2}$ (`main.tex:409`). -/
def psiZero : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (rotX (Real.pi / 3) *ᵥ (Cslib.Quantum.ket false).ofLp)

theorem psiZero_apply_false : psiZero.ofLp false = (Real.sqrt 3 / 2 : ℂ) := by
  simp only [psiZero, rotX_eq_cos_sub_I_sin]
  simp [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, pauliX,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]

theorem psiZero_apply_true : psiZero.ofLp true = -Complex.I / 2 := by
  simp only [psiZero, rotX_eq_cos_sub_I_sin]
  simp [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, pauliX,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  ring

theorem norm_psiZero : ‖psiZero‖ = 1 := by
  have hsq : ‖psiZero‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_bool, psiZero_apply_false, psiZero_apply_true]
    have h1 : ‖(Real.sqrt 3 / 2 : ℂ)‖ ^ 2 = 3 / 4 := by
      have : (Real.sqrt 3 / 2 : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 : ‖(-Complex.I / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
      rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
      norm_num
    linarith
  nlinarith [norm_nonneg psiZero]

/-- Measuring Pauli $X$ (Hadamard basis $|\pm\rangle$) on $|\psi_0\rangle$ yields outcomes $+1$
and $-1$ with equal probability $1/2$ (`main.tex:500`). -/
theorem hadamard_mulVec_psiZero_norm_sq (b : Bool) :
    ‖(hadamardMat *ᵥ psiZero.ofLp) b‖ ^ 2 = 1 / 2 := by
  have hval : (hadamardMat *ᵥ psiZero.ofLp) b =
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 3 / 2 + (if b then Complex.I / 2 else -Complex.I / 2)) := by
    cases b <;>
      simp [hadamardMat, Matrix.mulVec, dotProduct, psiZero_apply_false, psiZero_apply_true] <;>
      ring
  rw [hval, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  cases b
  · have hnorm : ‖(Real.sqrt 3 / 2 : ℂ) + -Complex.I / 2‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.neg_re,
        Complex.I_re, neg_zero, zero_div, add_zero, Complex.add_im, Complex.div_ofNat_im,
        Complex.ofReal_im, zero_div, Complex.neg_im, Complex.I_im, zero_add]
      nlinarith
    simp [hnorm]
  · have hnorm : ‖(Real.sqrt 3 / 2 : ℂ) + Complex.I / 2‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.I_re,
        zero_div, add_zero, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im,
        Complex.I_im, zero_add]
      nlinarith
    simp [hnorm]

/-- Computational-basis probabilities of $R_X(\theta)|\psi_0\rangle = R_X(\pi/3 + \theta)|0\rangle$
(`main.tex:438,442`). -/
theorem rotX_mulVec_psiZero_prob (θ : ℝ) (b : Bool) :
    ‖(rotX θ *ᵥ psiZero.ofLp) b‖ ^ 2 =
      if b then Real.sin ((Real.pi / 3 + θ) / 2) ^ 2 else Real.cos ((Real.pi / 3 + θ) / 2) ^ 2 := by
  have hvec : rotX θ *ᵥ psiZero.ofLp =
      rotX (Real.pi / 3 + θ) *ᵥ (Cslib.Quantum.ket false).ofLp := by
    rw [psiZero, Matrix.mulVec_mulVec, ← rotX_add, add_comm]
  rw [hvec, rotX_eq_cos_sub_I_sin]
  cases b
  · have h0 : (((Real.cos ((Real.pi / 3 + θ) / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin ((Real.pi / 3 + θ) / 2) : ℂ)) • pauliX) *ᵥ
        (Cslib.Quantum.ket false).ofLp) false = (Real.cos ((Real.pi / 3 + θ) / 2) : ℂ) := by
      simp [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, pauliX]
    rw [h0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  · have h1 : (((Real.cos ((Real.pi / 3 + θ) / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin ((Real.pi / 3 + θ) / 2) : ℂ)) • pauliX) *ᵥ
        (Cslib.Quantum.ket false).ofLp) true =
        -(Complex.I * (Real.sin ((Real.pi / 3 + θ) / 2) : ℂ)) := by
      simp [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, pauliX]
    rw [h1, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    rfl

/-- Diagonal entries of $H |\psi_0\rangle\langle\psi_0| H$ are both $1/2$ (`main.tex:500`). -/
theorem hadamard_pureState_psiZero_hadamard_diag (b : Bool) :
    (hadamardMat * Cslib.Quantum.pureState psiZero * hadamardMat) b b = ((2 : ℝ)⁻¹ : ℂ) := by
  have hv : (hadamardMat * Cslib.Quantum.pureState psiZero * hadamardMat) b b =
      ((hadamardMat *ᵥ psiZero.ofLp) b) * (starRingEnd ℂ) ((hadamardMat *ᵥ psiZero.ofLp) b) := by
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_bool, hadamardMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      map_add, map_mul, Complex.star_def]
    cases b <;> simp <;> ring
  rw [hv, Complex.mul_conj, Complex.normSq_eq_norm_sq, hadamard_mulVec_psiZero_norm_sq b]
  push_cast
  norm_num

end SingleQubit

/-! ### $n$-Copy Tensor Powers and Local Operator Sums -/

section TensorPowersBasic

variable {ι : Type*}

/-- $n$-fold tensor power $A^{\otimes n}$ on `Fin n → ι`. -/
def tensorPow (n : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g ↦ ∏ r : Fin n, A (f r) (g r)

theorem tensorPow_apply (n : ℕ) (A : Matrix ι ι ℂ) (f g : Fin n → ι) :
    tensorPow n A f g = ∏ r : Fin n, A (f r) (g r) := by
  rw [tensorPow]; rfl

theorem tensorPow_conjTranspose (n : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPow n A)ᴴ = tensorPow n Aᴴ := by
  ext f g
  simp [tensorPow]

end TensorPowersBasic

section TensorPowersDecEq

variable {ι : Type*} [DecidableEq ι]

/-- Single-factor operator $A_{(r)} = I^{\otimes (r-1)} \otimes A \otimes I^{\otimes (n-r)}$
acting on the $r$-th tensor copy (`main.tex:425`). -/
def singleFactor (n : ℕ) (r : Fin n) (A : Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g ↦
    A (f r) (g r) * ∏ s ∈ Finset.univ.erase r, if f s = g s then (1 : ℂ) else 0

theorem singleFactor_apply (n : ℕ) (r : Fin n) (A : Matrix ι ι ℂ) (f g : Fin n → ι) :
    singleFactor n r A f g =
      A (f r) (g r) * ∏ s ∈ Finset.univ.erase r, if f s = g s then (1 : ℂ) else 0 := by
  rw [singleFactor]; rfl

/-- Sum of single-factor operators $\sum_{r=1}^n A_{(r)}$ (`main.tex:422`). -/
def sumSingleFactor (n : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ∑ r : Fin n, singleFactor n r A

theorem tensorPow_one (n : ℕ) :
    tensorPow n (1 : Matrix ι ι ℂ) = (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) := by
  ext f g
  by_cases hfg : f = g
  · subst hfg; simp [tensorPow]
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hfg
    rw [tensorPow_apply, Matrix.one_apply_ne hfg]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

theorem tensorPow_diagonal (n : ℕ) (d : ι → ℂ) :
    tensorPow n (Matrix.diagonal d) =
      Matrix.diagonal (fun f : Fin n → ι ↦ ∏ r : Fin n, d (f r)) := by
  ext f g
  by_cases hfg : f = g
  · subst hfg; simp [tensorPow]
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hfg
    rw [tensorPow_apply, Matrix.diagonal_apply_ne _ hfg]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

theorem sumSingleFactor_diagonal (n : ℕ) (d : ι → ℂ) :
    sumSingleFactor n (Matrix.diagonal d) =
      Matrix.diagonal (fun f : Fin n → ι ↦ ∑ r : Fin n, d (f r)) := by
  ext f g
  simp only [sumSingleFactor, Matrix.sum_apply, singleFactor, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hfg : f = g
  · subst hfg
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hfg h).elim)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : f r = g r
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp hfg
      have hsr : s ≠ r := fun h ↦ hs (h ▸ hr)
      have hprod : ∏ t ∈ Finset.univ.erase r, (if f t = g t then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (by simp [hs])
      simp [hprod]
    · simp [hr]

end TensorPowersDecEq

section TensorPowersFintype

variable {ι : Type*} [Fintype ι]

theorem tensorPow_mul (n : ℕ) (A B : Matrix ι ι ℂ) :
    tensorPow n A * tensorPow n B = tensorPow n (A * B) := by
  ext f g
  simp only [Matrix.mul_apply, tensorPow_apply]
  have h : ∀ h : Fin n → ι,
      (∏ r : Fin n, A (f r) (h r)) * (∏ r : Fin n, B (h r) (g r)) =
        ∏ r : Fin n, (A (f r) (h r) * B (h r) (g r)) :=
    fun h ↦ (Finset.prod_mul_distrib).symm
  simp_rw [h]
  exact (Fintype.prod_sum fun r x ↦ A (f r) x * B x (g r)).symm

theorem tensorPow_trace (n : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPow n A).trace = A.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag, tensorPow_apply]
  have h := (Fintype.prod_sum (fun (_ : Fin n) (x : ι) ↦ A x x)).symm
  simpa using h

end TensorPowersFintype

theorem posSemidef_tensorPow {ι : Type*} [Finite ι] (n : ℕ) {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) :
    (tensorPow n A).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  have hdiag : (Matrix.diagonal (fun f : Fin n → ι ↦
      ∏ r : Fin n, (hA.isHermitian.eigenvalues (f r) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro f
    have hnonneg : 0 ≤ ∏ r : Fin n, hA.isHermitian.eigenvalues (f r) :=
      Finset.prod_nonneg fun r _ ↦ hA.eigenvalues_nonneg (f r)
    exact_mod_cast hnonneg
  have hEq : tensorPow n A =
      tensorPow n U * Matrix.diagonal (fun f : Fin n → ι ↦
        ∏ r : Fin n, (hA.isHermitian.eigenvalues (f r) : ℂ)) * (tensorPow n U)ᴴ := by
    conv_lhs => rw [hspec]
    change tensorPow n (U * Matrix.diagonal (fun a ↦ (hA.isHermitian.eigenvalues a : ℂ)) * Uᴴ) = _
    rw [← tensorPow_mul, ← tensorPow_mul, tensorPow_conjTranspose, tensorPow_diagonal]
  rw [hEq]
  exact hdiag.mul_mul_conjTranspose_same (tensorPow n U)

theorem isDensityMatrix_tensorPow {ι : Type*} [Fintype ι] (n : ℕ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (tensorPow n ρ) where
  posSemidef := posSemidef_tensorPow n hρ.posSemidef
  trace_eq_one := by rw [tensorPow_trace, hρ.trace_eq_one, one_pow]

section TensorPowersFull

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tensorPow_mem_unitaryGroup (n : ℕ) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    tensorPow n U ∈ Matrix.unitaryGroup (Fin n → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorPow_conjTranspose,
    tensorPow_mul]
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [hUUh, tensorPow_one]

theorem singleFactor_conj_tensorPow (n : ℕ) (r : Fin n) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    tensorPow n U * singleFactor n r A * (tensorPow n U)ᴴ = singleFactor n r (U * A * Uᴴ) := by
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  ext f g
  have hEntry : ∀ x y : ι, (U * Uᴴ) x y = if x = y then 1 else 0 := fun x y ↦ by
    rw [hUUh, Matrix.one_apply]
  simp only [Matrix.mul_apply, tensorPow_conjTranspose, tensorPow_apply, singleFactor,
    Matrix.of_apply]
  have hL : ∀ k : Fin n → ι,
      (∑ j : Fin n → ι, (∏ s : Fin n, U (f s) (j s)) *
        (A (j r) (k r) * ∏ s ∈ Finset.univ.erase r, if j s = k s then (1 : ℂ) else 0)) =
      (U * A) (f r) (k r) * ∏ s ∈ Finset.univ.erase r, U (f s) (k s) := fun k ↦ by
    have hterm : ∀ j : Fin n → ι,
        (∏ s : Fin n, U (f s) (j s)) *
          (A (j r) (k r) * ∏ s ∈ Finset.univ.erase r, if j s = k s then (1 : ℂ) else 0) =
        (U (f r) (j r) * A (j r) (k r)) *
          ∏ s ∈ Finset.univ.erase r, (U (f s) (j s) * if j s = k s then (1 : ℂ) else 0) :=
      fun j ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Finset.prod_mul_distrib]
        ring
    simp_rw [hterm]
    let e : (Fin n → ι) ≃ ι × ({s : Fin n // s ≠ r} → ι) :=
      { toFun := fun j ↦ (j r, fun s ↦ j s.1)
        invFun := fun p s ↦ if h : s = r then p.1 else p.2 ⟨s, h⟩
        left_inv := fun j ↦ by ext s; by_cases h : s = r <;> simp [h]
        right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp) (funext fun s ↦ by simp [s.2]) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ x : ι,
        (∑ y : {s : Fin n // s ≠ r} → ι,
          (U (f r) (e.symm (x, y) r) * A (e.symm (x, y) r) (k r)) *
            ∏ s ∈ Finset.univ.erase r,
              (U (f s) (e.symm (x, y) s) * if e.symm (x, y) s = k s then (1 : ℂ) else 0)) =
        (U (f r) x * A x (k r)) * ∏ s ∈ Finset.univ.erase r, U (f s) (k s) := fun x ↦ by
      have hcoeff : ∀ y : {s : Fin n // s ≠ r} → ι, e.symm (x, y) r = x := fun y ↦ by simp [e]
      simp_rw [hcoeff, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single (fun s : {s : Fin n // s ≠ r} ↦ k s.1)]
      · refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
        simp [e, hsr]
      · intro y _ hy
        obtain ⟨⟨s, hsr⟩, hys⟩ := Function.ne_iff.mp hy
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) ?_
        simp [e, hsr, hys]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.sum_mul, Matrix.mul_apply]
  simp_rw [hL]
  have hterm2 : ∀ k : Fin n → ι,
      ((U * A) (f r) (k r) * ∏ s ∈ Finset.univ.erase r, U (f s) (k s)) *
        (∏ s : Fin n, Uᴴ (k s) (g s)) =
      ((U * A) (f r) (k r) * Uᴴ (k r) (g r)) *
        ∏ s ∈ Finset.univ.erase r, (U (f s) (k s) * Uᴴ (k s) (g s)) := fun k ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ Uᴴ (k s) (g s)) (Finset.mem_univ r),
      Finset.prod_mul_distrib]
    ring
  simp_rw [hterm2]
  have hprod_sum : (∑ k : Fin n → ι,
      ((U * A) (f r) (k r) * Uᴴ (k r) (g r)) *
        ∏ s ∈ Finset.univ.erase r, (U (f s) (k s) * Uᴴ (k s) (g s))) =
      ((U * A * Uᴴ) (f r) (g r)) *
        ∏ s ∈ Finset.univ.erase r, (U * Uᴴ) (f s) (g s) := by
    let F : Fin n → ι → ℂ := fun s x ↦
      if s = r then (U * A) (f r) x * Uᴴ x (g r) else U (f s) x * Uᴴ x (g s)
    have hF : ∀ k : Fin n → ι,
        ((U * A) (f r) (k r) * Uᴴ (k r) (g r)) *
          ∏ s ∈ Finset.univ.erase r, (U (f s) (k s) * Uᴴ (k s) (g s)) =
        ∏ s : Fin n, F s (k s) := fun k ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ F s (k s)) (Finset.mem_univ r)]
      congr 1
      · simp [F]
      · refine Finset.prod_congr rfl fun s hs ↦ ?_
        simp [F, (Finset.mem_erase.mp hs).1]
    simp_rw [hF]
    rw [← Fintype.prod_sum F,
      ← Finset.mul_prod_erase Finset.univ (fun s ↦ ∑ x : ι, F s x) (Finset.mem_univ r)]
    congr 1
    · simp [F, Matrix.mul_apply]
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      simp [F, (Finset.mem_erase.mp hs).1, Matrix.mul_apply]
  rw [hprod_sum]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ hEntry (f s) (g s)

theorem sumSingleFactor_conj_tensorPow (n : ℕ) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    tensorPow n U * sumSingleFactor n A * (tensorPow n U)ᴴ = sumSingleFactor n (U * A * Uᴴ) := by
  simp only [sumSingleFactor, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ singleFactor_conj_tensorPow n r hU A

/-- For Hermitian `A`, `exp (c • ∑ r, A_{(r)}) = (exp (c • A))^⊗n` (`main.tex:488`). -/
theorem exp_smul_sumSingleFactor (n : ℕ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • sumSingleFactor n A) = tensorPow n (NormedSpace.exp (c • A)) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hA.eigenvectorUnitary.2
  have hUn : tensorPow n U ∈ Matrix.unitaryGroup (Fin n → ι) ℂ := tensorPow_mem_unitaryGroup n hU
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUnUnh : tensorPow n U * (tensorPow n U)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUn
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨Uᴴ, hUUh⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUUh
  have hUn_unit : IsUnit (tensorPow n U) :=
    isUnit_iff_exists_inv.mpr ⟨(tensorPow n U)ᴴ, hUnUnh⟩
  have hUn_inv : (tensorPow n U)⁻¹ = (tensorPow n U)ᴴ := Matrix.inv_eq_right_inv hUnUnh
  let d : ι → ℂ := fun a ↦ (hA.eigenvalues a : ℂ)
  have hA_eq : A = U * Matrix.diagonal d * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hsum_eq : c • sumSingleFactor n A =
      tensorPow n U * Matrix.diagonal (fun f : Fin n → ι ↦ ∑ r : Fin n, c * d (f r)) *
        (tensorPow n U)⁻¹ := by
    rw [hUn_inv, hA_eq, ← sumSingleFactor_conj_tensorPow n hU, sumSingleFactor_diagonal,
      ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext f g
    by_cases hfg : f = g <;> simp [hfg, Finset.mul_sum]
  have hsingle_eq : c • A = U * Matrix.diagonal (fun a ↦ c * d a) * U⁻¹ := by
    rw [hU_inv, hA_eq, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [hsum_eq, hsingle_eq, Matrix.exp_conj _ _ hUn_unit, Matrix.exp_conj _ _ hU_unit,
    Matrix.exp_diagonal, Matrix.exp_diagonal, hUn_inv, hU_inv,
    ← tensorPow_mul, ← tensorPow_mul, tensorPow_conjTranspose, tensorPow_diagonal]
  congr 2
  ext f g
  by_cases hfg : f = g
  · subst hfg
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
    have hℂ : ∀ z : ℂ, NormedSpace.exp z = Complex.exp z := fun z ↦
      (Complex.exp_eq_exp_ℂ).symm ▸ rfl
    simp_rw [hℂ, Complex.exp_sum]
  · simp [hfg]

end TensorPowersFull

end Papers.arxiv_2411_01420
