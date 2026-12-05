module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Agliari, Alberto Fachechi, Domenico
   Luongo, "A spectral approach to Hebbian-like neural networks", arXiv:2401.16114,
   https://arxiv.org/abs/2401.16114, DOI: https://doi.org/10.1016/j.amc.2024.128689. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import PaperLib.Probability.Distributions.BiasedRademacher

/-!
# Framework, Coupling Matrices, and Ensembles for Dreaming Hopfield Networks

This module formalizes the foundational objects, coupling matrices, thermodynamic-limit regime, and
probabilistic ensembles of Elena Agliari, Alberto Fachechi, and Domenico Luongo, *A spectral
approach to Hebbian-like neural networks* (`arXiv:2401.16114v1`).

Specifically:
1. **Binary spin vectors** (`IsBinarySpin`) in `{-1, 1}^N` and basic algebraic properties.
2. **Unified correlation and dreaming coupling matrices** (`correlationMatrix`,
   `hebbianCouplingMatrix`, `dreamingCouplingMatrix`) associated with an arbitrary real information
   matrix `X : Matrix κ (Fin N) ℝ` and normalization scalar `D`.
3. **Eigenvalue streaming maps** (`eigenvalueStream`, `eigenvalueStreamInv`) relating Hebbian
   (`t = 0`) eigenvalues to dreaming (`t ≥ 0`) eigenvalues.
4. **Three learning and storage settings**:
   * *Basic storing* (`basicCorrelationMatrix`, `basicHebbianMatrix`, `basicCouplingMatrix`);
   * *Supervised storing* (`corruptedExample`, `empiricalNoiseMean`, `empiricalClassMean`,
     `supervisedCorrelationMatrix`, `supervisedHebbianMatrix`, `supervisedCouplingMatrix`, and
     their infinite-sample limits `supervisedLimitHebbianMatrix`,
     `supervisedLimitCouplingMatrix`);
   * *Unsupervised storing* (`unsupervisedInfoMatrix`, `unsupervisedCorrelationMatrix`,
     `unsupervisedHebbianMatrix`, `unsupervisedCouplingMatrix`, and their infinite-sample limits
     `unsupervisedLimitHebbianMatrix`, `unsupervisedLimitCouplingMatrix`).
5. **Dataset quality properties**: expectation `r` of archetype alignment (`r = 0` giving expected
   orthogonality) and almost-sure exact replication at `r = 1`.
6. **Thermodynamic limit** (`IsThermodynamicLimit`) and canonical Rademacher and
   Gaussian-approximation ensemble predicates (`IsIIDStandardRademacher`, `IsIIDBiasedRademacher`,
   `IsGaussianApproximation`).

## Main declarations

* `Papers.arxiv_2401_16114.IsBinarySpin`
* `Papers.arxiv_2401_16114.correlationMatrix`,
  `Papers.arxiv_2401_16114.hebbianCouplingMatrix`,
  `Papers.arxiv_2401_16114.dreamingCouplingMatrix`
* `Papers.arxiv_2401_16114.eigenvalueStream`,
  `Papers.arxiv_2401_16114.eigenvalueStreamInv`
* `Papers.arxiv_2401_16114.basicCorrelationMatrix`,
  `Papers.arxiv_2401_16114.basicHebbianMatrix`,
  `Papers.arxiv_2401_16114.basicCouplingMatrix`
* `Papers.arxiv_2401_16114.corruptedExample`,
  `Papers.arxiv_2401_16114.empiricalNoiseMean`,
  `Papers.arxiv_2401_16114.empiricalClassMean`,
  `Papers.arxiv_2401_16114.supervisedCorrelationMatrix`,
  `Papers.arxiv_2401_16114.supervisedCouplingMatrix`,
  `Papers.arxiv_2401_16114.supervisedLimitHebbianMatrix`,
  `Papers.arxiv_2401_16114.supervisedLimitCouplingMatrix`
* `Papers.arxiv_2401_16114.unsupervisedInfoMatrix`,
  `Papers.arxiv_2401_16114.unsupervisedCorrelationMatrix`,
  `Papers.arxiv_2401_16114.unsupervisedCouplingMatrix`,
  `Papers.arxiv_2401_16114.unsupervisedLimitHebbianMatrix`,
  `Papers.arxiv_2401_16114.unsupervisedLimitCouplingMatrix`
* `Papers.arxiv_2401_16114.integral_corruptedExample_mul_archetype`,
  `Papers.arxiv_2401_16114.ae_corruptedExample_eq_archetype_of_one`
* `Papers.arxiv_2401_16114.IsThermodynamicLimit`,
  `Papers.arxiv_2401_16114.IsIIDStandardRademacher`,
  `Papers.arxiv_2401_16114.IsIIDBiasedRademacher`,
  `Papers.arxiv_2401_16114.IsGaussianApproximation`

## Source correspondence

* `AFL_RMT_2023_AMC.tex` (`arXiv:2401.16114v1`):
  * `\label{sec:framework}`, `\label{eq:what}` (lines 126–196):
    `correlationMatrix`, `hebbianCouplingMatrix`, `dreamingCouplingMatrix`, and the basic,
    supervised, and unsupervised specializations. Note that the unnumbered display equations on
    lines 157 and 165 contain typographical slips relative to `\label{eq:what}` (line 194); we
    follow `\label{eq:what}`, which all theorems and proofs in the paper use.
  * Remark 1 (lines 175–177): `integral_corruptedExample_mul_archetype`,
    `integral_corruptedExample_mul_archetype_zero`, `ae_corruptedExample_eq_archetype_of_one`.
  * Definition 1 (Thermodynamic limit, lines 186–189): `IsThermodynamicLimit`.
  * `\label{eq:lambda_streaming}` (line 206) and Appendix A (line 705): `eigenvalueStream`,
    `eigenvalueStreamInv`.
  * Working assumption (Gaussian approximation, lines 409–415): `IsGaussianApproximation`.
-/

public section

namespace Papers.arxiv_2401_16114

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

/-! ### Binary spin vectors -/

/-- A vector `σ : ι → ℝ` is a binary spin configuration if every coordinate lies in `{-1, 1}`. -/
def IsBinarySpin {ι : Type*} (σ : ι → ℝ) : Prop :=
  ∀ i, σ i ∈ ({-1, 1} : Set ℝ)

@[simp]
theorem isBinarySpin_iff {ι : Type*} {σ : ι → ℝ} :
    IsBinarySpin σ ↔ ∀ i, σ i = -1 ∨ σ i = 1 := by
  simp [IsBinarySpin]

/-- Every coordinate of a binary spin vector equals `-1` or `1`. -/
theorem IsBinarySpin.eq_neg_one_or_one {ι : Type*} {σ : ι → ℝ} (hσ : IsBinarySpin σ) (i : ι) :
    σ i = -1 ∨ σ i = 1 :=
  isBinarySpin_iff.mp hσ i

/-- Every coordinate square of a binary spin vector equals `1`. -/
theorem IsBinarySpin.sq_eq_one {ι : Type*} {σ : ι → ℝ} (hσ : IsBinarySpin σ) (i : ι) :
    σ i ^ 2 = 1 := by
  rcases hσ.eq_neg_one_or_one i with h | h <;> simp [h]

/-- Every coordinate self-product of a binary spin vector equals `1`. -/
theorem IsBinarySpin.mul_self_eq_one {ι : Type*} {σ : ι → ℝ} (hσ : IsBinarySpin σ) (i : ι) :
    σ i * σ i = 1 := by
  simpa [sq] using hσ.sq_eq_one i

/-- Every coordinate absolute value of a binary spin vector equals `1`. -/
theorem IsBinarySpin.abs_eq_one {ι : Type*} {σ : ι → ℝ} (hσ : IsBinarySpin σ) (i : ι) :
    |σ i| = 1 := by
  rcases hσ.eq_neg_one_or_one i with h | h <;> simp [h]

/-- Every coordinate of a binary spin vector is nonzero. -/
theorem IsBinarySpin.ne_zero {ι : Type*} {σ : ι → ℝ} (hσ : IsBinarySpin σ) (i : ι) :
    σ i ≠ 0 := by
  rcases hσ.eq_neg_one_or_one i with h | h <;> norm_num [h]

/-- Pointwise multiplication preserves binary spin vectors. -/
theorem IsBinarySpin.mul {ι : Type*} {σ τ : ι → ℝ} (hσ : IsBinarySpin σ) (hτ : IsBinarySpin τ) :
    IsBinarySpin (fun i ↦ σ i * τ i) := by
  rw [isBinarySpin_iff]
  intro i
  rcases hσ.eq_neg_one_or_one i with h1 | h1 <;>
    rcases hτ.eq_neg_one_or_one i with h2 | h2 <;> simp [h1, h2]

/-- The all-ones vector is a binary spin vector. -/
theorem isBinarySpin_const_one (ι : Type*) : IsBinarySpin (fun _ : ι ↦ (1 : ℝ)) := by
  simp

/-- The all-minus-ones vector is a binary spin vector. -/
theorem isBinarySpin_const_neg_one (ι : Type*) : IsBinarySpin (fun _ : ι ↦ (-1 : ℝ)) := by
  simp

/-! ### Unified correlation, Hebbian, and dreaming coupling matrices -/

private theorem isHermitian_smul_real {m : Type*} (c : ℝ) {A : Matrix m m ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Pattern/example correlation matrix `C = (1 / D) • (X * Xᵀ)` associated with an information
matrix `X : Matrix κ (Fin N) ℝ` and normalization scalar `D`. -/
noncomputable def correlationMatrix {κ : Type*} {N : ℕ} (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    Matrix κ κ ℝ :=
  (1 / D) • (X * Xᵀ)

theorem correlationMatrix_def {κ : Type*} {N : ℕ} (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    correlationMatrix D X = (1 / D) • (X * Xᵀ) := by rfl

@[simp]
theorem correlationMatrix_apply {κ : Type*} {N : ℕ} (D : ℝ) (X : Matrix κ (Fin N) ℝ) (μ ν : κ) :
    correlationMatrix D X μ ν = (1 / D) * ∑ i : Fin N, X μ i * X ν i := by
  simp [correlationMatrix, Matrix.mul_apply]

/-- Symmetric property of `correlationMatrix D X`. -/
theorem isSymm_correlationMatrix {κ : Type*} {N : ℕ} (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    (correlationMatrix D X).IsSymm := by
  ext μ ν
  simp [Matrix.transpose_apply, mul_comm]

/-- Hermitian property of `correlationMatrix D X` over `ℝ`. -/
theorem isHermitian_correlationMatrix {κ : Type*} {N : ℕ} (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    (correlationMatrix D X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_correlationMatrix D X

/-- Positive semidefiniteness of `correlationMatrix D X` for `0 ≤ D`. -/
theorem posSemidef_correlationMatrix {κ : Type*} {N : ℕ} [Finite κ] {D : ℝ} (hD : 0 ≤ D)
    (X : Matrix κ (Fin N) ℝ) :
    (correlationMatrix D X).PosSemidef := by
  cases nonempty_fintype κ
  rw [correlationMatrix_def]
  have hXX : (X * Xᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X
  exact hXX.smul (one_div_nonneg.mpr hD)

section HebbianAndDreaming

variable {κ : Type*} {N : ℕ} [Fintype κ]

/-- Hebbian coupling matrix `J^0 = (1 / D) • (Xᵀ * X)` on `Fin N`. -/
noncomputable def hebbianCouplingMatrix (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 / D) • (Xᵀ * X)

theorem hebbianCouplingMatrix_def (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    hebbianCouplingMatrix D X = (1 / D) • (Xᵀ * X) := by rfl

@[simp]
theorem hebbianCouplingMatrix_apply (D : ℝ) (X : Matrix κ (Fin N) ℝ) (i j : Fin N) :
    hebbianCouplingMatrix D X i j = (1 / D) * ∑ μ : κ, X μ i * X μ j := by
  simp [hebbianCouplingMatrix, Matrix.mul_apply]

/-- Symmetric property of `hebbianCouplingMatrix D X`. -/
theorem isSymm_hebbianCouplingMatrix (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    (hebbianCouplingMatrix D X).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, mul_comm]

/-- Hermitian property of `hebbianCouplingMatrix D X` over `ℝ`. -/
theorem isHermitian_hebbianCouplingMatrix (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    (hebbianCouplingMatrix D X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_hebbianCouplingMatrix D X

/-- Positive semidefiniteness of `hebbianCouplingMatrix D X` for `0 ≤ D`. -/
theorem posSemidef_hebbianCouplingMatrix {D : ℝ} (hD : 0 ≤ D) (X : Matrix κ (Fin N) ℝ) :
    (hebbianCouplingMatrix D X).PosSemidef := by
  rw [hebbianCouplingMatrix_def]
  have hXX : (Xᵀ * X).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  exact hXX.smul (one_div_nonneg.mpr hD)

/-- Dreaming Hopfield coupling matrix
`J(t) = (1 / D) • (Xᵀ * ((1 + t) • (1 + t • C)⁻¹) * X)` where `C = correlationMatrix D X` and
`t : ℝ` is the dreaming time. -/
noncomputable def dreamingCouplingMatrix [DecidableEq κ] (D : ℝ) (X : Matrix κ (Fin N) ℝ)
    (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / D) • (Xᵀ * ((1 + t) • (1 + t • correlationMatrix D X)⁻¹) * X)

theorem dreamingCouplingMatrix_def [DecidableEq κ] (D : ℝ) (X : Matrix κ (Fin N) ℝ) (t : ℝ) :
    dreamingCouplingMatrix D X t =
      (1 / D) • (Xᵀ * ((1 + t) • (1 + t • correlationMatrix D X)⁻¹) * X) := by rfl

@[simp]
theorem dreamingCouplingMatrix_apply [DecidableEq κ] (D : ℝ) (X : Matrix κ (Fin N) ℝ) (t : ℝ)
    (i j : Fin N) :
    dreamingCouplingMatrix D X t i j =
      (1 / D) * ∑ μ : κ, ∑ ν : κ,
        X μ i * ((1 + t) * (1 + t • correlationMatrix D X)⁻¹ μ ν) * X ν j := by
  simp only [dreamingCouplingMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_mul]

@[simp]
theorem dreamingCouplingMatrix_zero [DecidableEq κ] (D : ℝ) (X : Matrix κ (Fin N) ℝ) :
    dreamingCouplingMatrix D X 0 = hebbianCouplingMatrix D X := by
  rw [dreamingCouplingMatrix_def, hebbianCouplingMatrix_def, zero_smul, add_zero, add_zero,
    one_smul, inv_one, Matrix.mul_one]

/-- Hermitian property of `dreamingCouplingMatrix D X t` over `ℝ`. -/
theorem isHermitian_dreamingCouplingMatrix [DecidableEq κ] (D : ℝ) (X : Matrix κ (Fin N) ℝ)
    (t : ℝ) : (dreamingCouplingMatrix D X t).IsHermitian := by
  have h1 : (1 + t • correlationMatrix D X).IsHermitian :=
    Matrix.isHermitian_one.add (isHermitian_smul_real t (isHermitian_correlationMatrix D X))
  have hInv : ((1 + t • correlationMatrix D X)⁻¹).IsHermitian := h1.inv
  rw [Matrix.IsHermitian, dreamingCouplingMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hInvSymm : ((1 + t • correlationMatrix D X)⁻¹)ᵀ = (1 + t • correlationMatrix D X)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hInv.eq
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, hInvSymm, Matrix.mul_assoc]

/-- Symmetric property of `dreamingCouplingMatrix D X t`. -/
theorem isSymm_dreamingCouplingMatrix [DecidableEq κ] (D : ℝ) (X : Matrix κ (Fin N) ℝ) (t : ℝ) :
    (dreamingCouplingMatrix D X t).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isHermitian_dreamingCouplingMatrix D X t).eq

end HebbianAndDreaming

/-! ### Eigenvalue streaming maps -/

/-- Forward dreaming eigenvalue streaming map `λ₀ ↦ (1 + t) * λ₀ / (1 + t * λ₀)`. -/
noncomputable def eigenvalueStream (t lam0 : ℝ) : ℝ :=
  (1 + t) * lam0 / (1 + t * lam0)

theorem eigenvalueStream_def (t lam0 : ℝ) :
    eigenvalueStream t lam0 = (1 + t) * lam0 / (1 + t * lam0) := by rfl

@[simp]
theorem eigenvalueStream_zero_left (lam0 : ℝ) : eigenvalueStream 0 lam0 = lam0 := by
  simp [eigenvalueStream]

@[simp]
theorem eigenvalueStream_zero_right (t : ℝ) : eigenvalueStream t 0 = 0 := by
  simp [eigenvalueStream]

/-- Fixed point `eigenvalueStream t 1 = 1` whenever `1 + t ≠ 0`. -/
theorem eigenvalueStream_one_right {t : ℝ} (ht : 1 + t ≠ 0) : eigenvalueStream t 1 = 1 := by
  simp [eigenvalueStream, ht]

/-- Inverse dreaming eigenvalue streaming map `λ ↦ λ / (1 + t * (1 - λ))`. -/
noncomputable def eigenvalueStreamInv (t lam : ℝ) : ℝ :=
  lam / (1 + t * (1 - lam))

theorem eigenvalueStreamInv_def (t lam : ℝ) :
    eigenvalueStreamInv t lam = lam / (1 + t * (1 - lam)) := by rfl

@[simp]
theorem eigenvalueStreamInv_zero_left (lam : ℝ) : eigenvalueStreamInv 0 lam = lam := by
  simp [eigenvalueStreamInv]

@[simp]
theorem eigenvalueStreamInv_zero_right (t : ℝ) : eigenvalueStreamInv t 0 = 0 := by
  simp [eigenvalueStreamInv]

@[simp]
theorem eigenvalueStreamInv_one_right (t : ℝ) : eigenvalueStreamInv t 1 = 1 := by
  simp [eigenvalueStreamInv]

/-- Left-inverse identity `eigenvalueStreamInv t (eigenvalueStream t λ₀) = λ₀` when `1 + t ≠ 0` and
`1 + t * λ₀ ≠ 0`. -/
theorem eigenvalueStreamInv_eigenvalueStream {t lam0 : ℝ} (ht : 1 + t ≠ 0)
    (hden : 1 + t * lam0 ≠ 0) :
    eigenvalueStreamInv t (eigenvalueStream t lam0) = lam0 := by
  rw [eigenvalueStreamInv_def, eigenvalueStream_def]
  have h2 : 1 + t * (1 - (1 + t) * lam0 / (1 + t * lam0)) = (1 + t) / (1 + t * lam0) := by
    field_simp [hden]
    ring
  rw [h2]
  field_simp [ht, hden]

/-- Right-inverse identity `eigenvalueStream t (eigenvalueStreamInv t λ) = λ` when `1 + t ≠ 0` and
`1 + t * (1 - λ) ≠ 0`. -/
theorem eigenvalueStream_eigenvalueStreamInv {t lam : ℝ} (ht : 1 + t ≠ 0)
    (hden : 1 + t * (1 - lam) ≠ 0) :
    eigenvalueStream t (eigenvalueStreamInv t lam) = lam := by
  rw [eigenvalueStream_def, eigenvalueStreamInv_def]
  have h2 : 1 + t * (lam / (1 + t * (1 - lam))) = (1 + t) / (1 + t * (1 - lam)) := by
    field_simp [hden]
    ring
  rw [h2]
  field_simp [ht, hden]

/-! ### Setting a): Basic storing -/

/-- Correlation matrix `C = (1 / N) • (ξ * ξᵀ)` in the basic storing setting (`P` patterns on `N`
neurons). -/
noncomputable def basicCorrelationMatrix {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) :
    Matrix (Fin P) (Fin P) ℝ :=
  correlationMatrix (N : ℝ) ξ

theorem basicCorrelationMatrix_def {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) :
    basicCorrelationMatrix ξ = correlationMatrix (N : ℝ) ξ := by rfl

@[simp]
theorem basicCorrelationMatrix_apply {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (μ ν : Fin P) :
    basicCorrelationMatrix ξ μ ν = (1 / (N : ℝ)) * ∑ i : Fin N, ξ μ i * ξ ν i := by
  simp [basicCorrelationMatrix]

/-- Hebbian coupling matrix `J^0 = (1 / N) • (ξᵀ * ξ)` in the basic storing setting. -/
noncomputable def basicHebbianMatrix {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  hebbianCouplingMatrix (N : ℝ) ξ

theorem basicHebbianMatrix_def {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) :
    basicHebbianMatrix ξ = hebbianCouplingMatrix (N : ℝ) ξ := by rfl

@[simp]
theorem basicHebbianMatrix_apply {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (i j : Fin N) :
    basicHebbianMatrix ξ i j = (1 / (N : ℝ)) * ∑ μ : Fin P, ξ μ i * ξ μ j := by
  simp [basicHebbianMatrix]

/-- Dreaming coupling matrix `J^ξ(t)` in the basic storing setting. -/
noncomputable def basicCouplingMatrix {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dreamingCouplingMatrix (N : ℝ) ξ t

theorem basicCouplingMatrix_def {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    basicCouplingMatrix ξ t = dreamingCouplingMatrix (N : ℝ) ξ t := by rfl

@[simp]
theorem basicCouplingMatrix_zero {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) :
    basicCouplingMatrix ξ 0 = basicHebbianMatrix ξ := by
  simp [basicCouplingMatrix, basicHebbianMatrix]

/-- Hermitian property of `basicCouplingMatrix ξ t`. -/
theorem isHermitian_basicCouplingMatrix {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    (basicCouplingMatrix ξ t).IsHermitian :=
  isHermitian_dreamingCouplingMatrix (N : ℝ) ξ t

/-- Hermitian property of `basicHebbianMatrix ξ`. -/
theorem isHermitian_basicHebbianMatrix {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) :
    (basicHebbianMatrix ξ).IsHermitian :=
  isHermitian_hebbianCouplingMatrix (N : ℝ) ξ

/-! ### Setting b): Supervised storing -/

/-- Corrupted example entry `ξ^{μ, A}_i = χ^{μ, A}_i * ζ^μ_i` obtained by multiplying ground-truth
archetype `ζ` entrywise by multiplicative noise `χ`. -/
def corruptedExample {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (μ : Fin P) (A : Fin M) (i : Fin N) : ℝ :=
  χ μ A i * ζ μ i

@[simp]
theorem corruptedExample_apply {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (μ : Fin P) (A : Fin M) (i : Fin N) :
    corruptedExample ζ χ μ A i = χ μ A i * ζ μ i := by rfl

/-- Empirical within-class noise mean `χ̄^μ_i = (1 / M) * ∑_A χ^{μ, A}_i`. -/
noncomputable def empiricalNoiseMean {P M N : ℕ} (χ : Fin P → Fin M → Fin N → ℝ) :
    Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun μ i ↦ (1 / (M : ℝ)) * ∑ A : Fin M, χ μ A i

@[simp]
theorem empiricalNoiseMean_apply {P M N : ℕ} (χ : Fin P → Fin M → Fin N → ℝ)
    (μ : Fin P) (i : Fin N) :
    empiricalNoiseMean χ μ i = (1 / (M : ℝ)) * ∑ A : Fin M, χ μ A i := by
  simp [empiricalNoiseMean]

/-- Empirical within-class example mean `ξ̄^μ_i = (1 / M) * ∑_A ξ^{μ, A}_i`. -/
noncomputable def empiricalClassMean {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) : Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun μ i ↦ (1 / (M : ℝ)) * ∑ A : Fin M, corruptedExample ζ χ μ A i

@[simp]
theorem empiricalClassMean_apply {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (μ : Fin P) (i : Fin N) :
    empiricalClassMean ζ χ μ i = (1 / (M : ℝ)) * ∑ A : Fin M, corruptedExample ζ χ μ A i := by
  simp [empiricalClassMean]

/-- Factorization `ξ̄^μ_i = χ̄^μ_i * ζ^μ_i` of the empirical class mean into empirical noise mean
times ground-truth archetype. -/
theorem empiricalClassMean_eq_noiseMean_mul {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (μ : Fin P) (i : Fin N) :
    empiricalClassMean ζ χ μ i = empiricalNoiseMean χ μ i * ζ μ i := by
  simp [← Finset.sum_mul, mul_assoc]

/-- Correlation matrix `C^s` of the empirical class means in the supervised setting. -/
noncomputable def supervisedCorrelationMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  correlationMatrix (N : ℝ) (empiricalClassMean ζ χ)

theorem supervisedCorrelationMatrix_def {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) :
    supervisedCorrelationMatrix ζ χ = correlationMatrix (N : ℝ) (empiricalClassMean ζ χ) := by rfl

/-- Hebbian coupling matrix `J^{s, 0}_M` in the supervised setting (`t = 0`). -/
noncomputable def supervisedHebbianMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  hebbianCouplingMatrix (N : ℝ) (empiricalClassMean ζ χ)

theorem supervisedHebbianMatrix_def {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) :
    supervisedHebbianMatrix ζ χ = hebbianCouplingMatrix (N : ℝ) (empiricalClassMean ζ χ) := by rfl

/-- Dreaming coupling matrix `J^s_M(t)` in the supervised setting. -/
noncomputable def supervisedCouplingMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dreamingCouplingMatrix (N : ℝ) (empiricalClassMean ζ χ) t

theorem supervisedCouplingMatrix_def {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) :
    supervisedCouplingMatrix ζ χ t =
      dreamingCouplingMatrix (N : ℝ) (empiricalClassMean ζ χ) t := by rfl

@[simp]
theorem supervisedCouplingMatrix_zero {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) :
    supervisedCouplingMatrix ζ χ 0 = supervisedHebbianMatrix ζ χ := by
  simp [supervisedCouplingMatrix_def, supervisedHebbianMatrix_def]

/-- Hermitian property of `supervisedCouplingMatrix ζ χ t`. -/
theorem isHermitian_supervisedCouplingMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) :
    (supervisedCouplingMatrix ζ χ t).IsHermitian :=
  isHermitian_dreamingCouplingMatrix (N : ℝ) (empiricalClassMean ζ χ) t

/-- Infinite-sample (`M → ∞`) noise-averaged supervised Hebbian matrix `r^2 • J^{0, ζ}`. -/
noncomputable def supervisedLimitHebbianMatrix {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (r ^ 2) • basicHebbianMatrix ζ

theorem supervisedLimitHebbianMatrix_def {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    supervisedLimitHebbianMatrix r ζ = (r ^ 2) • basicHebbianMatrix ζ := by rfl

/-- Infinite-sample (`M → ∞`) noise-averaged supervised dreaming coupling matrix
`dreamingCouplingMatrix N (r • ζ) t`. -/
noncomputable def supervisedLimitCouplingMatrix {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dreamingCouplingMatrix (N : ℝ) (r • ζ) t

theorem supervisedLimitCouplingMatrix_def {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ)
    (t : ℝ) :
    supervisedLimitCouplingMatrix r ζ t = dreamingCouplingMatrix (N : ℝ) (r • ζ) t := by rfl

@[simp]
theorem supervisedLimitCouplingMatrix_zero {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    supervisedLimitCouplingMatrix r ζ 0 = supervisedLimitHebbianMatrix r ζ := by
  rw [supervisedLimitCouplingMatrix_def, dreamingCouplingMatrix_zero,
    supervisedLimitHebbianMatrix_def, basicHebbianMatrix_def]
  ext i j
  simp only [hebbianCouplingMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Hermitian property of `supervisedLimitCouplingMatrix r ζ t`. -/
theorem isHermitian_supervisedLimitCouplingMatrix {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    (supervisedLimitCouplingMatrix r ζ t).IsHermitian :=
  isHermitian_dreamingCouplingMatrix (N : ℝ) (r • ζ) t

/-! ### Setting c): Unsupervised storing -/

/-- Flattened `(Fin P × Fin M) × Fin N` dataset information matrix `X_{(μ, A), i} = ξ^{μ, A}_i` in
the unsupervised setting. -/
def unsupervisedInfoMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) : Matrix (Fin P × Fin M) (Fin N) ℝ :=
  Matrix.of fun μA i ↦ corruptedExample ζ χ μA.1 μA.2 i

@[simp]
theorem unsupervisedInfoMatrix_apply {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (μA : Fin P × Fin M) (i : Fin N) :
    unsupervisedInfoMatrix ζ χ μA i = corruptedExample ζ χ μA.1 μA.2 i := by
  simp [unsupervisedInfoMatrix]

/-- Dataset correlation matrix `C^u = (1 / (N * M)) • (X^u * (X^u)ᵀ)` in the unsupervised
setting. -/
noncomputable def unsupervisedCorrelationMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) : Matrix (Fin P × Fin M) (Fin P × Fin M) ℝ :=
  correlationMatrix ((N : ℝ) * (M : ℝ)) (unsupervisedInfoMatrix ζ χ)

theorem unsupervisedCorrelationMatrix_def {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) :
    unsupervisedCorrelationMatrix ζ χ =
      correlationMatrix ((N : ℝ) * (M : ℝ)) (unsupervisedInfoMatrix ζ χ) := by rfl

/-- Hebbian coupling matrix `J^{u, 0}_M` in the unsupervised setting (`t = 0`). -/
noncomputable def unsupervisedHebbianMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  hebbianCouplingMatrix ((N : ℝ) * (M : ℝ)) (unsupervisedInfoMatrix ζ χ)

theorem unsupervisedHebbianMatrix_def {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) :
    unsupervisedHebbianMatrix ζ χ =
      hebbianCouplingMatrix ((N : ℝ) * (M : ℝ)) (unsupervisedInfoMatrix ζ χ) := by rfl

/-- Dreaming coupling matrix `J^u_M(t)` in the unsupervised setting. -/
noncomputable def unsupervisedCouplingMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dreamingCouplingMatrix ((N : ℝ) * (M : ℝ)) (unsupervisedInfoMatrix ζ χ) t

theorem unsupervisedCouplingMatrix_def {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) :
    unsupervisedCouplingMatrix ζ χ t =
      dreamingCouplingMatrix ((N : ℝ) * (M : ℝ)) (unsupervisedInfoMatrix ζ χ) t := by rfl

@[simp]
theorem unsupervisedCouplingMatrix_zero {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) :
    unsupervisedCouplingMatrix ζ χ 0 = unsupervisedHebbianMatrix ζ χ := by
  simp [unsupervisedCouplingMatrix_def, unsupervisedHebbianMatrix_def]

/-- Hermitian property of `unsupervisedCouplingMatrix ζ χ t`. -/
theorem isHermitian_unsupervisedCouplingMatrix {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) :
    (unsupervisedCouplingMatrix ζ χ t).IsHermitian :=
  isHermitian_dreamingCouplingMatrix ((N : ℝ) * (M : ℝ)) (unsupervisedInfoMatrix ζ χ) t

/-- Infinite-sample (`M → ∞`) noise-averaged unsupervised Hebbian matrix
`((P / N) * (1 - r^2)) • 1 + r^2 • J^{0, ζ}`. -/
noncomputable def unsupervisedLimitHebbianMatrix {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
    (r ^ 2) • basicHebbianMatrix ζ

theorem unsupervisedLimitHebbianMatrix_def {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    unsupervisedLimitHebbianMatrix r ζ =
      ((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (r ^ 2) • basicHebbianMatrix ζ := by rfl

/-- Infinite-sample (`M → ∞`) noise-averaged unsupervised dreaming coupling matrix
`(1 + t) • J^{u, 0}_∞ * (1 + t • J^{u, 0}_∞)⁻¹`. -/
noncomputable def unsupervisedLimitCouplingMatrix {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 + t) • unsupervisedLimitHebbianMatrix r ζ *
    (1 + t • unsupervisedLimitHebbianMatrix r ζ)⁻¹

theorem unsupervisedLimitCouplingMatrix_def {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ)
    (t : ℝ) :
    unsupervisedLimitCouplingMatrix r ζ t =
      (1 + t) • unsupervisedLimitHebbianMatrix r ζ *
        (1 + t • unsupervisedLimitHebbianMatrix r ζ)⁻¹ := by rfl

@[simp]
theorem unsupervisedLimitCouplingMatrix_zero {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    unsupervisedLimitCouplingMatrix r ζ 0 = unsupervisedLimitHebbianMatrix r ζ := by
  rw [unsupervisedLimitCouplingMatrix_def, zero_smul, add_zero, add_zero, one_smul,
    inv_one, Matrix.mul_one]

/-- Hermitian property of `unsupervisedLimitHebbianMatrix r ζ`. -/
theorem isHermitian_unsupervisedLimitHebbianMatrix {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) :
    (unsupervisedLimitHebbianMatrix r ζ).IsHermitian := by
  rw [unsupervisedLimitHebbianMatrix_def]
  exact (isHermitian_smul_real _ Matrix.isHermitian_one).add
    (isHermitian_smul_real _ (isHermitian_basicHebbianMatrix ζ))

/-- Positive semidefiniteness of `unsupervisedLimitHebbianMatrix r ζ` for `r ∈ [-1, 1]`. -/
theorem posSemidef_unsupervisedLimitHebbianMatrix {P N : ℕ} {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    (unsupervisedLimitHebbianMatrix r ζ).PosSemidef := by
  rw [unsupervisedLimitHebbianMatrix_def]
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1 : (((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg (div_nonneg (Nat.cast_nonneg P) (Nat.cast_nonneg N)) hr2)
  have h2 : ((r ^ 2) • basicHebbianMatrix ζ).PosSemidef :=
    (posSemidef_hebbianCouplingMatrix (Nat.cast_nonneg N) ζ).smul (sq_nonneg r)
  exact h1.add h2

/-- Symmetric property of `unsupervisedLimitHebbianMatrix r ζ`. -/
theorem isSymm_unsupervisedLimitHebbianMatrix {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    (unsupervisedLimitHebbianMatrix r ζ).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isHermitian_unsupervisedLimitHebbianMatrix r ζ).eq

/-- Hermitian property of `unsupervisedLimitCouplingMatrix r ζ t` for `r ∈ [-1, 1]` and `0 ≤ t`. -/
theorem isHermitian_unsupervisedLimitCouplingMatrix {P N : ℕ} {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (unsupervisedLimitCouplingMatrix r ζ t).IsHermitian := by
  set A := unsupervisedLimitHebbianMatrix r ζ
  set B := (1 : Matrix (Fin N) (Fin N) ℝ) + t • A
  have hA : A.IsHermitian := isHermitian_unsupervisedLimitHebbianMatrix r ζ
  have hB : B.IsHermitian := Matrix.isHermitian_one.add (isHermitian_smul_real t hA)
  have hPosDef : B.PosDef :=
    Matrix.PosDef.one.add_posSemidef ((posSemidef_unsupervisedLimitHebbianMatrix hr ζ).smul ht)
  let _ : Invertible B := hPosDef.isUnit.invertible
  have hBA : B * A = A * B := by
    simp only [B, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hcomm : B⁻¹ * A = A * B⁻¹ := by
    calc B⁻¹ * A = B⁻¹ * A * (B * B⁻¹) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = B⁻¹ * (A * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (B * A) * B⁻¹ := by rw [hBA]
      _ = (B⁻¹ * B) * (A * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A * B⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [Matrix.IsHermitian, unsupervisedLimitCouplingMatrix_def]
  change ((1 + t) • A * B⁻¹)ᴴ = (1 + t) • A * B⁻¹
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial, hA.eq, hB.inv.eq,
    mul_smul_comm, smul_mul_assoc, hcomm]

/-! ### Dataset quality properties (Remark 1) -/

/-- Expected archetype alignment of a corrupted example entry: for binary spin `ζ μ i ∈ {-1, 1}`
and noise `χ μ A i` with law `biasedRademacherMeasure r` (`r ∈ [-1, 1]`), the expected product
`𝔼[ξ^{μ, A}_i * ζ^μ_i]` equals `r`. -/
theorem integral_corruptedExample_mul_archetype {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {P M N : ℕ} {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ : Fin P → Fin M → Fin N → Ω → ℝ} {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (μ : Fin P) (A : Fin M) (i : Fin N)
    (hLaw : HasLaw (χ μ A i) (biasedRademacherMeasure r) ν) :
    ∫ ω, corruptedExample ζ (fun a b c ↦ χ a b c ω) μ A i * ζ μ i ∂ν = r := by
  have hsq : ζ μ i * ζ μ i = 1 := (hζ μ).mul_self_eq_one i
  have heq : (fun ω ↦ corruptedExample ζ (fun a b c ↦ χ a b c ω) μ A i * ζ μ i) = χ μ A i := by
    ext ω
    simp [corruptedExample, mul_assoc, hsq]
  rw [heq]
  exact integral_of_hasLaw_biasedRademacherMeasure hr hLaw

/-- At quality `r = 0`, each corrupted example coordinate has zero expected correlation with the
corresponding ground-truth archetype coordinate. -/
theorem integral_corruptedExample_mul_archetype_zero {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {P M N : ℕ} {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ : Fin P → Fin M → Fin N → Ω → ℝ} (μ : Fin P) (A : Fin M) (i : Fin N)
    (hLaw : HasLaw (χ μ A i) (biasedRademacherMeasure 0) ν) :
    ∫ ω, corruptedExample ζ (fun a b c ↦ χ a b c ω) μ A i * ζ μ i ∂ν = 0 :=
  integral_corruptedExample_mul_archetype hζ ⟨by norm_num, by norm_num⟩ μ A i hLaw

/-- At quality `r = 1`, each corrupted example coordinate almost surely equals its ground-truth
archetype coordinate. -/
theorem ae_corruptedExample_eq_archetype_of_one {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    {χ : Fin P → Fin M → Fin N → Ω → ℝ} (μ : Fin P) (A : Fin M) (i : Fin N)
    (hLaw : HasLaw (χ μ A i) (biasedRademacherMeasure 1) ν) :
    ∀ᵐ ω ∂ν, corruptedExample ζ (fun a b c ↦ χ a b c ω) μ A i = ζ μ i := by
  have hmap : ν.map (χ μ A i) = Measure.dirac 1 := by
    simpa [biasedRademacherMeasure_one] using hLaw.map_eq
  have hcompl : ν ((χ μ A i) ⁻¹' ({1} : Set ℝ)ᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable (measurableSet_singleton 1).compl,
      hmap]
    simp
  rw [ae_iff]
  refine measure_mono_null ?_ hcompl
  intro ω hω h1
  apply hω
  have hχ1 : χ μ A i ω = 1 := h1
  simp [corruptedExample, hχ1]

/-! ### Thermodynamic limit and random ensemble predicates -/

/-- Thermodynamic limit (high-storage regime): `0 < α ≤ 1` and `(P N : ℝ) / (N : ℝ) → α` as
`N → ∞`. -/
def IsThermodynamicLimit (P : ℕ → ℕ) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ Tendsto (fun N : ℕ ↦ (P N : ℝ) / (N : ℝ)) atTop (𝓝 α)

@[simp]
theorem isThermodynamicLimit_iff {P : ℕ → ℕ} {α : ℝ} :
    IsThermodynamicLimit P α ↔
      0 < α ∧ α ≤ 1 ∧ Tendsto (fun N : ℕ ↦ (P N : ℝ) / (N : ℝ)) atTop (𝓝 α) :=
  Iff.rfl

/-- Positivity `0 < α` of the storage load in the thermodynamic limit. -/
theorem IsThermodynamicLimit.alpha_pos {P : ℕ → ℕ} {α : ℝ} (h : IsThermodynamicLimit P α) :
    0 < α :=
  h.1

/-- Upper bound `α ≤ 1` on the storage load in the thermodynamic limit. -/
theorem IsThermodynamicLimit.alpha_le_one {P : ℕ → ℕ} {α : ℝ} (h : IsThermodynamicLimit P α) :
    α ≤ 1 :=
  h.2.1

/-- Ratio convergence `P(N) / N → α` in the thermodynamic limit. -/
theorem IsThermodynamicLimit.tendsto_ratio {P : ℕ → ℕ} {α : ℝ} (h : IsThermodynamicLimit P α) :
    Tendsto (fun N : ℕ ↦ (P N : ℝ) / (N : ℝ)) atTop (𝓝 α) :=
  h.2.2

/-- In the thermodynamic limit (`P(N) / N → α > 0`), the number of patterns `P(N)` diverges to
`∞` as `N → ∞`. -/
theorem IsThermodynamicLimit.tendsto_numPatterns_atTop {P : ℕ → ℕ} {α : ℝ}
    (h : IsThermodynamicLimit P α) : Tendsto P atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hgt : ∀ᶠ N : ℕ in atTop, α / 2 < (P N : ℝ) / (N : ℝ) :=
    h.tendsto_ratio.eventually (Ioi_mem_nhds (half_lt_self h.alpha_pos))
  rw [eventually_atTop] at hgt
  obtain ⟨N₀, hN₀⟩ := hgt
  refine ⟨max (max N₀ 1) (Nat.ceil ((2 * (b : ℝ)) / α)), fun N hN ↦ ?_⟩
  have hN_ge_N0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have hN_ceil : (2 * (b : ℝ)) / α ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hPN : (α / 2) * (N : ℝ) < (P N : ℝ) := (lt_div_iff₀ hN_pos).mp (hN₀ N hN_ge_N0)
  have hb_le : (b : ℝ) ≤ (α / 2) * (N : ℝ) := by
    have hα : 0 < α := h.alpha_pos
    have := mul_le_mul_of_nonneg_left hN_ceil (half_pos hα).le
    calc (b : ℝ) = (α / 2) * ((2 * (b : ℝ)) / α) := by field_simp [hα.ne']
      _ ≤ (α / 2) * (N : ℝ) := this
  exact_mod_cast (hb_le.trans_lt hPN).le

/-- Eventually `0 < P(N)` along any thermodynamic-limit schedule. -/
theorem IsThermodynamicLimit.eventually_pos {P : ℕ → ℕ} {α : ℝ} (h : IsThermodynamicLimit P α) :
    ∀ᶠ N : ℕ in atTop, 0 < P N :=
  h.tendsto_numPatterns_atTop.eventually (eventually_gt_atTop 0)

/-- Family of mutually independent standard Rademacher (`Rad(0)`) random variables. -/
def IsIIDStandardRademacher {ι Ω : Type*} [MeasurableSpace Ω] (ξ : ι → Ω → ℝ)
    (ν : Measure Ω) : Prop :=
  iIndepFun ξ ν ∧ ∀ idx, HasLaw (ξ idx) TauCeti.Probability.rademacherMeasure ν

@[simp]
theorem isIIDStandardRademacher_iff {ι Ω : Type*} [MeasurableSpace Ω] {ξ : ι → Ω → ℝ}
    {ν : Measure Ω} :
    IsIIDStandardRademacher ξ ν ↔
      iIndepFun ξ ν ∧ ∀ idx, HasLaw (ξ idx) TauCeti.Probability.rademacherMeasure ν :=
  Iff.rfl

/-- Family of mutually independent biased Rademacher (`Rad(r)`, `r ∈ [-1, 1]`) random variables. -/
def IsIIDBiasedRademacher {ι Ω : Type*} [MeasurableSpace Ω] (χ : ι → Ω → ℝ) (r : ℝ)
    (ν : Measure Ω) : Prop :=
  r ∈ Set.Icc (-1 : ℝ) 1 ∧ iIndepFun χ ν ∧
    ∀ idx, HasLaw (χ idx) (biasedRademacherMeasure r) ν

@[simp]
theorem isIIDBiasedRademacher_iff {ι Ω : Type*} [MeasurableSpace Ω] {χ : ι → Ω → ℝ} {r : ℝ}
    {ν : Measure Ω} :
    IsIIDBiasedRademacher χ r ν ↔
      r ∈ Set.Icc (-1 : ℝ) 1 ∧ iIndepFun χ ν ∧
        ∀ idx, HasLaw (χ idx) (biasedRademacherMeasure r) ν :=
  Iff.rfl

/-- Gaussian approximation (GA) working assumption: a family of random variables `Δ` is mutually
independent and identically distributed as `𝒩(μ₁, μ₂ - μ₁^2)` with strictly positive variance
`0 < μ₂ - μ₁^2`. -/
def IsGaussianApproximation {ι Ω : Type*} [MeasurableSpace Ω] (Δ : ι → Ω → ℝ) (μ₁ μ₂ : ℝ)
    (ν : Measure Ω) : Prop :=
  μ₁ ^ 2 < μ₂ ∧ iIndepFun Δ ν ∧
    ∀ i, HasLaw (Δ i) (gaussianReal μ₁ (μ₂ - μ₁ ^ 2).toNNReal) ν

@[simp]
theorem isGaussianApproximation_iff {ι Ω : Type*} [MeasurableSpace Ω] {Δ : ι → Ω → ℝ}
    {μ₁ μ₂ : ℝ} {ν : Measure Ω} :
    IsGaussianApproximation Δ μ₁ μ₂ ν ↔
      μ₁ ^ 2 < μ₂ ∧ iIndepFun Δ ν ∧
        ∀ i, HasLaw (Δ i) (gaussianReal μ₁ (μ₂ - μ₁ ^ 2).toNNReal) ν :=
  Iff.rfl

end Papers.arxiv_2401_16114
