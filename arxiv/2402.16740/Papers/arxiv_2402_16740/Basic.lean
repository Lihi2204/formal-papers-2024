module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Lane P. Hughston,
   "Decoherence Implies Information Gain", arXiv:2402.16740 (v1),
   https://arxiv.org/abs/2402.16740v1, DOI: https://doi.org/10.1103/PhysRevResearch.7.L012040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Quantum States, Density Matrices, and Measurement Entropy

Foundational Hilbert-space, density-matrix, and von Neumann entropy setup for nondegenerate
observables, pure state vectors, random pure-state ensembles, and projective measurement without
outcome recording, proved under standard Lean axioms.

## Main declarations

- `observableOp`, `observableOp_def`, `observableOp_apply`, `observableOp_basis`,
  `isSymmetric_observableOp`, `observableOp_comp_observableOp`: nondegenerate observable
  diagonalized in an orthonormal eigenbasis.
- `stateVector`, `stateVector_def`, `inner_basis_stateVector`, `isNormalizedState_stateVector`,
  `expectationValue_observableOp_stateVector`, `expectationValue_observableOp_sq_stateVector`,
  `variance_observableOp_stateVector`: pure state expansions, expectation values, and variance.
- `pureDensityMatrix`, `pureDensityMatrix_def`, `pureDensityMatrix_apply`,
  `isDensityMatrix_pureDensityMatrix`, `pureDensityMatrix_stateVector_apply`,
  `norm_pureDensityMatrix_stateVector_apply`, `vonNeumannEntropy_pureDensityMatrix_eq_zero`:
  initial pure-state density matrix and vanishing von Neumann entropy.
- `meanDensityMatrix`, `meanDensityMatrix_def`, `meanDensityMatrix_apply`,
  `meanDensityMatrix_apply_eq_integral`, `meanDensityMatrix_diag_eq`,
  `isDensityMatrix_meanDensityMatrix`, `expectationValue_eq_re_trace_mul_pureDensityMatrix`,
  `integral_expectationValue_eq_re_trace_mul_meanDensityMatrix`: ensemble mean density matrix of a
  random pure-state unravelling and trace expectation formulas.
- `vonNeumannEntropy_diagonal_of_nonneg`, `measurement_meanDensityMatrix_eq_diagonal`,
  `vonNeumannEntropy_measurement_meanDensityMatrix`,
  `vonNeumannEntropy_measurement_meanDensityMatrix_nonneg`,
  `vonNeumannEntropy_measurement_meanDensityMatrix_pos`: measurement apparatus diagonalization
  and von Neumann / Shannon entropy identities and positivity.

## Source correspondence

In `main.tex` (`arXiv:2402.16740v1`):
- Pure state expansion, observable, and initial density matrix: `observableOp`,
  `stateVector`, `pureDensityMatrix`, `pureDensityMatrix_stateVector_apply`,
  `norm_pureDensityMatrix_stateVector_apply`, `vonNeumannEntropy_pureDensityMatrix_eq_zero`.
- Random state transformation and mean density matrix: `meanDensityMatrix`,
  `meanDensityMatrix_apply_eq_integral`, `meanDensityMatrix_diag_eq`,
  `isDensityMatrix_meanDensityMatrix`, `expectationValue_eq_re_trace_mul_pureDensityMatrix`,
  `integral_expectationValue_eq_re_trace_mul_meanDensityMatrix`.
- Measurement example and entropy gain (lines 149--181): `vonNeumannEntropy_diagonal_of_nonneg`,
  `measurement_meanDensityMatrix_eq_diagonal`, `vonNeumannEntropy_measurement_meanDensityMatrix`,
  `vonNeumannEntropy_measurement_meanDensityMatrix_nonneg`,
  `vonNeumannEntropy_measurement_meanDensityMatrix_pos`.
- Observable expectation, second moment, and variance:
  `observableOp_comp_observableOp`, `expectationValue_observableOp_stateVector`,
  `expectationValue_observableOp_sq_stateVector`, `variance_observableOp_stateVector`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_16740

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

section ObservableAndState

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Nondegenerate observable operator in an orthonormal eigenbasis `b` with real eigenvalues
`x : ι → ℝ`. -/
noncomputable def observableOp (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) : H →ₗ[ℂ] H where
  toFun ψ := ∑ k : ι, ((x k : ℂ) * ⟪b k, ψ⟫_ℂ) • b k
  map_add' ψ φ := by
    simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_left_comm]

/-- Function-level unfolding of `observableOp`. -/
theorem observableOp_def (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) :
    (observableOp b x : H → H) = fun ψ ↦ ∑ k : ι, ((x k : ℂ) * ⟪b k, ψ⟫_ℂ) • b k := by
  rfl

/-- Pointwise evaluation of `observableOp b x` on a state vector `ψ`. -/
@[simp]
theorem observableOp_apply (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) (ψ : H) :
    observableOp b x ψ = ∑ k : ι, ((x k : ℂ) * ⟪b k, ψ⟫_ℂ) • b k := by
  rfl

/-- Each basis vector `b i` is an eigenstate of `observableOp b x` with eigenvalue `x i`. -/
theorem observableOp_basis (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) (i : ι) :
    observableOp b x (b i) = (x i : ℂ) • b i := by
  rw [observableOp_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [b.inner_eq_zero hki]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Every observable operator `observableOp b x` with real eigenvalues is symmetric. -/
theorem isSymmetric_observableOp (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) :
    (observableOp b x).IsSymmetric := by
  intro u v
  simp only [observableOp_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

/-- Squaring `observableOp b x` under linear map composition squares its eigenvalues. -/
theorem observableOp_comp_observableOp (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ) :
    (observableOp b x) ∘ₗ (observableOp b x) = observableOp b (fun k ↦ x k ^ 2) := by
  ext ψ
  simp only [LinearMap.comp_apply, observableOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  simp_rw [inner_smul_right]
  rw [Finset.sum_eq_single k]
  · rw [b.inner_eq_one, mul_one, Complex.ofReal_pow]
    congr 1
    ring
  · intro j _ hjk
    rw [b.inner_eq_zero hjk.symm, mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Pure state vector expanded in the orthonormal basis `b` with weights `p` and phases `θ`. -/
noncomputable def stateVector (b : OrthonormalBasis ι ℂ H) (p θ : ι → ℝ) : H :=
  ∑ k : ι, ((Real.sqrt (p k) : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))) • b k

/-- Definitional unfolding of `stateVector`. -/
theorem stateVector_def (b : OrthonormalBasis ι ℂ H) (p θ : ι → ℝ) :
    stateVector b p θ =
      ∑ k : ι, ((Real.sqrt (p k) : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))) • b k := by
  rfl

/-- Coordinate inner product of `b i` against `stateVector b p θ`. -/
@[simp]
theorem inner_basis_stateVector (b : OrthonormalBasis ι ℂ H) (p θ : ι → ℝ) (i : ι) :
    ⟪b i, stateVector b p θ⟫_ℂ =
      (Real.sqrt (p i) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) := by
  rw [stateVector_def, inner_sum]
  simp_rw [inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [b.inner_eq_one, mul_one]
  · intro k _ hki
    rw [b.inner_eq_zero hki.symm, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma coord_mul_conj_stateVector {a b_phase : ℝ} (ha : 0 ≤ a) :
    ((Real.sqrt a : ℂ) * Complex.exp (Complex.I * (b_phase : ℂ))) *
      star ((Real.sqrt a : ℂ) * Complex.exp (Complex.I * (b_phase : ℂ))) = (a : ℂ) := by
  have hconj : star (Complex.exp (Complex.I * (b_phase : ℂ))) =
      Complex.exp (-(Complex.I * (b_phase : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_comm]
  rw [star_mul, hconj, Complex.star_def, Complex.conj_ofReal]
  calc
    (Real.sqrt a : ℂ) * Complex.exp (Complex.I * (b_phase : ℂ)) *
        (Complex.exp (-(Complex.I * (b_phase : ℂ))) * (Real.sqrt a : ℂ))
      = ((Real.sqrt a : ℂ) * (Real.sqrt a : ℂ)) *
          (Complex.exp (Complex.I * (b_phase : ℂ)) *
            Complex.exp (-(Complex.I * (b_phase : ℂ)))) := by ring
    _ = ((Real.sqrt a * Real.sqrt a : ℝ) : ℂ) * 1 := by
          rw [← Complex.ofReal_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    _ = (a : ℂ) := by rw [mul_one, Real.mul_self_sqrt ha]

/-- When `p` is a finite probability distribution, `stateVector b p θ` is a normalized state. -/
theorem isNormalizedState_stateVector (b : OrthonormalBasis ι ℂ H) {p : ι → ℝ}
    (hp : IsProbDist p) (θ : ι → ℝ) :
    QuantumInformation.IsNormalizedState (stateVector b p θ) := by
  rw [QuantumInformation.isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
  nth_rw 1 [stateVector_def]
  rw [sum_inner]
  have hsum : ∑ k : ι,
      ⟪((Real.sqrt (p k) : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))) • b k,
        stateVector b p θ⟫_ℂ = ∑ k : ι, (p k : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, inner_basis_stateVector, mul_comm, ← Complex.star_def,
      coord_mul_conj_stateVector (hp.nonneg k)]
  rw [hsum, ← Complex.ofReal_sum, hp.sum_eq_one, Complex.ofReal_one]

/-- Expectation value of `observableOp b x` in the pure state `stateVector b p θ`. -/
theorem expectationValue_observableOp_stateVector (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ)
    {p : ι → ℝ} (hp : IsProbDist p) (θ : ι → ℝ) :
    QuantumInformation.expectationValue (observableOp b x) (stateVector b p θ) =
      ∑ k : ι, p k * x k := by
  rw [QuantumInformation.expectationValue_apply, observableOp_apply, inner_sum]
  simp_rw [inner_smul_right, inner_basis_stateVector]
  have hterm : ∀ k : ι,
      ((x k : ℂ) * ((Real.sqrt (p k) : ℂ) * Complex.exp (Complex.I * (θ k : ℂ)))) *
        ⟪stateVector b p θ, b k⟫_ℂ = ((p k * x k : ℝ) : ℂ) := by
    intro k
    rw [← inner_conj_symm (stateVector b p θ) (b k), inner_basis_stateVector,
      ← Complex.star_def, mul_assoc ((x k : ℂ)), coord_mul_conj_stateVector (hp.nonneg k),
      mul_comm, ← Complex.ofReal_mul]
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Expectation value of the squared observable `(observableOp b x) ∘ₗ (observableOp b x)` in
`stateVector b p θ`. -/
theorem expectationValue_observableOp_sq_stateVector (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ)
    {p : ι → ℝ} (hp : IsProbDist p) (θ : ι → ℝ) :
    QuantumInformation.expectationValue ((observableOp b x) ∘ₗ (observableOp b x))
        (stateVector b p θ) =
      ∑ k : ι, p k * x k ^ 2 := by
  rw [observableOp_comp_observableOp]
  exact expectationValue_observableOp_stateVector b (fun k ↦ x k ^ 2) hp θ

/-- Quantum variance of `observableOp b x` in the pure state `stateVector b p θ`. -/
theorem variance_observableOp_stateVector (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ)
    {p : ι → ℝ} (hp : IsProbDist p) (θ : ι → ℝ) :
    QuantumInformation.variance (observableOp b x) (stateVector b p θ) =
      (∑ k : ι, p k * x k ^ 2) - (∑ k : ι, p k * x k) ^ 2 := by
  rw [(isNormalizedState_stateVector b hp θ).variance_eq_expectationValue_comp_self_sub_sq
      (isSymmetric_observableOp b x),
    expectationValue_observableOp_sq_stateVector b x hp θ,
    expectationValue_observableOp_stateVector b x hp θ]

end ObservableAndState

section DensityMatrices

variable {ι H Ω : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Density matrix of a pure state `ψ` represented in the orthonormal eigenbasis `b`. -/
noncomputable def pureDensityMatrix (b : OrthonormalBasis ι ℂ H) (ψ : H) : Matrix ι ι ℂ :=
  Matrix.pureVecDensity fun i ↦ ⟪b i, ψ⟫_ℂ

/-- Matrix-level unfolding of `pureDensityMatrix`. -/
theorem pureDensityMatrix_def (b : OrthonormalBasis ι ℂ H) (ψ : H) :
    pureDensityMatrix b ψ = Matrix.pureVecDensity fun i ↦ ⟪b i, ψ⟫_ℂ := by
  rfl

/-- Entrywise evaluation of `pureDensityMatrix`. -/
@[simp]
theorem pureDensityMatrix_apply (b : OrthonormalBasis ι ℂ H) (ψ : H) (i j : ι) :
    pureDensityMatrix b ψ i j = ⟪b i, ψ⟫_ℂ * star ⟪b j, ψ⟫_ℂ := by
  rfl

/-- For every normalized state `ψ`, `pureDensityMatrix b ψ` is a quantum density matrix. -/
theorem isDensityMatrix_pureDensityMatrix (b : OrthonormalBasis ι ℂ H) {ψ : H}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    (pureDensityMatrix b ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_pureVecDensity
    ((b.sum_sq_norm_inner_right ψ).trans hψ.norm_sq_eq_one)

/-- Explicit matrix elements of `pureDensityMatrix b (stateVector b p θ)` for nonnegative `p`. -/
theorem pureDensityMatrix_stateVector_apply (b : OrthonormalBasis ι ℂ H) {p : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k) (θ : ι → ℝ) (i j : ι) :
    pureDensityMatrix b (stateVector b p θ) i j =
      (Real.sqrt (p i * p j) : ℂ) * Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) := by
  rw [pureDensityMatrix_apply, inner_basis_stateVector, inner_basis_stateVector]
  have hconj : star (Complex.exp (Complex.I * (θ j : ℂ))) =
      Complex.exp (-(Complex.I * (θ j : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_comm]
  rw [star_mul, hconj, Complex.star_def, Complex.conj_ofReal]
  calc
    (Real.sqrt (p i) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) *
        (Complex.exp (-(Complex.I * (θ j : ℂ))) * (Real.sqrt (p j) : ℂ))
      = ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
          (Complex.exp (Complex.I * (θ i : ℂ)) *
            Complex.exp (-(Complex.I * (θ j : ℂ)))) := by ring
    _ = (Real.sqrt (p i * p j) : ℂ) *
          Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) := by
          rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hp i), ← Complex.exp_add]
          congr 2
          rw [Complex.ofReal_sub]
          ring

/-- Magnitudes of the matrix elements of `pureDensityMatrix b (stateVector b p θ)`. -/
theorem norm_pureDensityMatrix_stateVector_apply (b : OrthonormalBasis ι ℂ H) {p : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k) (θ : ι → ℝ) (i j : ι) :
    ‖pureDensityMatrix b (stateVector b p θ) i j‖ = Real.sqrt (p i * p j) := by
  rw [pureDensityMatrix_stateVector_apply b hp θ i j, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every pure-state density matrix has vanishing von Neumann entropy. -/
theorem vonNeumannEntropy_pureDensityMatrix_eq_zero [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ) :
    Matrix.vonNeumannEntropy (pureDensityMatrix b ψ) = 0 :=
  Matrix.vonNeumannEntropy_pureVecDensity
    ((b.sum_sq_norm_inner_right ψ).trans hψ.norm_sq_eq_one)

/-- Ensemble mean density matrix `𝔼[|Ψ⟩⟨Ψ|]` of a random pure-state transformation with
probabilities `π` and phases `φ`. -/
noncomputable def meanDensityMatrix [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    (π φ : ι → Ω → ℝ) (P : Measure Ω) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦
    ∫ ω, pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) i j ∂P

/-- Matrix-level unfolding of `meanDensityMatrix`. -/
theorem meanDensityMatrix_def [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    (π φ : ι → Ω → ℝ) (P : Measure Ω) :
    meanDensityMatrix b π φ P = Matrix.of fun i j ↦
      ∫ ω, pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) i j ∂P := by
  rfl

/-- Entrywise evaluation of `meanDensityMatrix`. -/
@[simp]
theorem meanDensityMatrix_apply [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    (π φ : ι → Ω → ℝ) (P : Measure Ω) (i j : ι) :
    meanDensityMatrix b π φ P i j =
      ∫ ω, pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) i j ∂P := by
  rfl

/-- Integral representation of the `(i, j)` matrix element of `meanDensityMatrix` under a.e.
nonnegativity of `π`. -/
theorem meanDensityMatrix_apply_eq_integral [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π : ι → Ω → ℝ} (φ : ι → Ω → ℝ) (P : Measure Ω)
    (hπ : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω) (i j : ι) :
    meanDensityMatrix b π φ P i j =
      ∫ ω, (Real.sqrt (π i ω * π j ω) : ℂ) *
        Complex.exp (Complex.I * ((φ i ω - φ j ω : ℝ) : ℂ)) ∂P := by
  rw [meanDensityMatrix_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hπ] with ω hω
  exact pureDensityMatrix_stateVector_apply b hω (fun k ↦ φ k ω) i j

/-- Diagonal entries of `meanDensityMatrix` equal the expected probabilities `𝔼[πᵢ]`. -/
theorem meanDensityMatrix_diag_eq [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π : ι → Ω → ℝ} (φ : ι → Ω → ℝ) (P : Measure Ω)
    (hπ : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω) (i : ι) :
    meanDensityMatrix b π φ P i i = ((∫ ω, π i ω ∂P : ℝ) : ℂ) := by
  rw [meanDensityMatrix_apply_eq_integral b φ P hπ i i]
  have hae : (fun ω ↦ (Real.sqrt (π i ω * π i ω) : ℂ) *
      Complex.exp (Complex.I * ((φ i ω - φ i ω : ℝ) : ℂ))) =ᵐ[P]
      (fun ω ↦ (π i ω : ℂ)) := by
    filter_upwards [hπ] with ω hω
    simp [Real.sqrt_mul_self (hω i)]
  rw [MeasureTheory.integral_congr_ae hae]
  exact integral_ofReal

private lemma integrable_pureDensityMatrix_entry [MeasurableSpace Ω]
    (b : OrthonormalBasis ι ℂ H) {π φ : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P) (i j : ι) :
    Integrable (fun ω ↦
      pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) i j) P := by
  have h_meas_coord : ∀ k, AEStronglyMeasurable
      (fun ω ↦ ⟪b k, stateVector b (fun m ↦ π m ω) (fun m ↦ φ m ω)⟫_ℂ) P := by
    intro k
    simp_rw [inner_basis_stateVector]
    have h1 : AEStronglyMeasurable (fun ω ↦ (Real.sqrt (π k ω) : ℂ)) P :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable (hπm k)
    have h2 : AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (φ k ω : ℂ))) P :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).comp_aestronglyMeasurable (hφm k)
    exact h1.mul h2
  refine Integrable.of_bound
    ((h_meas_coord i).mul ((h_meas_coord j).star)) (1 : ℝ) ?_
  filter_upwards [hπ] with ω hω
  rw [norm_pureDensityMatrix_stateVector_apply b hω.nonneg]
  refine Real.sqrt_le_one.mpr ?_
  nlinarith [hω.nonneg i, hω.le_one i, hω.nonneg j, hω.le_one j]

/-- If `(π k ω)` is a.e. a probability distribution and `π k`, `φ k` are a.e. strongly
measurable on a probability space, then `meanDensityMatrix b π φ P` is a density matrix. -/
theorem isDensityMatrix_meanDensityMatrix [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π φ : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P) :
    (meanDensityMatrix b π φ P).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  let R : Ω → Matrix ι ι ℂ := fun ω ↦
    pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω))
  have hπ_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω := by
    filter_upwards [hπ] with ω hω
    exact hω.nonneg
  have hR_int : ∀ i j, Integrable (fun ω ↦ R ω i j) P :=
    integrable_pureDensityMatrix_entry b hπ hπm hφm
  have hπ_int : ∀ i, Integrable (π i) P := by
    intro i
    refine Integrable.of_bound (hπm i) (1 : ℝ) ?_
    filter_upwards [hπ] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hω.nonneg i)]
    exact hω.le_one i
  have hHerm : (meanDensityMatrix b π φ P).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, meanDensityMatrix_apply, meanDensityMatrix_apply,
      Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    have hstar := congrArg (fun M : Matrix ι ι ℂ ↦ M i j)
      (Matrix.pureVecDensity_isHermitian
        (fun k ↦ ⟪b k, stateVector b (fun m ↦ π m ω) (fun m ↦ φ m ω)⟫_ℂ)).eq
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using hstar
  have hPSD : (meanDensityMatrix b π φ P).PosSemidef := by
    refine ⟨hHerm, fun x ↦ ?_⟩
    have hint_ij : ∀ i ∈ x.support, ∀ j ∈ x.support,
        Integrable (fun ω ↦ star (x i) * R ω i j * x j) P := by
      intro i _ j _
      exact ((hR_int i j).const_mul (star (x i))).mul_const (x j)
    have hsum_int :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * meanDensityMatrix b π φ P i j * xj) =
          ∫ ω, (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * R ω i j * xj) ∂P := by
      simp only [Finsupp.sum]
      rw [MeasureTheory.integral_finsetSum _ fun i hi ↦
        MeasureTheory.integrable_finsetSum _ fun j hj ↦ hint_ij i hi j hj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun j hj ↦ hint_ij i hi j hj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change star (x i) * (∫ ω, R ω i j ∂P) * x j = ∫ ω, star (x i) * R ω i j * x j ∂P
      rw [← integral_const_mul, ← integral_mul_const]
    have hint_quad : Integrable
        (fun ω ↦ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * R ω i j * xj) P :=
      MeasureTheory.integrable_finsetSum _ fun i hi ↦
        MeasureTheory.integrable_finsetSum _ fun j hj ↦ hint_ij i hi j hj
    rw [hsum_int, RCLike.nonneg_iff (K := ℂ)]
    have hpt : ∀ ω, 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * R ω i j * xj :=
      fun ω ↦ (Matrix.pureVecDensity_posSemidef
        (fun k ↦ ⟪b k, stateVector b (fun m ↦ π m ω) (fun m ↦ φ m ω)⟫_ℂ)).2 x
    refine ⟨?_, ?_⟩
    · have hre : RCLike.re (∫ ω, (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * R ω i j * xj) ∂P) =
          ∫ ω, RCLike.re (x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * R ω i j * xj) ∂P :=
        Complex.reCLM.integral_comp_comm hint_quad |>.symm
      rw [hre]
      exact integral_nonneg fun ω ↦ (RCLike.nonneg_iff.mp (hpt ω)).1
    · have him : RCLike.im (∫ ω, (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * R ω i j * xj) ∂P) =
          ∫ ω, RCLike.im (x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * R ω i j * xj) ∂P :=
        Complex.imCLM.integral_comp_comm hint_quad |>.symm
      rw [him]
      have h0 : (fun ω ↦ RCLike.im (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * R ω i j * xj)) = fun _ ↦ 0 := by
        ext ω
        exact (RCLike.nonneg_iff.mp (hpt ω)).2
      rw [h0]
      simp
  refine ⟨hPSD, ?_⟩
  change (∑ i : ι, meanDensityMatrix b π φ P i i) = 1
  have hdiag : ∀ i : ι, meanDensityMatrix b π φ P i i = ((∫ ω, π i ω ∂P : ℝ) : ℂ) :=
    fun i ↦ meanDensityMatrix_diag_eq b φ P hπ_nonneg i
  simp_rw [hdiag, ← Complex.ofReal_sum,
    ← MeasureTheory.integral_finsetSum _ fun i _ ↦ hπ_int i]
  have hsum1 : (fun ω ↦ ∑ i : ι, π i ω) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hπ] with ω hω
    exact hω.sum_eq_one
  rw [integral_congr_ae hsum1, integral_const, smul_eq_mul, MeasureTheory.probReal_univ,
    mul_one, Complex.ofReal_one]

/-- Expectation value of any linear operator `F` in a pure state `ψ` equals the real part of the
trace of its basis matrix against `pureDensityMatrix b ψ`. -/
theorem expectationValue_eq_re_trace_mul_pureDensityMatrix (b : OrthonormalBasis ι ℂ H)
    (F : H →ₗ[ℂ] H) (ψ : H) :
    QuantumInformation.expectationValue F ψ =
      RCLike.re ((Matrix.of fun i j ↦ ⟪b i, F (b j)⟫_ℂ) * pureDensityMatrix b ψ).trace := by
  rw [QuantumInformation.expectationValue_apply]
  have hinner : ⟪ψ, F ψ⟫_ℂ =
      ((Matrix.of fun i j ↦ ⟪b i, F (b j)⟫_ℂ) * pureDensityMatrix b ψ).trace := by
    calc
      ⟪ψ, F ψ⟫_ℂ = ⟪∑ i : ι, ⟪b i, ψ⟫_ℂ • b i, F (∑ j : ι, ⟪b j, ψ⟫_ℂ • b j)⟫_ℂ := by
        rw [b.sum_repr' ψ]
      _ = ∑ i : ι, star ⟪b i, ψ⟫_ℂ * ∑ j : ι, ⟪b j, ψ⟫_ℂ * ⟪b i, F (b j)⟫_ℂ := by
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, inner_sum]
        simp_rw [map_smul, inner_smul_right, Complex.star_def]
      _ = ∑ i : ι, ∑ j : ι, ⟪b i, F (b j)⟫_ℂ * (⟪b j, ψ⟫_ℂ * star ⟪b i, ψ⟫_ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = ((Matrix.of fun i j ↦ ⟪b i, F (b j)⟫_ℂ) * pureDensityMatrix b ψ).trace := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensityMatrix_apply]
  rw [hinner]
  rfl

/-- Ensemble average of the expectation value of a linear operator `F` in the random pure state
`stateVector b (π · ω) (φ · ω)` equals the real part of the trace of its basis matrix against
`meanDensityMatrix b π φ P`. -/
theorem integral_expectationValue_eq_re_trace_mul_meanDensityMatrix [MeasurableSpace Ω]
    (b : OrthonormalBasis ι ℂ H) (F : H →ₗ[ℂ] H) {π φ : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P) (hφm : ∀ k, AEStronglyMeasurable (φ k) P) :
    ∫ ω, QuantumInformation.expectationValue F
        (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) ∂P =
      RCLike.re ((Matrix.of fun i j ↦ ⟪b i, F (b j)⟫_ℂ) * meanDensityMatrix b π φ P).trace := by
  let M : Matrix ι ι ℂ := Matrix.of fun i j ↦ ⟪b i, F (b j)⟫_ℂ
  let R : Ω → Matrix ι ι ℂ := fun ω ↦
    pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω))
  have hR_int : ∀ i j, Integrable (fun ω ↦ R ω i j) P :=
    integrable_pureDensityMatrix_entry b hπ hπm hφm
  have hint_ij : ∀ i j : ι, Integrable (fun ω ↦ M i j * R ω j i) P :=
    fun i j ↦ (hR_int j i).const_mul (M i j)
  have hint_tr : Integrable (fun ω ↦ (M * R ω).trace) P := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  have hfun : (fun ω ↦ QuantumInformation.expectationValue F
      (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω))) =
      fun ω ↦ RCLike.re (M * R ω).trace := by
    ext ω
    exact expectationValue_eq_re_trace_mul_pureDensityMatrix b F _
  have hre : RCLike.re (∫ ω, (M * R ω).trace ∂P) = ∫ ω, RCLike.re (M * R ω).trace ∂P :=
    (Complex.reCLM.integral_comp_comm hint_tr).symm
  rw [hfun, ← hre]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  rfl

end DensityMatrices

section MeasurementEntropy

variable {ι H Ω : Type*}

/-- Von Neumann entropy of a real nonnegative diagonal matrix equals the discrete Shannon entropy
of its diagonal entries. -/
theorem vonNeumannEntropy_diagonal_of_nonneg [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) :
    Matrix.vonNeumannEntropy (Matrix.diagonal fun k ↦ (p k : ℂ)) =
      InformationTheory.finiteShannonEntropy p := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun k ↦ (p k : ℂ)
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun k ↦
    RCLike.ofReal_nonneg.mpr (hp k)
  have hD : D.IsHermitian := hD_psd.1
  have hdiag : ∀ k : ι, (cfc Real.negMulLog D) k k = (Real.negMulLog (p k) : ℂ) := by
    intro k
    have : Nonempty ι := ⟨k⟩
    let E : Matrix ι ι ℂ := Matrix.diagonal fun j ↦ if j = k then (1 : ℂ) else 0
    let B : Matrix ι ι ℂ := (p k : ℝ) • (1 : Matrix ι ι ℂ)
    have hB : B.IsHermitian := Matrix.isHermitian_one.smul (IsSelfAdjoint.all (p k))
    have hcomm : D * E = E * B := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k <;> simp [D, E, B, hik, Matrix.mul_diagonal, Matrix.diagonal_mul]
      · simp [D, E, B, hij, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hcfc := hD.cfc_mul_eq_mul_cfc hB hcomm Real.negMulLog
    have hcfcB : cfc Real.negMulLog B = (Real.negMulLog (p k) : ℝ) • (1 : Matrix ι ι ℂ) := by
      dsimp only [B]
      rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
    have hkk := congrArg (fun M : Matrix ι ι ℂ ↦ M k k) hcfc
    rw [hcfcB] at hkk
    simpa [E, Matrix.mul_diagonal, Matrix.diagonal_mul] using hkk
  rw [Matrix.vonNeumannEntropy_def]
  change RCLike.re (∑ k : ι, (cfc Real.negMulLog D) k k) = _
  simp [hdiag, ← Complex.ofReal_sum, InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]

private lemma isProbDist_measurement_outcome [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {x : ι → ℝ} (hx : Function.Injective x)
    {X : Ω → ℝ} (hX : Measurable X) (hX_range : ∀ ω, X ω ∈ Set.range x) :
    IsProbDist (fun k ↦ P.real (X ⁻¹' {x k})) := by
  classical
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) (fun k ↦ X ⁻¹' {x k}) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    apply hij
    apply hx
    have h1 : X ω = x i := by simpa using hi
    have h2 : X ω = x j := by simpa using hj
    exact h1.symm.trans h2
  have hunion : (⋃ k ∈ (Finset.univ : Finset ι), X ⁻¹' {x k}) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
      exists_true_left]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨k, hk⟩ := hX_range ω
    exact ⟨k, hk.symm⟩
  have hmeas : ∀ k ∈ (Finset.univ : Finset ι), MeasurableSet (X ⁻¹' {x k}) :=
    fun k _ ↦ hX (measurableSet_singleton (x k))
  rw [← measureReal_biUnion_finset hdisj (fun k hk ↦ hmeas k hk), hunion,
    MeasureTheory.probReal_univ]

/-- Projective measurement of a nondegenerate observable without outcome recording yields a mean
density matrix that is diagonal in the observable eigenbasis with diagonal entries `p k`. -/
theorem measurement_meanDensityMatrix_eq_diagonal [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : OrthonormalBasis ι ℂ H) (P : Measure Ω)
    {x : ι → ℝ} (hx : Function.Injective x) {X : Ω → ℝ} (hX : Measurable X) (θ : ι → ℝ) :
    meanDensityMatrix b
        (fun k ω ↦ (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω)
        (fun k _ ↦ θ k) P =
      Matrix.diagonal fun k ↦ (P.real (X ⁻¹' {x k}) : ℂ) := by
  let π : ι → Ω → ℝ := fun k ω ↦ (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω
  have hπ_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ π k ω := ae_of_all P fun ω k ↦ by
    dsimp only [π]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  ext i j
  rw [meanDensityMatrix_apply_eq_integral b (fun k _ ↦ θ k) P hπ_nonneg i j]
  by_cases hij : i = j
  · subst hij
    have hfun : (fun ω ↦ (Real.sqrt (π i ω * π i ω) : ℂ) *
        Complex.exp (Complex.I * ((θ i - θ i : ℝ) : ℂ))) =
        fun ω ↦ (((X ⁻¹' {x i}).indicator (1 : Ω → ℝ) ω : ℝ) : ℂ) := by
      ext ω
      dsimp only [π]
      by_cases hω : ω ∈ X ⁻¹' {x i} <;> simp [hω]
    rw [hfun,
      show (∫ ω, (((X ⁻¹' {x i}).indicator (1 : Ω → ℝ) ω : ℝ) : ℂ) ∂P) =
        ((∫ ω, (X ⁻¹' {x i}).indicator (1 : Ω → ℝ) ω ∂P : ℝ) : ℂ) from integral_ofReal,
      MeasureTheory.integral_indicator_one (hX (measurableSet_singleton (x i)))]
    simp
  · have hzero : (fun ω ↦ (Real.sqrt (π i ω * π j ω) : ℂ) *
        Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ))) = fun _ ↦ (0 : ℂ) := by
      ext ω
      dsimp only [π]
      by_cases hi : ω ∈ X ⁻¹' {x i}
      · have hj : ω ∉ X ⁻¹' {x j} := by
          intro hj
          apply hij
          apply hx
          have h1 : X ω = x i := by simpa using hi
          have h2 : X ω = x j := by simpa using hj
          exact h1.symm.trans h2
        simp [hi, hj]
      · simp [hi]
    rw [hzero, MeasureTheory.integral_zero, Matrix.diagonal_apply_ne _ hij]

/-- Von Neumann entropy of the post-measurement mean density matrix equals the Shannon entropy of
the measurement outcome probabilities. -/
theorem vonNeumannEntropy_measurement_meanDensityMatrix [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : OrthonormalBasis ι ℂ H) (P : Measure Ω)
    {x : ι → ℝ} (hx : Function.Injective x) {X : Ω → ℝ} (hX : Measurable X) (θ : ι → ℝ) :
    Matrix.vonNeumannEntropy
        (meanDensityMatrix b
          (fun k ω ↦ (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω)
          (fun k _ ↦ θ k) P) =
      InformationTheory.finiteShannonEntropy (fun k ↦ P.real (X ⁻¹' {x k})) := by
  rw [measurement_meanDensityMatrix_eq_diagonal b P hx hX θ]
  exact vonNeumannEntropy_diagonal_of_nonneg fun _ ↦ measureReal_nonneg

/-- The post-measurement mean density matrix has nonnegative von Neumann entropy. -/
theorem vonNeumannEntropy_measurement_meanDensityMatrix_nonneg [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : OrthonormalBasis ι ℂ H) (P : Measure Ω) [IsProbabilityMeasure P]
    {x : ι → ℝ} (hx : Function.Injective x)
    {X : Ω → ℝ} (hX : Measurable X) (hX_range : ∀ ω, X ω ∈ Set.range x) (θ : ι → ℝ) :
    0 ≤ Matrix.vonNeumannEntropy
      (meanDensityMatrix b
        (fun k ω ↦ (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω)
        (fun k _ ↦ θ k) P) := by
  rw [vonNeumannEntropy_measurement_meanDensityMatrix b P hx hX θ]
  exact InformationTheory.finiteShannonEntropy_nonneg
    (isProbDist_measurement_outcome P hx hX hX_range)

/-- When the pre-measurement state is not a single eigenstate (`∀ k, p k < 1`), the
post-measurement mean density matrix has strictly positive von Neumann entropy. -/
theorem vonNeumannEntropy_measurement_meanDensityMatrix_pos [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : OrthonormalBasis ι ℂ H) (P : Measure Ω) [IsProbabilityMeasure P]
    {x : ι → ℝ} (hx : Function.Injective x)
    {X : Ω → ℝ} (hX : Measurable X) (hX_range : ∀ ω, X ω ∈ Set.range x) (θ : ι → ℝ)
    (hlt : ∀ k, P.real (X ⁻¹' {x k}) < 1) :
    0 < Matrix.vonNeumannEntropy
      (meanDensityMatrix b
        (fun k ω ↦ (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω)
        (fun k _ ↦ θ k) P) := by
  rw [vonNeumannEntropy_measurement_meanDensityMatrix b P hx hX θ,
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]
  have hp := isProbDist_measurement_outcome P hx hX hX_range
  obtain ⟨k₀, hk₀⟩ := hp.exists_pos
  have hterm_nonneg : ∀ k : ι, 0 ≤ Real.negMulLog (P.real (X ⁻¹' {x k})) :=
    fun k ↦ Real.negMulLog_nonneg (hp.nonneg k) (hp.le_one k)
  have hterm_pos : 0 < Real.negMulLog (P.real (X ⁻¹' {x k₀})) := by
    rw [Real.negMulLog]
    have hlog : Real.log (P.real (X ⁻¹' {x k₀})) < 0 := Real.log_neg hk₀ (hlt k₀)
    nlinarith
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun k _ ↦ hterm_nonneg k) (Finset.mem_univ k₀))

end MeasurementEntropy

end Papers.arxiv_2402_16740
