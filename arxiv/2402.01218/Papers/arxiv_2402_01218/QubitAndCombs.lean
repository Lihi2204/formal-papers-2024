module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Lonigro, Fattah Sakuldee, Łukasz
   Cywiński, Dariusz Chruściński, Piotr Szańkowski, "Double or nothing: a Kolmogorov extension
   theorem for multitime (bi)probabilities in quantum mechanics", arXiv:2402.01218 (v1),
   https://arxiv.org/abs/2402.01218, DOI: https://doi.org/10.22331/q-2024-08-27-1447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2402_01218.QuantumUniformBound
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

/-!
# Qubit Infinite-Time Counterexample, Quantum Combs, and Bi-Instruments

This module formalizes the two-dimensional qubit dynamics and infinite-time non-convergence
example from Section 4.1, together with the quantum comb matrix-inner-product representation,
Schatten–Hölder estimate, and non-completely-positive bi-instrument formalism from Section 4.3 of
Lonigro, Sakuldee, Cywiński, Chruściński, and Szańkowski (`arXiv:2402.01218v1`).

## Main declarations

- **Canonical qubit system and closed-form propagator**: `QubitHilbert`, `finrank_qubitHilbert`,
  `qubitKetPlus`, `qubitKetMinus`, `qubitKetPlusX`, `qubitRhoPlus`, `qubitRhoPlusX`,
  `qubitPauliZPVM`, `qubitPauliZOp`, `qubitPauliXCLM`, `qubitHamiltonian`, and
  `unitaryPropagator_qubitHamiltonian`.
- **Single-time qubit bi-probabilities and infinite-time non-convergence**:
  `qubit_singleTime_biProb_plus`, `qubit_singleTime_biProb_minus`,
  `qubit_singleTime_biProb_offDiag`, and `qubit_singleTime_biProb_not_tendsto_atTop`.
- **Two-time quantum witnesses on the qubit**: `qubit_twoTime_kolmogorov_inconsistent`,
  `qubit_twoTime_biProb_eq_I_div_four`, and `qubit_twoTime_biProb_im_ne_zero`.
- **Quantum comb matrix representation and Schatten–Hölder bound**: `biProbMatrixPaper`,
  `biProbMatrix`, `isHermitian_biProbMatrixPaper_quantumBiProb`,
  `posSemidef_biProbMatrixPaper_quantumBiProb`, `posSemidef_biProbMatrix_quantumBiProb`,
  `trace_biProbMatrixPaper_quantumBiProb`, `trace_biProbMatrix_quantumBiProb`,
  `traceNorm_biProbMatrixPaper_quantumBiProb`, `trace_conjTranspose_biProbMatrixPaper_mul`,
  `qubit_trace_biProbMatrixPaper_ne_sum`, `trace_conjTranspose_biProbMatrix_mul`,
  `frobenius_inner_biProbMatrix_eq_sum`, `trace_transpose_biProbMatrixPaper_mul`,
  `norm_trace_conjTranspose_mul_le_traceNorm_mul_opNorm`, and
  `posSemidef_comb_holder_inequality`.
- **Bi-instruments and sequential composition**: `biInstrument`, `sum_biInstrument_eq_id`,
  `isPositive_biInstrument_self`, `biInstrument_not_isPositive_densityOperator_of_ne`,
  `biInstrument_not_isPositive_of_ne`, `leftOrderedFinProd_biInstrument_apply`,
  `sum_leftOrderedFinProd_biInstrument_insertNth`, and
  `trace_leftOrderedFinProd_biInstrument_eq_quantumBiProb`.

## Source correspondence

- Source paper: `arXiv:2402.01218v1` (`manuscript.tex`).
- `\label{sec:the_matter_of_time}` (lines 652–664): `QubitHilbert`, `qubitKetPlus`,
  `qubitKetMinus`, `qubitRhoPlus`, `qubitPauliZPVM`, `qubitPauliZOp`, `qubitPauliXCLM`,
  `qubitHamiltonian`, `unitaryPropagator_qubitHamiltonian`, `qubit_singleTime_biProb_plus`,
  `qubit_singleTime_biProb_minus`, `qubit_singleTime_biProb_offDiag`,
  `qubit_singleTime_biProb_not_tendsto_atTop`, `qubit_twoTime_kolmogorov_inconsistent`,
  `qubit_twoTime_biProb_eq_I_div_four`, `qubit_twoTime_biProb_im_ne_zero`.
- `\label{subsec:quantum_combs}`, `\label{eq:average-comb}`
  (lines 775–806, 823–828): `biProbMatrixPaper`, `biProbMatrix`,
  `posSemidef_biProbMatrixPaper_quantumBiProb`, `posSemidef_biProbMatrix_quantumBiProb`,
  `trace_biProbMatrixPaper_quantumBiProb`, `trace_biProbMatrix_quantumBiProb`,
  `traceNorm_biProbMatrixPaper_quantumBiProb`, `trace_conjTranspose_biProbMatrixPaper_mul`,
  `qubit_trace_biProbMatrixPaper_ne_sum`, `trace_conjTranspose_biProbMatrix_mul`,
  `frobenius_inner_biProbMatrix_eq_sum`, `trace_transpose_biProbMatrixPaper_mul`,
  `norm_trace_conjTranspose_mul_le_traceNorm_mul_opNorm`, `posSemidef_comb_holder_inequality`.
- `\label{eq:N-maps}`, `\label{eq:T-to-Q}` (lines 811–822): `biInstrument`,
  `sum_biInstrument_eq_id`, `isPositive_biInstrument_self`,
  `biInstrument_not_isPositive_densityOperator_of_ne`, `biInstrument_not_isPositive_of_ne`,
  `leftOrderedFinProd_biInstrument_apply`, `sum_leftOrderedFinProd_biInstrument_insertNth`,
  `trace_leftOrderedFinProd_biInstrument_eq_quantumBiProb`.

## Formalization Notes

- At `manuscript.tex:805`, the trajectory-indexed matrix is defined with transposed index order
  `$[\mathbf{Q}]_{\bm{f}_n^-,\bm{f}_n^+} := Q_{\bm{t}_n}(\bm{f}_n^+,\bm{f}_n^-)^*$`, for which
  `$\mathrm{tr}(\mathbf{Q}^\dagger \cdot \mathbf{X})$` evaluates
  `$\sum Q(f^+, f^-) X(f^-, f^+)$` (`trace_conjTranspose_biProbMatrixPaper_mul`) rather than the
  average `$\sum Q(f^+, f^-) X(f^+, f^-)$`; whenever `$Q$` has non-real off-diagonal entries, the
  two sums need not agree even for Hermitian `$\mathbf{X}$`, as witnessed on the canonical 2D
  qubit in `qubit_trace_biProbMatrixPaper_ne_sum`. Setting
  `$[\mathbf{Q}]_{\bm{f}_n^+,\bm{f}_n^-} := Q_{\bm{t}_n}(\bm{f}_n^+,\bm{f}_n^-)^*$`
  (`biProbMatrix`), or equivalently replacing `$\mathbf{Q}^\dagger$` by `$\mathbf{Q}^\mathsf{T}$`
  when `$Q$` is Hermitian-symmetric, restores the exact identity
  (`trace_conjTranspose_biProbMatrix_mul`, `trace_transpose_biProbMatrixPaper_mul`).

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01218

open scoped InnerProductSpace ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Canonical two-dimensional qubit system and closed-form propagator -/

section QubitSystem

/-- Canonical two-dimensional complex Hilbert space `ℂ²` equipped with the `ℓ²` inner product. -/
abbrev QubitHilbert := EuclideanSpace ℂ (Fin 2)

/-- Complex dimension of `QubitHilbert` equals `2`. -/
theorem finrank_qubitHilbert : Module.finrank ℂ QubitHilbert = 2 := by
  simp [QubitHilbert]

/-- Computational `+1`-eigenstate `|0⟩` of the Pauli-`z` observable on `QubitHilbert`. -/
def qubitKetPlus : QubitHilbert := EuclideanSpace.single 0 1

/-- Definitional unfolding of `qubitKetPlus`. -/
theorem qubitKetPlus_def : qubitKetPlus = EuclideanSpace.single 0 1 := by rfl

/-- Coordinate evaluation of `qubitKetPlus`. -/
@[simp] theorem qubitKetPlus_apply (i : Fin 2) :
    qubitKetPlus i = if i = 0 then 1 else 0 := by
  simp [qubitKetPlus_def]

/-- Computational `-1`-eigenstate `|1⟩` of the Pauli-`z` observable on `QubitHilbert`. -/
def qubitKetMinus : QubitHilbert := EuclideanSpace.single 1 1

/-- Definitional unfolding of `qubitKetMinus`. -/
theorem qubitKetMinus_def : qubitKetMinus = EuclideanSpace.single 1 1 := by rfl

/-- Coordinate evaluation of `qubitKetMinus`. -/
@[simp] theorem qubitKetMinus_apply (i : Fin 2) :
    qubitKetMinus i = if i = 1 then 1 else 0 := by
  simp [qubitKetMinus_def]

/-- Unit-norm property of `qubitKetPlus`. -/
@[simp] theorem norm_qubitKetPlus : ‖qubitKetPlus‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0

/-- Unit-norm property of `qubitKetMinus`. -/
@[simp] theorem norm_qubitKetMinus : ‖qubitKetMinus‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1

/-- Orthogonality of `qubitKetPlus` and `qubitKetMinus`. -/
@[simp] theorem inner_qubitKetPlus_qubitKetMinus :
    ⟪qubitKetPlus, qubitKetMinus⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)

/-- Equal-superposition state `(|0⟩ + |1⟩) / √2` on `QubitHilbert`. -/
def qubitKetPlusX : QubitHilbert :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (qubitKetPlus + qubitKetMinus)

/-- Definitional unfolding of `qubitKetPlusX`. -/
theorem qubitKetPlusX_def :
    qubitKetPlusX = ((Real.sqrt 2 : ℂ)⁻¹) • (qubitKetPlus + qubitKetMinus) := by rfl

/-- Coordinate evaluation of `qubitKetPlusX`. -/
@[simp] theorem qubitKetPlusX_apply (i : Fin 2) :
    qubitKetPlusX i = (Real.sqrt 2 : ℂ)⁻¹ := by
  fin_cases i <;> simp [qubitKetPlusX_def]

/-- Unit-norm property of `qubitKetPlusX`. -/
@[simp] theorem norm_qubitKetPlusX : ‖qubitKetPlusX‖ = 1 := by
  have h10 : ⟪qubitKetMinus, qubitKetPlus⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_qubitKetPlus_qubitKetMinus, map_zero]
  have hsq : ‖qubitKetPlus + qubitKetMinus‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
      inner_qubitKetPlus_qubitKetMinus, h10]
    simp [inner_self_eq_norm_sq_to_K]
    norm_num
  have hnorm : ‖qubitKetPlus + qubitKetMinus‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [qubitKetPlusX_def, norm_smul, hnorm, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- Pure initial density operator `|0⟩⟨0|` corresponding to the `+1` eigenstate of `σ_z`. -/
def qubitRhoPlus : QubitHilbert →ₗ[ℂ] QubitHilbert :=
  (InnerProductSpace.rankOne ℂ qubitKetPlus qubitKetPlus : QubitHilbert →ₗ[ℂ] QubitHilbert)

/-- Definitional unfolding of `qubitRhoPlus`. -/
theorem qubitRhoPlus_def :
    qubitRhoPlus =
      (InnerProductSpace.rankOne ℂ qubitKetPlus qubitKetPlus :
        QubitHilbert →ₗ[ℂ] QubitHilbert) := by rfl

/-- Action of `qubitRhoPlus` on a vector `v`. -/
@[simp] theorem qubitRhoPlus_apply (v : QubitHilbert) :
    qubitRhoPlus v = ⟪qubitKetPlus, v⟫_ℂ • qubitKetPlus := by rfl

/-- `qubitRhoPlus` is a valid quantum density operator. -/
theorem isDensityOperator_qubitRhoPlus : QuantumInformation.IsDensityOperator qubitRhoPlus :=
  QuantumInformation.isDensityOperator_rankOne norm_qubitKetPlus

/-- Pure initial density operator `|+⟩⟨+|` for the superposition state `qubitKetPlusX`. -/
def qubitRhoPlusX : QubitHilbert →ₗ[ℂ] QubitHilbert :=
  (InnerProductSpace.rankOne ℂ qubitKetPlusX qubitKetPlusX : QubitHilbert →ₗ[ℂ] QubitHilbert)

/-- Definitional unfolding of `qubitRhoPlusX`. -/
theorem qubitRhoPlusX_def :
    qubitRhoPlusX =
      (InnerProductSpace.rankOne ℂ qubitKetPlusX qubitKetPlusX :
        QubitHilbert →ₗ[ℂ] QubitHilbert) := by rfl

/-- Action of `qubitRhoPlusX` on a vector `v`. -/
@[simp] theorem qubitRhoPlusX_apply (v : QubitHilbert) :
    qubitRhoPlusX v = ⟪qubitKetPlusX, v⟫_ℂ • qubitKetPlusX := by rfl

/-- `qubitRhoPlusX` is a valid quantum density operator. -/
theorem isDensityOperator_qubitRhoPlusX : QuantumInformation.IsDensityOperator qubitRhoPlusX :=
  QuantumInformation.isDensityOperator_rankOne norm_qubitKetPlusX

/-- Projective measurement of the Pauli-`z` observable `σ_z` on `QubitHilbert`, indexed by `Fin 2`
(`0` for eigenvalue `+1` and `1` for eigenvalue `-1`). -/
def qubitPauliZPVM : Fin 2 →₀ (QubitHilbert →ₗ[ℂ] QubitHilbert) :=
  rankOnePVM (EuclideanSpace.basisFun (Fin 2) ℂ)

/-- Definitional unfolding of `qubitPauliZPVM`. -/
theorem qubitPauliZPVM_def :
    qubitPauliZPVM = rankOnePVM (EuclideanSpace.basisFun (Fin 2) ℂ) := by rfl

/-- Evaluation of `qubitPauliZPVM` at outcome `i : Fin 2`. -/
@[simp] theorem qubitPauliZPVM_apply (i : Fin 2) :
    qubitPauliZPVM i =
      (InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)
        (EuclideanSpace.basisFun (Fin 2) ℂ i) : QubitHilbert →ₗ[ℂ] QubitHilbert) := by rfl

/-- `qubitPauliZPVM` is a projective measurement on `QubitHilbert`. -/
theorem isProjectiveMeasurement_qubitPauliZPVM :
    QuantumInformation.IsProjectiveMeasurement qubitPauliZPVM :=
  isProjectiveMeasurement_rankOnePVM (EuclideanSpace.basisFun (Fin 2) ℂ)

/-- Pauli-`z` observable `σ_z = P(0) - P(1)` on `QubitHilbert`. -/
def qubitPauliZOp : QubitHilbert →ₗ[ℂ] QubitHilbert :=
  qubitPauliZPVM 0 - qubitPauliZPVM 1

/-- Definitional unfolding of `qubitPauliZOp`. -/
theorem qubitPauliZOp_def : qubitPauliZOp = qubitPauliZPVM 0 - qubitPauliZPVM 1 := by rfl

/-- Action of `qubitPauliZOp` on a vector `v`. -/
@[simp] theorem qubitPauliZOp_apply (v : QubitHilbert) :
    qubitPauliZOp v = qubitPauliZPVM 0 v - qubitPauliZPVM 1 v := by rfl

/-- Spectral decomposition of `qubitPauliZOp` over `qubitPauliZPVM` with eigenvalues `±1`. -/
theorem qubitPauliZOp_eq_sum :
    ∑ i : Fin 2, (if i = 0 then (1 : ℂ) else -1) • qubitPauliZPVM i = qubitPauliZOp := by
  rw [Fin.sum_univ_two]
  simp [qubitPauliZOp_def, sub_eq_add_neg]

/-- `qubitKetPlus` is a `+1`-eigenvector of `qubitPauliZOp`. -/
theorem qubitPauliZOp_qubitKetPlus : qubitPauliZOp qubitKetPlus = qubitKetPlus := by
  have horth :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (1 : Fin 2) ≠ 0)
  simp [qubitPauliZOp_apply, qubitPauliZPVM_apply, InnerProductSpace.rankOne_apply,
    EuclideanSpace.basisFun_apply, qubitKetPlus_def, horth]

/-- `qubitKetMinus` is a `-1`-eigenvector of `qubitPauliZOp`. -/
theorem qubitPauliZOp_qubitKetMinus : qubitPauliZOp qubitKetMinus = -qubitKetMinus := by
  have horth :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
  simp [qubitPauliZOp_apply, qubitPauliZPVM_apply, InnerProductSpace.rankOne_apply,
    EuclideanSpace.basisFun_apply, qubitKetMinus_def, horth]

/-- Pauli-`x` continuous linear operator `σ_x` on `QubitHilbert` swapping coordinates `0` and
`1`. -/
def qubitPauliXCLM : QubitHilbert →L[ℂ] QubitHilbert :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1)

/-- Definitional unfolding of `qubitPauliXCLM`. -/
theorem qubitPauliXCLM_def :
    qubitPauliXCLM =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1) := by
  rfl

/-- Coordinate evaluation of `qubitPauliXCLM v`. -/
@[simp] theorem qubitPauliXCLM_apply (v : QubitHilbert) (i : Fin 2) :
    qubitPauliXCLM v i = v (1 - i) := by
  rw [qubitPauliXCLM_def, Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Involution identity `σ_x² = 1` for `qubitPauliXCLM`. -/
@[simp] theorem qubitPauliXCLM_sq : qubitPauliXCLM * qubitPauliXCLM = 1 := by
  ext v i
  fin_cases i <;> simp

/-- Self-adjointness of `qubitPauliXCLM`. -/
theorem isSelfAdjoint_qubitPauliXCLM : IsSelfAdjoint qubitPauliXCLM := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, qubitPauliXCLM_def,
    Matrix.adjoint_toEuclideanCLM]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Time-independent qubit Hamiltonian `H(t) = (ω / 2) σ_x` on `QubitHilbert`. -/
def qubitHamiltonian (ω : ℝ) : ℝ → (QubitHilbert →L[ℂ] QubitHilbert) :=
  fun _ ↦ (ω / 2 : ℝ) • qubitPauliXCLM

/-- Definitional unfolding of `qubitHamiltonian`. -/
theorem qubitHamiltonian_def (ω : ℝ) :
    qubitHamiltonian ω = fun _ ↦ (ω / 2 : ℝ) • qubitPauliXCLM := by rfl

/-- Evaluation of `qubitHamiltonian` at time `s`. -/
@[simp] theorem qubitHamiltonian_apply (ω s : ℝ) :
    qubitHamiltonian ω s = (ω / 2 : ℝ) • qubitPauliXCLM := by rfl

/-- Continuity of the autonomous Hamiltonian path `qubitHamiltonian ω`. -/
theorem continuous_qubitHamiltonian (ω : ℝ) : Continuous (qubitHamiltonian ω) :=
  continuous_const

/-- Pointwise self-adjointness of `qubitHamiltonian ω`. -/
theorem isSelfAdjoint_qubitHamiltonian (ω s : ℝ) : IsSelfAdjoint (qubitHamiltonian ω s) := by
  rw [qubitHamiltonian_apply, IsSelfAdjoint, star_smul, star_trivial,
    isSelfAdjoint_qubitPauliXCLM.star_eq]

/-- Closed-form unitary propagator `U_{t, s} = cos(ω(t - s)/2) 1 - i sin(ω(t - s)/2) σ_x` for the
qubit Hamiltonian `H = (ω / 2) σ_x`. -/
theorem unitaryPropagator_qubitHamiltonian (ω t s : ℝ) :
    unitaryPropagator (qubitHamiltonian ω) t s =
      (Real.cos (ω * (t - s) / 2) : ℂ) • (1 : QubitHilbert →L[ℂ] QubitHilbert) -
        (Complex.I * (Real.sin (ω * (t - s) / 2) : ℂ)) • qubitPauliXCLM := by
  let Y : ℝ → (QubitHilbert →L[ℂ] QubitHilbert) := fun τ ↦
    Real.cos (ω * (τ - s) / 2) • (1 : QubitHilbert →L[ℂ] QubitHilbert) +
      Real.sin (ω * (τ - s) / 2) • ((-Complex.I) • qubitPauliXCLM)
  have hYs : Y s = 1 := by simp [Y]
  have hderiv : ∀ τ : ℝ,
      HasDerivAt Y (((-Complex.I) • qubitHamiltonian ω τ) * Y τ) τ := by
    intro τ
    have hθ : HasDerivAt (fun r : ℝ ↦ ω * (r - s) / 2) (ω / 2) τ := by
      simpa [mul_div_assoc, mul_one] using
        (((hasDerivAt_id τ).sub_const s).const_mul ω).div_const 2
    have hsum : HasDerivAt Y
        ((-Real.sin (ω * (τ - s) / 2) * (ω / 2)) • (1 : QubitHilbert →L[ℂ] QubitHilbert) +
          (Real.cos (ω * (τ - s) / 2) * (ω / 2)) • ((-Complex.I) • qubitPauliXCLM)) τ :=
      (hθ.cos.smul_const (1 : QubitHilbert →L[ℂ] QubitHilbert)).add
        (hθ.sin.smul_const ((-Complex.I) • qubitPauliXCLM))
    refine hsum.congr_deriv ?_
    dsimp only [Y]
    rw [qubitHamiltonian_apply, mul_add]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      smul_smul, smul_mul_assoc, mul_smul_comm, mul_one, qubitPauliXCLM_sq]
    rw [add_comm]
    congr 1
    · congr 1; ring
    · congr 1
      ring_nf
      rw [Complex.I_sq]
      ring
  have hp : Continuous (fun r : ℝ ↦ (-Complex.I) • qubitHamiltonian ω r) :=
    (continuous_qubitHamiltonian ω).const_smul (-Complex.I)
  have heq := TauCeti.eq_linearPropagator_mul hp hderiv t s
  rw [hYs, mul_one, ← unitaryPropagator_def] at heq
  rw [← heq]
  dsimp only [Y]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, smul_smul]
  conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Diagonal standard-basis matrix elements of `unitaryPropagator (qubitHamiltonian ω) t s`. -/
theorem inner_basis_unitaryPropagator_qubitHamiltonian_same (ω t s : ℝ) (i : Fin 2) :
    ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
      unitaryPropagator (qubitHamiltonian ω) t s (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ =
      (Real.cos (ω * (t - s) / 2) : ℂ) := by
  rw [unitaryPropagator_qubitHamiltonian, EuclideanSpace.basisFun_inner]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Off-diagonal standard-basis matrix elements of `unitaryPropagator (qubitHamiltonian ω) t s`. -/
theorem inner_basis_unitaryPropagator_qubitHamiltonian_ne (ω t s : ℝ) {i j : Fin 2}
    (hij : i ≠ j) :
    ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
      unitaryPropagator (qubitHamiltonian ω) t s (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ =
      -Complex.I * (Real.sin (ω * (t - s) / 2) : ℂ) := by
  rw [unitaryPropagator_qubitHamiltonian, EuclideanSpace.basisFun_inner]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [EuclideanSpace.basisFun_apply]
  · simp [EuclideanSpace.basisFun_apply]
  · exact absurd rfl hij

private lemma inner_unitaryPropagator_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ham : ℝ → (H →L[ℂ] H)) (t₀ : ℝ) (ψ u v : H) :
    ⟪u, (unitaryPropagator ham t₀ 0).toLinearMap
        ((InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
          ((unitaryPropagator ham 0 t₀).toLinearMap v))⟫_ℂ =
      ⟪ψ, unitaryPropagator ham 0 t₀ v⟫_ℂ * ⟪u, unitaryPropagator ham t₀ 0 ψ⟫_ℂ := by
  simp [InnerProductSpace.rankOne_apply, map_smul, inner_smul_right]

/-! ### Single-time qubit bi-probabilities, infinite-time non-convergence, and 2-time witnesses -/

/-- Single-time `+1` bi-probability `Q_T(+1, +1) = (1 + cos(ω T)) / 2` for the canonical qubit. -/
theorem qubit_singleTime_biProb_plus (ω T : ℝ) :
    quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] ![0] ![0] =
      (((1 + Real.cos (ω * T)) / 2 : ℝ) : ℂ) := by
  rw [qubitPauliZPVM_def, qubitRhoPlus_def,
    quantumBiProb_rankOnePVM_eq (continuous_qubitHamiltonian ω) (isSelfAdjoint_qubitHamiltonian ω)]
  simp only [Fin.last_zero, Matrix.cons_val_zero, ↓reduceIte, one_mul, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, inner_unitaryPropagator_rankOne]
  have hket : qubitKetPlus = EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
    rw [EuclideanSpace.basisFun_apply, qubitKetPlus_def]
  rw [hket, inner_basis_unitaryPropagator_qubitHamiltonian_same,
    inner_basis_unitaryPropagator_qubitHamiltonian_same, sub_zero]
  have harg : ω * (0 - T) / 2 = -(ω * T / 2) := by ring
  rw [harg, Real.cos_neg]
  norm_cast
  have h2 : ω * T = 2 * (ω * T / 2) := by ring
  rw [h2, Real.cos_two_mul]
  ring

/-- Single-time `-1` bi-probability `Q_T(-1, -1) = (1 - cos(ω T)) / 2` for the canonical qubit. -/
theorem qubit_singleTime_biProb_minus (ω T : ℝ) :
    quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] ![1] ![1] =
      (((1 - Real.cos (ω * T)) / 2 : ℝ) : ℂ) := by
  have hsum := quantumProb_sum_eq_one (continuous_qubitHamiltonian ω)
    (isSelfAdjoint_qubitHamiltonian ω) isDensityOperator_qubitRhoPlus
    isProjectiveMeasurement_qubitPauliZPVM ![T]
  have hsplit : ∑ f : Fin 1 → Fin 2,
      quantumProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] f =
      quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] ![0] ![0] +
        quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] ![1] ![1] := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
      (fun f ↦ quantumProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] f)
      (fun a : Fin 2 ↦
        quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] ![a] ![a])
      (fun f ↦ by
        rw [quantumProb_def]
        congr 1 <;> ext i <;> fin_cases i <;> rfl)]
    exact Fin.sum_univ_two _
  rw [hsplit, qubit_singleTime_biProb_plus] at hsum
  calc
    quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] ![1] ![1]
      = 1 - (((1 + Real.cos (ω * T)) / 2 : ℝ) : ℂ) := eq_sub_of_add_eq' hsum
    _ = (((1 - Real.cos (ω * T)) / 2 : ℝ) : ℂ) := by push_cast; ring

/-- Off-diagonal single-time bi-probabilities vanish for the canonical qubit. -/
theorem qubit_singleTime_biProb_offDiag (ω T : ℝ) {i j : Fin 2} (hij : i ≠ j) :
    quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] ![i] ![j] = 0 :=
  quantumBiProb_causality (continuous_qubitHamiltonian ω) (isSelfAdjoint_qubitHamiltonian ω)
    qubitRhoPlus isProjectiveMeasurement_qubitPauliZPVM ![T] ![i] ![j] (by simpa using hij)

/-- Non-existence of the infinite-time limit `lim_{T → ∞} Q_T(i, i)` for any nonzero frequency
`ω ≠ 0` on the canonical qubit. -/
theorem qubit_singleTime_biProb_not_tendsto_atTop {ω : ℝ} (hω : ω ≠ 0) (i : Fin 2) :
    ¬ ∃ L : ℂ, Filter.Tendsto
      (fun T : ℝ ↦
        quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM ![T] ![i] ![i])
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hωpos : 0 < |ω| := abs_pos.mpr hω
  let TEven : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) * Real.pi) / |ω|
  let TOdd : ℕ → ℝ := fun k ↦ ((2 * (k : ℝ) + 1) * Real.pi) / |ω|
  have hc_pos : 0 < 2 * Real.pi / |ω| := div_pos (mul_pos two_pos Real.pi_pos) hωpos
  have hEven_top : Filter.Tendsto TEven Filter.atTop Filter.atTop := by
    have hlin : TEven = fun k : ℕ ↦ (2 * Real.pi / |ω|) * (k : ℝ) := by
      ext k; simp [TEven]; ring
    rw [hlin]
    exact Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop
  have hOdd_top : Filter.Tendsto TOdd Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun k ↦ ?_) hEven_top
    dsimp only [TEven, TOdd]
    gcongr
    linarith [Real.pi_pos]
  have hcosEven : ∀ k : ℕ, Real.cos (ω * TEven k) = 1 := fun k ↦ by
    rw [← Real.cos_abs (ω * TEven k), abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) hωpos.le)]
    have hmul : |ω| * (2 * (k : ℝ) * Real.pi / |ω|) = (k : ℝ) * (2 * Real.pi) := by
      field_simp [hωpos.ne']
    rw [hmul, Real.cos_nat_mul_two_pi]
  have hcosOdd : ∀ k : ℕ, Real.cos (ω * TOdd k) = -1 := fun k ↦ by
    rw [← Real.cos_abs (ω * TOdd k), abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) hωpos.le)]
    have hmul : |ω| * ((2 * (k : ℝ) + 1) * Real.pi / |ω|) =
        (k : ℝ) * (2 * Real.pi) + Real.pi := by
      field_simp [hωpos.ne']
    rw [hmul, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
  fin_cases i
  · have hLEven : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℂ)) Filter.atTop (nhds L) :=
      (hL.comp hEven_top).congr fun k ↦ by
        change quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM
          ![TEven k] ![0] ![0] = 1
        rw [qubit_singleTime_biProb_plus, hcosEven k]; norm_num
    have hLOdd : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℂ)) Filter.atTop (nhds L) :=
      (hL.comp hOdd_top).congr fun k ↦ by
        change quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM
          ![TOdd k] ![0] ![0] = 0
        rw [qubit_singleTime_biProb_plus, hcosOdd k]; norm_num
    exact one_ne_zero ((tendsto_nhds_unique hLEven tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique hLOdd tendsto_const_nhds))
  · have hLEven : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℂ)) Filter.atTop (nhds L) :=
      (hL.comp hEven_top).congr fun k ↦ by
        change quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM
          ![TEven k] ![1] ![1] = 0
        rw [qubit_singleTime_biProb_minus, hcosEven k]; norm_num
    have hLOdd : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℂ)) Filter.atTop (nhds L) :=
      (hL.comp hOdd_top).congr fun k ↦ by
        change quantumBiProb (qubitHamiltonian ω) qubitRhoPlus qubitPauliZPVM
          ![TOdd k] ![1] ![1] = 1
        rw [qubit_singleTime_biProb_minus, hcosOdd k]; norm_num
    exact zero_ne_one ((tendsto_nhds_unique hLEven tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique hLOdd tendsto_const_nhds))

/-- Explicit failure of classical Kolmogorov marginal consistency for sequential projective
measurements on the canonical qubit at times `t₁ = π / 2 < t₂ = π` (`ω = 1`). -/
theorem qubit_twoTime_kolmogorov_inconsistent :
    quantumProb (qubitHamiltonian 1) qubitRhoPlus qubitPauliZPVM ![Real.pi] ![0] = 0 ∧
      ∑ a : Fin 2,
          quantumProb (qubitHamiltonian 1) qubitRhoPlus qubitPauliZPVM
            ![Real.pi / 2, Real.pi] ![a, 0] = (1 / 2 : ℂ) ∧
      ∑ a : Fin 2,
          quantumProb (qubitHamiltonian 1) qubitRhoPlus qubitPauliZPVM
            ![Real.pi / 2, Real.pi] ![a, 0] ≠
        quantumProb (qubitHamiltonian 1) qubitRhoPlus qubitPauliZPVM ![Real.pi] ![0] := by
  have h1 : quantumProb (qubitHamiltonian 1) qubitRhoPlus qubitPauliZPVM ![Real.pi] ![0] = 0 := by
    rw [quantumProb_def, qubit_singleTime_biProb_plus]
    simp [Real.cos_pi]
  have hket : qubitKetPlus = EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
    rw [EuclideanSpace.basisFun_apply, qubitKetPlus_def]
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have h2 : ∑ a : Fin 2,
      quantumProb (qubitHamiltonian 1) qubitRhoPlus qubitPauliZPVM
        ![Real.pi / 2, Real.pi] ![a, 0] = (1 / 2 : ℂ) := by
    rw [Fin.sum_univ_two]
    simp only [quantumProb_def, qubitPauliZPVM_def, qubitRhoPlus_def,
      quantumBiProb_rankOnePVM_eq (continuous_qubitHamiltonian 1)
        (isSelfAdjoint_qubitHamiltonian 1),
      hlast1, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, one_mul,
      Fin.prod_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      inner_unitaryPropagator_rankOne, hket]
    have hdiag : ∀ t s : ℝ, t - s = Real.pi / 2 ∨ t - s = -(Real.pi / 2) →
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0,
          unitaryPropagator (qubitHamiltonian 1) t s
            (EuclideanSpace.basisFun (Fin 2) ℂ 0)⟫_ℂ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rintro t s (hts | hts) <;>
        rw [inner_basis_unitaryPropagator_qubitHamiltonian_same, one_mul, hts]
      · rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
      · rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
    have hoff_pos : ∀ t s : ℝ, t - s = Real.pi / 2 → ∀ {i j : Fin 2}, i ≠ j →
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          unitaryPropagator (qubitHamiltonian 1) t s
            (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ =
          -Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      intro t s hts i j hij
      rw [inner_basis_unitaryPropagator_qubitHamiltonian_ne 1 t s hij, one_mul, hts,
        show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have h01_neg : ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0,
        unitaryPropagator (qubitHamiltonian 1) 0 (Real.pi / 2)
          (EuclideanSpace.basisFun (Fin 2) ℂ 1)⟫_ℂ = Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [inner_basis_unitaryPropagator_qubitHamiltonian_ne 1 0 (Real.pi / 2) (by decide),
        show 1 * (0 - Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg,
        Real.sin_pi_div_four]
      push_cast; ring
    rw [hdiag (Real.pi / 2) 0 (Or.inl (by ring)), hdiag 0 (Real.pi / 2) (Or.inr (by ring)),
      hdiag Real.pi (Real.pi / 2) (Or.inl (by ring)),
      hoff_pos (Real.pi / 2) 0 (by ring) (by decide), h01_neg,
      hoff_pos Real.pi (Real.pi / 2) (by ring) (by decide)]
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      neg_neg]
    have hc4_real : (Real.sqrt 2 / 2 : ℝ) ^ 4 = 1 / 4 := by
      calc
        (Real.sqrt 2 / 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 / 16 := by ring
        _ = 1 / 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hc4 : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 4 = (1 / 4 : ℂ) := by
      rw [← Complex.ofReal_pow, hc4_real]; norm_num
    trans ((((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 4 * (1 + Complex.I ^ 4))
    · ring
    · rw [hc4, Complex.I_pow_four]; norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h2, h1]; norm_num

/-- Exact purely imaginary two-time bi-probability `Q_{(0, π/2)}((0, 0), (1, 0)) = i / 4` on the
canonical 2D qubit initialized in `qubitRhoPlusX` under `qubitHamiltonian 1` and
`qubitPauliZPVM`. -/
theorem qubit_twoTime_biProb_eq_I_div_four :
    quantumBiProb (qubitHamiltonian 1) qubitRhoPlusX qubitPauliZPVM
      ![0, Real.pi / 2] ![0, 0] ![1, 0] = Complex.I / 4 := by
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [qubitPauliZPVM_def, qubitRhoPlusX_def,
    quantumBiProb_rankOnePVM_eq (continuous_qubitHamiltonian 1) (isSelfAdjoint_qubitHamiltonian 1)]
  simp only [hlast1, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, one_mul,
    Fin.prod_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, inner_unitaryPropagator_rankOne]
  rw [unitaryPropagator_self (continuous_qubitHamiltonian 1) 0, one_apply_eq_self,
    one_apply_eq_self]
  have hb0 : ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0, qubitKetPlusX⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [EuclideanSpace.basisFun_inner, qubitKetPlusX_apply]
  have hb1 : ⟪qubitKetPlusX, EuclideanSpace.basisFun (Fin 2) ℂ 1⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← inner_conj_symm, EuclideanSpace.basisFun_inner, qubitKetPlusX_apply,
      Complex.conj_inv, Complex.conj_ofReal]
  have hu00 : ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0,
      unitaryPropagator (qubitHamiltonian 1) (Real.pi / 2) 0
        (EuclideanSpace.basisFun (Fin 2) ℂ 0)⟫_ℂ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [inner_basis_unitaryPropagator_qubitHamiltonian_same,
      show 1 * (Real.pi / 2 - 0) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hu01 : ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0,
      unitaryPropagator (qubitHamiltonian 1) (Real.pi / 2) 0
        (EuclideanSpace.basisFun (Fin 2) ℂ 1)⟫_ℂ = -Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [inner_basis_unitaryPropagator_qubitHamiltonian_ne 1 (Real.pi / 2) 0 (by decide),
      show 1 * (Real.pi / 2 - 0) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  rw [hb0, hb1, hu00, hu01]
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  field_simp [hs2ne]
  ring

private lemma evolvedProj_qubitHamiltonian_add_two_pi {Ω : Type*}
    (P : Ω →₀ (QubitHilbert →ₗ[ℂ] QubitHilbert)) (t : ℝ) :
    evolvedProj (qubitHamiltonian 1) P (t + 2 * Real.pi) =
      evolvedProj (qubitHamiltonian 1) P t := by
  have hU_neg : ∀ s : ℝ,
      unitaryPropagator (qubitHamiltonian 1) (s + 2 * Real.pi) s = -1 ∧
        unitaryPropagator (qubitHamiltonian 1) s (s + 2 * Real.pi) = -1 := fun s ↦ by
    constructor <;> rw [unitaryPropagator_qubitHamiltonian]
    · rw [show 1 * (s + 2 * Real.pi - s) / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi]; simp
    · rw [show 1 * (s - (s + 2 * Real.pi)) / 2 = -Real.pi by ring, Real.cos_neg, Real.cos_pi,
        Real.sin_neg, Real.sin_pi]; simp
  ext f v
  have hleft : unitaryPropagator (qubitHamiltonian 1) 0 (t + 2 * Real.pi) =
      -unitaryPropagator (qubitHamiltonian 1) 0 t := by
    rw [← unitaryPropagator_mul (continuous_qubitHamiltonian 1) 0 t (t + 2 * Real.pi),
      (hU_neg t).2, mul_neg, mul_one]
  have hright : unitaryPropagator (qubitHamiltonian 1) (t + 2 * Real.pi) 0 =
      -unitaryPropagator (qubitHamiltonian 1) t 0 := by
    rw [← unitaryPropagator_mul (continuous_qubitHamiltonian 1) (t + 2 * Real.pi) t 0,
      (hU_neg t).1, neg_mul, one_mul]
  simp [evolvedProj_apply, hleft, hright]

/-- Strict-positive-time witness `0 < t₀ < t₁` (`t = ![2π, 5π/2]`) where the canonical 2D qubit
exhibits a genuinely complex (non-zero imaginary part) bi-probability. -/
theorem qubit_twoTime_biProb_im_ne_zero :
    ∃ t : Fin 2 → ℝ, 0 < t 0 ∧ t 0 < t 1 ∧
      (quantumBiProb (qubitHamiltonian 1) qubitRhoPlusX qubitPauliZPVM t ![0, 0] ![1, 0]).im ≠
        0 := by
  refine ⟨![2 * Real.pi, 5 * Real.pi / 2], ?_, ?_, ?_⟩
  · simp [Real.pi_pos]
  · simp; linarith [Real.pi_pos]
  · have hshift : ∀ j : Fin 2,
        evolvedProj (qubitHamiltonian 1) qubitPauliZPVM (![2 * Real.pi, 5 * Real.pi / 2] j) =
          evolvedProj (qubitHamiltonian 1) qubitPauliZPVM (![0, Real.pi / 2] j) := by
      intro j
      fin_cases j
      · simpa using evolvedProj_qubitHamiltonian_add_two_pi qubitPauliZPVM 0
      · have h5 : (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi := by ring
        simpa [h5] using evolvedProj_qubitHamiltonian_add_two_pi qubitPauliZPVM (Real.pi / 2)
    have heq : quantumBiProb (qubitHamiltonian 1) qubitRhoPlusX qubitPauliZPVM
        ![2 * Real.pi, 5 * Real.pi / 2] ![0, 0] ![1, 0] =
        quantumBiProb (qubitHamiltonian 1) qubitRhoPlusX qubitPauliZPVM
          ![0, Real.pi / 2] ![0, 0] ![1, 0] := by
      simp only [quantumBiProb_def, hshift]
    rw [heq, qubit_twoTime_biProb_eq_I_div_four]
    simp

end QubitSystem

/-! ### Quantum comb matrix representation, index-order erratum, and Schatten–Hölder bound -/

section QuantumCombMatrix

/-- Literal trajectory-indexed matrix `[Q]_{f⁻, f⁺} = star (Q f⁺ f⁻)` from the source text. -/
def biProbMatrixPaper {α : Type*} (Q : α → α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun fMinus fPlus ↦ star (Q fPlus fMinus)

/-- Definitional unfolding of `biProbMatrixPaper`. -/
theorem biProbMatrixPaper_def {α : Type*} (Q : α → α → ℂ) :
    biProbMatrixPaper Q = Matrix.of fun fMinus fPlus ↦ star (Q fPlus fMinus) := by rfl

/-- Entrywise evaluation of `biProbMatrixPaper`. -/
@[simp] theorem biProbMatrixPaper_apply {α : Type*} (Q : α → α → ℂ) (fMinus fPlus : α) :
    biProbMatrixPaper Q fMinus fPlus = star (Q fPlus fMinus) := by rfl

/-- Repaired trajectory-indexed matrix `[Q]_{f⁺, f⁻} = star (Q f⁺ f⁻)` whose Hilbert–Schmidt inner
product `tr(Q† X)` reproduces `∑_{f⁺, f⁻} Q(f⁺, f⁻) X(f⁺, f⁻)`. -/
def biProbMatrix {α : Type*} (Q : α → α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun fPlus fMinus ↦ star (Q fPlus fMinus)

/-- Definitional unfolding of `biProbMatrix`. -/
theorem biProbMatrix_def {α : Type*} (Q : α → α → ℂ) :
    biProbMatrix Q = Matrix.of fun fPlus fMinus ↦ star (Q fPlus fMinus) := by rfl

/-- Entrywise evaluation of `biProbMatrix`. -/
@[simp] theorem biProbMatrix_apply {α : Type*} (Q : α → α → ℂ) (fPlus fMinus : α) :
    biProbMatrix Q fPlus fMinus = star (Q fPlus fMinus) := by rfl

/-- Transposing `biProbMatrixPaper` yields `biProbMatrix`. -/
@[simp] theorem transpose_biProbMatrixPaper {α : Type*} (Q : α → α → ℂ) :
    (biProbMatrixPaper Q)ᵀ = biProbMatrix Q := by
  ext fPlus fMinus; rfl

/-- Hermitian property of `biProbMatrixPaper` for any quantum bi-probability kernel. -/
theorem isHermitian_biProbMatrixPaper_quantumBiProb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {n : ℕ} (t : Fin n → ℝ) :
    (biProbMatrixPaper (quantumBiProb ham ρ P t)).IsHermitian := by
  ext fMinus fPlus
  simp [Matrix.conjTranspose_apply, star_quantumBiProb hcont hsa hρ hP t]

/-- Positive semidefiniteness of `biProbMatrixPaper` for any quantum bi-probability kernel. -/
theorem posSemidef_biProbMatrixPaper_quantumBiProb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Ω : Type*} [Finite Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {n : ℕ} (t : Fin n → ℝ) :
    (biProbMatrixPaper (quantumBiProb ham ρ P t)).PosSemidef := by
  cases nonempty_fintype Ω
  refine ⟨isHermitian_biProbMatrixPaper_quantumBiProb hcont hsa hρ hP t, fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * biProbMatrixPaper (quantumBiProb ham ρ P t) i j * xj) =
      ∑ i : Fin n → Ω, ∑ j : Fin n → Ω,
        star (x i) * quantumBiProb ham ρ P t i j * star (star (x j)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [biProbMatrixPaper_apply, star_quantumBiProb hcont hsa hρ hP t, star_star]
  rw [hsum]
  exact quantumBiProb_posSemidef hcont hsa hρ hP t (fun f ↦ star (x f))

/-- Positive semidefiniteness of `biProbMatrix` for any quantum bi-probability kernel. -/
theorem posSemidef_biProbMatrix_quantumBiProb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Ω : Type*} [Finite Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {n : ℕ} (t : Fin n → ℝ) :
    (biProbMatrix (quantumBiProb ham ρ P t)).PosSemidef := by
  rw [← transpose_biProbMatrixPaper, Matrix.posSemidef_transpose_iff]
  exact posSemidef_biProbMatrixPaper_quantumBiProb hcont hsa hρ hP t

/-- Unit trace of `biProbMatrixPaper` for any quantum bi-probability kernel. -/
theorem trace_biProbMatrixPaper_quantumBiProb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {n : ℕ} (t : Fin n → ℝ) :
    (biProbMatrixPaper (quantumBiProb ham ρ P t)).trace = 1 := by
  simp_rw [Matrix.trace, Matrix.diag_apply, biProbMatrixPaper_apply,
    star_quantumBiProb hcont hsa hρ hP t, ← quantumProb_def]
  exact quantumProb_sum_eq_one hcont hsa hρ hP t

/-- Unit trace of `biProbMatrix` for any quantum bi-probability kernel. -/
theorem trace_biProbMatrix_quantumBiProb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {n : ℕ} (t : Fin n → ℝ) :
    (biProbMatrix (quantumBiProb ham ρ P t)).trace = 1 := by
  rw [← transpose_biProbMatrixPaper, Matrix.trace_transpose]
  exact trace_biProbMatrixPaper_quantumBiProb hcont hsa hρ hP t

/-- Unit Schatten-1 (trace) norm of `biProbMatrixPaper` for any quantum bi-probability kernel. -/
theorem traceNorm_biProbMatrixPaper_quantumBiProb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {n : ℕ} (t : Fin n → ℝ) :
    (biProbMatrixPaper (quantumBiProb ham ρ P t)).traceNorm = 1 := by
  rw [(posSemidef_biProbMatrixPaper_quantumBiProb hcont hsa hρ hP t).traceNorm_eq_re_trace,
    trace_biProbMatrixPaper_quantumBiProb hcont hsa hρ hP t]
  rfl

/-- Under the literal transposed indexing `biProbMatrixPaper`, `tr(Q† X)` evaluates
`∑_{f⁺, f⁻} Q(f⁺, f⁻) X(f⁻, f⁺)`. -/
theorem trace_conjTranspose_biProbMatrixPaper_mul {α : Type*} [Fintype α]
    (Q X : α → α → ℂ) :
    ((biProbMatrixPaper Q)ᴴ * Matrix.of X).trace =
      ∑ fPlus : α, ∑ fMinus : α, Q fPlus fMinus * X fMinus fPlus := by
  simp [Matrix.trace, Matrix.mul_apply]

private lemma sum_ite_pair {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (F : α → α → ℂ) :
    (∑ x : α, ∑ y : α, if x = a ∧ y = b then F x y else 0) = F a b := by
  simp [ite_and]

/-- Genuine-carrier 2D qubit counterexample showing that under `biProbMatrixPaper`, `tr(Q† X)`
fails to equal `∑_{f⁺, f⁻} Q(f⁺, f⁻) X(f⁺, f⁻)` even for a Hermitian observable matrix `X`. -/
theorem qubit_trace_biProbMatrixPaper_ne_sum :
    ∃ X : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℂ,
      (Matrix.of X).IsHermitian ∧
      ((biProbMatrixPaper
          (quantumBiProb (qubitHamiltonian 1) qubitRhoPlusX qubitPauliZPVM ![0, Real.pi / 2]))ᴴ *
          Matrix.of X).trace ≠
        ∑ fPlus : Fin 2 → Fin 2, ∑ fMinus : Fin 2 → Fin 2,
          quantumBiProb (qubitHamiltonian 1) qubitRhoPlusX qubitPauliZPVM ![0, Real.pi / 2]
            fPlus fMinus * X fPlus fMinus := by
  let a : Fin 2 → Fin 2 := ![0, 0]
  let b : Fin 2 → Fin 2 := ![1, 0]
  have hab : a ≠ b := fun h ↦ by simpa [a, b] using congr_fun h 0
  let X : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℂ := fun fPlus fMinus ↦
    if fPlus = a ∧ fMinus = b then -Complex.I
    else if fPlus = b ∧ fMinus = a then Complex.I else 0
  refine ⟨X, ?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, X]
    by_cases h1 : j = a ∧ i = b
    · rcases h1 with ⟨rfl, rfl⟩; simp [hab, Ne.symm hab]
    · by_cases h2 : j = b ∧ i = a
      · rcases h2 with ⟨rfl, rfl⟩; simp [hab, Ne.symm hab]
      · simp [h1, h2, show ¬ (i = a ∧ j = b) from fun ⟨hi, hj⟩ ↦ h2 ⟨hj, hi⟩,
          show ¬ (i = b ∧ j = a) from fun ⟨hi, hj⟩ ↦ h1 ⟨hj, hi⟩]
  · let Q : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℂ :=
      quantumBiProb (qubitHamiltonian 1) qubitRhoPlusX qubitPauliZPVM ![0, Real.pi / 2]
    have hQab : Q a b = Complex.I / 4 := qubit_twoTime_biProb_eq_I_div_four
    have hQba : Q b a = -(Complex.I / 4) := by
      change quantumBiProb (qubitHamiltonian 1) qubitRhoPlusX qubitPauliZPVM ![0, Real.pi / 2]
          b a = _
      rw [← star_quantumBiProb (continuous_qubitHamiltonian 1) (isSelfAdjoint_qubitHamiltonian 1)
        isDensityOperator_qubitRhoPlusX isProjectiveMeasurement_qubitPauliZPVM ![0, Real.pi / 2]
        a b]
      change star (Q a b) = _
      rw [hQab]; simp; ring
    rw [trace_conjTranspose_biProbMatrixPaper_mul]
    change (∑ fPlus, ∑ fMinus, Q fPlus fMinus * X fMinus fPlus) ≠
      ∑ fPlus, ∑ fMinus, Q fPlus fMinus * X fPlus fMinus
    have hX_split : ∀ p q : Fin 2 → Fin 2,
        X p q = (if p = a ∧ q = b then -Complex.I else 0) +
          (if p = b ∧ q = a then Complex.I else 0) := by
      intro p q; dsimp only [X]
      by_cases h1 : p = a ∧ q = b
      · rcases h1 with ⟨rfl, rfl⟩; simp [hab, Ne.symm hab]
      · simp [h1]
    have hL : (∑ fPlus, ∑ fMinus, Q fPlus fMinus * X fMinus fPlus) =
        Q b a * (-Complex.I) + Q a b * Complex.I := by
      simp_rw [hX_split, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
      have hswap : ∀ u v : Fin 2 → Fin 2, ∀ c : ℂ,
          (∑ fPlus, ∑ fMinus, if fMinus = u ∧ fPlus = v then Q fPlus fMinus * c else 0) =
            Q v u * c := fun u v c ↦ by
        rw [Finset.sum_comm]; exact sum_ite_pair u v (fun x y ↦ Q y x * c)
      rw [hswap a b (-Complex.I), hswap b a Complex.I]
    have hR : (∑ fPlus, ∑ fMinus, Q fPlus fMinus * X fPlus fMinus) =
        Q a b * (-Complex.I) + Q b a * Complex.I := by
      simp_rw [hX_split, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
        sum_ite_pair a b (fun x y ↦ Q x y * (-Complex.I)),
        sum_ite_pair b a (fun x y ↦ Q x y * Complex.I)]
    rw [hL, hR, hQab, hQba]
    intro heq
    have hre := congr_arg Complex.re heq
    norm_num [Complex.mul_re, Complex.div_ofNat_re] at hre

/-- Repaired matrix-trace identity: under `biProbMatrix`, `tr(Q† X)` equals the exact trajectory
average `∑_{f⁺, f⁻} Q(f⁺, f⁻) X(f⁺, f⁻)`. -/
theorem trace_conjTranspose_biProbMatrix_mul {α : Type*} [Fintype α]
    (Q X : α → α → ℂ) :
    ((biProbMatrix Q)ᴴ * Matrix.of X).trace =
      ∑ fPlus : α, ∑ fMinus : α, Q fPlus fMinus * X fPlus fMinus := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    biProbMatrix_apply, star_star, Matrix.of_apply]
  exact Finset.sum_comm

/-- Repaired Frobenius inner-product representation `⟪biProbMatrix Q, Matrix.of X⟫ = ∑ Q X`. -/
theorem frobenius_inner_biProbMatrix_eq_sum {α : Type*} [Fintype α]
    (Q X : α → α → ℂ) :
    ⟪biProbMatrix Q, Matrix.of X⟫_ℂ =
      ∑ fPlus : α, ∑ fMinus : α, Q fPlus fMinus * X fPlus fMinus := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, trace_conjTranspose_biProbMatrix_mul]

/-- Alternative repair: when `Q` is Hermitian-symmetric (`star (Q f⁺ f⁻) = Q f⁻ f⁺`), replacing
`Q†` by `Qᵀ` on `biProbMatrixPaper` also recovers `∑_{f⁺, f⁻} Q(f⁺, f⁻) X(f⁺, f⁻)`. -/
theorem trace_transpose_biProbMatrixPaper_mul {α : Type*} [Fintype α]
    {Q : α → α → ℂ} (hQ : ∀ fPlus fMinus, star (Q fPlus fMinus) = Q fMinus fPlus)
    (X : α → α → ℂ) :
    ((biProbMatrixPaper Q)ᵀ * Matrix.of X).trace =
      ∑ fPlus : α, ∑ fMinus : α, Q fPlus fMinus * X fPlus fMinus := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    biProbMatrixPaper_apply, hQ, Matrix.of_apply]
  exact Finset.sum_comm

/-- Schatten `(1, ∞)` Hölder bound on the Hilbert–Schmidt pairing `tr(Q† M)` of complex matrices:
`‖(Qᴴ * M).trace‖ ≤ Q.traceNorm * ‖Matrix.toEuclideanCLM M‖`. -/
theorem norm_trace_conjTranspose_mul_le_traceNorm_mul_opNorm
    {α : Type*} [Fintype α] [DecidableEq α] (Q M : Matrix α α ℂ) :
    ‖(Qᴴ * M).trace‖ ≤ Q.traceNorm * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
  have hcomp : Matrix.toEuclideanLin (Qᴴ * M) =
      (Matrix.toEuclideanLin Qᴴ).comp (Matrix.toEuclideanLin M) := by
    ext x i
    simp only [LinearMap.comp_apply, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hM : ∀ x : EuclideanSpace ℂ α,
      ‖Matrix.toEuclideanLin M x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖x‖ := fun x ↦ by
    rw [← Matrix.toEuclideanCLM_apply]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) x
  calc
    ‖(Qᴴ * M).trace‖
      ≤ (Qᴴ * M).traceNorm := Matrix.norm_trace_le_traceNorm (Qᴴ * M)
    _ = TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ α)
          (EuclideanSpace ℂ α) 1 ((Matrix.toEuclideanLin Qᴴ).comp (Matrix.toEuclideanLin M)) := by
        rw [Matrix.traceNorm_eq_nuclear, ← TauCeti.UnitarilyInvariantSeminorm.schatten_one, hcomp]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ *
          TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ α)
            (EuclideanSpace ℂ α) 1 (Matrix.toEuclideanLin Qᴴ) :=
        TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right 1
          (Matrix.toEuclideanLin Qᴴ) (Matrix.toEuclideanLin M) (norm_nonneg _) hM
    _ = Q.traceNorm * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
        rw [TauCeti.UnitarilyInvariantSeminorm.schatten_one, ← Matrix.traceNorm_eq_nuclear,
          Matrix.traceNorm_conjTranspose, mul_comm]

/-- Positive-semidefinite quantum-comb Schatten–Hölder inequality
`0 ≤ (Q, M) ≤ ‖Q‖₁ ‖M‖_∞` (`0 ≤ tr(Q† M)` and `re tr(Q† M) ≤ Q.traceNorm * ‖toEuclideanCLM M‖`). -/
theorem posSemidef_comb_holder_inequality {α : Type*} [Fintype α] [DecidableEq α]
    {Q M : Matrix α α ℂ} (hQ : Q.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (Qᴴ * M).trace ∧
      (Qᴴ * M).trace.re ≤ Q.traceNorm * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
  have hnonneg : 0 ≤ (Qᴴ * M).trace := by
    let U : Matrix α α ℂ := hQ.1.eigenvectorUnitary
    let d : α → ℂ := RCLike.ofReal ∘ hQ.1.eigenvalues
    have hspec : Q = U * Matrix.diagonal d * Uᴴ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hQ.1.spectral_theorem
    have hB : (Uᴴ * M * U).PosSemidef := hM.conjTranspose_mul_mul_same U
    have htr : (Qᴴ * M).trace = ∑ i : α, d i * (Uᴴ * M * U) i i := by
      calc
        (Qᴴ * M).trace = ((U * Matrix.diagonal d * Uᴴ) * M).trace := by rw [hQ.isHermitian, hspec]
        _ = (U * (Matrix.diagonal d * Uᴴ * M)).trace := by simp [Matrix.mul_assoc]
        _ = (Matrix.diagonal d * (Uᴴ * M * U)).trace := by
            rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        _ = ∑ i : α, d i * (Uᴴ * M * U) i i := by simp [Matrix.trace]
    rw [htr]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
    · simpa [d] using hQ.eigenvalues_nonneg i
    · simpa using hB.2 (Finsupp.single i 1)
  exact ⟨hnonneg, (Complex.re_le_norm _).trans
    (norm_trace_conjTranspose_mul_le_traceNorm_mul_opNorm Q M)⟩

end QuantumCombMatrix

/-! ### Bi-instruments, non-positivity, and sequential bi-probability reproduction -/

section BiInstruments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Single-step bi-instrument superoperator `N_t(f⁺, f⁻)(A) = P_t(f⁺) A P_t(f⁻)` acting on linear
endomorphisms of `H`. -/
def biInstrument {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (P : Ω →₀ (H →ₗ[ℂ] H)) (t : ℝ)
    (fPlus fMinus : Ω) : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun A := evolvedProj ham P t fPlus * A * evolvedProj ham P t fMinus
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' c A := by simp

/-- Definitional unfolding of `biInstrument` on operators. -/
theorem biInstrument_def {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (P : Ω →₀ (H →ₗ[ℂ] H)) (t : ℝ)
    (fPlus fMinus : Ω) :
    ⇑(biInstrument ham P t fPlus fMinus) =
      fun A ↦ evolvedProj ham P t fPlus * A * evolvedProj ham P t fMinus := by rfl

/-- Evaluation of `biInstrument` on a linear operator `A`. -/
@[simp] theorem biInstrument_apply {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (P : Ω →₀ (H →ₗ[ℂ] H))
    (t : ℝ) (fPlus fMinus : Ω) (A : H →ₗ[ℂ] H) :
    biInstrument ham P t fPlus fMinus A =
      evolvedProj ham P t fPlus * A * evolvedProj ham P t fMinus := by rfl

/-- Consistency (identity-channel resolution) of bi-instruments: summing `N_t(f⁺, f⁻)` over all
outcome pairs `(f⁺, f⁻)` yields the identity superoperator `LinearMap.id`. -/
theorem sum_biInstrument_eq_id [FiniteDimensional ℂ H] {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P) (t : ℝ) :
    ∑ fPlus : Ω, ∑ fMinus : Ω, biInstrument ham P t fPlus fMinus = LinearMap.id := by
  have hsum : ∑ f : Ω, evolvedProj ham P t f = 1 :=
    (isProjectiveMeasurement_evolvedProj hcont hsa hP t).sum_univ_eq_one
  apply LinearMap.ext; intro A
  simp only [LinearMap.sum_apply, biInstrument_apply, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
    one_mul, mul_one, LinearMap.id_apply]

/-- Diagonal bi-instruments `N_t(f, f)` preserve operator positivity. -/
theorem isPositive_biInstrument_self [FiniteDimensional ℂ H] {Ω : Type*}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P) (t : ℝ) (f : Ω)
    {A : H →ₗ[ℂ] H} (hA : A.IsPositive) :
    (biInstrument ham P t f f A).IsPositive := by
  have hevP := isProjectiveMeasurement_evolvedProj hcont hsa hP t
  have hsymm : ∀ x y : H, ⟪evolvedProj ham P t f x, y⟫_ℂ = ⟪x, evolvedProj ham P t f y⟫_ℂ :=
    hevP.isSymmetric f
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [biInstrument_apply, mul_apply_eq_comp]
    rw [hsymm, hA.isSymmetric, ← hsymm]
  · simp only [biInstrument_apply, mul_apply_eq_comp]
    rw [hsymm]
    exact hA.re_inner_nonneg_left _

private lemma evolvedProj_ne_zero_of_ne_zero [FiniteDimensional ℂ H] {Ω : Type*}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) {P : Ω →₀ (H →ₗ[ℂ] H)} (t : ℝ) {f : Ω}
    (hf : P f ≠ 0) : evolvedProj ham P t f ≠ 0 := by
  intro h0
  apply hf
  have hU1 : (unitaryPropagator ham t 0).toLinearMap *
      (unitaryPropagator ham 0 t).toLinearMap = 1 := by
    change (unitaryPropagator ham t 0 * unitaryPropagator ham 0 t).toLinearMap = 1
    rw [unitaryPropagator_mul hcont, unitaryPropagator_self hcont]; rfl
  have hconj : (unitaryPropagator ham t 0).toLinearMap * evolvedProj ham P t f *
      (unitaryPropagator ham 0 t).toLinearMap = P f := by
    calc
      (unitaryPropagator ham t 0).toLinearMap * evolvedProj ham P t f *
          (unitaryPropagator ham 0 t).toLinearMap
        = ((unitaryPropagator ham t 0).toLinearMap *
            (unitaryPropagator ham 0 t).toLinearMap) * P f *
            ((unitaryPropagator ham t 0).toLinearMap *
              (unitaryPropagator ham 0 t).toLinearMap) := by simp [evolvedProj_apply, mul_assoc]
      _ = P f := by rw [hU1, one_mul, mul_one]
  rw [← hconj, h0, mul_zero, zero_mul]

/-- Off-diagonal bi-instruments `N_t(f⁺, f⁻)` (`f⁺ ≠ f⁻`) with nontrivial projectors fail to map
even pure density operators to positive operators. -/
theorem biInstrument_not_isPositive_densityOperator_of_ne [FiniteDimensional ℂ H] {Ω : Type*}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P) (t : ℝ)
    {fPlus fMinus : Ω} (hne : fPlus ≠ fMinus) (hPlus : P fPlus ≠ 0) (hMinus : P fMinus ≠ 0) :
    ∃ ρ : H →ₗ[ℂ] H, QuantumInformation.IsDensityOperator ρ ∧
      ¬ (biInstrument ham P t fPlus fMinus ρ).IsPositive := by
  have hevP := isProjectiveMeasurement_evolvedProj hcont hsa hP t
  set pPlus := evolvedProj ham P t fPlus
  set pMinus := evolvedProj ham P t fMinus
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H, pPlus x₀ ≠ 0 := by
    by_contra! hall; exact evolvedProj_ne_zero_of_ne_zero hcont t hPlus (LinearMap.ext hall)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : H, pMinus y₀ ≠ 0 := by
    by_contra! hall; exact evolvedProj_ne_zero_of_ne_zero hcont t hMinus (LinearMap.ext hall)
  set u := pPlus x₀
  set v := pMinus y₀
  have hpPlus_u : pPlus u = u := by
    change (pPlus * pPlus) x₀ = pPlus x₀; rw [(hevP.isStarProjection fPlus).isIdempotentElem.eq]
  have hpMinus_v : pMinus v = v := by
    change (pMinus * pMinus) y₀ = pMinus y₀; rw [(hevP.isStarProjection fMinus).isIdempotentElem.eq]
  have hpPlus_v : pPlus v = 0 := by
    change (pPlus * pMinus) y₀ = 0; rw [hevP.mul_eq_zero_of_ne hne]; rfl
  have hpMinus_u : pMinus u = 0 := by
    change (pMinus * pPlus) x₀ = 0; rw [hevP.mul_eq_zero_of_ne hne.symm]; rfl
  have horth : ⟪u, v⟫_ℂ = 0 := by
    rw [show ⟪u, v⟫_ℂ = ⟪x₀, pPlus v⟫_ℂ from hevP.isSymmetric fPlus x₀ v, hpPlus_v,
      inner_zero_right]
  have hw_ne : u + v ≠ 0 := fun hsum0 ↦ hx₀ <| by
    calc
      u = pPlus u + pPlus v := by rw [hpPlus_u, hpPlus_v, add_zero]
      _ = pPlus (u + v) := (map_add pPlus u v).symm
      _ = 0 := by rw [hsum0, map_zero]
  set c : ℂ := ((‖u + v‖⁻¹ : ℝ) : ℂ)
  have hc_ne : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne))
  set ψ : H := c • (u + v)
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  refine ⟨(InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H),
    QuantumInformation.isDensityOperator_rankOne hψ_norm, fun hpos ↦ ?_⟩
  set B := biInstrument ham P t fPlus fMinus (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
  have hBu : B u = 0 := by
    change pPlus ((InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) (pMinus u)) = 0
    rw [hpMinus_u, map_zero, map_zero]
  have hpPlus_ψ : pPlus ψ = c • u := by
    simp [ψ, hpPlus_u, hpPlus_v]
  have hinner_ψv : ⟪ψ, v⟫_ℂ = star c * ⟪v, v⟫_ℂ := by
    rw [show ψ = c • u + c • v from smul_add c u v, inner_add_left, inner_smul_left,
      inner_smul_left, horth, mul_zero, zero_add, Complex.star_def]
  have hBv : B v = (c * star c * ⟪v, v⟫_ℂ) • u := by
    change pPlus ((InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) (pMinus v)) = _
    rw [hpMinus_v, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, map_smul,
      hpPlus_ψ, hinner_ψv, smul_smul]
    congr 1; ring
  have hsymm := hpos.isSymmetric v u
  rw [hBu, inner_zero_right, hBv, inner_smul_left] at hsymm
  refine (mul_ne_zero ?_ (inner_self_ne_zero.mpr hx₀)) hsymm
  rw [← Complex.star_def]
  exact star_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero hc_ne (star_ne_zero.mpr hc_ne)) (inner_self_ne_zero.mpr hy₀))

/-- Off-diagonal bi-instruments `N_t(f⁺, f⁻)` (`f⁺ ≠ f⁻`) with nontrivial projectors are not
positive (and therefore not completely positive) maps on `H →ₗ[ℂ] H`. -/
theorem biInstrument_not_isPositive_of_ne [FiniteDimensional ℂ H] {Ω : Type*}
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P) (t : ℝ)
    {fPlus fMinus : Ω} (hne : fPlus ≠ fMinus) (hPlus : P fPlus ≠ 0) (hMinus : P fMinus ≠ 0) :
    ∃ A : H →ₗ[ℂ] H, A.IsPositive ∧ ¬ (biInstrument ham P t fPlus fMinus A).IsPositive := by
  obtain ⟨ρ, hρ, hnot⟩ :=
    biInstrument_not_isPositive_densityOperator_of_ne hcont hsa hP t hne hPlus hMinus
  exact ⟨ρ, hρ.isPositive, hnot⟩

/-- Sequential composition of `n` single-step bi-instruments implements two-sided ordered
projector multiplication `P_{t_{n-1}}(f⁺_{n-1}) ⋯ P_{t_0}(f⁺_0) A P_{t_0}(f⁻_0) ⋯`. -/
theorem leftOrderedFinProd_biInstrument_apply {Ω : Type*} (ham : ℝ → (H →L[ℂ] H))
    (P : Ω →₀ (H →ₗ[ℂ] H)) {n : ℕ} (t : Fin n → ℝ) (fPlus fMinus : Fin n → Ω)
    (A : H →ₗ[ℂ] H) :
    (leftOrderedFinProd fun j ↦ biInstrument ham P (t j) (fPlus j) (fMinus j)) A =
      leftOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (fPlus j)) * A *
        rightOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (fMinus j)) := by
  induction n with
  | zero => simp [one_apply_eq_self]
  | succ n ih =>
    rw [leftOrderedFinProd_succ, mul_apply_eq_comp, biInstrument_apply]
    dsimp only [Function.comp_def]
    rw [ih (fun x ↦ t x.castSucc) (fun x ↦ fPlus x.castSucc) (fun x ↦ fMinus x.castSucc),
      leftOrderedFinProd_succ, rightOrderedFinProd_succ]
    simp [Function.comp_def, mul_assoc]

/-- Comb-level consistency of sequential bi-instruments: summing over both outcomes `(a, b)` at
step `j` drops time `t j` from the ordered superoperator product. -/
theorem sum_leftOrderedFinProd_biInstrument_insertNth [FiniteDimensional ℂ H]
    {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (fPlus fMinus : Fin n → Ω) :
    ∑ a : Ω, ∑ b : Ω,
      leftOrderedFinProd (fun k ↦
        biInstrument ham P (t k)
          ((Fin.insertNth j a fPlus : Fin (n + 1) → Ω) k)
          ((Fin.insertNth j b fMinus : Fin (n + 1) → Ω) k)) =
      leftOrderedFinProd (fun k ↦
        biInstrument ham P (t (j.succAbove k)) (fPlus k) (fMinus k)) := by
  let M : Fin (n + 1) → ((H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :=
    Fin.insertNth (α := fun _ ↦ (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) j 1
      (fun k ↦ biInstrument ham P (t (j.succAbove k)) (fPlus k) (fMinus k))
  have hrew : ∀ p : Ω × Ω,
      (fun k ↦
        biInstrument ham P (t k)
          ((Fin.insertNth j p.1 fPlus : Fin (n + 1) → Ω) k)
          ((Fin.insertNth j p.2 fMinus : Fin (n + 1) → Ω) k)) =
        Function.update M j (biInstrument ham P (t j) p.1 p.2) := fun p ↦ by
    funext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp
    · intro i; simp [M, Fin.succAbove_ne]
  have hid : ∑ p : Ω × Ω, biInstrument ham P (t j) p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type, sum_biInstrument_eq_id hcont hsa hP (t j)]; rfl
  rw [(Fintype.sum_prod_type fun p : Ω × Ω ↦
    leftOrderedFinProd (fun k ↦
      biInstrument ham P (t k)
        ((Fin.insertNth j p.1 fPlus : Fin (n + 1) → Ω) k)
        ((Fin.insertNth j p.2 fMinus : Fin (n + 1) → Ω) k))).symm]
  simp_rw [hrew, sum_leftOrderedFinProd_update, hid, leftOrderedFinProd_update_one]
  exact congr_arg leftOrderedFinProd (funext fun k ↦ by simp [M])

/-- Applying the unitary-evolution comb functional `X ↦ tr(X ρ)` to the sequential composition of
bi-instruments reproduces the multitime quantum bi-probability `Q_t(f⁺, f⁻)`. -/
theorem trace_leftOrderedFinProd_biInstrument_eq_quantumBiProb {Ω : Type*}
    (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P : Ω →₀ (H →ₗ[ℂ] H)) {n : ℕ}
    (t : Fin n → ℝ) (fPlus fMinus : Fin n → Ω) :
    LinearMap.trace ℂ H
      ((leftOrderedFinProd fun j ↦ biInstrument ham P (t j) (fPlus j) (fMinus j)) ρ) =
      quantumBiProb ham ρ P t fPlus fMinus := by
  rw [leftOrderedFinProd_biInstrument_apply, quantumBiProb_def]

end BiInstruments

end Papers.arxiv_2402_01218
