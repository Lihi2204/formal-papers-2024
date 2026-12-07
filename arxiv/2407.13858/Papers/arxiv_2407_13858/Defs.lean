module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v2), https://arxiv.org/abs/2407.13858v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Core Definitions for Quantum Natural Stochastic Pairwise Coordinate Descent

This module formalizes the foundational objects of Sohail, Heidari, and Pradhan,
*Quantum Natural Stochastic Pairwise Coordinate Descent* (`arXiv:2407.13858v2`):

1. **Pure ensembles, density matrices, and observable covariance**: pure-state density matrices
   `pureDensity`, ensembles of normalized pure states `PureEnsemble`, ensemble density matrices
   `PureEnsemble.density`, observable commutators, anticommutators, and mixed-state covariance
   `observableCov` (symmetric and positive semidefinite for families of Hermitian observables).
2. **Ensemble fidelity and ensemble distance**: `ensembleOverlap`, `ensembleFidelity`,
   `ensembleDistSq`, and `ensembleDist` (Equations `eqn:ensemble_fid` and `eqn:ensemble_dist`).
3. **Parameterized quantum circuit (PQC) architecture**: single-qubit Pauli operators via
   `TauCeti.pauli`, matrix-exponential Euler identity `exp_I_smul_of_sq_eq_one`, single-qubit
   rotations `singleQubitRot`, multi-qubit lifted operators `liftQubitOp`, tensor layers
   `tensorQubitOps`, multi-layered PQC `LayeredPQC`, ordered partial layer products
   `LayeredPQC.layerProd`, coordinate derivative `pqc_partialDeriv` (`eqn:QNNgrad`), and the
   Hermitian involutory generator `LayeredPQC.generator` (Equation `eq:utheta`, Lemma 1).
4. **Quantum supervised learning model**: Born probabilities `bornProb` on
   `QuantumInformation.QuantumObservable` POVMs, per-sample expected loss `perSampleLoss`,
   expected loss `expectedLoss`, and empirical average per-sample expected loss `avgPerSampleLoss`
   (Equations `eqn:persampleloss` and `eqn:avgpersamplexpectedloss`).
5. **Quantum information metric tensors**: the Fubini–Study metric tensor `fubiniStudyMetric`
   (Supplementary Note 1, Definition 1, `def:fubinistudymetric`) and the Bures metric tensor
   `buresMetricEntry` (Supplementary Note 1, Definition 2, `def:Buresmetric`).

## Main declarations

- `pureDensity`, `PureEnsemble`, `PureEnsemble.density`, `PureEnsemble.evolve`
- `anticommutator`, `commutator`, `observableCov`, `posSemidef_observableCov`
- `ensembleOverlap`, `ensembleFidelity`, `ensembleDistSq`, `ensembleDist`
- `exp_I_smul_of_sq_eq_one`, `PauliAxis`, `pauliMat`, `singleQubitRot`, `QubitIdx`,
  `liftQubitOp`, `tensorQubitOps`, `LayeredPQC`, `LayeredPQC.layerProd`, `LayeredPQC.unitary`,
  `partialDerivMat`, `pqc_partialDeriv`, `pqcGenerator`
- `bornProb`, `perSampleLoss`, `expectedLoss`, `avgPerSampleLoss`
- `fubiniStudyEntry`, `fubiniStudyMetric`, `buresMetricEntry`

## Source correspondence

- `ArticleFile_npj.tex` lines 3926–3934 (notation and observable covariance)
- `ArticleFile_npj.tex` lines 4029–4082 (`eq:utheta`, `eqn:persampleloss`,
  `eqn:avgpersamplexpectedloss`)
- `ArticleFile_npj.tex` lines 4088–4104 (`eqn:ensemble_fid`, `eqn:ensemble_dist`)
- `SupplementMaterial_npj.tex` lines 117–146 (`def:fubinistudymetric`, `def:Buresmetric`)
- `SupplementMaterial_npj.tex` lines 527–540 (`eqn:QNNgrad`)

## Formalization Notes

None in the definitions formalized here; see `README.md#formalization-notes` for discrepancies
in downstream statements.
-/

public section

noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2407_13858

/-! ### Pure states and ensembles -/

section PureStates

variable {ι χ : Type*}

/-- The rank-one density matrix `|φ⟩⟨φ|` associated with a state vector `φ : ι → ℂ`. -/
@[expose]
def pureDensity (φ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ φ i * star (φ j)

/-- Definitional unfolding of `pureDensity`. -/
lemma pureDensity_def (φ : ι → ℂ) :
    pureDensity φ = Matrix.of fun i j ↦ φ i * star (φ j) := by rfl

@[simp]
lemma pureDensity_apply (φ : ι → ℂ) (i j : ι) :
    pureDensity φ i j = φ i * star (φ j) := by rfl

/-- `pureDensity φ` coincides with `CStarMatrix.pureState φ` under `CStarMatrix.ofMatrix`. -/
lemma ofMatrix_pureDensity (φ : ι → ℂ) :
    CStarMatrix.ofMatrix (pureDensity φ) = CStarMatrix.pureState φ := by rfl

/-- Every rank-one outer product `|φ⟩⟨φ|` is Hermitian. -/
lemma pureDensity_isHermitian (φ : ι → ℂ) : (pureDensity φ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Every rank-one outer product `|φ⟩⟨φ|` is positive semidefinite. -/
lemma pureDensity_posSemidef [Finite ι] (φ : ι → ℂ) : (pureDensity φ).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨pureDensity_isHermitian φ, fun x ↦ ?_⟩
  have hcalc : star x ⬝ᵥ (pureDensity φ).mulVec x =
      (∑ i : ι, star (x i) * φ i) * star (∑ i : ι, star (x i) * φ i) := by
    simp only [dotProduct, Matrix.mulVec, pureDensity_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hcalc]
  exact mul_star_self_nonneg _

/-- Trace of `|φ⟩⟨φ|` equals the squared Euclidean norm `∑ i, ‖φ i‖ ^ 2`. -/
lemma pureDensity_trace [Fintype ι] (φ : ι → ℂ) :
    (pureDensity φ).trace = ((∑ i : ι, ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureDensity_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- A normalized pure state vector defines a density matrix. -/
lemma pureDensity_isDensityMatrix [Fintype ι] {φ : ι → ℂ} (hφ : ∑ i : ι, ‖φ i‖ ^ 2 = 1) :
    (pureDensity φ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨pureDensity_posSemidef φ, by rw [pureDensity_trace, hφ, Complex.ofReal_one]⟩

/-- Squared Euclidean norm expressed as a Hermitian inner product `star φ ⬝ᵥ φ`. -/
lemma dotProduct_star_self_eq [Fintype ι] (φ : ι → ℂ) :
    star φ ⬝ᵥ φ = ((∑ i : ι, ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Trace of `A * |φ⟩⟨φ|` equals the quadratic form `⟨φ| A |φ⟩ = star φ ⬝ᵥ (A *ᵥ φ)`. -/
lemma trace_mul_pureDensity [Fintype ι] (A : Matrix ι ι ℂ) (φ : ι → ℂ) :
    (A * pureDensity φ).trace = star φ ⬝ᵥ (A.mulVec φ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Conjugating `|φ⟩⟨φ|` by a matrix `U` produces `|U φ⟩⟨U φ|`. -/
lemma mul_pureDensity_mul_conjTranspose [Fintype ι] (U : Matrix ι ι ℂ) (φ : ι → ℂ) :
    U * pureDensity φ * Uᴴ = pureDensity (U.mulVec φ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureDensity_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- A finite ensemble of normalized pure quantum states `{(Q_X(x), |φ_x⟩)}_{x ∈ χ}`. -/
structure PureEnsemble (χ ι : Type*) [Fintype χ] [Fintype ι] where
  /-- Probability distribution `Q_X` over ensemble indices. -/
  prob : χ → ℝ
  /-- Nonnegativity of `Q_X`. -/
  prob_nonneg : ∀ x, 0 ≤ prob x
  /-- Normalization `∑ x, Q_X(x) = 1`. -/
  sum_prob : ∑ x, prob x = 1
  /-- Pure state vectors `|φ_x⟩`. -/
  state : χ → (ι → ℂ)
  /-- Unit normalization `‖|φ_x⟩‖² = 1` for every `x`. -/
  state_norm : ∀ x, ∑ i : ι, ‖state x i‖ ^ 2 = 1

/-- Inner product normalization `⟨φ_x | φ_x⟩ = 1` for every state in a `PureEnsemble`. -/
@[simp]
lemma PureEnsemble.dotProduct_star_state [Fintype χ] [Fintype ι]
    (E : PureEnsemble χ ι) (x : χ) :
    star (E.state x) ⬝ᵥ E.state x = 1 := by
  rw [dotProduct_star_self_eq, E.state_norm x, Complex.ofReal_one]

/-- The density matrix `ρ = ∑ x, Q_X(x) |φ_x⟩⟨φ_x|` of a pure ensemble. -/
@[expose]
def PureEnsemble.density [Fintype χ] [Fintype ι] (E : PureEnsemble χ ι) : Matrix ι ι ℂ :=
  ∑ x : χ, (E.prob x : ℂ) • pureDensity (E.state x)

/-- Definitional unfolding of `PureEnsemble.density`. -/
lemma PureEnsemble.density_def [Fintype χ] [Fintype ι] (E : PureEnsemble χ ι) :
    E.density = ∑ x : χ, (E.prob x : ℂ) • pureDensity (E.state x) := by rfl

private lemma posSemidef_finset_sum {α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The density matrix of any pure ensemble is positive semidefinite. -/
lemma PureEnsemble.density_posSemidef [Fintype χ] [Fintype ι] (E : PureEnsemble χ ι) :
    E.density.PosSemidef := by
  rw [PureEnsemble.density_def]
  refine posSemidef_finset_sum Finset.univ _ fun x _ ↦ ?_
  have hreal : ((E.prob x : ℂ) • pureDensity (E.state x)) = E.prob x • pureDensity (E.state x) :=
    rfl
  rw [hreal]
  exact (pureDensity_posSemidef (E.state x)).smul (E.prob_nonneg x)

/-- The density matrix of any pure ensemble has unit trace. -/
lemma PureEnsemble.density_trace [Fintype χ] [Fintype ι] (E : PureEnsemble χ ι) :
    E.density.trace = 1 := by
  rw [PureEnsemble.density_def, Matrix.trace_sum]
  calc
    ∑ x : χ, ((E.prob x : ℂ) • pureDensity (E.state x)).trace
        = ∑ x : χ, (E.prob x : ℂ) * (pureDensity (E.state x)).trace := by
            simp [Matrix.trace_smul]
    _ = ∑ x : χ, (E.prob x : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [pureDensity_trace, E.state_norm x, Complex.ofReal_one, mul_one]
    _ = ((∑ x : χ, E.prob x : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
    _ = 1 := by rw [E.sum_prob, Complex.ofReal_one]

/-- The density matrix of any pure ensemble is a valid `Matrix.IsDensityMatrix`. -/
theorem PureEnsemble.density_isDensityMatrix [Fintype χ] [Fintype ι] (E : PureEnsemble χ ι) :
    E.density.IsDensityMatrix :=
  (Matrix.isDensityMatrix_iff).2 ⟨E.density_posSemidef, E.density_trace⟩

/-- Unitary evolution preserves squared Euclidean norm of a state vector. -/
lemma sum_norm_sq_mulVec_unitary [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (φ : ι → ℂ) :
    ∑ i : ι, ‖((U : Matrix ι ι ℂ).mulVec φ) i‖ ^ 2 = ∑ i : ι, ‖φ i‖ ^ 2 := by
  have h : (((∑ i : ι, ‖((U : Matrix ι ι ℂ).mulVec φ) i‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ i : ι, ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← dotProduct_star_self_eq, ← dotProduct_star_self_eq]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').1 U.2
    rw [hU, Matrix.one_mulVec]
  exact Complex.ofReal_injective h

/-- Action of a unitary operator `U` on a pure ensemble `E`: `{(Q_X(x), U|φ_x⟩)}`. -/
@[expose]
def PureEnsemble.evolve [Fintype χ] [Fintype ι] [DecidableEq ι]
    (E : PureEnsemble χ ι) (U : Matrix.unitaryGroup ι ℂ) : PureEnsemble χ ι where
  prob := E.prob
  prob_nonneg := E.prob_nonneg
  sum_prob := E.sum_prob
  state x := (U : Matrix ι ι ℂ).mulVec (E.state x)
  state_norm x := by rw [sum_norm_sq_mulVec_unitary, E.state_norm x]

/-- Density matrix of a unitarily evolved ensemble is `U ρ Uᴴ`. -/
lemma PureEnsemble.density_evolve [Fintype χ] [Fintype ι] [DecidableEq ι]
    (E : PureEnsemble χ ι) (U : Matrix.unitaryGroup ι ℂ) :
    (E.evolve U).density = (U : Matrix ι ι ℂ) * E.density * (U : Matrix ι ι ℂ)ᴴ := by
  rw [(E.evolve U).density_def, E.density_def]
  simp only [PureEnsemble.evolve, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_pureDensity_mul_conjTranspose]

end PureStates

/-! ### Commutator, anticommutator, and observable covariance -/

section ObservableCovariance

variable {ι κ : Type*}

/-- Anticommutator `{A, B} = A B + B A` of square complex matrices. -/
def anticommutator [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B + B * A

/-- Definitional unfolding of `anticommutator`. -/
lemma anticommutator_def [Fintype ι] (A B : Matrix ι ι ℂ) :
    anticommutator A B = A * B + B * A := by rfl

lemma anticommutator_comm [Fintype ι] (A B : Matrix ι ι ℂ) :
    anticommutator A B = anticommutator B A := by
  simp [anticommutator, add_comm]

/-- Commutator `[A, B] = A B - B A` of square complex matrices. -/
def commutator [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- Definitional unfolding of `commutator`. -/
lemma commutator_def [Fintype ι] (A B : Matrix ι ι ℂ) :
    commutator A B = A * B - B * A := by rfl

/-- Complex-valued covariance `(1/2) Tr({A, B} ρ) - Tr(A ρ) Tr(B ρ)` of observables `A, B`
on a state `ρ`. -/
def observableCovComplex [Fintype ι] (A B ρ : Matrix ι ι ℂ) : ℂ :=
  (1 / 2 : ℂ) * (anticommutator A B * ρ).trace - (A * ρ).trace * (B * ρ).trace

/-- Real-valued observable covariance `Cov(A, B)_ρ` (equals `observableCovComplex` when
`A`, `B`, and `ρ` are Hermitian). -/
def observableCov [Fintype ι] (A B ρ : Matrix ι ι ℂ) : ℝ :=
  (observableCovComplex A B ρ).re

/-- Definitional unfolding of `observableCov`. -/
lemma observableCov_def [Fintype ι] (A B ρ : Matrix ι ι ℂ) :
    observableCov A B ρ =
      ((1 / 2 : ℂ) * ((A * B + B * A) * ρ).trace - (A * ρ).trace * (B * ρ).trace).re := by rfl

/-- Conjugate of `Tr(M)` equals `Tr(Mᴴ)`. -/
private lemma star_trace_eq_trace_conjTranspose [Fintype ι] (M : Matrix ι ι ℂ) :
    star M.trace = Mᴴ.trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]

/-- For Hermitian `A` and `ρ`, `Tr(A ρ)` is real (`(Tr(A ρ)).im = 0`). -/
lemma trace_mul_im_eq_zero_of_isHermitian [Fintype ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hρ : ρ.IsHermitian) :
    (A * ρ).trace.im = 0 := by
  have hstar : star (A * ρ).trace = (A * ρ).trace := by
    rw [star_trace_eq_trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.eq,
      Matrix.trace_mul_comm]
  have him : -(A * ρ).trace.im = (A * ρ).trace.im := by
    have := congrArg Complex.im hstar
    simpa [Complex.star_def] using this
  linarith

/-- For Hermitian `A`, `B`, and `ρ`, `Tr(B A ρ) = star (Tr(A B ρ))`. -/
lemma trace_mul_mul_conj_of_isHermitian [Fintype ι] {A B ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hρ : ρ.IsHermitian) :
    (B * A * ρ).trace = star (A * B * ρ).trace := by
  rw [star_trace_eq_trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hA.eq, hB.eq, hρ.eq, Matrix.trace_mul_comm]

/-- For Hermitian `A`, `B`, and `ρ`, `(1/2) Tr({A, B} ρ) = Re(Tr(A B ρ))`. -/
lemma half_trace_anticommutator_mul_of_isHermitian [Fintype ι] {A B ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hρ : ρ.IsHermitian) :
    (1 / 2 : ℂ) * (anticommutator A B * ρ).trace = (((A * B * ρ).trace.re : ℝ) : ℂ) := by
  rw [anticommutator_def, add_mul, Matrix.trace_add,
    trace_mul_mul_conj_of_isHermitian hA hB hρ, Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-- For Hermitian `A`, `B`, `ρ`, `observableCov A B ρ = Re(Tr(A B ρ) - Tr(A ρ) Tr(B ρ))`. -/
theorem observableCov_eq_re_sub_of_isHermitian [Fintype ι] {A B ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hρ : ρ.IsHermitian) :
    observableCov A B ρ = ((A * B * ρ).trace - (A * ρ).trace * (B * ρ).trace).re := by
  unfold observableCov observableCovComplex
  rw [half_trace_anticommutator_mul_of_isHermitian hA hB hρ]
  simp

/-- For Hermitian `A`, `B`, `ρ`, `observableCov A B ρ = Re(Tr(A B ρ)) - Re(Tr(A ρ)) Re(Tr(B ρ))`. -/
theorem observableCov_eq_re_mul_re_of_isHermitian [Fintype ι] {A B ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hρ : ρ.IsHermitian) :
    observableCov A B ρ =
      (A * B * ρ).trace.re - (A * ρ).trace.re * (B * ρ).trace.re := by
  rw [observableCov_eq_re_sub_of_isHermitian hA hB hρ, Complex.sub_re, Complex.mul_re,
    trace_mul_im_eq_zero_of_isHermitian hA hρ, trace_mul_im_eq_zero_of_isHermitian hB hρ]
  ring

/-- Symmetry of observable covariance: `Cov(A, B)_ρ = Cov(B, A)_ρ`. -/
lemma observableCov_comm [Fintype ι] (A B ρ : Matrix ι ι ℂ) :
    observableCov A B ρ = observableCov B A ρ := by
  simp only [observableCov, observableCovComplex, anticommutator_comm]
  ring_nf

/-- For a Hermitian operator `A` with `A * A = (1 / 4 : ℂ) • 1` and density matrix `ρ`,
`Cov(A, A)_ρ = 1/4 - (Re Tr(A ρ))²`. -/
theorem observableCov_self_of_sq_eq_quarter [Fintype ι] [DecidableEq ι]
    {A ρ : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA2 : A * A = (1 / 4 : ℂ) • 1)
    (hρ : ρ.IsDensityMatrix) :
    observableCov A A ρ = 1 / 4 - ((A * ρ).trace.re) ^ 2 := by
  rw [observableCov_eq_re_mul_re_of_isHermitian hA hA hρ.isHermitian, hA2, Matrix.smul_mul,
    one_mul, Matrix.trace_smul, hρ.trace, smul_eq_mul, mul_one]
  norm_num [sq]

/-- The covariance matrix `(Cov(A_i, A_j)_ρ)_{i,j}` of any finite family of Hermitian observables
on a density matrix `ρ` is real symmetric positive semidefinite. -/
theorem posSemidef_observableCov [Fintype ι] [Finite κ]
    {A : κ → Matrix ι ι ℂ} (hA : ∀ k, (A k).IsHermitian)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (Matrix.of fun k l : κ ↦ observableCov (A k) (A l) ρ).PosSemidef := by
  classical
  let _ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext k l
    simp [Matrix.conjTranspose_apply, observableCov_comm]
  · let M : Matrix ι ι ℂ := ∑ k : κ, ((v k : ℝ) : ℂ) • (A k - (A k * ρ).trace • (1 : Matrix ι ι ℂ))
    have hM_herm : M.IsHermitian := by
      have hterm : ∀ k : κ, (((v k : ℝ) : ℂ) • (A k - (A k * ρ).trace • 1)).IsHermitian := by
        intro k
        have htr_star : star (A k * ρ).trace = (A k * ρ).trace := by
          apply Complex.ext
          · simp
          · simp [trace_mul_im_eq_zero_of_isHermitian (hA k) hρ.isHermitian]
        have hsub : (A k - (A k * ρ).trace • (1 : Matrix ι ι ℂ)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_one, (hA k).eq, htr_star]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsub.eq]
        simp
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (hterm k).eq
    have hnonneg : 0 ≤ (M * M * ρ).trace.re := by
      have hMM : (M * M).PosSemidef := by
        have : M * M = Mᴴ * M := by rw [hM_herm.eq]
        rw [this]
        exact Matrix.posSemidef_conjTranspose_mul_self M
      have htr : 0 ≤ CStarMatrix.trace (CStarMatrix.ofMatrix (M * M) * CStarMatrix.ofMatrix ρ) :=
        CStarMatrix.trace_mul_nonneg
          (CStarMatrix.nonneg_iff_posSemidef.2 hMM)
          (CStarMatrix.nonneg_iff_posSemidef.2 hρ.posSemidef)
      have htr_eq : CStarMatrix.trace (CStarMatrix.ofMatrix (M * M) * CStarMatrix.ofMatrix ρ) =
          (M * M * ρ).trace := rfl
      rw [htr_eq] at htr
      exact (Complex.nonneg_iff.1 htr).1
    have hquad : star v ⬝ᵥ (Matrix.of fun k l : κ ↦ observableCov (A k) (A l) ρ).mulVec v =
        (M * M * ρ).trace.re := by
      have hM_eq : (M * M * ρ).trace =
          ∑ k : κ, ∑ l : κ, ((v k * v l : ℝ) : ℂ) *
            ((A k * A l * ρ).trace - (A k * ρ).trace * (A l * ρ).trace) := by
        have hprod : M * M * ρ =
            ∑ k : κ, ∑ l : κ, (((v k : ℝ) : ℂ) • (A k - (A k * ρ).trace • 1)) *
              (((v l : ℝ) : ℂ) • (A l - (A l * ρ).trace • 1)) * ρ := by
          simp only [M, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hprod, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.trace_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h1 : (((v k : ℝ) : ℂ) • (A k - (A k * ρ).trace • 1) *
            (((v l : ℝ) : ℂ) • (A l - (A l * ρ).trace • 1)) * ρ) =
            ((v k * v l : ℝ) : ℂ) •
              ((A k - (A k * ρ).trace • 1) * (A l - (A l * ρ).trace • 1) * ρ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
            Complex.ofReal_mul]
        rw [h1, Matrix.trace_smul, smul_eq_mul]
        congr 1
        have hexp : (A k - (A k * ρ).trace • (1 : Matrix ι ι ℂ)) *
            (A l - (A l * ρ).trace • (1 : Matrix ι ι ℂ)) * ρ =
            A k * A l * ρ - (A k * ρ).trace • (A l * ρ) -
              (A l * ρ).trace • (A k * ρ) +
              ((A k * ρ).trace * (A l * ρ).trace) • ρ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, hρ.trace]
        simp only [smul_eq_mul, mul_one]
        ring
      rw [hM_eq, Complex.re_sum]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        observableCov_eq_re_sub_of_isHermitian (hA k) (hA l) hρ.isHermitian]
      ring
    rw [hquad]
    exact hnonneg

end ObservableCovariance

/-! ### Ensemble fidelity and ensemble distance -/

section EnsembleDistance

variable {χ ι : Type*}

/-- The weighted average inner product `∑ x, Q_X(x) ⟨φ_x | ψ_x⟩` between two ensembles. -/
@[expose]
def ensembleOverlap [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) : ℂ :=
  ∑ x : χ, (p x : ℂ) * (star (φ x) ⬝ᵥ ψ x)

/-- Ensemble fidelity `f_E = |∑ x, Q_X(x) ⟨φ_x | ψ_x⟩|²` (Equation `eqn:ensemble_fid`). -/
def ensembleFidelity [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) : ℝ :=
  ‖ensembleOverlap p φ ψ‖ ^ 2

/-- Definitional unfolding of `ensembleFidelity`. -/
lemma ensembleFidelity_def [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) :
    ensembleFidelity p φ ψ = ‖ensembleOverlap p φ ψ‖ ^ 2 := by rfl

/-- Squared ensemble distance `d_E² = 2 - 2 √(f_E)` (Equation `eqn:ensemble_dist`). -/
@[expose]
def ensembleDistSq [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) : ℝ :=
  2 - 2 * Real.sqrt (ensembleFidelity p φ ψ)

/-- Ensemble distance `d_E = (2 - 2 √(f_E))^(1/2)` (Equation `eqn:ensemble_dist`). -/
@[expose]
def ensembleDist [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) : ℝ :=
  Real.sqrt (ensembleDistSq p φ ψ)

/-- `√(ensembleFidelity p φ ψ) = ‖ensembleOverlap p φ ψ‖`. -/
@[simp]
lemma sqrt_ensembleFidelity [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) :
    Real.sqrt (ensembleFidelity p φ ψ) = ‖ensembleOverlap p φ ψ‖ :=
  Real.sqrt_sq (norm_nonneg _)

/-- `ensembleDistSq p φ ψ = 2 - 2 ‖ensembleOverlap p φ ψ‖`. -/
lemma ensembleDistSq_eq [Fintype χ] [Fintype ι]
    (p : χ → ℝ) (φ ψ : χ → (ι → ℂ)) :
    ensembleDistSq p φ ψ = 2 - 2 * ‖ensembleOverlap p φ ψ‖ := by
  simp [ensembleDistSq]

/-- Cauchy–Schwarz bound `‖star u ⬝ᵥ v‖ ≤ 1` for unit vectors `u, v : ι → ℂ`. -/
lemma norm_dotProduct_star_le_one [Fintype ι] {u v : ι → ℂ}
    (hu : ∑ i : ι, ‖u i‖ ^ 2 = 1) (hv : ∑ i : ι, ‖v i‖ ^ 2 = 1) :
    ‖star u ⬝ᵥ v‖ ≤ 1 := by
  have hcs : (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  rw [hu, hv, mul_one] at hcs
  have hsum_le : ∑ i : ι, ‖u i‖ * ‖v i‖ ≤ 1 := by
    nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : ι ↦ ‖u i‖ * ‖v i‖)
      (fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    ‖star u ⬝ᵥ v‖ = ‖∑ i : ι, star (u i) * v i‖ := rfl
    _ ≤ ∑ i : ι, ‖star (u i) * v i‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖u i‖ * ‖v i‖ := by simp
    _ ≤ 1 := hsum_le

/-- Norm of the ensemble overlap is at most `1` for normalized pure states. -/
lemma norm_ensembleOverlap_le_one [Fintype χ] [Fintype ι]
    {p : χ → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {φ ψ : χ → (ι → ℂ)} (hφ : ∀ x, ∑ i, ‖φ x i‖ ^ 2 = 1)
    (hψ : ∀ x, ∑ i, ‖ψ x i‖ ^ 2 = 1) :
    ‖ensembleOverlap p φ ψ‖ ≤ 1 := by
  calc
    ‖ensembleOverlap p φ ψ‖
        ≤ ∑ x : χ, ‖(p x : ℂ) * (star (φ x) ⬝ᵥ ψ x)‖ := norm_sum_le _ _
    _ = ∑ x : χ, p x * ‖star (φ x) ⬝ᵥ ψ x‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp x)]
    _ ≤ ∑ x : χ, p x * 1 := by
          refine Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (norm_dotProduct_star_le_one (hφ x) (hψ x)) (hp x)
    _ = 1 := by simp [hsum]

/-- Nonnegativity of `ensembleDistSq` for normalized pure ensembles. -/
lemma ensembleDistSq_nonneg [Fintype χ] [Fintype ι]
    {p : χ → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {φ ψ : χ → (ι → ℂ)} (hφ : ∀ x, ∑ i, ‖φ x i‖ ^ 2 = 1)
    (hψ : ∀ x, ∑ i, ‖ψ x i‖ ^ 2 = 1) :
    0 ≤ ensembleDistSq p φ ψ := by
  rw [ensembleDistSq_eq]
  linarith [norm_ensembleOverlap_le_one hp hsum hφ hψ]

/-- `ensembleOverlap` of unitarily evolved ensembles equals `Tr(Uᴴ V ρ)`. -/
lemma ensembleOverlap_unitary [Fintype χ] [Fintype ι]
    (E : PureEnsemble χ ι) (U V : Matrix ι ι ℂ) :
    ensembleOverlap E.prob (fun x ↦ U.mulVec (E.state x)) (fun x ↦ V.mulVec (E.state x)) =
      (Uᴴ * V * E.density).trace := by
  rw [E.density_def, Matrix.mul_sum, Matrix.trace_sum]
  unfold ensembleOverlap
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_pureDensity]
  dsimp only
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

end EnsembleDistance

/-! ### Matrix exponential for involutions, Pauli rotations, and PQC architecture -/

section PauliAndPQC

/-- For any square complex matrix `A` satisfying `A * A = 1`, the matrix exponential satisfies
`exp(c • A) = Complex.cosh c • 1 + Complex.sinh c • A`. -/
lemma exp_smul_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A * A = 1) (c : ℂ) :
    NormedSpace.exp (c • A) = Complex.cosh c • (1 : Matrix ι ι ℂ) + Complex.sinh c • A := by
  let P : Matrix ι ι ℂ := (2⁻¹ : ℂ) • (1 + A)
  let Q : Matrix ι ι ℂ := (2⁻¹ : ℂ) • (1 - A)
  have hPQ_add : P + Q = 1 := by
    simp only [P, Q, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPQ_sub : P - Q = A := by
    simp only [P, Q, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hP2 : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, hA]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQ2 : Q * Q = Q := by
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, hA]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPQ : P * Q = 0 := by
    simp only [P, Q, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, one_mul, mul_one, hA]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hQP : Q * P = 0 := by
    simp only [P, Q, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, one_mul, mul_one, hA]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hpow : ∀ n : ℕ, (c • A) ^ n = (c ^ n) • P + ((-c) ^ n) • Q := by
    intro n
    induction n with
    | zero =>
      simp [hPQ_add]
    | succ k ih =>
      rw [pow_succ, ih, ← hPQ_sub, smul_sub]
      simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP2, hQ2, hPQ, hQP,
        smul_zero, smul_smul, pow_succ]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
  have hPsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * c ^ n) • P)
      (Complex.exp c • P) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp c).smul_const P
    rw [Complex.exp_eq_exp_ℂ]
    refine h.congr_fun fun n ↦ ?_
    simp [div_eq_inv_mul, mul_comm]
  have hQsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * (-c) ^ n) • Q)
      (Complex.exp (-c) • Q) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (-c)).smul_const Q
    rw [Complex.exp_eq_exp_ℂ]
    refine h.congr_fun fun n ↦ ?_
    simp [div_eq_inv_mul]
  have hcomb : HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • (c • A) ^ n)
      (Complex.exp c • P + Complex.exp (-c) • Q) := by
    refine (hPsum.add hQsum).congr_fun fun n ↦ ?_
    rw [hpow n, smul_add]
    congr 1 <;> rw [← smul_assoc, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  have heq : NormedSpace.exp (c • A) = Complex.exp c • P + Complex.exp (-c) • Q := by
    rw [NormedSpace.exp_eq_tsum_rat]
    exact hcomb.tsum_eq
  rw [heq]
  simp only [P, Q, Complex.cosh, Complex.sinh]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Euler formula for involutory matrices: if `A * A = 1`, then
`exp((i * β) • A) = cos(β) • 1 + (i * sin(β)) • A` for every `β : ℝ`. -/
theorem exp_I_smul_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A * A = 1) (β : ℝ) :
    NormedSpace.exp ((Complex.I * (β : ℂ)) • A) =
      (Real.cos β : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin β : ℂ)) • A := by
  rw [exp_smul_of_sq_eq_one hA (Complex.I * (β : ℂ))]
  have h1 : Complex.cosh (Complex.I * (β : ℂ)) = (Real.cos β : ℂ) := by
    rw [mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]
  have h2 : Complex.sinh (Complex.I * (β : ℂ)) = Complex.I * (Real.sin β : ℂ) := by
    rw [mul_comm, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
  rw [h1, h2]

/-- Single-qubit Pauli rotation axes `X`, `Y`, `Z`. -/
inductive PauliAxis : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- Standard `2 × 2` Pauli matrix `σ_X`, `σ_Y`, or `σ_Z`, built via `TauCeti.pauli`. -/
@[expose]
def pauliMat : PauliAxis → Matrix (Fin 2) (Fin 2) ℂ
  | .X => TauCeti.pauli ![1, 0, 0]
  | .Y => TauCeti.pauli ![0, 1, 0]
  | .Z => TauCeti.pauli ![0, 0, 1]

/-- Every Pauli matrix is Hermitian. -/
lemma pauliMat_isHermitian (a : PauliAxis) : (pauliMat a).IsHermitian := by
  cases a <;> exact TauCeti.isHermitian_pauli _

/-- Every Pauli matrix is involutory: `σ * σ = 1`. -/
@[simp]
lemma pauliMat_mul_self (a : PauliAxis) : pauliMat a * pauliMat a = 1 := by
  cases a <;> simp [pauliMat, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]

/-- Every Pauli matrix is traceless. -/
@[simp]
lemma pauliMat_trace (a : PauliAxis) : (pauliMat a).trace = 0 := by
  cases a <;> exact TauCeti.trace_pauli _

/-- Single-qubit Pauli rotation gate `R_σ(α) = exp(-i α σ / 2) = cos(α/2) I - i sin(α/2) σ`. -/
@[expose]
def singleQubitRot (σ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (α / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * (Real.sin (α / 2) : ℂ)) • σ

/-- `singleQubitRot σ α` equals the matrix exponential `exp((-i α / 2) • σ)` whenever `σ² = 1`. -/
theorem singleQubitRot_eq_exp {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ * σ = 1) (α : ℝ) :
    singleQubitRot σ α = NormedSpace.exp ((-(Complex.I * ((α / 2 : ℝ) : ℂ))) • σ) := by
  have h := exp_I_smul_of_sq_eq_one hσ (-(α / 2))
  simp only [Complex.ofReal_neg, mul_neg, Real.cos_neg, Real.sin_neg] at h
  rw [h, singleQubitRot]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Every single-qubit Pauli rotation is unitary when `σ` is Hermitian with `σ² = 1`. -/
lemma singleQubitRot_mem_unitaryGroup {σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : σ.IsHermitian) (hσ : σ * σ = 1) (α : ℝ) :
    singleQubitRot σ α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hadj : (singleQubitRot σ α)ᴴ =
      (Real.cos (α / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin (α / 2) : ℂ)) • σ := by
    rw [singleQubitRot, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
    have h1 : star (Real.cos (α / 2) : ℂ) = (Real.cos (α / 2) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have h2 : star (Complex.I * (Real.sin (α / 2) : ℂ)) =
        -(Complex.I * (Real.sin (α / 2) : ℂ)) := by
      rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [h1, h2, neg_smul, sub_neg_eq_add]
  rw [hadj, singleQubitRot]
  simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hσ, smul_smul]
  have htrig : ((Real.cos (α / 2) : ℂ) * (Real.cos (α / 2) : ℂ) -
      Complex.I * (Real.sin (α / 2) : ℂ) * (Complex.I * (Real.sin (α / 2) : ℂ))) = 1 := by
    have hcs : (Real.cos (α / 2)) ^ 2 + (Real.sin (α / 2)) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    calc
      (Real.cos (α / 2) : ℂ) * (Real.cos (α / 2) : ℂ) -
          Complex.I * (Real.sin (α / 2) : ℂ) * (Complex.I * (Real.sin (α / 2) : ℂ))
          = ((Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
              linear_combination -(Real.sin (α / 2) : ℂ) ^ 2 * Complex.I_sq
      _ = 1 := by rw [hcs, Complex.ofReal_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * htrig

/-- Entrywise derivative of `singleQubitRot σ` equals `-(i/2) (singleQubitRot σ α * σ)` when
`σ² = 1`. -/
lemma hasDerivAt_singleQubitRot_apply {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ * σ = 1)
    (α : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ singleQubitRot σ t i j)
      ((-(Complex.I / 2 : ℂ) • (singleQubitRot σ α * σ)) i j) α := by
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) α :=
    (hasDerivAt_id α).div_const 2
  have hcosR : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (α / 2) * (1 / 2)) α := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (α / 2)).comp α hhalf
  have hsinR : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (α / 2) * (1 / 2)) α := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (α / 2)).comp α hhalf
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ))
      ((-Real.sin (α / 2) * (1 / 2) : ℝ) : ℂ) α := hcosR.ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin (t / 2) : ℂ))
      ((Real.cos (α / 2) * (1 / 2) : ℝ) : ℂ) α := hsinR.ofReal_comp
  have hcomb : HasDerivAt
      (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j -
        Complex.I * (Real.sin (t / 2) : ℂ) * σ i j)
      (((-Real.sin (α / 2) * (1 / 2) : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j -
        Complex.I * ((Real.cos (α / 2) * (1 / 2) : ℝ) : ℂ) * σ i j) α :=
    (hcos.mul_const _).sub ((hsin.const_mul Complex.I).mul_const _)
  have hfun : (fun t : ℝ ↦ singleQubitRot σ t i j) =
      fun t : ℝ ↦ (Real.cos (t / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j -
        Complex.I * (Real.sin (t / 2) : ℂ) * σ i j := by
    funext t
    simp [singleQubitRot, mul_assoc]
  rw [hfun]
  refine hcomb.congr_deriv ?_
  have hmul : singleQubitRot σ α * σ =
      (Real.cos (α / 2) : ℂ) • σ - (Complex.I * (Real.sin (α / 2) : ℂ)) • 1 := by
    simp [singleQubitRot, sub_mul, hσ]
  rw [hmul]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination -((Real.sin (α / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j / 2) *
    Complex.I_sq

/-- Computational basis index type for `d` qubits: `Fin d → Fin 2`. -/
abbrev QubitIdx (d : ℕ) : Type := Fin d → Fin 2

/-- Tensor product `⨂_{p : Fin d} M p` of `d` single-qubit `2 × 2` matrices. -/
@[expose]
def tensorQubitOps {d : ℕ} (M : Fin d → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  Matrix.of fun x y ↦ ∏ p : Fin d, M p (x p) (y p)

@[simp]
lemma tensorQubitOps_apply {d : ℕ} (M : Fin d → Matrix (Fin 2) (Fin 2) ℂ) (x y : QubitIdx d) :
    tensorQubitOps M x y = ∏ p : Fin d, M p (x p) (y p) := by rfl

/-- Tensor product of identity operators is the `d`-qubit identity matrix. -/
@[simp]
lemma tensorQubitOps_one {d : ℕ} :
    tensorQubitOps (fun _ : Fin d ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [tensorQubitOps]
  · have ⟨p, hp⟩ : ∃ p : Fin d, x p ≠ y p := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    simp only [tensorQubitOps_apply, Matrix.one_apply, h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])

/-- Multiplicativity of tensor products of single-qubit operators. -/
lemma tensorQubitOps_mul {d : ℕ} (M N : Fin d → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorQubitOps M * tensorQubitOps N = tensorQubitOps (fun p ↦ M p * N p) := by
  ext x y
  simp only [Matrix.mul_apply, tensorQubitOps_apply]
  have hprod : (∏ p : Fin d, ∑ b : Fin 2, M p (x p) b * N p b (y p)) =
      ∑ z : QubitIdx d, ∏ p : Fin d, M p (x p) (z p) * N p (z p) (y p) :=
    Fintype.prod_sum fun p b ↦ M p (x p) b * N p b (y p)
  rw [hprod]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Conjugate transpose commutes with `tensorQubitOps`. -/
lemma tensorQubitOps_conjTranspose {d : ℕ} (M : Fin d → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorQubitOps M)ᴴ = tensorQubitOps (fun p ↦ (M p)ᴴ) := by
  ext x y
  simp [Matrix.conjTranspose_apply, tensorQubitOps_apply]

/-- Tensor product of single-qubit unitaries is unitary. -/
lemma tensorQubitOps_mem_unitaryGroup {d : ℕ} {M : Fin d → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ p, M p ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    tensorQubitOps M ∈ Matrix.unitaryGroup (QubitIdx d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, tensorQubitOps_conjTranspose,
    tensorQubitOps_mul]
  have h1 : (fun p : Fin d ↦ (M p)ᴴ * M p) = fun _ ↦ 1 :=
    funext fun p ↦ by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').1 (hM p)
  rw [h1, tensorQubitOps_one]

/-- Lifting a single-qubit operator `M` to qubit `p` (`I^{⊗[1:p)} ⊗ M ⊗ I^{⊗(p:d]}`). -/
@[expose]
def liftQubitOp {d : ℕ} (p : Fin d) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  tensorQubitOps (Function.update (fun _ : Fin d ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) p M)

/-- Multiplicativity of `liftQubitOp` on the same qubit. -/
lemma liftQubitOp_mul {d : ℕ} (p : Fin d) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubitOp p M * liftQubitOp p N = liftQubitOp p (M * N) := by
  unfold liftQubitOp
  rw [tensorQubitOps_mul]
  congr 1
  ext q i j
  by_cases h : q = p <;> simp [h]

/-- `liftQubitOp` preserves `1`. -/
@[simp]
lemma liftQubitOp_one {d : ℕ} (p : Fin d) :
    liftQubitOp p (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  unfold liftQubitOp
  have h : Function.update (fun _ : Fin d ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) p 1 = fun _ ↦ 1 := by
    ext q i j; by_cases hq : q = p <;> simp [hq]
  rw [h, tensorQubitOps_one]

/-- `liftQubitOp` preserves Hermiticity. -/
lemma liftQubitOp_isHermitian {d : ℕ} (p : Fin d) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) : (liftQubitOp p M).IsHermitian := by
  rw [Matrix.IsHermitian, liftQubitOp, tensorQubitOps_conjTranspose]
  congr 1
  ext q i j
  by_cases h : q = p
  · subst h
    have heq := congrFun (congrFun hM.eq i) j
    simpa [Matrix.conjTranspose_apply] using heq
  · simp only [Function.update_of_ne h, Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

/-- `liftQubitOp` preserves involutions (`M² = 1`). -/
lemma liftQubitOp_sq_eq_one {d : ℕ} (p : Fin d) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M * M = 1) : liftQubitOp p M * liftQubitOp p M = 1 := by
  rw [liftQubitOp_mul, hM, liftQubitOp_one]

/-- Lifted operators on distinct qubits commute. -/
lemma liftQubitOp_comm {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubitOp p M * liftQubitOp q N = liftQubitOp q N * liftQubitOp p M := by
  unfold liftQubitOp
  rw [tensorQubitOps_mul, tensorQubitOps_mul]
  congr 1
  ext r i j
  by_cases hrp : r = p
  · subst hrp; simp [hpq]
  · by_cases hrq : r = q
    · subst hrq; simp [Ne.symm hpq]
    · simp [hrp, hrq]

/-- A `d`-qubit, `L`-layer parameterized quantum circuit (Equation `eq:utheta`): each layer `a`
applies single-qubit Pauli rotations `R_{σ_p^a}(θ_{(a,p)})` followed by a fixed entangling
unitary `V_a`. -/
structure LayeredPQC (d L : ℕ) where
  /-- Single-qubit Pauli rotation axis `σ_p^a` for layer `a` and qubit `p`. -/
  pauli : Fin L → Fin d → PauliAxis
  /-- Fixed (non-parameterized) entangling unitary `V_a` for layer `a`. -/
  fixedGate : Fin L → Matrix.unitaryGroup (QubitIdx d) ℂ

/-- Lifted Pauli observable `Σ_p^a = I^{⊗[1:p)} ⊗ σ_p^a ⊗ I^{⊗(p:d]}`. -/
@[expose]
def LayeredPQC.sigmaOp {d L : ℕ} (C : LayeredPQC d L) (a : Fin L) (p : Fin d) :
    Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  liftQubitOp p (pauliMat (C.pauli a p))

lemma LayeredPQC.sigmaOp_isHermitian {d L : ℕ} (C : LayeredPQC d L) (a : Fin L) (p : Fin d) :
    (C.sigmaOp a p).IsHermitian :=
  liftQubitOp_isHermitian p (pauliMat_isHermitian _)

@[simp]
lemma LayeredPQC.sigmaOp_mul_self {d L : ℕ} (C : LayeredPQC d L) (a : Fin L) (p : Fin d) :
    C.sigmaOp a p * C.sigmaOp a p = 1 :=
  liftQubitOp_sq_eq_one p (pauliMat_mul_self _)

/-- Parameterized rotation layer `U_a(θ_a) = ⨂_p R_{σ_p^a}(θ_{(a,p)})`. -/
@[expose]
def LayeredPQC.paramLayer {d L : ℕ} (C : LayeredPQC d L) (a : Fin L)
    (θ : Fin L × Fin d → ℝ) : Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  tensorQubitOps fun p ↦ singleQubitRot (pauliMat (C.pauli a p)) (θ (a, p))

/-- Combined layer unitary `W_a(θ_a) = V_a U_a(θ_a)`. -/
@[expose]
def LayeredPQC.layerUnitary {d L : ℕ} (C : LayeredPQC d L) (a : Fin L)
    (θ : Fin L × Fin d → ℝ) : Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  (C.fixedGate a : Matrix (QubitIdx d) (QubitIdx d) ℂ) * C.paramLayer a θ

lemma LayeredPQC.paramLayer_mem_unitaryGroup {d L : ℕ} (C : LayeredPQC d L) (a : Fin L)
    (θ : Fin L × Fin d → ℝ) :
    C.paramLayer a θ ∈ Matrix.unitaryGroup (QubitIdx d) ℂ :=
  tensorQubitOps_mem_unitaryGroup fun _ ↦
    singleQubitRot_mem_unitaryGroup (pauliMat_isHermitian _) (pauliMat_mul_self _) _

lemma LayeredPQC.layerUnitary_mem_unitaryGroup {d L : ℕ} (C : LayeredPQC d L) (a : Fin L)
    (θ : Fin L × Fin d → ℝ) :
    C.layerUnitary a θ ∈ Matrix.unitaryGroup (QubitIdx d) ℂ :=
  Submonoid.mul_mem _ (C.fixedGate a).2 (C.paramLayer_mem_unitaryGroup a θ)

/-- Ordered product of circuit layers `W_{hi-1} ⋯ W_{lo}` (for `lo ≤ hi`, identity if `hi ≤ lo`).
With `lo = 0, hi = L` this equals `U(θ) = W_{L-1} ⋯ W_0` (`eq:utheta`). -/
@[expose]
def LayeredPQC.layerProd {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (lo : ℕ) : ℕ → Matrix (QubitIdx d) (QubitIdx d) ℂ
  | 0 => 1
  | hi + 1 =>
    if lo ≤ hi then
      (if h : hi < L then C.layerUnitary ⟨hi, h⟩ θ else 1) * C.layerProd θ lo hi
    else 1

/-- Partial layer product with `hi ≤ lo` is the identity matrix. -/
lemma LayeredPQC.layerProd_of_le {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    {lo hi : ℕ} (h : hi ≤ lo) :
    C.layerProd θ lo hi = 1 := by
  cases hi with
  | zero => rfl
  | succ k =>
    have hnot : ¬ lo ≤ k := by omega
    simp [LayeredPQC.layerProd, hnot]

/-- Single-step recursion for `layerProd` when `lo ≤ hi < L`. -/
lemma LayeredPQC.layerProd_succ {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < L) :
    C.layerProd θ lo (hi + 1) = C.layerUnitary ⟨hi, hhi⟩ θ * C.layerProd θ lo hi := by
  simp [LayeredPQC.layerProd, hlo, hhi]

/-- Splitting identity `W_{[hi:mid)} * W_{[mid:lo)} = W_{[hi:lo)}` for `lo ≤ mid ≤ hi`. -/
theorem LayeredPQC.layerProd_mul_layerProd {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    C.layerProd θ mid hi * C.layerProd θ lo mid = C.layerProd θ lo hi := by
  induction hi with
  | zero =>
    have hlo : lo = 0 := by omega
    have hmid : mid = 0 := by omega
    subst hlo; subst hmid; simp [LayeredPQC.layerProd]
  | succ k ih =>
    by_cases hk : mid ≤ k
    · have hlo : lo ≤ k := le_trans h1 hk
      simp only [LayeredPQC.layerProd, hk, hlo, ↓reduceIte]
      rw [Matrix.mul_assoc, ih hk]
    · have heq : mid = k + 1 := by omega
      subst heq
      rw [C.layerProd_of_le θ (le_refl _), one_mul]

/-- Every partial layer product `layerProd C θ lo hi` is unitary. -/
lemma LayeredPQC.layerProd_mem_unitaryGroup {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) (lo hi : ℕ) :
    C.layerProd θ lo hi ∈ Matrix.unitaryGroup (QubitIdx d) ℂ := by
  induction hi with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    simp only [LayeredPQC.layerProd]
    split_ifs with h1 h2
    · exact Submonoid.mul_mem _ (C.layerUnitary_mem_unitaryGroup ⟨k, h2⟩ θ) ih
    · exact Submonoid.mul_mem _ (Submonoid.one_mem _) ih
    · exact Submonoid.one_mem _

/-- The full PQC unitary operator `U(θ) = W_{L-1}(θ_{L-1}) ⋯ W_0(θ_0)` (Equation `eq:utheta`). -/
@[expose]
def LayeredPQC.unitary {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) :
    Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  C.layerProd θ 0 L

/-- `C.unitary θ` is unitary for every parameter vector `θ`. -/
lemma LayeredPQC.unitary_mem_unitaryGroup {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) :
    C.unitary θ ∈ Matrix.unitaryGroup (QubitIdx d) ℂ :=
  C.layerProd_mem_unitaryGroup θ 0 L

/-- `C.unitary θ` packaged as an element of `Matrix.unitaryGroup`. -/
@[expose]
def LayeredPQC.unitaryElem {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) :
    Matrix.unitaryGroup (QubitIdx d) ℂ :=
  ⟨C.unitary θ, C.unitary_mem_unitaryGroup θ⟩

/-- Splitting `U(θ)` around layer `a`: `W_{[L:a+1]} * W_a * W_{(a:1]} = U(θ)`. -/
lemma LayeredPQC.unitary_split {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (a : Fin L) :
    C.layerProd θ (a.1 + 1) L * C.layerUnitary a θ * C.layerProd θ 0 a.1 = C.unitary θ := by
  have h1 : C.layerUnitary a θ * C.layerProd θ 0 a.1 = C.layerProd θ 0 (a.1 + 1) :=
    (C.layerProd_succ θ (Nat.zero_le a.1) a.2).symm
  rw [Matrix.mul_assoc, h1]
  exact C.layerProd_mul_layerProd θ (Nat.zero_le _) a.2

/-- Entrywise coordinate partial derivative `∂_k U(θ)` of a parameterized complex matrix. -/
@[expose]
def partialDerivMat {κ ι : Type*} [DecidableEq κ]
    (U : (κ → ℝ) → Matrix ι ι ℂ) (θ : κ → ℝ) (k : κ) : Matrix ι ι ℂ :=
  Matrix.of fun r s ↦ deriv (fun t : ℝ ↦ U (Function.update θ k t) r s) (θ k)

/-- Partial layer product `layerProd C θ lo hi` is independent of parameter `(a, p)` when
`a.1 < lo` or `hi ≤ a.1`. -/
lemma LayeredPQC.layerProd_update_eq {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) (a : Fin L) (p : Fin d) (t : ℝ)
    {lo hi : ℕ} (hout : a.1 < lo ∨ hi ≤ a.1) :
    C.layerProd (Function.update θ (a, p) t) lo hi = C.layerProd θ lo hi := by
  induction hi with
  | zero => rfl
  | succ k ih =>
    simp only [LayeredPQC.layerProd]
    split_ifs with h1 h2
    · have hne : (⟨k, h2⟩ : Fin L) ≠ a := by
        intro heq
        have hka : k = a.1 := congrArg Fin.val heq
        omega
      have hlayer : C.layerUnitary ⟨k, h2⟩ (Function.update θ (a, p) t) =
          C.layerUnitary ⟨k, h2⟩ θ := by
        simp only [LayeredPQC.layerUnitary, LayeredPQC.paramLayer]
        congr 1
        ext x y
        simp only [tensorQubitOps_apply]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hneq : ((⟨k, h2⟩ : Fin L), q) ≠ (a, p) := by
          intro hpair
          exact hne (congrArg Prod.fst hpair)
        rw [Function.update_of_ne hneq]
      have hout' : a.1 < lo ∨ k ≤ a.1 := by omega
      rw [hlayer, ih hout']
    · have hout' : a.1 < lo ∨ k ≤ a.1 := by omega
      rw [ih hout']
    · rfl

/-- Entrywise derivative of `paramLayer C a` with respect to qubit parameter `(a, p)`. -/
lemma LayeredPQC.hasDerivAt_paramLayer_apply {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) (a : Fin L) (p : Fin d) (x y : QubitIdx d) :
    HasDerivAt (fun t : ℝ ↦ C.paramLayer a (Function.update θ (a, p) t) x y)
      ((-(Complex.I / 2 : ℂ) • (C.paramLayer a θ * C.sigmaOp a p)) x y) (θ (a, p)) := by
  let rest : ℂ := ∏ q ∈ Finset.univ.erase p,
    singleQubitRot (pauliMat (C.pauli a q)) (θ (a, q)) (x q) (y q)
  have hfun : (fun t : ℝ ↦ C.paramLayer a (Function.update θ (a, p) t) x y) =
      fun t : ℝ ↦ singleQubitRot (pauliMat (C.pauli a p)) t (x p) (y p) * rest := by
    funext t
    simp only [LayeredPQC.paramLayer, tensorQubitOps_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqp : q ≠ p := (Finset.mem_erase.1 hq).1
      have hpair : (a, q) ≠ (a, p) := fun h ↦ hqp (congrArg Prod.snd h)
      rw [Function.update_of_ne hpair]
  rw [hfun]
  have hd := (hasDerivAt_singleQubitRot_apply (pauliMat_mul_self (C.pauli a p))
    (θ (a, p)) (x p) (y p)).mul_const rest
  refine hd.congr_deriv ?_
  have hmul : C.paramLayer a θ * C.sigmaOp a p =
      tensorQubitOps (Function.update
        (fun q ↦ singleQubitRot (pauliMat (C.pauli a q)) (θ (a, q)))
        p (singleQubitRot (pauliMat (C.pauli a p)) (θ (a, p)) * pauliMat (C.pauli a p))) := by
    simp only [LayeredPQC.paramLayer, LayeredPQC.sigmaOp, liftQubitOp, tensorQubitOps_mul]
    congr 1
    ext q i j
    by_cases hqp : q = p <;> simp [hqp]
  rw [hmul]
  simp only [Matrix.smul_apply, smul_eq_mul, tensorQubitOps_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
  have hrest : ∏ q ∈ Finset.univ.erase p,
      Function.update (fun q ↦ singleQubitRot (pauliMat (C.pauli a q)) (θ (a, q))) p
        (singleQubitRot (pauliMat (C.pauli a p)) (θ (a, p)) * pauliMat (C.pauli a p)) q
        (x q) (y q) = rest := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.1 hq).1]
  rw [hrest]
  ring

/-- Entrywise derivative of the full PQC unitary `U(θ)` with respect to parameter `(a, p)`
(Supplementary Note 6, Equation `eqn:QNNgrad`). -/
theorem LayeredPQC.hasDerivAt_unitary_apply {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) (a : Fin L) (p : Fin d) (x y : QubitIdx d) :
    HasDerivAt (fun t : ℝ ↦ C.unitary (Function.update θ (a, p) t) x y)
      ((-(Complex.I / 2 : ℂ) •
        (C.layerProd θ a.1 L * C.sigmaOp a p * C.layerProd θ 0 a.1)) x y) (θ (a, p)) := by
  let A : Matrix (QubitIdx d) (QubitIdx d) ℂ :=
    C.layerProd θ (a.1 + 1) L * (C.fixedGate a : Matrix (QubitIdx d) (QubitIdx d) ℂ)
  let B : Matrix (QubitIdx d) (QubitIdx d) ℂ := C.layerProd θ 0 a.1
  have hsplit : ∀ t : ℝ, C.unitary (Function.update θ (a, p) t) =
      A * C.paramLayer a (Function.update θ (a, p) t) * B := by
    intro t
    rw [← C.unitary_split (Function.update θ (a, p) t) a, LayeredPQC.layerUnitary]
    rw [C.layerProd_update_eq θ a p t (Or.inl (Nat.lt_add_one a.1)),
      C.layerProd_update_eq θ a p t (Or.inr (le_refl a.1))]
    simp only [A, B, Matrix.mul_assoc]
  have hfun : (fun t : ℝ ↦ C.unitary (Function.update θ (a, p) t) x y) =
      fun t : ℝ ↦ ∑ r : QubitIdx d, ∑ s : QubitIdx d,
        A x r * (C.paramLayer a (Function.update θ (a, p) t) r s * B s y) := by
    funext t
    rw [hsplit t]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hfun]
  have hd : HasDerivAt
      (fun t : ℝ ↦ ∑ r : QubitIdx d, ∑ s : QubitIdx d,
        A x r * (C.paramLayer a (Function.update θ (a, p) t) r s * B s y))
      (∑ r : QubitIdx d, ∑ s : QubitIdx d,
        A x r * ((-(Complex.I / 2 : ℂ) • (C.paramLayer a θ * C.sigmaOp a p)) r s * B s y))
      (θ (a, p)) := by
    refine HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun s _ ↦ ?_
    exact ((C.hasDerivAt_paramLayer_apply θ a p r s).mul_const (B s y)).const_mul (A x r)
  refine hd.congr_deriv ?_
  have hmat : -(Complex.I / 2 : ℂ) • (C.layerProd θ a.1 L * C.sigmaOp a p * C.layerProd θ 0 a.1) =
      A * (-(Complex.I / 2 : ℂ) • (C.paramLayer a θ * C.sigmaOp a p)) * B := by
    have hL : C.layerProd θ a.1 L = C.layerProd θ (a.1 + 1) L * C.layerUnitary a θ := by
      have hstep : C.layerProd θ a.1 (a.1 + 1) = C.layerUnitary a θ := by
        rw [C.layerProd_succ θ (le_refl a.1) a.2, C.layerProd_of_le θ (le_refl a.1), mul_one]
      rw [← hstep]
      exact (C.layerProd_mul_layerProd θ (Nat.le_succ a.1) a.2).symm
    rw [hL, LayeredPQC.layerUnitary]
    simp only [A, B, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hmat]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Matrix form of the PQC coordinate derivative (Supplementary Note 6, Equation `eqn:QNNgrad`). -/
theorem LayeredPQC.pqc_partialDeriv {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) (a : Fin L) (p : Fin d) :
    partialDerivMat C.unitary θ (a, p) =
      (-(Complex.I / 2 : ℂ)) • (C.layerProd θ a.1 L * C.sigmaOp a p * C.layerProd θ 0 a.1) := by
  ext x y
  exact (C.hasDerivAt_unitary_apply θ a p x y).deriv

/-- Explicit Hermitian generator `Υ_{a_p}(θ) = W_{(a:1]}ᴴ (Σ_p^a / 2) W_{(a:1]}` of the PQC
(Lemma 1, `lem:QNN_EQFI`). -/
@[expose]
def LayeredPQC.generator {d L : ℕ} (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (k : Fin L × Fin d) : Matrix (QubitIdx d) (QubitIdx d) ℂ :=
  (C.layerProd θ 0 k.1.1)ᴴ * ((1 / 2 : ℂ) • C.sigmaOp k.1 k.2) * C.layerProd θ 0 k.1.1

/-- `C.generator θ k` is Hermitian for every coordinate `k = (a, p)`. -/
lemma LayeredPQC.generator_isHermitian {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) (k : Fin L × Fin d) :
    (C.generator θ k).IsHermitian := by
  rw [Matrix.IsHermitian, LayeredPQC.generator, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    (C.sigmaOp_isHermitian k.1 k.2).eq, Matrix.mul_assoc]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf]

/-- `C.generator θ k` squares to `(1 / 4) • 1` (Lemma 1, `lem:QNN_EQFI`). -/
theorem LayeredPQC.generator_mul_self {d L : ℕ} (C : LayeredPQC d L)
    (θ : Fin L × Fin d → ℝ) (k : Fin L × Fin d) :
    C.generator θ k * C.generator θ k = (1 / 4 : ℂ) • (1 : Matrix (QubitIdx d) (QubitIdx d) ℂ) := by
  let W := C.layerProd θ 0 k.1.1
  have hW : W ∈ Matrix.unitaryGroup (QubitIdx d) ℂ := C.layerProd_mem_unitaryGroup θ 0 k.1.1
  have hWW : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).1 hW
  have hW'W : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').1 hW
  calc
    C.generator θ k * C.generator θ k
        = Wᴴ * ((1 / 2 : ℂ) • C.sigmaOp k.1 k.2) * (W * Wᴴ) *
            ((1 / 2 : ℂ) • C.sigmaOp k.1 k.2) * W := by
          simp only [LayeredPQC.generator, W, Matrix.mul_assoc]
    _ = Wᴴ * (((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (C.sigmaOp k.1 k.2 * C.sigmaOp k.1 k.2)) * W := by
          rw [hWW, mul_one, Matrix.mul_assoc]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = (1 / 4 : ℂ) • (Wᴴ * W) := by
          rw [C.sigmaOp_mul_self, Matrix.mul_smul, Matrix.smul_mul, mul_one]
          norm_num
    _ = (1 / 4 : ℂ) • 1 := by rw [hW'W]

end PauliAndPQC

/-! ### Quantum supervised learning model and loss functions -/

section QuantumLearning

variable {χ ι γ : Type*}

/-- Born-rule conditional label probability `P_{Y|X}(ŷ | |φ⟩, θ) = Tr(Λ_{ŷ} U |φ⟩⟨φ| Uᴴ)`. -/
@[expose]
def bornProb [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Λ : QuantumInformation.QuantumObservable ι γ) (U : Matrix ι ι ℂ) (φ : ι → ℂ) (yhat : γ) :
    ℝ :=
  (CStarMatrix.trace (Λ yhat * CStarMatrix.ofMatrix (U * pureDensity φ * Uᴴ))).re

/-- Per-sample expected loss `L(θ, |φ⟩, y) = ∑_{ŷ} ℓ(y, ŷ) P_{Y|X}(ŷ | |φ⟩, θ)`
(Equation `eqn:persampleloss`). -/
@[expose]
def perSampleLoss [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Λ : QuantumInformation.QuantumObservable ι γ) (ℓ : γ → γ → ℝ)
    (U : Matrix ι ι ℂ) (φ : ι → ℂ) (y : γ) : ℝ :=
  ∑ yhat : γ, ℓ y yhat * bornProb Λ U φ yhat

/-- Expected loss `L(θ) = E_{Q_{XY}}[L(θ, |φ_X⟩, Y)]`. -/
@[expose]
def expectedLoss [Fintype χ] [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Q : χ × γ → ℝ) (φ : χ → (ι → ℂ))
    (Λ : QuantumInformation.QuantumObservable ι γ) (ℓ : γ → γ → ℝ)
    (U : Matrix ι ι ℂ) : ℝ :=
  ∑ xy : χ × γ, Q xy * perSampleLoss Λ ℓ U (φ xy.1) xy.2

/-- Average per-sample expected loss on `n` training samples (Equation
`eqn:avgpersamplexpectedloss`). -/
@[expose]
def avgPerSampleLoss {n : ℕ} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (samples : Fin n → (ι → ℂ) × γ)
    (Λ : QuantumInformation.QuantumObservable ι γ) (ℓ : γ → γ → ℝ)
    (U : Matrix ι ι ℂ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, perSampleLoss Λ ℓ U (samples i).1 (samples i).2

/-- Born probabilities are nonnegative for any pure state `φ`. -/
lemma bornProb_nonneg [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Λ : QuantumInformation.QuantumObservable ι γ) (U : Matrix ι ι ℂ) (φ : ι → ℂ) (yhat : γ) :
    0 ≤ bornProb Λ U φ yhat := by
  unfold bornProb
  have hρ : (0 : CStarMatrix ι ι ℂ) ≤ CStarMatrix.ofMatrix (U * pureDensity φ * Uᴴ) := by
    rw [mul_pureDensity_mul_conjTranspose, ofMatrix_pureDensity]
    exact CStarMatrix.pureState_nonneg _
  have htr : 0 ≤ CStarMatrix.trace (Λ yhat * CStarMatrix.ofMatrix (U * pureDensity φ * Uᴴ)) :=
    CStarMatrix.trace_mul_nonneg (Λ.nonneg yhat) hρ
  exact (Complex.nonneg_iff.1 htr).1

/-- Born probabilities sum to `1` for any unitary `U` and normalized state `φ`. -/
lemma sum_bornProb_eq_one [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Λ : QuantumInformation.QuantumObservable ι γ)
    (U : Matrix.unitaryGroup ι ℂ) {φ : ι → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∑ yhat : γ, bornProb Λ (U : Matrix ι ι ℂ) φ yhat = 1 := by
  unfold bornProb
  rw [← Complex.re_sum]
  have hsum : ∑ yhat : γ,
      CStarMatrix.trace (Λ yhat * CStarMatrix.ofMatrix ((U : Matrix ι ι ℂ) * pureDensity φ *
        (U : Matrix ι ι ℂ)ᴴ)) = 1 := by
    rw [← CStarMatrix.trace_sum]
    have hmul : ∑ yhat : γ,
        Λ yhat * CStarMatrix.ofMatrix ((U : Matrix ι ι ℂ) * pureDensity φ *
          (U : Matrix ι ι ℂ)ᴴ) =
        (∑ yhat : γ, Λ yhat) * CStarMatrix.ofMatrix ((U : Matrix ι ι ℂ) * pureDensity φ *
          (U : Matrix ι ι ℂ)ᴴ) := (Finset.sum_mul ..).symm
    rw [hmul, Λ.sum_eq_one, one_mul, CStarMatrix.trace_ofMatrix,
      mul_pureDensity_mul_conjTranspose, pureDensity_trace,
      sum_norm_sq_mulVec_unitary, hφ, Complex.ofReal_one]
  rw [hsum]
  simp

end QuantumLearning

/-! ### Fubini–Study and Bures metric tensor definitions (Supplementary Note 1) -/

section MetricTensors

variable {ι κ τ : Type*}

/-- Entry `(i, j)` of the Fubini–Study metric tensor given state `φ` and its partial derivatives
`dφ` (Supplementary Note 1, Definition 1, `def:fubinistudymetric`). -/
@[expose]
def fubiniStudyEntry [Fintype ι] (dφ : κ → (ι → ℂ)) (φ : ι → ℂ) (i j : κ) : ℝ :=
  ((star (dφ i) ⬝ᵥ dφ j) - (star (dφ i) ⬝ᵥ φ) * (star φ ⬝ᵥ dφ j)).re

/-- Fubini–Study metric tensor `F^φ(θ)` of a parameterized pure state `φ : (κ → ℝ) → (ι → ℂ)`
computed from coordinate partial derivatives at `θ` (`def:fubinistudymetric`). -/
@[expose]
def fubiniStudyMetric [Fintype ι] [DecidableEq κ]
    (φ : (κ → ℝ) → (ι → ℂ)) (θ : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    fubiniStudyEntry (fun k r ↦ deriv (fun t ↦ φ (Function.update θ k t) r) (θ k)) (φ θ) i j

/-- Entry `(i, j)` of the Bures metric tensor `F^ρ` in terms of parameterized spectral data
`{(λ_k, |λ_k⟩)}` and their partial derivatives (Supplementary Note 1, Definition 2,
`def:Buresmetric`), summed over strictly positive eigenvalues. -/
def buresMetricEntry [Fintype ι] [Fintype τ]
    (lam : τ → ℝ) (dlam : κ → τ → ℝ)
    (v : τ → (ι → ℂ)) (dv : κ → τ → (ι → ℂ)) (i j : κ) : ℝ :=
  let posIdx := Finset.univ.filter (fun k : τ ↦ 0 < lam k)
  (∑ k ∈ posIdx, (1 / 4 : ℝ) * (dlam i k * dlam j k) / lam k) +
    (∑ k ∈ posIdx, lam k * (star (dv i k) ⬝ᵥ dv j k).re) -
    (∑ k₁ ∈ posIdx, ∑ k₂ ∈ posIdx,
      (2 * lam k₁ * lam k₂ / (lam k₁ + lam k₂)) *
        ((star (dv i k₁) ⬝ᵥ v k₂) * (star (v k₂) ⬝ᵥ dv j k₁)).re)

end MetricTensors

end Papers.arxiv_2407_13858
