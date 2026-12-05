module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v1), https://arxiv.org/abs/2411.06309v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2411_06309.ChannelModel
public import Papers.arxiv_2411_06309.LoSOptimization
public import Papers.arxiv_2411_06309.MultiSector
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Structural Scattering Strength in Two-RIS SISO Channels and Non-Vacuity

This module formalizes Section VIII-B of Nerini–Gradoni–Clerckx (`arXiv:2411.06309v1`) under
standard Lean axioms: the squared Frobenius norm, spectral norm, and singular-value decomposition
for `N_I × N_I` complex matrices; the `L = 2` SISO cascaded structural-scattering reduction from
`channelPhysics`; the normalized average structural scattering strength `s` across equations
`\label{eq:s1}`–`\label{eq:s4}`; the rank-1 LoS minimum `1 / N_I^2` and multipath strict increase;
and an explicit `L = 2, N_R = N_T = N_I = 2` intended-domain joint non-vacuity witness with
passive lossless reactances and i.i.d. `CN(0, 1)` channel vectors.

## Main declarations

* `Papers.arxiv_2411_06309.frobeniusNormSq`, `Papers.arxiv_2411_06309.matrixSingularValue`,
  `Papers.arxiv_2411_06309.frobeniusNormSq_eq_sum_singularValues_sq`,
  `Papers.arxiv_2411_06309.l2_opNorm_sq_eq_matrixSingularValue_zero_sq`:
  Frobenius norm squared, singular values, and spectral-norm bridge.
* `Papers.arxiv_2411_06309.sisoTwoRis_structuralScattering_entry`,
  `Papers.arxiv_2411_06309.scatteringStrength`,
  `Papers.arxiv_2411_06309.scatteringStrength_eq_sum_entrywise`,
  `Papers.arxiv_2411_06309.scatteringStrength_eq_frobenius_div_opNorm`,
  `Papers.arxiv_2411_06309.scatteringStrength_eq_singularValue_sum`:
  SISO `L = 2` structural-scattering reduction and equations `\label{eq:s1}`–`\label{eq:s4}`.
* `Papers.arxiv_2411_06309.one_div_sq_le_scatteringStrength`,
  `Papers.arxiv_2411_06309.scatteringStrength_eq_min_of_los`,
  `Papers.arxiv_2411_06309.one_div_sq_lt_scatteringStrength_of_pos_second_singularValue`:
  LoS minimum characterization and strict increase under multipath rank richness.
* `Papers.arxiv_2411_06309.exists_nondegenerate_multiRIS_witness`:
  concrete joint non-vacuity witness for the multiport model and Section VIII-B analysis.

## Source correspondence

* `main.tex`: `\label{eq:H2}` (structural-scattering `(false, false)`
  term), Section VIII-B lines 1080–1119, `\label{eq:s1}`–`\label{eq:s4}`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2411_06309

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

/-! ### Frobenius Norm, Spectral Norm, and Singular-Value Identities -/

section MatrixNormsAndSingularValues

/-- Entrywise squared Frobenius norm `‖A‖_F^2 = ∑ i, ∑ j, ‖A i j‖^2` on complex matrices. -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl

lemma frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Bridge connecting `frobeniusNormSq A` to TauCeti's scoped Frobenius norm
`Matrix.frobenius_norm_sq_eq_sum_normSq`. -/
lemma frobeniusNormSq_eq_scoped_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq A, frobeniusNormSq_def]
  simp_rw [Complex.normSq_eq_norm_sq]

/-- Trace formula `frobeniusNormSq A = (Aᴴ * A).trace.re`. -/
theorem frobeniusNormSq_eq_re_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = (Aᴴ * A).trace.re := by
  rw [frobeniusNormSq_def, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The `k`-th singular value of an `n × n` complex matrix `A`, indexed by `k : Fin n`. -/
noncomputable def matrixSingularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues k

lemma matrixSingularValue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    matrixSingularValue A k = (Matrix.toEuclideanLin A).singularValues k := by
  rfl

lemma matrixSingularValue_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    0 ≤ matrixSingularValue A k :=
  LinearMap.singularValues_nonneg (Matrix.toEuclideanLin A) k

lemma matrixSingularValue_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Antitone (matrixSingularValue A) := fun _ _ h ↦
  LinearMap.singularValues_antitone (Matrix.toEuclideanLin A) (Fin.val_le_of_le h)

/-- Squared Frobenius norm equals the sum of squared singular values:
`‖A‖_F^2 = ∑ k, σ_k(A)^2`. -/
theorem frobeniusNormSq_eq_sum_singularValues_sq {N_I : ℕ} (A : Matrix (Fin N_I) (Fin N_I) ℂ) :
    frobeniusNormSq A = ∑ k : Fin N_I, matrixSingularValue A k ^ 2 := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let D : Matrix (Fin N_I) (Fin N_I) ℂ :=
    Matrix.diagonal fun k : Fin N_I ↦ ((matrixSingularValue A k : ℝ) : ℂ)
  have hU_mul : (U : Matrix (Fin N_I) (Fin N_I) ℂ)ᴴ * (U : Matrix (Fin N_I) (Fin N_I) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hV_mul : (V : Matrix (Fin N_I) (Fin N_I) ℂ) * (V : Matrix (Fin N_I) (Fin N_I) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp V.2
  have hA_trace : (Aᴴ * A).trace = (Dᴴ * D).trace := by
    let Um : Matrix (Fin N_I) (Fin N_I) ℂ := U
    let Vm : Matrix (Fin N_I) (Fin N_I) ℂ := V
    have hmul : Aᴴ * A = Vmᴴ * (Dᴴ * D) * Vm := by
      have hUV : A = Um * D * Vm := hSVD
      calc
        Aᴴ * A = (Um * D * Vm)ᴴ * (Um * D * Vm) := by rw [hUV]
        _ = Vmᴴ * (Dᴴ * ((Umᴴ * Um) * D) * Vm) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Vmᴴ * (Dᴴ * D) * Vm := by rw [hU_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hV_mul, Matrix.one_mul]
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, hA_trace]
  simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace,
    Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
    sq]

open scoped Matrix.Norms.L2Operator in
/-- Squared spectral norm equals the largest squared singular value `σ_0(A)^2` when `0 < N_I`. -/
theorem l2_opNorm_sq_eq_matrixSingularValue_zero_sq {N_I : ℕ} (hN : 0 < N_I)
    (A : Matrix (Fin N_I) (Fin N_I) ℂ) :
    ‖A‖ ^ 2 = matrixSingularValue A ⟨0, hN⟩ ^ 2 := by
  have hspec : ‖A‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ :=
    Matrix.l2_opNorm_def A
  rw [hspec, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  rfl

/-- Each squared singular value is bounded by the squared Frobenius norm. -/
lemma matrixSingularValue_sq_le_frobeniusNormSq {N_I : ℕ} (A : Matrix (Fin N_I) (Fin N_I) ℂ)
    (k : Fin N_I) :
    matrixSingularValue A k ^ 2 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_sum_singularValues_sq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (matrixSingularValue A i)) (Finset.mem_univ k)

/-- On a rank-`≤ 1` matrix (in particular, a rank-1 LoS link matrix), all singular values at
index `k.1 ≥ 1` vanish. -/
lemma matrixSingularValue_eq_zero_of_rank_le_one {N_I : ℕ} {A : Matrix (Fin N_I) (Fin N_I) ℂ}
    (hrank : A.rank ≤ 1) {k : Fin N_I} (hk : 1 ≤ k.1) :
    matrixSingularValue A k = 0 := by
  rw [matrixSingularValue_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact le_trans hrank hk

/-- For a rank-1 LoS link matrix `losLinkMatrix Λ a b`, every higher singular value (`k.1 ≥ 1`)
vanishes. -/
lemma matrixSingularValue_losLinkMatrix_eq_zero {N_I : ℕ} (Λ : ℝ) (a b : Fin N_I → ℂ)
    {k : Fin N_I} (hk : 1 ≤ k.1) :
    matrixSingularValue (losLinkMatrix Λ a b) k = 0 := by
  refine matrixSingularValue_eq_zero_of_rank_le_one ?_ hk
  rw [losLinkMatrix_def, outerProd_def]
  by_cases hΛ : (Λ : ℂ) = 0
  · rw [hΛ, zero_smul, Matrix.rank_zero]; exact Nat.zero_le 1
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hΛ)]
    exact Matrix.rank_vecMulVec_le a b

end MatrixNormsAndSingularValues

/-! ### SISO `L = 2` Cascaded Structural Scattering and Equations `(s1)`–`(s4)` -/

section ScatteringStrength

open scoped Matrix.Norms.L2Operator

/-- For SISO (`N_R = N_T = 1`) and `L = 2` RISs, setting `Θ = 0` in `channelPhysics` isolates the
`(false, false)` cascaded structural-scattering channel `h_RI * H_21 * h_IT`, whose `(0, 0)` scalar
entry is `h_RI ⬝ᵥ (H_21 *ᵥ h_IT) = ∑ i, ∑ j, h_RI i * H_21 i j * h_IT j`. -/
theorem sisoTwoRis_structuralScattering_entry {N_I : ℕ}
    (h_RI : Fin N_I → ℂ) (H_21 : Matrix (Fin N_I) (Fin N_I) ℂ) (h_IT : Fin N_I → ℂ) :
    let H_RI_2 : Matrix (Fin 1) (Fin N_I) ℂ := Matrix.of fun _ j ↦ h_RI j
    let H_IT_1 : Matrix (Fin N_I) (Fin 1) ℂ := Matrix.of fun i _ ↦ h_IT i
    let H_hop : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ := fun _ ↦ H_21
    let hL : 1 ≤ 2 := by decide
    channelPhysics hL H_RI_2 H_hop H_IT_1 (fun _ ↦ 0) 0 0 = h_RI ⬝ᵥ (H_21 *ᵥ h_IT) ∧
      h_RI ⬝ᵥ (H_21 *ᵥ h_IT) = ∑ i : Fin N_I, ∑ j : Fin N_I, h_RI i * H_21 i j * h_IT j := by
  dsimp only
  have hdesc : descProd (fun p ↦ if hp : p < 2 - 1 then
      H_21 * ((0 : Matrix (Fin N_I) (Fin N_I) ℂ) - 1) else 1) 0 (2 - 1) = -H_21 := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, descProd_one]; simp
  refine ⟨?_, ?_⟩
  · rw [channelPhysics_def, hdesc]
    simp only [zero_sub, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, neg_neg,
      Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Normalized average cascaded structural scattering strength:
`s = E[|h_RIᵀ H_21 h_IT|^2] / E[‖h_RI‖^2 ‖H_21‖^2 ‖h_IT‖^2]`. -/
noncomputable def scatteringStrength {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N_I : ℕ} (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ) : ℝ :=
  (∫ ω, ‖h_RI ω ⬝ᵥ (H_21 ω *ᵥ h_IT ω)‖ ^ 2 ∂P) /
    (∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 *
      ‖H_21 ω‖ ^ 2 *
      ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)

lemma scatteringStrength_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N_I : ℕ} (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ) :
    scatteringStrength P h_RI H_21 h_IT =
      (∫ ω, ‖h_RI ω ⬝ᵥ (H_21 ω *ᵥ h_IT ω)‖ ^ 2 ∂P) /
        (∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 *
          ‖H_21 ω‖ ^ 2 *
          ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P) := by
  rfl

/-- Mean squared `k`-th singular value `λ̄_k = E[σ_k(H_21)^2]`. -/
noncomputable def meanSquaredSingularValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N_I : ℕ} (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ) (k : Fin N_I) : ℝ :=
  ∫ ω, matrixSingularValue (H_21 ω) k ^ 2 ∂P

lemma meanSquaredSingularValue_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N_I : ℕ} (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ) (k : Fin N_I) :
    meanSquaredSingularValue P H_21 k = ∫ ω, matrixSingularValue (H_21 ω) k ^ 2 ∂P := by
  rfl

lemma meanSquaredSingularValue_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N_I : ℕ} (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ) (k : Fin N_I) :
    0 ≤ meanSquaredSingularValue P H_21 k := by
  rw [meanSquaredSingularValue_def]
  exact integral_nonneg fun ω ↦ sq_nonneg _

private lemma norm_sum_sq_eq_sum_diag_add_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) :
    ‖∑ p : ι, f p‖ ^ 2 =
      (∑ p : ι, ‖f p‖ ^ 2) +
        ∑ p : ι, ∑ q ∈ Finset.univ.erase p, (f p * star (f q)).re := by
  have h : ((‖∑ p : ι, f p‖ ^ 2 : ℝ) : ℂ) = (∑ p : ι, f p) * star (∑ q : ι, f q) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp [mul_comm]
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re, star_sum, Finset.sum_mul, Complex.re_sum] at hre
  refine hre.trans ?_
  have hsplit (p : ι) :
      (f p * ∑ q : ι, star (f q)).re =
        ‖f p‖ ^ 2 + ∑ q ∈ Finset.univ.erase p, (f p * star (f q)).re := by
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (f p)),
      Complex.normSq_eq_conj_mul_self]
    simp [mul_comm]
  simp_rw [hsplit, Finset.sum_add_distrib]

/-- Equation (`\label{eq:s1}` → `\label{eq:s2}`): when all cross-terms have zero expected real
part, the numerator expands into the sum of entrywise mean-squared contributions. -/
theorem scatteringStrength_eq_sum_entrywise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N_I : ℕ} (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ)
    (hIntDiag : ∀ i j : Fin N_I,
      Integrable (fun ω ↦ ‖h_RI ω i * H_21 ω i j * h_IT ω j‖ ^ 2) P)
    (hIntCross : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      Integrable (fun ω ↦ ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re) P)
    (hUncorr : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0)
    (hPosDenom : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 *
      ‖H_21 ω‖ ^ 2 * ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P) :
    scatteringStrength P h_RI H_21 h_IT =
      ∑ i : Fin N_I, ∑ j : Fin N_I,
        (∫ ω, ‖h_RI ω i * H_21 ω i j * h_IT ω j‖ ^ 2 ∂P) /
          (∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 *
            ‖H_21 ω‖ ^ 2 *
            ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P) := by
  let f : Ω → Fin N_I × Fin N_I → ℂ := fun ω p ↦ h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2
  have hpt (ω : Ω) :
      ‖h_RI ω ⬝ᵥ (H_21 ω *ᵥ h_IT ω)‖ ^ 2 =
        (∑ p : Fin N_I × Fin N_I, ‖f ω p‖ ^ 2) +
          ∑ p : Fin N_I × Fin N_I,
            ∑ q ∈ Finset.univ.erase p, (f ω p * star (f ω q)).re := by
    have hdot : h_RI ω ⬝ᵥ (H_21 ω *ᵥ h_IT ω) = ∑ p : Fin N_I × Fin N_I, f ω p := by
      rw [Fintype.sum_prod_type]
      simp only [f, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hdot, norm_sum_sq_eq_sum_diag_add_cross (f ω)]
  have hInt1 : Integrable (fun ω ↦ ∑ p : Fin N_I × Fin N_I, ‖f ω p‖ ^ 2) P :=
    integrable_finsetSum _ fun p _ ↦ hIntDiag p.1 p.2
  have hInt2 : Integrable (fun ω ↦ ∑ p : Fin N_I × Fin N_I,
      ∑ q ∈ Finset.univ.erase p, (f ω p * star (f ω q)).re) P :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q hq ↦
      hIntCross p q (Finset.ne_of_mem_erase hq).symm
  have hcross0 : (∫ ω, ∑ p : Fin N_I × Fin N_I,
      ∑ q ∈ Finset.univ.erase p, (f ω p * star (f ω q)).re ∂P) = 0 := by
    rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q hq ↦
      hIntCross p q (Finset.ne_of_mem_erase hq).symm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q hq ↦ hIntCross p q (Finset.ne_of_mem_erase hq).symm]
    exact Finset.sum_eq_zero fun q hq ↦ hUncorr p q (Finset.ne_of_mem_erase hq).symm
  have hnum : (∫ ω, ‖h_RI ω ⬝ᵥ (H_21 ω *ᵥ h_IT ω)‖ ^ 2 ∂P) =
      ∑ i : Fin N_I, ∑ j : Fin N_I, ∫ ω, ‖h_RI ω i * H_21 ω i j * h_IT ω j‖ ^ 2 ∂P := by
    simp_rw [hpt]
    rw [integral_add hInt1 hInt2, hcross0, add_zero,
      integral_finsetSum _ fun p _ ↦ hIntDiag p.1 p.2, Fintype.sum_prod_type]
  rw [scatteringStrength_def, hnum, div_eq_iff hPosDenom.ne', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (div_mul_cancel₀ _ hPosDenom.ne').symm

/-- Sufficient condition for the cross-term vanishing hypothesis of
`scatteringStrength_eq_sum_entrywise`: whenever `h_RI`, `H_21`, and `h_IT` are mutually independent
and the entries of `h_RI` (respectively `h_IT`) are mutually independent with zero mean, all
off-diagonal cross-terms `(p ≠ q)` have zero expectation. -/
theorem integral_crossTerm_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N_I : ℕ} (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ)
    (hmRI : Measurable h_RI) (hmH : Measurable H_21) (hmIT : Measurable h_IT)
    (hIndepVecs : IndepFun (fun ω ↦ (h_RI ω, h_IT ω)) H_21 P)
    (hIndepRI_IT : IndepFun h_RI h_IT P)
    (hIndepRI_entries : iIndepFun (fun i ω ↦ h_RI ω i) P)
    (hIndepIT_entries : iIndepFun (fun j ω ↦ h_IT ω j) P)
    (hZeroRI : ∀ i, ∫ ω, h_RI ω i ∂P = 0)
    (hZeroIT : ∀ j, ∫ ω, h_IT ω j ∂P = 0)
    (hIntH : ∀ i j i' j', Integrable (fun ω ↦ H_21 ω i j * star (H_21 ω i' j')) P)
    (hIntRI : ∀ i, Integrable (fun ω ↦ ‖h_RI ω i‖ ^ 2) P)
    (hIntIT : ∀ j, Integrable (fun ω ↦ ‖h_IT ω j‖ ^ 2) P)
    {p q : Fin N_I × Fin N_I} (hpq : p ≠ q) :
    ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
      star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0 := by
  have hmRI_i (i : Fin N_I) : Measurable (fun ω ↦ h_RI ω i) := (measurable_pi_apply i).comp hmRI
  have hmIT_j (j : Fin N_I) : Measurable (fun ω ↦ h_IT ω j) := (measurable_pi_apply j).comp hmIT
  have hmStar : Measurable (star : ℂ → ℂ) := continuous_star.measurable
  let fRI : (Fin N_I → ℂ) × (Fin N_I → ℂ) → ℂ := fun uv ↦ uv.1 p.1 * star (uv.1 q.1) *
    (uv.2 p.2 * star (uv.2 q.2))
  let fH : Matrix (Fin N_I) (Fin N_I) ℂ → ℂ := fun M ↦ M p.1 p.2 * star (M q.1 q.2)
  have hm1 : Measurable (fun u : Fin N_I → ℂ ↦ u p.1 * star (u q.1)) :=
    (measurable_pi_apply p.1).mul (hmStar.comp (measurable_pi_apply q.1))
  have hm2 : Measurable (fun v : Fin N_I → ℂ ↦ v p.2 * star (v q.2)) :=
    (measurable_pi_apply p.2).mul (hmStar.comp (measurable_pi_apply q.2))
  have hfRI_meas : Measurable fRI := (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
  have hfH_meas : Measurable fH := Matrix.measurable_apply.mul (hmStar.comp Matrix.measurable_apply)
  have hprod_eq (ω : Ω) :
      (h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2) =
      fRI (h_RI ω, h_IT ω) * fH (H_21 ω) := by
    simp only [fRI, fH, star_mul]; ring
  have hfRI_zero : ∫ ω, fRI (h_RI ω, h_IT ω) ∂P = 0 := by
    have hsplit : ∫ ω, fRI (h_RI ω, h_IT ω) ∂P =
        (∫ ω, h_RI ω p.1 * star (h_RI ω q.1) ∂P) *
          (∫ ω, h_IT ω p.2 * star (h_IT ω q.2) ∂P) := by
      simpa [fRI] using hIndepRI_IT.integral_fun_comp_mul_comp
        hmRI.aemeasurable hmIT.aemeasurable hm1.aestronglyMeasurable hm2.aestronglyMeasurable
    rw [hsplit]
    have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · have hind : IndepFun (fun ω ↦ h_RI ω p.1) (fun ω ↦ star (h_RI ω q.1)) P :=
        (hIndepRI_entries.indepFun h1).comp measurable_id hmStar
      have h0 : ∫ ω, h_RI ω p.1 * star (h_RI ω q.1) ∂P = 0 := by
        rw [hind.integral_fun_mul_eq_mul_integral (hmRI_i p.1).aestronglyMeasurable
          (hmStar.comp (hmRI_i q.1)).aestronglyMeasurable, hZeroRI p.1, zero_mul]
      rw [h0, zero_mul]
    · have hind : IndepFun (fun ω ↦ h_IT ω p.2) (fun ω ↦ star (h_IT ω q.2)) P :=
        (hIndepIT_entries.indepFun h2).comp measurable_id hmStar
      have h0 : ∫ ω, h_IT ω p.2 * star (h_IT ω q.2) ∂P = 0 := by
        rw [hind.integral_fun_mul_eq_mul_integral (hmIT_j p.2).aestronglyMeasurable
          (hmStar.comp (hmIT_j q.2)).aestronglyMeasurable, hZeroIT p.2, zero_mul]
      rw [h0, mul_zero]
  have hIntRI_prod : Integrable (fun ω ↦ h_RI ω p.1 * star (h_RI ω q.1)) P :=
    ((memLp_two_iff_integrable_sq_norm (hmRI_i p.1).aestronglyMeasurable).mpr
      (hIntRI p.1)).integrable_mul
      ((memLp_two_iff_integrable_sq_norm (hmRI_i q.1).aestronglyMeasurable).mpr (hIntRI q.1)).star
  have hIntIT_prod : Integrable (fun ω ↦ h_IT ω p.2 * star (h_IT ω q.2)) P :=
    ((memLp_two_iff_integrable_sq_norm (hmIT_j p.2).aestronglyMeasurable).mpr
      (hIntIT p.2)).integrable_mul
      ((memLp_two_iff_integrable_sq_norm (hmIT_j q.2).aestronglyMeasurable).mpr (hIntIT q.2)).star
  have hIntAll : Integrable (fun ω ↦ (h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
      star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)) P := by
    simp_rw [hprod_eq]
    exact (hIndepVecs.comp hfRI_meas hfH_meas).integrable_mul
      ((hIndepRI_IT.comp hm1 hm2).integrable_mul hIntRI_prod hIntIT_prod) (hIntH p.1 p.2 q.1 q.2)
  have hre : ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
      star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P =
      (∫ ω, (h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2) ∂P).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hIntAll
  rw [hre]
  simp_rw [hprod_eq]
  rw [hIndepVecs.integral_fun_comp_mul_comp (hmRI.prodMk hmIT).aemeasurable hmH.aemeasurable
    hfRI_meas.aestronglyMeasurable hfH_meas.aestronglyMeasurable, hfRI_zero, zero_mul,
    Complex.zero_re]

private lemma integral_euclideanNorm_sq_eq_natCast_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N_I : ℕ} {v : Ω → Fin N_I → ℂ}
    (hvInt : ∀ i, Integrable (fun ω ↦ ‖v ω i‖ ^ 2) P)
    (hvEq : ∀ i j, ∫ ω, ‖v ω i‖ ^ 2 ∂P = ∫ ω, ‖v ω j‖ ^ 2 ∂P)
    (i₀ : Fin N_I) :
    ∫ ω, ‖(WithLp.toLp 2 (v ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P =
      (N_I : ℝ) * ∫ ω, ‖v ω i₀‖ ^ 2 ∂P := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  change ∫ ω, ∑ i : Fin N_I, ‖v ω i‖ ^ 2 ∂P = (N_I : ℝ) * ∫ ω, ‖v ω i₀‖ ^ 2 ∂P
  rw [integral_finsetSum _ fun i _ ↦ hvInt i]
  have hconst : ∀ i : Fin N_I, ∫ ω, ‖v ω i‖ ^ 2 ∂P = ∫ ω, ‖v ω i₀‖ ^ 2 ∂P :=
    fun i ↦ hvEq i i₀
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Equation (`\label{eq:s2}` → `\label{eq:s3}`): under mutual independence of `h_RI`, `H_21`,
`h_IT`, identical entrywise second moments for `h_RI` and `h_IT`, and zero cross-term means,
`scatteringStrength` reduces to `(1 / N_I^2) * (E[‖H_21‖_F^2] / E[‖H_21‖^2])`. -/
theorem scatteringStrength_eq_frobenius_div_opNorm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N_I : ℕ} (hN : 0 < N_I)
    (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ)
    (hmRI : Measurable h_RI) (hmH : Measurable H_21) (hmIT : Measurable h_IT)
    (hIndepRI_rest : IndepFun h_RI (fun ω ↦ (H_21 ω, h_IT ω)) P)
    (hIndepH_IT : IndepFun H_21 h_IT P)
    (hIndepVecs : IndepFun (fun ω ↦ (h_RI ω, h_IT ω)) H_21 P)
    (hIntRI : ∀ i, Integrable (fun ω ↦ ‖h_RI ω i‖ ^ 2) P)
    (hIntIT : ∀ j, Integrable (fun ω ↦ ‖h_IT ω j‖ ^ 2) P)
    (hIntH_entry : ∀ i j, Integrable (fun ω ↦ ‖H_21 ω i j‖ ^ 2) P)
    (hIntCross : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      Integrable (fun ω ↦ ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re) P)
    (hUncorr : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0)
    (hIdentRI : ∀ i j, ∫ ω, ‖h_RI ω i‖ ^ 2 ∂P = ∫ ω, ‖h_RI ω j‖ ^ 2 ∂P)
    (hIdentIT : ∀ i j, ∫ ω, ‖h_IT ω i‖ ^ 2 ∂P = ∫ ω, ‖h_IT ω j‖ ^ 2 ∂P)
    (hPosRI : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosIT : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosH : 0 < ∫ ω, ‖H_21 ω‖ ^ 2 ∂P) :
    scatteringStrength P h_RI H_21 h_IT =
      (1 / (N_I : ℝ) ^ 2) *
        ((∫ ω, frobeniusNormSq (H_21 ω) ∂P) / (∫ ω, ‖H_21 ω‖ ^ 2 ∂P)) := by
  let i₀ : Fin N_I := ⟨0, hN⟩
  have hm_norm (i : Fin N_I) : Measurable (fun v : Fin N_I → ℂ ↦ ‖v i‖ ^ 2) :=
    (measurable_pi_apply i).norm.pow_const 2
  have hm_normVec : Measurable (fun v : Fin N_I → ℂ ↦
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N_I))‖ ^ 2) :=
    ((continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin N_I ↦ ℂ))).pow 2).measurable
  have hm_opH : Measurable (fun M : Matrix (Fin N_I) (Fin N_I) ℂ ↦ ‖M‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hIndepRI_IT : IndepFun h_RI h_IT P := hIndepRI_rest.comp measurable_id measurable_snd
  have hIntDiag (i j : Fin N_I) :
      Integrable (fun ω ↦ ‖h_RI ω i * H_21 ω i j * h_IT ω j‖ ^ 2) P := by
    have hpt (ω : Ω) : ‖h_RI ω i * H_21 ω i j * h_IT ω j‖ ^ 2 =
        (‖h_RI ω i‖ ^ 2 * ‖h_IT ω j‖ ^ 2) * ‖H_21 ω i j‖ ^ 2 := by
      simp only [norm_mul, mul_pow]; ring
    simp_rw [hpt]
    exact (hIndepVecs.comp
      (((hm_norm i).comp measurable_fst).mul ((hm_norm j).comp measurable_snd))
      (Matrix.measurable_apply.norm.pow_const 2)).integrable_mul
      ((hIndepRI_IT.comp (hm_norm i) (hm_norm j)).integrable_mul (hIntRI i) (hIntIT j))
      (hIntH_entry i j)
  have hNumEntry (i j : Fin N_I) :
      ∫ ω, ‖h_RI ω i * H_21 ω i j * h_IT ω j‖ ^ 2 ∂P =
        (∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, ‖H_21 ω i j‖ ^ 2 ∂P) *
          (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P) := by
    have hpt (ω : Ω) : ‖h_RI ω i * H_21 ω i j * h_IT ω j‖ ^ 2 =
        ‖h_RI ω i‖ ^ 2 * (‖H_21 ω i j‖ ^ 2 * ‖h_IT ω j‖ ^ 2) := by
      simp only [norm_mul, mul_pow]; ring
    have hm2 : Measurable (fun p : Matrix (Fin N_I) (Fin N_I) ℂ × (Fin N_I → ℂ) ↦
        ‖p.1 i j‖ ^ 2 * ‖p.2 j‖ ^ 2) :=
      ((Matrix.measurable_apply.comp measurable_fst).norm.pow_const 2).mul
        (((measurable_pi_apply j).comp measurable_snd).norm.pow_const 2)
    have hmH_ij : Measurable (fun M : Matrix (Fin N_I) (Fin N_I) ℂ ↦ ‖M i j‖ ^ 2) :=
      Matrix.measurable_apply.norm.pow_const 2
    simp_rw [hpt]
    rw [hIndepRI_rest.integral_fun_comp_mul_comp hmRI.aemeasurable (hmH.prodMk hmIT).aemeasurable
        (hm_norm i).aestronglyMeasurable hm2.aestronglyMeasurable,
      hIndepH_IT.integral_fun_comp_mul_comp hmH.aemeasurable hmIT.aemeasurable
        hmH_ij.aestronglyMeasurable (hm_norm j).aestronglyMeasurable,
      hIdentRI i i₀, hIdentIT j i₀]
    ring
  have hDenom :
      (∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 *
        ‖H_21 ω‖ ^ 2 *
        ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P) =
      (N_I : ℝ) ^ 2 * (∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, ‖H_21 ω‖ ^ 2 ∂P) *
        (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P) := by
    have hpt (ω : Ω) :
        ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 *
          ‖H_21 ω‖ ^ 2 *
          ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 =
        ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 *
          (‖H_21 ω‖ ^ 2 *
            ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2) := by ring
    have hm_pair : Measurable (fun p : Matrix (Fin N_I) (Fin N_I) ℂ × (Fin N_I → ℂ) ↦
        ‖p.1‖ ^ 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℂ (Fin N_I))‖ ^ 2) :=
      (hm_opH.comp measurable_fst).mul (hm_normVec.comp measurable_snd)
    simp_rw [hpt]
    rw [hIndepRI_rest.integral_fun_comp_mul_comp hmRI.aemeasurable (hmH.prodMk hmIT).aemeasurable
        hm_normVec.aestronglyMeasurable hm_pair.aestronglyMeasurable,
      hIndepH_IT.integral_fun_comp_mul_comp hmH.aemeasurable hmIT.aemeasurable
        hm_opH.aestronglyMeasurable hm_normVec.aestronglyMeasurable,
      integral_euclideanNorm_sq_eq_natCast_mul hIntRI hIdentRI i₀,
      integral_euclideanNorm_sq_eq_natCast_mul hIntIT hIdentIT i₀]
    ring
  have hRI0_pos : 0 < ∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P :=
    pos_of_mul_pos_right (integral_euclideanNorm_sq_eq_natCast_mul hIntRI hIdentRI i₀ ▸ hPosRI)
      (Nat.cast_nonneg N_I)
  have hIT0_pos : 0 < ∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P :=
    pos_of_mul_pos_right (integral_euclideanNorm_sq_eq_natCast_mul hIntIT hIdentIT i₀ ▸ hPosIT)
      (Nat.cast_nonneg N_I)
  have hPosDenom : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 *
      ‖H_21 ω‖ ^ 2 * ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P := by
    rw [hDenom]
    positivity
  have hFrob : ∑ i : Fin N_I, ∑ j : Fin N_I, ∫ ω, ‖H_21 ω i j‖ ^ 2 ∂P =
      ∫ ω, frobeniusNormSq (H_21 ω) ∂P := by
    have hinner (i : Fin N_I) :
        ∑ j : Fin N_I, ∫ ω, ‖H_21 ω i j‖ ^ 2 ∂P =
          ∫ ω, ∑ j : Fin N_I, ‖H_21 ω i j‖ ^ 2 ∂P :=
      (integral_finsetSum _ fun j _ ↦ hIntH_entry i j).symm
    simp_rw [hinner]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hIntH_entry i j]
    rfl
  rw [scatteringStrength_eq_sum_entrywise P h_RI H_21 h_IT hIntDiag hIntCross hUncorr hPosDenom]
  simp_rw [hNumEntry, hDenom]
  have hsum_num :
      ∑ i : Fin N_I, ∑ j : Fin N_I,
          ((∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, ‖H_21 ω i j‖ ^ 2 ∂P) *
            (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P)) /
            ((N_I : ℝ) ^ 2 * (∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, ‖H_21 ω‖ ^ 2 ∂P) *
              (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P)) =
        ((∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, frobeniusNormSq (H_21 ω) ∂P) *
          (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P)) /
            ((N_I : ℝ) ^ 2 * (∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, ‖H_21 ω‖ ^ 2 ∂P) *
              (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P)) := by
    simp_rw [← Finset.sum_div]
    congr 1
    calc
      ∑ i : Fin N_I, ∑ j : Fin N_I,
          (∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, ‖H_21 ω i j‖ ^ 2 ∂P) *
            (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P)
          = ((∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P)) *
              ∑ i : Fin N_I, ∑ j : Fin N_I, ∫ ω, ‖H_21 ω i j‖ ^ 2 ∂P := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∫ ω, ‖h_RI ω i₀‖ ^ 2 ∂P) * (∫ ω, frobeniusNormSq (H_21 ω) ∂P) *
            (∫ ω, ‖h_IT ω i₀‖ ^ 2 ∂P) := by rw [hFrob]; ring
  rw [hsum_num]
  have hN_ne : (N_I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN_ne, hRI0_pos.ne', hIT0_pos.ne', hPosH.ne']

lemma integrable_matrixSingularValue_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_I : ℕ} {H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ}
    (hmH : Measurable H_21)
    (hIntFrob : Integrable (fun ω ↦ frobeniusNormSq (H_21 ω)) P)
    (k : Fin N_I) :
    Integrable (fun ω ↦ matrixSingularValue (H_21 ω) k ^ 2) P := by
  have h1 : Continuous (fun A : Matrix (Fin N_I) (Fin N_I) ℂ ↦
      (Matrix.toEuclideanLin A).singularValues k) := by
    let φ : Matrix (Fin N_I) (Fin N_I) ℂ →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin N_I) →L[ℂ] EuclideanSpace ℂ (Fin N_I)) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    rw [continuous_iff_continuousAt]
    intro A
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hT : ContinuousAt φ A := φ.continuous_of_finiteDimensional.continuousAt
    rw [Metric.continuousAt_iff'] at hT
    filter_upwards [hT ε hε] with B hBA
    rw [Real.dist_eq]
    have hWeyl := LinearMap.abs_singularValues_sub_singularValues_le
      (Matrix.toEuclideanLin B) (Matrix.toEuclideanLin A) k
    have hdist : ‖LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin B - Matrix.toEuclideanLin A)‖ = dist (φ B) (φ A) := by
      rw [dist_eq_norm]; simp [φ]
    rw [hdist] at hWeyl
    exact hWeyl.trans_lt hBA
  refine hIntFrob.mono ((h1.pow 2).measurable.comp hmH).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (frobeniusNormSq_nonneg _)]
  exact matrixSingularValue_sq_le_frobeniusNormSq (H_21 ω) k

/-- Equation (`\label{eq:s3}` → `\label{eq:s4}`): expressing `E[‖H_21‖_F^2] = ∑_k λ̄_k` and
`E[‖H_21‖^2] = λ̄_0` yields
`s = (1 / N_I^2) * (1 + ∑_{k ≠ 0} λ̄_k / λ̄_0)`. -/
theorem scatteringStrength_eq_singularValue_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N_I : ℕ} (hN : 0 < N_I)
    (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ)
    (hmRI : Measurable h_RI) (hmH : Measurable H_21) (hmIT : Measurable h_IT)
    (hIndepRI_rest : IndepFun h_RI (fun ω ↦ (H_21 ω, h_IT ω)) P)
    (hIndepH_IT : IndepFun H_21 h_IT P)
    (hIndepVecs : IndepFun (fun ω ↦ (h_RI ω, h_IT ω)) H_21 P)
    (hIntRI : ∀ i, Integrable (fun ω ↦ ‖h_RI ω i‖ ^ 2) P)
    (hIntIT : ∀ j, Integrable (fun ω ↦ ‖h_IT ω j‖ ^ 2) P)
    (hIntH_entry : ∀ i j, Integrable (fun ω ↦ ‖H_21 ω i j‖ ^ 2) P)
    (hIntCross : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      Integrable (fun ω ↦ ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re) P)
    (hUncorr : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0)
    (hIdentRI : ∀ i j, ∫ ω, ‖h_RI ω i‖ ^ 2 ∂P = ∫ ω, ‖h_RI ω j‖ ^ 2 ∂P)
    (hIdentIT : ∀ i j, ∫ ω, ‖h_IT ω i‖ ^ 2 ∂P = ∫ ω, ‖h_IT ω j‖ ^ 2 ∂P)
    (hPosRI : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosIT : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosSing0 : 0 < meanSquaredSingularValue P H_21 ⟨0, hN⟩) :
    scatteringStrength P h_RI H_21 h_IT =
      (1 / (N_I : ℝ) ^ 2) *
        (1 + ∑ k ∈ Finset.univ.erase ⟨0, hN⟩,
          meanSquaredSingularValue P H_21 k / meanSquaredSingularValue P H_21 ⟨0, hN⟩) := by
  have hIntFrob : Integrable (fun ω ↦ frobeniusNormSq (H_21 ω)) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hIntH_entry i j
  have hFrobSing :
      ∫ ω, frobeniusNormSq (H_21 ω) ∂P = ∑ k : Fin N_I, meanSquaredSingularValue P H_21 k := by
    simp_rw [frobeniusNormSq_eq_sum_singularValues_sq]
    exact integral_finsetSum _ fun k _ ↦ integrable_matrixSingularValue_sq hmH hIntFrob k
  have hOpSing : ∫ ω, ‖H_21 ω‖ ^ 2 ∂P = meanSquaredSingularValue P H_21 ⟨0, hN⟩ := by
    simp_rw [l2_opNorm_sq_eq_matrixSingularValue_zero_sq hN]; rfl
  rw [scatteringStrength_eq_frobenius_div_opNorm P hN h_RI H_21 h_IT hmRI hmH hmIT
    hIndepRI_rest hIndepH_IT hIndepVecs hIntRI hIntIT hIntH_entry hIntCross hUncorr
    hIdentRI hIdentIT hPosRI hPosIT (hOpSing ▸ hPosSing0), hFrobSing, hOpSing]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N_I)), add_div,
    div_self hPosSing0.ne', Finset.sum_div]

/-- Lower bound and equality characterization (`line 1116`): `1 / N_I^2 ≤ s`, with equality iff
every higher mean squared singular value `λ̄_k` (`k.1 ≠ 0`) vanishes. -/
theorem one_div_sq_le_scatteringStrength {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N_I : ℕ} (hN : 0 < N_I)
    (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ)
    (hmRI : Measurable h_RI) (hmH : Measurable H_21) (hmIT : Measurable h_IT)
    (hIndepRI_rest : IndepFun h_RI (fun ω ↦ (H_21 ω, h_IT ω)) P)
    (hIndepH_IT : IndepFun H_21 h_IT P)
    (hIndepVecs : IndepFun (fun ω ↦ (h_RI ω, h_IT ω)) H_21 P)
    (hIntRI : ∀ i, Integrable (fun ω ↦ ‖h_RI ω i‖ ^ 2) P)
    (hIntIT : ∀ j, Integrable (fun ω ↦ ‖h_IT ω j‖ ^ 2) P)
    (hIntH_entry : ∀ i j, Integrable (fun ω ↦ ‖H_21 ω i j‖ ^ 2) P)
    (hIntCross : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      Integrable (fun ω ↦ ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re) P)
    (hUncorr : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0)
    (hIdentRI : ∀ i j, ∫ ω, ‖h_RI ω i‖ ^ 2 ∂P = ∫ ω, ‖h_RI ω j‖ ^ 2 ∂P)
    (hIdentIT : ∀ i j, ∫ ω, ‖h_IT ω i‖ ^ 2 ∂P = ∫ ω, ‖h_IT ω j‖ ^ 2 ∂P)
    (hPosRI : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosIT : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosSing0 : 0 < meanSquaredSingularValue P H_21 ⟨0, hN⟩) :
    1 / (N_I : ℝ) ^ 2 ≤ scatteringStrength P h_RI H_21 h_IT ∧
      (scatteringStrength P h_RI H_21 h_IT = 1 / (N_I : ℝ) ^ 2 ↔
        ∀ k : Fin N_I, k.1 ≠ 0 → meanSquaredSingularValue P H_21 k = 0) := by
  have hs4 := scatteringStrength_eq_singularValue_sum P hN h_RI H_21 h_IT hmRI hmH hmIT
    hIndepRI_rest hIndepH_IT hIndepVecs hIntRI hIntIT hIntH_entry hIntCross hUncorr
    hIdentRI hIdentIT hPosRI hPosIT hPosSing0
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N_I),
        meanSquaredSingularValue P H_21 k / meanSquaredSingularValue P H_21 ⟨0, hN⟩ :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (meanSquaredSingularValue_nonneg P H_21 k) hPosSing0.le
  have hN2_pos : (0 : ℝ) < (N_I : ℝ) ^ 2 := by positivity
  rw [hs4]
  refine ⟨by nlinarith [show (0 : ℝ) ≤ 1 / (N_I : ℝ) ^ 2 by positivity], ⟨?_, ?_⟩⟩
  · intro hEq k hk0
    have hmul := congrArg ((N_I : ℝ) ^ 2 * ·) hEq
    field_simp [hN2_pos.ne'] at hmul
    have hsum0 : ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N_I),
        meanSquaredSingularValue P H_21 j / meanSquaredSingularValue P H_21 ⟨0, hN⟩ = 0 := by
      linarith
    have hmem : k ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N_I) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hk0 (congrArg Fin.val h), Finset.mem_univ k⟩
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      div_nonneg (meanSquaredSingularValue_nonneg P H_21 j) hPosSing0.le).mp hsum0 k hmem
    exact (div_eq_zero_iff.mp hterm0).resolve_right hPosSing0.ne'
  · intro hzero
    have hsum0 : ∑ k ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N_I),
        meanSquaredSingularValue P H_21 k / meanSquaredSingularValue P H_21 ⟨0, hN⟩ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hzero k (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)), zero_div]
    rw [hsum0, add_zero, mul_one]

/-- Under a rank-1 LoS inter-RIS channel `H_21 ω = losLinkMatrix (Λ ω) (a ω) (b ω)` a.e.,
every higher singular value vanishes a.e. and `s = 1 / N_I^2`. -/
theorem scatteringStrength_eq_min_of_los {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N_I : ℕ} (hN : 0 < N_I)
    (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ)
    (Λ : Ω → ℝ) (a b : Ω → Fin N_I → ℂ)
    (hLoS : ∀ᵐ ω ∂P, H_21 ω = losLinkMatrix (Λ ω) (a ω) (b ω))
    (hmRI : Measurable h_RI) (hmH : Measurable H_21) (hmIT : Measurable h_IT)
    (hIndepRI_rest : IndepFun h_RI (fun ω ↦ (H_21 ω, h_IT ω)) P)
    (hIndepH_IT : IndepFun H_21 h_IT P)
    (hIndepVecs : IndepFun (fun ω ↦ (h_RI ω, h_IT ω)) H_21 P)
    (hIntRI : ∀ i, Integrable (fun ω ↦ ‖h_RI ω i‖ ^ 2) P)
    (hIntIT : ∀ j, Integrable (fun ω ↦ ‖h_IT ω j‖ ^ 2) P)
    (hIntH_entry : ∀ i j, Integrable (fun ω ↦ ‖H_21 ω i j‖ ^ 2) P)
    (hIntCross : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      Integrable (fun ω ↦ ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re) P)
    (hUncorr : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0)
    (hIdentRI : ∀ i j, ∫ ω, ‖h_RI ω i‖ ^ 2 ∂P = ∫ ω, ‖h_RI ω j‖ ^ 2 ∂P)
    (hIdentIT : ∀ i j, ∫ ω, ‖h_IT ω i‖ ^ 2 ∂P = ∫ ω, ‖h_IT ω j‖ ^ 2 ∂P)
    (hPosRI : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosIT : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosSing0 : 0 < meanSquaredSingularValue P H_21 ⟨0, hN⟩) :
    scatteringStrength P h_RI H_21 h_IT = 1 / (N_I : ℝ) ^ 2 := by
  refine (one_div_sq_le_scatteringStrength P hN h_RI H_21 h_IT hmRI hmH hmIT hIndepRI_rest
    hIndepH_IT hIndepVecs hIntRI hIntIT hIntH_entry hIntCross hUncorr hIdentRI hIdentIT
    hPosRI hPosIT hPosSing0).2.mpr fun k hk0 ↦ ?_
  have hae : (fun ω ↦ matrixSingularValue (H_21 ω) k ^ 2) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [hLoS] with ω hω
    rw [hω, matrixSingularValue_losLinkMatrix_eq_zero (Λ ω) (a ω) (b ω) (by omega)]; simp
  rw [meanSquaredSingularValue_def, integral_congr_ae hae, integral_zero]

/-- Multipath strict increase (`line 1117`): when `2 ≤ N_I` and the second mean squared singular
value is positive (`0 < λ̄_1`), the structural scattering strength strictly exceeds `1 / N_I^2`. -/
theorem one_div_sq_lt_scatteringStrength_of_pos_second_singularValue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N_I : ℕ} (hN2 : 2 ≤ N_I)
    (h_RI : Ω → Fin N_I → ℂ) (H_21 : Ω → Matrix (Fin N_I) (Fin N_I) ℂ)
    (h_IT : Ω → Fin N_I → ℂ)
    (hmRI : Measurable h_RI) (hmH : Measurable H_21) (hmIT : Measurable h_IT)
    (hIndepRI_rest : IndepFun h_RI (fun ω ↦ (H_21 ω, h_IT ω)) P)
    (hIndepH_IT : IndepFun H_21 h_IT P)
    (hIndepVecs : IndepFun (fun ω ↦ (h_RI ω, h_IT ω)) H_21 P)
    (hIntRI : ∀ i, Integrable (fun ω ↦ ‖h_RI ω i‖ ^ 2) P)
    (hIntIT : ∀ j, Integrable (fun ω ↦ ‖h_IT ω j‖ ^ 2) P)
    (hIntH_entry : ∀ i j, Integrable (fun ω ↦ ‖H_21 ω i j‖ ^ 2) P)
    (hIntCross : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      Integrable (fun ω ↦ ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re) P)
    (hUncorr : ∀ p q : Fin N_I × Fin N_I, p ≠ q →
      ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0)
    (hIdentRI : ∀ i j, ∫ ω, ‖h_RI ω i‖ ^ 2 ∂P = ∫ ω, ‖h_RI ω j‖ ^ 2 ∂P)
    (hIdentIT : ∀ i j, ∫ ω, ‖h_IT ω i‖ ^ 2 ∂P = ∫ ω, ‖h_IT ω j‖ ^ 2 ∂P)
    (hPosRI : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosIT : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin N_I))‖ ^ 2 ∂P)
    (hPosSing0 : 0 < meanSquaredSingularValue P H_21 ⟨0, by omega⟩)
    (hPosSing1 : 0 < meanSquaredSingularValue P H_21 ⟨1, hN2⟩) :
    1 / (N_I : ℝ) ^ 2 < scatteringStrength P h_RI H_21 h_IT := by
  have hchar := one_div_sq_le_scatteringStrength P (by omega : 0 < N_I) h_RI H_21 h_IT
    hmRI hmH hmIT hIndepRI_rest hIndepH_IT hIndepVecs hIntRI hIntIT hIntH_entry hIntCross
    hUncorr hIdentRI hIdentIT hPosRI hPosIT hPosSing0
  refine lt_of_le_of_ne hchar.1 fun heq ↦ ?_
  have hzero := hchar.2.mp heq.symm ⟨1, hN2⟩ (by simp)
  linarith

end ScatteringStrength

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

open scoped ComplexOrder Matrix.Norms.L2Operator

private lemma complexGaussian_entries_iIndepFun (n : ℕ) :
    iIndepFun (fun i (z : Fin n → ℂ) ↦ z i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
    (1 : Matrix (Fin n) (Fin n) ℂ)
  let e : (Fin n → ℂ) →L[ℝ] (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    { toLinearMap :=
        { toFun := fun z i ↦ WithLp.toLp 2 ![(z i).re, (z i).im]
          map_add' := fun z w ↦ by ext i j; fin_cases j <;> simp
          map_smul' := fun r z ↦ by ext i j; fin_cases j <;> simp }
      cont := continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        fin_cases j
        · exact Complex.continuous_re.comp (continuous_apply i)
        · exact Complex.continuous_im.comp (continuous_apply i)) }
  have hIndepReal : iIndepFun (fun i z ↦ e z i) μ := by
    refine (IsGaussian.hasGaussianLaw_id.map_fun e).iIndepFun_of_covariance_inner
      fun i j hij x y ↦ ?_
    have hcov_coord (a b : Fin 2) :
        cov[fun z : Fin n → ℂ ↦ if a = 0 then (z i).re else (z i).im,
          fun z : Fin n → ℂ ↦ if b = 0 then (z j).re else (z j).im; μ] = 0 := by
      let μR := multivariateGaussian (TauCeti.complexToRealEuclidean (Fin n) 0)
        (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix (Fin n) (Fin n) ℂ))
      have hS_psd : (TauCeti.Probability.complexGaussianRealCovariance
          (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
        rw [TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff]
        exact Matrix.PosSemidef.one
      have hcovR : cov[fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
            x (if a = 0 then Sum.inl i else Sum.inr i),
          fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
            x (if b = 0 then Sum.inl j else Sum.inr j); μR] = 0 := by
        rw [covariance_eval_multivariateGaussian hS_psd]
        fin_cases a <;> fin_cases b <;> simp [hij]
      have hid (c : Fin 2) (k : Fin n) :
          (fun z : Fin n → ℂ ↦ if c = 0 then (z k).re else (z k).im) =
            (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
              x (if c = 0 then Sum.inl k else Sum.inr k)) ∘
                TauCeti.complexToRealEuclidean (Fin n) := by
        ext z; fin_cases c <;> simp [TauCeti.complexToRealEuclidean_apply]
      have hmeas (k : Fin n ⊕ Fin n) :
          Measurable (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ x k) :=
        ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).measurable
      rw [hid a i, hid b j, ← covariance_map (hmeas _).aestronglyMeasurable
        (hmeas _).aestronglyMeasurable
        (TauCeti.complexToRealEuclidean (Fin n)).continuous.measurable.aemeasurable,
        TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure]
      exact hcovR
    have hinner (v : EuclideanSpace ℝ (Fin 2)) (k : Fin n) :
        (fun ω : Fin n → ℂ ↦ inner ℝ v (e (id ω) k)) =
          fun z ↦ v 0 * (z k).re + v 1 * (z k).im := by
      ext z; simp [e, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
    have hmem_re (k : Fin n) : MemLp (fun z : Fin n → ℂ ↦ (z k).re) 2 μ :=
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure (0 : Fin n → ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ) k 2 (by simp)).continuousLinearMap_comp Complex.reCLM
    have hmem_im (k : Fin n) : MemLp (fun z : Fin n → ℂ ↦ (z k).im) 2 μ :=
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure (0 : Fin n → ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ) k 2 (by simp)).continuousLinearMap_comp Complex.imCLM
    rw [hinner x i, hinner y j]
    change cov[(fun z : Fin n → ℂ ↦ x 0 * (z i).re) + (fun z : Fin n → ℂ ↦ x 1 * (z i).im),
      (fun z : Fin n → ℂ ↦ y 0 * (z j).re) + (fun z : Fin n → ℂ ↦ y 1 * (z j).im); μ] = 0
    rw [covariance_add_left ((hmem_re i).const_mul (x 0)) ((hmem_im i).const_mul (x 1))
        (((hmem_re j).const_mul (y 0)).add ((hmem_im j).const_mul (y 1))),
      covariance_add_right ((hmem_re i).const_mul (x 0)) ((hmem_re j).const_mul (y 0))
        ((hmem_im j).const_mul (y 1)),
      covariance_add_right ((hmem_im i).const_mul (x 1)) ((hmem_re j).const_mul (y 0))
        ((hmem_im j).const_mul (y 1)),
      covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right]
    have c00 := hcov_coord 0 0; have c01 := hcov_coord 0 1
    have c10 := hcov_coord 1 0; have c11 := hcov_coord 1 1
    simp only [↓reduceIte, Fin.isValue] at c00 c01 c10 c11
    have h01 : cov[fun z : Fin n → ℂ ↦ (z i).re, fun z : Fin n → ℂ ↦ (z j).im; μ] = 0 := by
      simpa using c01
    have h10 : cov[fun z : Fin n → ℂ ↦ (z i).im, fun z : Fin n → ℂ ↦ (z j).re; μ] = 0 := by
      simpa using c10
    have h11 : cov[fun z : Fin n → ℂ ↦ (z i).im, fun z : Fin n → ℂ ↦ (z j).im; μ] = 0 := by
      simpa using c11
    rw [c00, h01, h10, h11]; ring
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun w ↦ (w 0 : ℂ) + (w 1 : ℂ) * Complex.I
  have hg : Measurable g :=
    ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))).mul
        continuous_const)).measurable
  have hcomp_eq : (fun i (z : Fin n → ℂ) ↦ z i) = fun i z ↦ g (e z i) := by
    ext i z; simp [e, g, Complex.re_add_im]
  change iIndepFun (fun i (z : Fin n → ℂ) ↦ z i) μ
  rw [hcomp_eq]
  exact hIndepReal.comp (fun _ ↦ g) (fun _ ↦ hg)

private lemma scatteringMatrix_zero_eq_neg_one (Z₀ : ℂ) (hZ₀ : Z₀ ≠ 0) :
    scatteringMatrix Z₀ (0 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [scatteringMatrix_def, zero_add, zero_sub]
  have hinv : (Z₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = Z₀⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hZ₀,
        one_smul, Matrix.one_mul])
  rw [hinv, Matrix.mul_neg, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hZ₀,
    one_smul]

/-- Joint intended-domain non-vacuity witness for a passive lossless `L = 2, N_R = N_T = N_I = 2,
Z₀ = 50` multi-RIS MIMO system and the Section VIII-B structural-scattering theorem:
1. Passive lossless diagonal reactance matrices `Z_{I,ℓ} = j diag(θ_X)` satisfy
   `IsUnit (Z_{I,ℓ} + Z₀ I)` and produce unitary scattering matrices `Θ_ℓ ∈ U(2)`;
2. Both `channelPhysics` and `channelWidelyUsed` are non-zero and distinct;
3. On a concrete probability space with i.i.d. `CN(0, 1)` vectors `h_RI, h_IT` and full-rank
   `H_21`, all hypotheses of `scatteringStrength_eq_singularValue_sum` and
   `one_div_sq_lt_scatteringStrength_of_pos_second_singularValue` hold simultaneously, and
   `1 / 2^2 < s`. -/
theorem exists_nondegenerate_multiRIS_witness :
    ∃ (Z₀ : ℂ) (θ_X : Fin 2 → Fin 2 → ℝ)
      (H_RI_2 : Matrix (Fin 2) (Fin 2) ℂ) (H_hop : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (H_IT_1 : Matrix (Fin 2) (Fin 2) ℂ),
      Z₀ = 50 ∧
      (∀ ℓ : Fin 2,
        let Z_I := Complex.I • Matrix.diagonal (fun k ↦ (θ_X ℓ k : ℂ))
        IsUnit (Z_I + Z₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        scatteringMatrix Z₀ Z_I ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (let Θ := fun ℓ : Fin 2 ↦
          scatteringMatrix Z₀ (Complex.I • Matrix.diagonal (fun k ↦ (θ_X ℓ k : ℂ)))
       let hL : 1 ≤ 2 := by decide
       channelPhysics hL H_RI_2 H_hop H_IT_1 Θ ≠ 0 ∧
       channelWidelyUsed hL H_RI_2 H_hop H_IT_1 Θ ≠ 0 ∧
       channelPhysics hL H_RI_2 H_hop H_IT_1 Θ ≠
         channelWidelyUsed hL H_RI_2 H_hop H_IT_1 Θ) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h_RI : Ω → Fin 2 → ℂ) (H_21 : Ω → Matrix (Fin 2) (Fin 2) ℂ) (h_IT : Ω → Fin 2 → ℂ),
        Measurable h_RI ∧ Measurable H_21 ∧ Measurable h_IT ∧
        IndepFun h_RI (fun ω ↦ (H_21 ω, h_IT ω)) P ∧
        IndepFun H_21 h_IT P ∧
        IndepFun (fun ω ↦ (h_RI ω, h_IT ω)) H_21 P ∧
        (∀ i, Integrable (fun ω ↦ ‖h_RI ω i‖ ^ 2) P) ∧
        (∀ j, Integrable (fun ω ↦ ‖h_IT ω j‖ ^ 2) P) ∧
        (∀ i j, Integrable (fun ω ↦ ‖H_21 ω i j‖ ^ 2) P) ∧
        Integrable (fun ω ↦ ‖H_21 ω‖ ^ 2) P ∧
        (∀ p q : Fin 2 × Fin 2, p ≠ q →
          Integrable (fun ω ↦ ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
            star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re) P) ∧
        (∀ p q : Fin 2 × Fin 2, p ≠ q →
          ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
            star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0) ∧
        (∀ i j, ∫ ω, ‖h_RI ω i‖ ^ 2 ∂P = ∫ ω, ‖h_RI ω j‖ ^ 2 ∂P) ∧
        (∀ i j, ∫ ω, ‖h_IT ω i‖ ^ 2 ∂P = ∫ ω, ‖h_IT ω j‖ ^ 2 ∂P) ∧
        0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ∂P ∧
        0 < ∫ ω, ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ∂P ∧
        0 < meanSquaredSingularValue P H_21 ⟨0, by decide⟩ ∧
        0 < meanSquaredSingularValue P H_21 ⟨1, by decide⟩ ∧
        1 / (2 : ℝ) ^ 2 < scatteringStrength P h_RI H_21 h_IT := by
  let Z₀ : ℂ := 50
  let θ_X : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let H_RI_2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H_hop : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let H_IT_1 : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hZ₀_ne : Z₀ ≠ 0 := by norm_num [Z₀]
  have hZ0 (ℓ : Fin 2) : Complex.I • Matrix.diagonal (fun k : Fin 2 ↦ (θ_X ℓ k : ℂ)) = 0 := by
    ext i j; simp [θ_X]
  have hReact : ∀ ℓ : Fin 2,
      let Z_I := Complex.I • Matrix.diagonal (fun k ↦ (θ_X ℓ k : ℂ))
      IsUnit (Z_I + Z₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      scatteringMatrix Z₀ Z_I ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    intro ℓ; dsimp only; rw [hZ0 ℓ, zero_add]
    refine ⟨⟨⟨Z₀ • 1, Z₀⁻¹ • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hZ₀_ne,
        one_smul, Matrix.one_mul],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hZ₀_ne,
        one_smul, Matrix.one_mul]⟩, rfl⟩, ?_⟩
    rw [scatteringMatrix_zero_eq_neg_one Z₀ hZ₀_ne, Matrix.mem_unitaryGroup_iff]
    simp
  have hChannels :
      (let Θ := fun ℓ : Fin 2 ↦
          scatteringMatrix Z₀ (Complex.I • Matrix.diagonal (fun k ↦ (θ_X ℓ k : ℂ)))
       let hL : 1 ≤ 2 := by decide
       channelPhysics hL H_RI_2 H_hop H_IT_1 Θ ≠ 0 ∧
       channelWidelyUsed hL H_RI_2 H_hop H_IT_1 Θ ≠ 0 ∧
       channelPhysics hL H_RI_2 H_hop H_IT_1 Θ ≠
         channelWidelyUsed hL H_RI_2 H_hop H_IT_1 Θ) := by
    dsimp only
    have hΘ : (fun ℓ : Fin 2 ↦
        scatteringMatrix Z₀ (Complex.I • Matrix.diagonal (fun k ↦ (θ_X ℓ k : ℂ)))) =
        fun _ ↦ (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext ℓ i j; rw [hZ0 ℓ, scatteringMatrix_zero_eq_neg_one Z₀ hZ₀_ne]
    rw [hΘ]
    have hP : channelPhysics (by decide : 1 ≤ 2) H_RI_2 H_hop H_IT_1
        (fun _ ↦ (-1 : Matrix (Fin 2) (Fin 2) ℂ)) = 4 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [channelPhysics_def]
      have hdesc : descProd (fun p ↦ if hp : p < 2 - 1 then
          H_hop ⟨p, hp⟩ * ((-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) else 1) 0 (2 - 1) =
          -(2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have hdp := descProd_one (fun p ↦ if hp : p < 2 - 1 then
          H_hop ⟨p, hp⟩ * ((-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) else 1) 0
        change descProd (fun p ↦ if hp : p < 2 - 1 then
          H_hop ⟨p, hp⟩ * ((-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) else 1) 0 1 = _
        rw [hdp, dite_eq_left (by decide)]
        ext i j
        simp only [H_hop, Matrix.one_mul, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hdesc]; ext i j; simp only [H_RI_2, H_IT_1, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.one_apply]
      split_ifs <;> ring
    have hW : channelWidelyUsed (by decide : 1 ≤ 2) H_RI_2 H_hop H_IT_1
        (fun _ ↦ (-1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [channelWidelyUsed_def]
      have hdp := descProd_one (fun p ↦ if hp : p < 2 - 1 then
        H_hop ⟨p, hp⟩ * (-1 : Matrix (Fin 2) (Fin 2) ℂ) else 1) 0
      change H_RI_2 * (-1) * descProd (fun p ↦ if hp : p < 2 - 1 then
        H_hop ⟨p, hp⟩ * (-1 : Matrix (Fin 2) (Fin 2) ℂ) else 1) 0 1 * H_IT_1 = _
      rw [hdp, dite_eq_left (by decide)]
      simp [H_RI_2, H_hop, H_IT_1]
    rw [hP, hW]
    refine ⟨?_, one_ne_zero, ?_⟩ <;> intro h <;>
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h <;> norm_num at h00
  let μVec : Measure (Fin 2 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let P : Measure ((Fin 2 → ℂ) × (Fin 2 → ℂ)) := μVec.prod μVec
  have hProb : IsProbabilityMeasure P := inferInstance
  let h_RI : (Fin 2 → ℂ) × (Fin 2 → ℂ) → Fin 2 → ℂ := Prod.fst
  let H_21 : (Fin 2 → ℂ) × (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let h_IT : (Fin 2 → ℂ) × (Fin 2 → ℂ) → Fin 2 → ℂ := Prod.snd
  have hmRI : Measurable h_RI := measurable_fst
  have hmH : Measurable H_21 := measurable_const
  have hmIT : Measurable h_IT := measurable_snd
  have hIndepPair : IndepFun h_RI h_IT P := indepFun_prod measurable_id measurable_id
  have hIndepRI_rest : IndepFun h_RI (fun ω ↦ (H_21 ω, h_IT ω)) P :=
    hIndepPair.comp measurable_id (measurable_const.prodMk measurable_id)
  have hIndepH_IT : IndepFun H_21 h_IT P := indepFun_const_left (1 : Matrix (Fin 2) (Fin 2) ℂ) h_IT
  have hIndepVecs : IndepFun (fun ω ↦ (h_RI ω, h_IT ω)) H_21 P :=
    indepFun_const_right (fun ω ↦ (h_RI ω, h_IT ω)) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hInt_pull {f : (Fin 2 → ℂ) × (Fin 2 → ℂ) → Fin 2 → ℂ} (hf : Measurable f)
      (hmap : P.map f = μVec) (i : Fin 2) : Integrable (fun ω ↦ ‖f ω i‖ ^ 2) P := by
    have h0 : Integrable (fun z : Fin 2 → ℂ ↦ ‖z i‖ ^ 2) μVec := by
      simpa only [Pi.zero_apply, sub_zero] using
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
          (0 : Fin 2 → ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) i
    rw [← hmap] at h0
    exact (integrable_map_measure
      ((measurable_pi_apply i).norm.pow_const 2).aestronglyMeasurable hf.aemeasurable).mp h0
  have hIntRI_entry (i : Fin 2) : Integrable (fun ω ↦ ‖h_RI ω i‖ ^ 2) P :=
    hInt_pull measurable_fst (measurePreserving_fst (μ := μVec) (ν := μVec)).map_eq i
  have hIntIT_entry (j : Fin 2) : Integrable (fun ω ↦ ‖h_IT ω j‖ ^ 2) P :=
    hInt_pull measurable_snd (measurePreserving_snd (μ := μVec) (ν := μVec)).map_eq j
  have hIntH_entry (i j : Fin 2) : Integrable (fun ω ↦ ‖H_21 ω i j‖ ^ 2) P := by
    change Integrable (fun _ ↦ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ^ 2) P
    exact integrable_const _
  have hIndep_pull {f : (Fin 2 → ℂ) × (Fin 2 → ℂ) → Fin 2 → ℂ} (hf : Measurable f)
      (hmap : P.map f = μVec) : iIndepFun (fun i ω ↦ f ω i) P := by
    have h0 : iIndepFun (fun i (z : Fin 2 → ℂ) ↦ z i) μVec := complexGaussian_entries_iIndepFun 2
    rw [← hmap] at h0
    change iIndepFun (fun (i : Fin 2) ↦ (fun z : Fin 2 → ℂ ↦ z i) ∘ f) P
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ ((measurable_pi_apply i).comp hf).aemeasurable) (μ := P)]
    have h_iff0 := (iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ (measurable_pi_apply i).aemeasurable) (μ := P.map f)).mp h0
    have h1 : P.map (fun ω i ↦ ((fun z : Fin 2 → ℂ ↦ z i) ∘ f) ω) =
        (P.map f).map (fun z i ↦ z i) :=
      (Measure.map_map (measurable_pi_iff.mpr measurable_pi_apply) hf).symm
    have h2 (i : Fin 2) : P.map ((fun z : Fin 2 → ℂ ↦ z i) ∘ f) =
        (P.map f).map (fun z ↦ z i) :=
      (Measure.map_map (measurable_pi_apply i) hf).symm
    rw [h1]; simp_rw [h2]; exact h_iff0
  have hZero_coord (i : Fin 2) : ∫ z, z i ∂μVec = 0 := by
    have h1 := TauCeti.Probability.integral_id_properComplexGaussianMeasure
      (0 : Fin 2 → ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hproj : ∫ z, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i) z ∂μVec =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i) (∫ z, z ∂μVec) :=
      ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id
    rw [h1] at hproj
    exact hproj
  have hZeroRI (i : Fin 2) : ∫ ω, h_RI ω i ∂P = 0 := by
    have h := integral_fun_fst (μ := μVec) (ν := μVec) (fun z : Fin 2 → ℂ ↦ z i)
    rw [hZero_coord, smul_zero] at h; exact h
  have hZeroIT (j : Fin 2) : ∫ ω, h_IT ω j ∂P = 0 := by
    have h := integral_fun_snd (μ := μVec) (ν := μVec) (fun z : Fin 2 → ℂ ↦ z j)
    rw [hZero_coord, smul_zero] at h; exact h
  have hIntCross (p q : Fin 2 × Fin 2) (_ : p ≠ q) :
      Integrable (fun ω ↦ ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re) P := by
    have hm_RIi (c : Fin 2) : MemLp (fun ω ↦ h_RI ω c) 2 P :=
      (memLp_two_iff_integrable_sq_norm
        ((measurable_pi_apply c).comp hmRI).aestronglyMeasurable).mpr (hIntRI_entry c)
    have hm_ITj (c : Fin 2) : MemLp (fun ω ↦ h_IT ω c) 2 P :=
      (memLp_two_iff_integrable_sq_norm
        ((measurable_pi_apply c).comp hmIT).aestronglyMeasurable).mpr (hIntIT_entry c)
    have hmStar : Measurable (star : ℂ → ℂ) := continuous_star.measurable
    have hm1 : Measurable (fun u : Fin 2 → ℂ ↦ u p.1 * star (u q.1)) :=
      (measurable_pi_apply p.1).mul (hmStar.comp (measurable_pi_apply q.1))
    have hm2 : Measurable (fun v : Fin 2 → ℂ ↦ v p.2 * star (v q.2)) :=
      (measurable_pi_apply p.2).mul (hmStar.comp (measurable_pi_apply q.2))
    have hrewrite : (fun ω ↦ (h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)) =
        fun ω ↦ ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2 *
          star ((1 : Matrix (Fin 2) (Fin 2) ℂ) q.1 q.2)) *
          ((h_RI ω p.1 * star (h_RI ω q.1)) * (h_IT ω p.2 * star (h_IT ω q.2))) := by
      ext ω; simp [H_21, star_mul]; ring
    exact (hrewrite ▸ (((hIndepPair.comp hm1 hm2).integrable_mul
      ((hm_RIi p.1).integrable_mul (hm_RIi q.1).star)
      ((hm_ITj p.2).integrable_mul (hm_ITj q.2).star)).const_mul _)).re
  have hUncorr (p q : Fin 2 × Fin 2) (hpq : p ≠ q) :
      ∫ ω, ((h_RI ω p.1 * H_21 ω p.1 p.2 * h_IT ω p.2) *
        star (h_RI ω q.1 * H_21 ω q.1 q.2 * h_IT ω q.2)).re ∂P = 0 :=
    integral_crossTerm_eq_zero_of_indep P h_RI H_21 h_IT hmRI hmH hmIT
      hIndepVecs hIndepPair
      (hIndep_pull measurable_fst (measurePreserving_fst (μ := μVec) (ν := μVec)).map_eq)
      (hIndep_pull measurable_snd (measurePreserving_snd (μ := μVec) (ν := μVec)).map_eq)
      hZeroRI hZeroIT
      (fun i j i' j' ↦ by
        change Integrable (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) i j *
          star ((1 : Matrix (Fin 2) (Fin 2) ℂ) i' j')) P
        exact integrable_const _)
      hIntRI_entry hIntIT_entry hpq
  have hMean_coord (i : Fin 2) : ∫ z, ‖z i‖ ^ 2 ∂μVec = 1 := by
    have h1 := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 2 → ℂ) (hC := (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)) i
    simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] using h1
  have hMeanRI (i : Fin 2) : ∫ ω, ‖h_RI ω i‖ ^ 2 ∂P = 1 := by
    have h := integral_fun_fst (μ := μVec) (ν := μVec) (fun z : Fin 2 → ℂ ↦ ‖z i‖ ^ 2)
    rw [hMean_coord, probReal_univ, smul_eq_mul, mul_one] at h; exact h
  have hMeanIT (j : Fin 2) : ∫ ω, ‖h_IT ω j‖ ^ 2 ∂P = 1 := by
    have h := integral_fun_snd (μ := μVec) (ν := μVec) (fun z : Fin 2 → ℂ ↦ ‖z j‖ ^ 2)
    rw [hMean_coord, probReal_univ, smul_eq_mul, mul_one] at h; exact h
  have hIdentRI : ∀ i j, ∫ ω, ‖h_RI ω i‖ ^ 2 ∂P = ∫ ω, ‖h_RI ω j‖ ^ 2 ∂P :=
    fun i j ↦ by rw [hMeanRI i, hMeanRI j]
  have hIdentIT : ∀ i j, ∫ ω, ‖h_IT ω i‖ ^ 2 ∂P = ∫ ω, ‖h_IT ω j‖ ^ 2 ∂P :=
    fun i j ↦ by rw [hMeanIT i, hMeanIT j]
  have hPosRI : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_RI ω) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ∂P := by
    rw [integral_euclideanNorm_sq_eq_natCast_mul hIntRI_entry hIdentRI 0, hMeanRI 0]; norm_num
  have hPosIT : 0 < ∫ ω, ‖(WithLp.toLp 2 (h_IT ω) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ∂P := by
    rw [integral_euclideanNorm_sq_eq_natCast_mul hIntIT_entry hIdentIT 0, hMeanIT 0]; norm_num
  have hSingOne (k : Fin 2) : matrixSingularValue (1 : Matrix (Fin 2) (Fin 2) ℂ) k = 1 :=
    Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun _ _ _ ↦ le_rfl) 1 1 (by simp) k
  have hPosSing0 : 0 < meanSquaredSingularValue P H_21 ⟨0, by decide⟩ := by
    rw [meanSquaredSingularValue_def]; simp [H_21, hSingOne]
  have hPosSing1 : 0 < meanSquaredSingularValue P H_21 ⟨1, by decide⟩ := by
    rw [meanSquaredSingularValue_def]; simp [H_21, hSingOne]
  have hStrict : 1 / (2 : ℝ) ^ 2 < scatteringStrength P h_RI H_21 h_IT :=
    one_div_sq_lt_scatteringStrength_of_pos_second_singularValue P le_rfl h_RI H_21 h_IT
      hmRI hmH hmIT hIndepRI_rest hIndepH_IT hIndepVecs hIntRI_entry hIntIT_entry hIntH_entry
      hIntCross hUncorr hIdentRI hIdentIT hPosRI hPosIT hPosSing0 hPosSing1
  have hIntH_op : Integrable (fun ω ↦ ‖H_21 ω‖ ^ 2) P := by
    change Integrable (fun _ ↦ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2) P; exact integrable_const _
  exact ⟨Z₀, θ_X, H_RI_2, H_hop, H_IT_1, rfl, hReact, hChannels,
    ((Fin 2 → ℂ) × (Fin 2 → ℂ)), inferInstance, P, hProb, h_RI, H_21, h_IT,
    hmRI, hmH, hmIT, hIndepRI_rest, hIndepH_IT, hIndepVecs,
    hIntRI_entry, hIntIT_entry, hIntH_entry, hIntH_op, hIntCross, hUncorr,
    hIdentRI, hIdentIT, hPosRI, hPosIT, hPosSing0, hPosSing1, hStrict⟩

end NonVacuity

end Papers.arxiv_2411_06309
