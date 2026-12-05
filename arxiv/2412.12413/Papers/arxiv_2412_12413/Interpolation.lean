module

public import PaperLib.LinearAlgebra.QuantumInformation.SubspaceSuboptimality
public import Mathlib.Analysis.Complex.Hadamard
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Complex Interpolation and Fourth-Power Norm Bounds for Weighted Projective Measurements

Formalization of the complex interpolation argument extracting fourth-power operator-norm weights
from weighted projective measurements on finite-dimensional Hilbert spaces, proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2412_12413.spectralImagPow`,
  `Papers.arxiv_2412_12413.spectralPosImagPowEquiv`: spectral imaginary powers
  $|K|^{-\mathrm{i} t}$ of a symmetric operator $K$ and the associated unitary equivalences when
  $K$ is strictly positive.
- `Papers.arxiv_2412_12413.exists_probMeasure_unitary_integral_conj`: Cauchy-measure unitary
  integral representation $K A K = \int_{\mathbb{R}} |K|^{-\mathrm{i} t} D A D
  |K|^{-\mathrm{i} t}\,\mathrm{d}\mu(t)$ for symmetric contractions $K$ with $\|K\|_{\mathrm{op}}
  \le 1$.
- `Papers.arxiv_2412_12413.hadamard_three_lines_unitStrip`,
  `Papers.arxiv_2412_12413.hadamard_three_lines_strip_two`: Hadamard's three-lines theorem on
  the unit vertical strip and its width-$2$ strip specialization $|\Psi(1)| \le \max(M_0, M_2)$.
- `Papers.arxiv_2412_12413.exists_pm_re_trace_max`,
  `Papers.arxiv_2412_12413.exists_pm_re_trace_weightedPM_le_of_isPositive`,
  `Papers.arxiv_2412_12413.exists_pm_re_trace_weightedPM_le`,
  `Papers.arxiv_2412_12413.exists_pm_re_trace_weightedPM_le_subspace`: compactness attainment for
  rank-one projective measurements and fourth-power operator-norm extraction
  $\mathrm{Re}\,\mathrm{Tr}(\sigma \mathcal{Q}_L[\eta]) \le \|L\|_{\mathrm{op}}^4
  \mathrm{Re}\,\mathrm{Tr}(\sigma \mathcal{Z}[\eta])$.

## Source correspondence

- Source TeX: `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex` in
  `arXiv:2412.12413`:
  - `\label{lemma:integral_representation_conjugation}`: `spectralImagPow`,
    `spectralPosImagPowEquiv`, `exists_probMeasure_unitary_integral_conj`
  - `\label{lemma:hadamard_three_lines}`: `hadamard_three_lines_unitStrip`,
    `hadamard_three_lines_strip_two`
  - `\label{lem:inequality_bound_norm_fourth}`: `exists_pm_re_trace_max`,
    `exists_pm_re_trace_weightedPM_le_of_isPositive`, `exists_pm_re_trace_weightedPM_le`,
    `exists_pm_re_trace_weightedPM_le_subspace`

## Formalization Notes

In the source statement of Hadamard's three-lines theorem (`\label{lemma:hadamard_three_lines}` in
`arXiv:2412.12413v1`), the exponents $\mathrm{Re}(z)$ and $1 - \mathrm{Re}(z)$ on $M_0$ and $M_1$
are transposed in the printed display; `hadamard_three_lines_unitStrip` formalizes the standard
bound $M_0^{1 - \mathrm{Re}(z)} M_1^{\mathrm{Re}(z)}$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Module ProbabilityTheory QuantumInformation
open scoped ComplexConjugate ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2412_12413

/-! ### Spectral Diagonal Operators and Imaginary Powers -/

section SpectralDiagonal

private def diagOnBasis {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Fintype ι]
    (b : OrthonormalBasis ι ℂ S) (w : ι → ℂ) : S →ₗ[ℂ] S :=
  ∑ i, w i • (InnerProductSpace.rankOne ℂ (b i) (b i) : S →ₗ[ℂ] S)

private lemma diagOnBasis_apply {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) (w : ι → ℂ) (x : S) :
    diagOnBasis b w x = ∑ i, (w i * ⟪b i, x⟫_ℂ) • b i := by
  simp only [diagOnBasis, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, smul_smul]

private lemma diagOnBasis_basis {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) (w : ι → ℂ) (j : ι) :
    diagOnBasis b w (b j) = w j • b j := by
  classical
  rw [diagOnBasis_apply, Finset.sum_eq_single j]
  · simp [b.orthonormal.1 j]
  · intro i _ hij; simp [b.orthonormal.2 hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma diagOnBasis_mul {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) (w₁ w₂ : ι → ℂ) :
    diagOnBasis b w₁ * diagOnBasis b w₂ = diagOnBasis b (fun i ↦ w₁ i * w₂ i) := by
  refine b.toBasis.ext fun j ↦ ?_
  change diagOnBasis b w₁ (diagOnBasis b w₂ (b j)) = diagOnBasis b (fun i ↦ w₁ i * w₂ i) (b j)
  rw [diagOnBasis_basis, map_smul, diagOnBasis_basis, diagOnBasis_basis, smul_smul, mul_comm]

private lemma diagOnBasis_one {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) : diagOnBasis b (fun _ ↦ 1) = 1 := by
  refine b.toBasis.ext fun j ↦ ?_; simp [diagOnBasis_basis]

private lemma diagOnBasis_adjoint {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Fintype ι] (b : OrthonormalBasis ι ℂ S) (w : ι → ℂ) :
    LinearMap.adjoint (diagOnBasis b w) = diagOnBasis b (fun i ↦ star (w i)) := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  change ⟪y, LinearMap.adjoint (diagOnBasis b w) x⟫_ℂ =
    ⟪y, diagOnBasis b (fun i ↦ star (w i)) x⟫_ℂ
  rw [LinearMap.adjoint_inner_right]
  simp only [diagOnBasis_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    map_mul, inner_conj_symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def]; ring

private lemma diagOnBasis_isSymmetric_of_real {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Fintype ι]
    (b : OrthonormalBasis ι ℂ S) (r : ι → ℝ) :
    (diagOnBasis b (fun i ↦ (r i : ℂ))).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', diagOnBasis_adjoint]
  simp

private lemma diagOnBasis_isPositive_of_nonneg {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Fintype ι]
    (b : OrthonormalBasis ι ℂ S) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    (diagOnBasis b (fun i ↦ (r i : ℂ))).IsPositive := by
  refine ⟨diagOnBasis_isSymmetric_of_real b r, fun x ↦ ?_⟩
  simp only [diagOnBasis_apply, sum_inner, inner_smul_left, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [show (starRingEnd ℂ) (↑(r i) * ⟪b i, x⟫_ℂ) * ⟪b i, x⟫_ℂ =
      ((r i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) from by
    rw [map_mul, Complex.conj_ofReal, mul_assoc, RCLike.conj_mul]; push_cast; rfl]
  change 0 ≤ ((r i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ).re
  rw [Complex.ofReal_re]; exact mul_nonneg (hr i) (sq_nonneg _)

private lemma diagOnBasis_eigenvalues {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) :
    K = diagOnBasis (hK.eigenvectorBasis rfl) (fun i ↦ (hK.eigenvalues rfl i : ℂ)) := by
  refine (hK.eigenvectorBasis rfl).toBasis.ext fun j ↦ ?_
  change K (hK.eigenvectorBasis rfl j) =
    diagOnBasis (hK.eigenvectorBasis rfl) (fun i ↦ (hK.eigenvalues rfl i : ℂ))
      (hK.eigenvectorBasis rfl j)
  rw [diagOnBasis_basis]; convert hK.apply_eigenvectorBasis rfl j

private lemma norm_sq_eq_sum_inner_basis {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [Fintype ι] (b : OrthonormalBasis ι ℂ S) (y : S) :
    ‖y‖ ^ 2 = ∑ i, ‖⟪b i, y⟫_ℂ‖ ^ 2 := by
  rw [← b.repr.norm_map y, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [b.repr_apply_apply]

private lemma norm_diagOnBasis_sq {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) (w : ι → ℂ) (x : S) :
    ‖diagOnBasis b w x‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  classical
  rw [norm_sq_eq_sum_inner_basis b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ⟪b i, diagOnBasis b w x⟫_ℂ = w i * ⟪b i, x⟫_ℂ := by
    simp only [diagOnBasis_apply, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · simp [b.orthonormal.1 i]
    · intro j _ hij; simp [b.orthonormal.2 hij.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hinner, norm_mul, mul_pow]

private lemma opNorm_diagOnBasis_le_one {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Fintype ι]
    (b : OrthonormalBasis ι ℂ S) {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖(diagOnBasis b w).toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖diagOnBasis b w x‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [norm_diagOnBasis_sq, norm_sq_eq_sum_inner_basis b x]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa using mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg (w i), hw i] : ‖w i‖ ^ 2 ≤ 1) (sq_nonneg ‖⟪b i, x⟫_ℂ‖)

private lemma diagOnBasis_conj_mul {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) {w : ι → ℂ} (hw : ∀ i, ‖w i‖ = 1) :
    diagOnBasis b (fun i ↦ star (w i)) * diagOnBasis b w = 1 := by
  rw [diagOnBasis_mul, ← diagOnBasis_one b]; congr 1; ext i
  rw [RCLike.star_def, RCLike.conj_mul, hw i]; simp

private lemma diagOnBasis_mul_conj {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) {w : ι → ℂ} (hw : ∀ i, ‖w i‖ = 1) :
    diagOnBasis b w * diagOnBasis b (fun i ↦ star (w i)) = 1 := by
  rw [diagOnBasis_mul, ← diagOnBasis_one b]; congr 1; ext i
  rw [RCLike.star_def, mul_comm, RCLike.conj_mul, hw i]; simp

private def equivOfDiagOnBasis {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) {w : ι → ℂ}
    (hw : ∀ i, ‖w i‖ = 1) : S ≃ₗᵢ[ℂ] S where
  toLinearMap := diagOnBasis b w
  invFun := diagOnBasis b (fun i ↦ star (w i))
  left_inv x := DFunLike.congr_fun (diagOnBasis_conj_mul b hw) x
  right_inv x := DFunLike.congr_fun (diagOnBasis_mul_conj b hw) x
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖diagOnBasis b w x‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_diagOnBasis_sq, norm_sq_eq_sum_inner_basis b x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hw i]; simp

end SpectralDiagonal

section SpectralImagPow

/-- Spectral imaginary power $|K|^{-\mathrm{i} t}$ of a symmetric operator $K$ on a
finite-dimensional complex inner product space, vanishing on $\ker K$. -/
def spectralImagPow {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) (t : ℝ) : S →ₗ[ℂ] S :=
  ∑ i, (if (0 : ℝ) < |hK.eigenvalues rfl i|
      then ((|hK.eigenvalues rfl i| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) else 0) •
    (InnerProductSpace.rankOne ℂ (hK.eigenvectorBasis rfl i) (hK.eigenvectorBasis rfl i) :
      S →ₗ[ℂ] S)

/-- Definitional equation for `spectralImagPow`. -/
theorem spectralImagPow_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) (t : ℝ) :
    spectralImagPow hK t =
      ∑ i, (if (0 : ℝ) < |hK.eigenvalues rfl i|
          then ((|hK.eigenvalues rfl i| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) else 0) •
        (InnerProductSpace.rankOne ℂ
          (hK.eigenvectorBasis rfl i) (hK.eigenvectorBasis rfl i) : S →ₗ[ℂ] S) := rfl

private lemma spectralImagPow_eq_diagOnBasis {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S}
    (hK : K.IsSymmetric) (t : ℝ) :
    spectralImagPow hK t = diagOnBasis (hK.eigenvectorBasis rfl) (fun i ↦
      if (0 : ℝ) < |hK.eigenvalues rfl i|
      then ((|hK.eigenvalues rfl i| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) else 0) := rfl

/-- Pointwise evaluation of `spectralImagPow` in the eigenbasis of $K$. -/
@[simp, grind =]
theorem spectralImagPow_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) (t : ℝ) (x : S) :
    spectralImagPow hK t x =
      ∑ i, ((if (0 : ℝ) < |hK.eigenvalues rfl i|
          then ((|hK.eigenvalues rfl i| : ℝ) : ℂ) ^ (-((t : ℂ) * Complex.I)) else 0) *
        ⟪hK.eigenvectorBasis rfl i, x⟫_ℂ) • hK.eigenvectorBasis rfl i := by
  rw [spectralImagPow_eq_diagOnBasis, diagOnBasis_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [neg_mul]

/-- Action of `spectralImagPow` on eigenvectors of $K$. -/
theorem spectralImagPow_eigenvectorBasis {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric)
    (t : ℝ) (i : Fin (Module.finrank ℂ S)) :
    spectralImagPow hK t (hK.eigenvectorBasis rfl i) =
      (if (0 : ℝ) < |hK.eigenvalues rfl i|
        then ((|hK.eigenvalues rfl i| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) else 0) •
        hK.eigenvectorBasis rfl i := by
  rw [spectralImagPow_eq_diagOnBasis, diagOnBasis_basis]

private lemma norm_cpow_neg_mul_I {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]; simp [Real.rpow_zero]

private lemma conj_cpow_neg_mul_I {r : ℝ} (hr : 0 < r) (t : ℝ) :
    star ((r : ℂ) ^ (-(t : ℂ) * Complex.I)) = (r : ℂ) ^ (-((-t : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    RCLike.star_def, ← Complex.exp_conj]
  congr 1; rw [← Complex.ofReal_log hr.le]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

/-- The adjoint of `spectralImagPow hK t` equals `spectralImagPow hK (-t)`. -/
@[simp, grind =]
theorem spectralImagPow_adjoint {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) (t : ℝ) :
    LinearMap.adjoint (spectralImagPow hK t) = spectralImagPow hK (-t) := by
  rw [spectralImagPow_eq_diagOnBasis, diagOnBasis_adjoint, spectralImagPow_eq_diagOnBasis]
  congr 1; ext i; split_ifs with hi
  · exact conj_cpow_neg_mul_I hi t
  · simp

/-- Operator norm bound `‖(spectralImagPow hK t).toContinuousLinearMap‖ ≤ 1`. -/
theorem opNorm_spectralImagPow_le_one {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) (t : ℝ) :
    ‖(spectralImagPow hK t).toContinuousLinearMap‖ ≤ 1 := by
  rw [spectralImagPow_eq_diagOnBasis]
  refine opNorm_diagOnBasis_le_one _ fun i ↦ ?_
  split_ifs with hi
  · rw [norm_cpow_neg_mul_I hi t]
  · simp

/-- When all eigenvalues of $K$ are nonzero, `spectralImagPow hK t` is unitary. -/
theorem spectralImagPow_mul_adjoint_of_ne_zero {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric)
    (hne : ∀ i, hK.eigenvalues rfl i ≠ 0) (t : ℝ) :
    spectralImagPow hK t * LinearMap.adjoint (spectralImagPow hK t) = 1 := by
  rw [spectralImagPow_eq_diagOnBasis, diagOnBasis_adjoint, diagOnBasis_mul,
    ← diagOnBasis_one (hK.eigenvectorBasis rfl)]
  congr 1; ext i
  have hi : (0 : ℝ) < |hK.eigenvalues rfl i| := abs_pos.mpr (hne i)
  rw [ite_eq_left hi, RCLike.star_def, mul_comm, RCLike.conj_mul, norm_cpow_neg_mul_I hi t]; simp

/-- Unitary equivalence $K^{-\mathrm{i} t}$ on $S$ when $K$ is symmetric with strictly positive
eigenvalues. -/
def spectralPosImagPowEquiv {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} {hK : K.IsSymmetric}
    (hpos : ∀ i, 0 < hK.eigenvalues rfl i) (t : ℝ) : S ≃ₗᵢ[ℂ] S where
  toLinearMap := spectralImagPow hK t
  invFun := spectralImagPow hK (-t)
  left_inv x := by
    have hmul : spectralImagPow hK (-t) * spectralImagPow hK t = 1 := by
      rw [← spectralImagPow_adjoint hK t, spectralImagPow_eq_diagOnBasis, diagOnBasis_adjoint]
      exact diagOnBasis_conj_mul (hK.eigenvectorBasis rfl) fun i ↦ by
        have hi : (0 : ℝ) < |hK.eigenvalues rfl i| := abs_pos.mpr (hpos i).ne'
        rw [ite_eq_left hi, norm_cpow_neg_mul_I hi t]
    exact DFunLike.congr_fun hmul x
  right_inv x := by
    have hmul := spectralImagPow_mul_adjoint_of_ne_zero hK (fun i ↦ (hpos i).ne') t
    rw [spectralImagPow_adjoint] at hmul
    exact DFunLike.congr_fun hmul x
  norm_map' x := by
    change ‖diagOnBasis (hK.eigenvectorBasis rfl) _ x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_diagOnBasis_sq,
      norm_sq_eq_sum_inner_basis (hK.eigenvectorBasis rfl) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (0 : ℝ) < |hK.eigenvalues rfl i| := abs_pos.mpr (hpos i).ne'
    rw [ite_eq_left hi, norm_cpow_neg_mul_I hi t]; ring

/-- Definitional equation for `spectralPosImagPowEquiv`. -/
theorem spectralPosImagPowEquiv_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} {hK : K.IsSymmetric}
    (hpos : ∀ i, 0 < hK.eigenvalues rfl i) (t : ℝ) :
    (spectralPosImagPowEquiv hpos t : S → S) = spectralImagPow hK t := rfl

/-- Underlying linear map of `spectralPosImagPowEquiv`. -/
@[simp, grind =]
theorem toLinearMap_spectralPosImagPowEquiv {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} {hK : K.IsSymmetric}
    (hpos : ∀ i, 0 < hK.eigenvalues rfl i) (t : ℝ) :
    (spectralPosImagPowEquiv hpos t).toLinearMap = spectralImagPow hK t := rfl

/-- Pointwise evaluation of `spectralPosImagPowEquiv`. -/
@[simp, grind =]
theorem spectralPosImagPowEquiv_apply {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} {hK : K.IsSymmetric}
    (hpos : ∀ i, 0 < hK.eigenvalues rfl i) (t : ℝ) (x : S) :
    spectralPosImagPowEquiv hpos t x = spectralImagPow hK t x := rfl

/-- Inverse evaluation of `spectralPosImagPowEquiv`. -/
@[simp, grind =]
theorem spectralPosImagPowEquiv_symm_apply {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} {hK : K.IsSymmetric}
    (hpos : ∀ i, 0 < hK.eigenvalues rfl i) (t : ℝ) (x : S) :
    (spectralPosImagPowEquiv hpos t).symm x = spectralImagPow hK (-t) x := rfl

end SpectralImagPow

/-! ### Integral Representation of Symmetric Contraction Conjugation -/

section IntegralRepresentation

private lemma abs_eigenvalue_le_opNorm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric)
    (i : Fin (Module.finrank ℂ S)) :
    |hK.eigenvalues rfl i| ≤ ‖K.toContinuousLinearMap‖ := by
  set b := hK.eigenvectorBasis rfl
  have hnorm : ‖K (b i)‖ = |hK.eigenvalues rfl i| := by
    rw [hK.apply_eigenvectorBasis rfl i, norm_smul, RCLike.norm_ofReal,
      b.orthonormal.1 i, mul_one]
  rw [← hnorm]
  simpa [b.orthonormal.1 i] using K.toContinuousLinearMap.le_opNorm (b i)

private lemma eigenvalue_nonneg_of_isPositive {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsPositive)
    (i : Fin (Module.finrank ℂ S)) :
    0 ≤ hK.isSymmetric.eigenvalues rfl i := by
  set b := hK.isSymmetric.eigenvectorBasis rfl
  have hre : 0 ≤ (⟪b i, K (b i)⟫_ℂ).re := hK.re_inner_nonneg_right (b i)
  have heig : (⟪b i, K (b i)⟫_ℂ).re = hK.isSymmetric.eigenvalues rfl i := by
    rw [hK.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    norm_num
  rwa [heig] at hre

private def signSymmOp {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) : S →ₗ[ℂ] S :=
  diagOnBasis (hK.eigenvectorBasis rfl) (fun i ↦
    if 0 ≤ hK.eigenvalues rfl i then (1 : ℂ) else -1)

private lemma signSymmOp_adjoint {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) :
    LinearMap.adjoint (signSymmOp hK) = signSymmOp hK := by
  rw [signSymmOp, diagOnBasis_adjoint]; congr 1; ext i; split_ifs <;> simp

private lemma signSymmOp_mul_self {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsSymmetric) :
    signSymmOp hK * signSymmOp hK = 1 := by
  rw [signSymmOp, diagOnBasis_mul, ← diagOnBasis_one (hK.eigenvectorBasis rfl)]
  congr 1; ext i; split_ifs <;> norm_num

private lemma signSymmOp_eq_one_of_isPositive {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S} (hK : K.IsPositive) :
    signSymmOp hK.isSymmetric = 1 := by
  rw [signSymmOp, ← diagOnBasis_one (hK.isSymmetric.eigenvectorBasis rfl)]
  congr 1; ext i; rw [ite_eq_left (eigenvalue_nonneg_of_isPositive hK i)]

private lemma integral_cauchy_charFun_pair {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (∫ t : ℝ, (a : ℂ) ^ (-(t : ℂ) * Complex.I) * (b : ℂ) ^ (-(t : ℂ) * Complex.I)
        ∂(cauchyMeasure 0 1)) = ((a * b : ℝ) : ℂ) := by
  let x : ℝ := -(Real.log a + Real.log b)
  have hx_nonneg : 0 ≤ x := by
    have := Real.log_nonpos ha0.le ha1; have := Real.log_nonpos hb0.le hb1; dsimp [x]; linarith
  have hfn : (fun t : ℝ ↦ (a : ℂ) ^ (-(t : ℂ) * Complex.I) * (b : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp ((x : ℂ) * t * Complex.I) := by
    ext t
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne'),
      ← Complex.exp_add, ← Complex.ofReal_log ha0.le, ← Complex.ofReal_log hb0.le]
    congr 1; simp only [x, Complex.ofReal_neg, Complex.ofReal_add]; ring
  rw [hfn, ← charFun_apply_real (μ := cauchyMeasure 0 1) x,
    TauCeti.Probability.charFun_cauchyMeasure]
  simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one, one_mul,
    abs_of_nonneg hx_nonneg, x]
  rw [zero_mul, zero_sub, Complex.ofReal_neg, neg_neg, Complex.ofReal_add, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log ha0, ← Complex.ofReal_exp, Real.exp_log hb0,
    ← Complex.ofReal_mul]

private lemma integrable_diagOnBasis_sandwich_cauchyMeasure {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Fintype ι] [CompleteSpace S]
    (b : OrthonormalBasis ι ℂ S) {f : ℝ → ι → ℂ} (hf_cont : ∀ i, Continuous (fun t ↦ f t i))
    (hf_norm : ∀ t i, ‖f t i‖ ≤ 1) (X : S →ₗ[ℂ] S) :
    Integrable (fun t : ℝ ↦ (diagOnBasis b (f t) * X * diagOnBasis b (f t)).toContinuousLinearMap)
      (cauchyMeasure 0 1) := by
  let E : ι → S →L[ℂ] S :=
    fun k ↦ (InnerProductSpace.rankOne ℂ (b k) (b k) : S →ₗ[ℂ] S).toContinuousLinearMap
  let Wclm : ℝ → S →L[ℂ] S := fun t ↦ ∑ k, f t k • E k
  have hW : ∀ t, Wclm t = (diagOnBasis b (f t)).toContinuousLinearMap := fun t ↦ by
    ext y; simp [Wclm, diagOnBasis, E]
  have hfn_eq :
      (fun t : ℝ ↦ (diagOnBasis b (f t) * X * diagOnBasis b (f t)).toContinuousLinearMap) =
      fun t : ℝ ↦ Wclm t * X.toContinuousLinearMap * Wclm t := by
    ext t x; rw [hW t]; rfl
  rw [hfn_eq]
  have hcont_W : Continuous Wclm :=
    continuous_finsetSum Finset.univ fun k _ ↦ (hf_cont k).smul continuous_const
  refine Integrable.of_bound ((hcont_W.mul continuous_const).mul hcont_W).aestronglyMeasurable
    ‖X.toContinuousLinearMap‖ (ae_of_all _ fun t ↦ ?_)
  have hW_norm : ‖Wclm t‖ ≤ 1 := by rw [hW t]; exact opNorm_diagOnBasis_le_one b (hf_norm t)
  calc ‖Wclm t * X.toContinuousLinearMap * Wclm t‖
      ≤ ‖Wclm t * X.toContinuousLinearMap‖ * ‖Wclm t‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖Wclm t‖ * ‖X.toContinuousLinearMap‖) * ‖Wclm t‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖X.toContinuousLinearMap‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hW_norm (norm_nonneg _)) hW_norm
          (norm_nonneg _) (by positivity)
    _ = ‖X.toContinuousLinearMap‖ := by ring

private lemma integral_diagOnBasis_cauchyMeasure {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S)
    {ν : Fin (Module.finrank ℂ S) → ℝ} (hν : ∀ i, |ν i| ≤ 1) (A : S →ₗ[ℂ] S) :
    diagOnBasis b (fun i ↦ (ν i : ℂ)) * A * diagOnBasis b (fun i ↦ (ν i : ℂ)) =
      (∫ t : ℝ,
        (diagOnBasis b (fun i ↦
          if (0 : ℝ) < |ν i| then ((|ν i| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) else 0) *
        (diagOnBasis b (fun i ↦ if 0 ≤ ν i then (1 : ℂ) else -1) * A *
          diagOnBasis b (fun i ↦ if 0 ≤ ν i then (1 : ℂ) else -1)) *
        diagOnBasis b (fun i ↦ if (0 : ℝ) < |ν i|
          then ((|ν i| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) else 0)).toContinuousLinearMap
        ∂(cauchyMeasure 0 1)).toLinearMap := by
  let _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  let Q : Fin (Module.finrank ℂ S) → Fin (Module.finrank ℂ S) → (S →L[ℂ] S) := fun i j ↦
    ((InnerProductSpace.rankOne ℂ (b i) (b i) : S →ₗ[ℂ] S) * A *
      (InnerProductSpace.rankOne ℂ (b j) (b j) : S →ₗ[ℂ] S)).toContinuousLinearMap
  let d : Fin (Module.finrank ℂ S) → ℂ := fun i ↦ if 0 ≤ ν i then 1 else -1
  let f : ℝ → Fin (Module.finrank ℂ S) → ℂ := fun t i ↦
    if (0 : ℝ) < |ν i| then ((|ν i| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) else 0
  have hexp : ∀ u v : Fin (Module.finrank ℂ S) → ℂ,
      (diagOnBasis b u * A * diagOnBasis b v).toContinuousLinearMap =
        ∑ i, ∑ j, (u i * v j) • Q i j := fun u v ↦ by
    have h1 : diagOnBasis b u * A * diagOnBasis b v =
        ∑ i, ∑ j, (u i * v j) • ((InnerProductSpace.rankOne ℂ (b i) (b i) : S →ₗ[ℂ] S) * A *
          (InnerProductSpace.rankOne ℂ (b j) (b j) : S →ₗ[ℂ] S)) := by
      simp only [diagOnBasis, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (v j) (u i)]
    rw [h1]; simp only [map_sum, map_smul]; rfl
  have hRHS_eq : ∀ t : ℝ,
      (diagOnBasis b (f t) * (diagOnBasis b d * A * diagOnBasis b d) *
        diagOnBasis b (f t)).toContinuousLinearMap =
        ∑ i, ∑ j, (f t i * d i * d j * f t j) • Q i j := fun t ↦ by
    have h1 : diagOnBasis b (f t) * (diagOnBasis b d * A * diagOnBasis b d) *
        diagOnBasis b (f t) =
        diagOnBasis b (fun i ↦ f t i * d i) * A * diagOnBasis b (fun j ↦ d j * f t j) := by
      rw [← diagOnBasis_mul, ← diagOnBasis_mul]; noncomm_ring
    rw [h1, hexp]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  have hcont_f : ∀ i, Continuous (fun t : ℝ ↦ f t i) := fun i ↦ by
    dsimp [f]; split_ifs with hi
    · exact (Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr hi.ne'))).continuous.comp
        (Complex.continuous_ofReal.neg.mul continuous_const)
    · exact continuous_const
  have hint_term : ∀ i j,
      Integrable (fun t : ℝ ↦ (f t i * d i * d j * f t j) • Q i j) (cauchyMeasure 0 1) :=
    fun i j ↦ by
      refine Integrable.smul_const (Integrable.of_bound
        (((((hcont_f i).mul continuous_const).mul continuous_const).mul
          (hcont_f j)).aestronglyMeasurable) 1 (ae_of_all _ fun t ↦ ?_)) _
      have hd_norm : ∀ k, ‖d k‖ = 1 := fun k ↦ by dsimp [d]; split_ifs <;> simp
      have hfn : ∀ k, ‖f t k‖ ≤ 1 := fun k ↦ by
        dsimp [f]; split_ifs with hk
        · exact (norm_cpow_neg_mul_I hk t).le
        · rw [norm_zero]; exact zero_le_one
      simp only [Pi.mul_apply, norm_mul]
      rw [hd_norm i, hd_norm j, mul_one, mul_one]
      exact (mul_le_mul (hfn i) (hfn j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hclm_eq : (diagOnBasis b (fun i ↦ (ν i : ℂ)) * A *
      diagOnBasis b (fun i ↦ (ν i : ℂ))).toContinuousLinearMap =
      ∫ t : ℝ, (diagOnBasis b (f t) * (diagOnBasis b d * A * diagOnBasis b d) *
        diagOnBasis b (f t)).toContinuousLinearMap ∂(cauchyMeasure 0 1) := by
    rw [hexp]; simp_rw [hRHS_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const]; congr 1
    by_cases hi : ν i = 0
    · dsimp [f]; simp [hi]
    · by_cases hj : ν j = 0
      · dsimp [f]; simp [hj]
      · have hi_pos : (0 : ℝ) < |ν i| := abs_pos.mpr hi
        have hj_pos : (0 : ℝ) < |ν j| := abs_pos.mpr hj
        have hfn_ij : (fun t : ℝ ↦ f t i * d i * d j * f t j) =
            fun t : ℝ ↦ (d i * d j) * (((|ν i| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ((|ν j| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
          ext t; dsimp [f]; rw [ite_eq_left hi_pos, ite_eq_left hj_pos]; ring
        rw [hfn_ij, integral_const_mul,
          integral_cauchy_charFun_pair hi_pos (hν i) hj_pos (hν j)]
        have hsign : ∀ k, (d k) * ((|ν k| : ℝ) : ℂ) = (ν k : ℂ) := fun k ↦ by
          dsimp [d]; split_ifs with hk
          · rw [abs_of_nonneg hk, one_mul]
          · rw [abs_of_neg (lt_of_not_ge hk), Complex.ofReal_neg, neg_one_mul, neg_neg]
        calc ((ν i : ℂ) * (ν j : ℂ))
            = (d i * ((|ν i| : ℝ) : ℂ)) * (d j * ((|ν j| : ℝ) : ℂ)) := by
                rw [hsign i, hsign j]
          _ = (d i * d j) * ((|ν i| * |ν j| : ℝ) : ℂ) := by push_cast; ring
  exact (LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap _ _).mp hclm_eq

/-- Integral representation of symmetric contraction conjugation:
for $K$ symmetric with $\|K\|_{\mathrm{op}} \le 1$ and any $A$, there exist a Borel probability
measure $\mu$ on $\mathbb{R}$ and a self-adjoint unitary $D$ (with $D = 1$ when $K \ge 0$) such
that
$$K A K = \int_{\mathbb{R}} |K|^{-\mathrm{i} t} D A D |K|^{-\mathrm{i} t}\,\mathrm{d}\mu(t).$$ -/
theorem exists_probMeasure_unitary_integral_conj {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {K : S →ₗ[ℂ] S}
    (hK : K.IsSymmetric) (hK_norm : ‖K.toContinuousLinearMap‖ ≤ 1) (A : S →ₗ[ℂ] S) :
    ∃ (μ : Measure ℝ) (D : S →ₗ[ℂ] S),
      IsProbabilityMeasure μ ∧
      LinearMap.adjoint D = D ∧
      D * D = 1 ∧
      (K.IsPositive → D = 1) ∧
      (K * A * K =
        (∫ t : ℝ,
          (spectralImagPow hK t * (D * A * D) * spectralImagPow hK t).toContinuousLinearMap
          ∂μ).toLinearMap) ∧
      ((∀ i, hK.eigenvalues rfl i ≠ 0) →
        ∀ t : ℝ, spectralImagPow hK t * LinearMap.adjoint (spectralImagPow hK t) = 1) ∧
      (∀ hpos : ∀ i, 0 < hK.eigenvalues rfl i,
        K * A * K =
          (∫ t : ℝ,
            ((spectralPosImagPowEquiv hpos t).toLinearMap * A *
              (spectralPosImagPowEquiv hpos t).toLinearMap).toContinuousLinearMap
            ∂μ).toLinearMap) := by
  have hint_main : K * A * K =
      (∫ t : ℝ,
        (spectralImagPow hK t * (signSymmOp hK * A * signSymmOp hK) *
          spectralImagPow hK t).toContinuousLinearMap ∂(cauchyMeasure 0 1)).toLinearMap := by
    have hrep := integral_diagOnBasis_cauchyMeasure (hK.eigenvectorBasis rfl)
      (fun i ↦ (abs_eigenvalue_le_opNorm hK i).trans hK_norm) A
    rwa [← diagOnBasis_eigenvalues hK] at hrep
  refine ⟨cauchyMeasure 0 1, signSymmOp hK, inferInstance, signSymmOp_adjoint hK,
    signSymmOp_mul_self hK, fun hpos ↦ signSymmOp_eq_one_of_isPositive hpos, hint_main,
    fun hne t ↦ spectralImagPow_mul_adjoint_of_ne_zero hK hne t, fun hpos ↦ ?_⟩
  have hD : signSymmOp hK = 1 := signSymmOp_eq_one_of_isPositive
    ((diagOnBasis_eigenvalues hK).symm ▸ diagOnBasis_isPositive_of_nonneg _ fun i ↦ (hpos i).le)
  have hint' := hint_main
  rw [hD, one_mul, mul_one] at hint'
  rwa [show (fun t : ℝ ↦ ((spectralPosImagPowEquiv hpos t).toLinearMap * A *
      (spectralPosImagPowEquiv hpos t).toLinearMap).toContinuousLinearMap) =
      fun t : ℝ ↦ (spectralImagPow hK t * A * spectralImagPow hK t).toContinuousLinearMap
    from funext fun _ ↦ rfl]

end IntegralRepresentation

/-! ### Hadamard Three-Lines Theorem -/

section HadamardThreeLines

private lemma diffContOnCl_verticalStrip {Ψ : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn Ψ (Complex.HadamardThreeLines.verticalClosedStrip a b))
    (hdiff : DifferentiableOn ℂ Ψ (Complex.HadamardThreeLines.verticalStrip a b)) :
    DiffContOnCl ℂ Ψ (Complex.HadamardThreeLines.verticalStrip a b) := by
  refine ⟨hdiff, ?_⟩
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip a b) =
      Complex.HadamardThreeLines.verticalClosedStrip a b := by
    change closure (Complex.re ⁻¹' Set.Ioo a b) = Complex.re ⁻¹' Set.Icc a b
    rw [Complex.closure_preimage_re, closure_Ioo hab.ne]
  rwa [hcl]

private lemma boundary_bound_of_vertical {Ψ : ℂ → ℂ} {x M : ℝ}
    (hx : ∀ t : ℝ, ‖Ψ ((x : ℂ) + Complex.I * t)‖ ≤ M) :
    ∀ w ∈ Complex.re ⁻¹' {x}, ‖Ψ w‖ ≤ M := fun w hw ↦ by
  have hre : w.re = x := hw
  rw [show w = (x : ℂ) + Complex.I * (w.im : ℂ) from by apply Complex.ext <;> simp [hre]]
  exact hx w.im

/-- Hadamard's three-lines theorem on the unit vertical strip $\{0 \le \mathrm{Re}(z) \le 1\}$. -/
theorem hadamard_three_lines_unitStrip {Ψ : ℂ → ℂ}
    (hcont : ContinuousOn Ψ (Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hdiff : DifferentiableOn ℂ Ψ (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hbdd : BddAbove ((norm ∘ Ψ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    {M₀ M₁ : ℝ}
    (h0 : ∀ t : ℝ, ‖Ψ (Complex.I * t)‖ ≤ M₀)
    (h1 : ∀ t : ℝ, ‖Ψ (1 + Complex.I * t)‖ ≤ M₁)
    {z : ℂ} (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖Ψ z‖ ≤ M₀ ^ (1 - z.re) * M₁ ^ z.re := by
  have hgoal := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    zero_lt_one hz (diffContOnCl_verticalStrip zero_lt_one hcont hdiff) hbdd
    (boundary_bound_of_vertical (x := 0) (by simpa using h0))
    (boundary_bound_of_vertical (x := 1) (by simpa using h1))
  simpa only [sub_zero, div_one] using hgoal

/-- Width-$2$ vertical strip corollary of Hadamard's three-lines theorem:
for $\Psi$ bounded and continuous on $\{0 \le \mathrm{Re}(z) \le 2\}$ and analytic on
$\{0 < \mathrm{Re}(z) < 2\}$, $|\Psi(1)| \le \max(M_0, M_2)$. -/
theorem hadamard_three_lines_strip_two {Ψ : ℂ → ℂ}
    (hcont : ContinuousOn Ψ (Complex.HadamardThreeLines.verticalClosedStrip 0 2))
    (hdiff : DifferentiableOn ℂ Ψ (Complex.HadamardThreeLines.verticalStrip 0 2))
    (hbdd : BddAbove ((norm ∘ Ψ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 2))
    {M₀ M₂ : ℝ}
    (h0 : ∀ t : ℝ, ‖Ψ (Complex.I * t)‖ ≤ M₀)
    (h2 : ∀ t : ℝ, ‖Ψ (2 + Complex.I * t)‖ ≤ M₂) :
    ‖Ψ 1‖ ≤ max M₀ M₂ := by
  have hz1 : (1 : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 2 := by
    change (1 : ℂ).re ∈ Set.Icc (0 : ℝ) 2; simp
  have hgoal := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (by norm_num : (0 : ℝ) < 2) hz1
    (diffContOnCl_verticalStrip (by norm_num : (0 : ℝ) < 2) hcont hdiff) hbdd
    (boundary_bound_of_vertical (x := 0) (by simpa using h0))
    (boundary_bound_of_vertical (x := 2) (by simpa using h2))
  norm_num at hgoal
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0)
  have hM2 : 0 ≤ M₂ := (norm_nonneg _).trans (h2 0)
  set M := max M₀ M₂
  have hM_nonneg : 0 ≤ M := le_max_of_le_left hM0
  have hmul : M₀ ^ (1 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) :=
    mul_le_mul (Real.rpow_le_rpow hM0 (le_max_left M₀ M₂) (by norm_num))
      (Real.rpow_le_rpow hM2 (le_max_right M₀ M₂) (by norm_num))
      (Real.rpow_nonneg hM2 _) (Real.rpow_nonneg hM_nonneg _)
  refine hgoal.trans (hmul.trans ?_)
  rcases eq_or_lt_of_le hM_nonneg with hM0' | hMpos
  · simp [← hM0']
  · rw [← Real.rpow_add hMpos]; norm_num

end HadamardThreeLines

/-! ### Polar Decomposition, Unitary Supremum Attainment, and Cauchy–Schwarz Trace Bounds -/

section PolarAndUnitaryCompactness

private lemma exists_polar_decomposition_pos {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] (L : S →ₗ[ℂ] S) :
    ∃ (K : S →ₗ[ℂ] S) (eU : S ≃ₗᵢ[ℂ] S),
      K.IsPositive ∧ ‖K.toContinuousLinearMap‖ = ‖L.toContinuousLinearMap‖ ∧
        L = K * eU.toLinearMap := by
  classical
  let N : S →ₗ[ℂ] S := LinearMap.adjoint L * L
  have hN_pos : N.IsPositive := ⟨LinearMap.isSymmetric_adjoint_mul_self L, fun x ↦ by
    rw [(LinearMap.isSymmetric_adjoint_mul_self L) _ x]
    exact LinearMap.re_inner_adjoint_mul_self_nonneg L x⟩
  let b := hN_pos.isSymmetric.eigenvectorBasis rfl
  let lam := hN_pos.isSymmetric.eigenvalues rfl
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ eigenvalue_nonneg_of_isPositive hN_pos i
  have hL_inner : ∀ i j : Fin (Module.finrank ℂ S), ⟪L (b i), L (b j)⟫_ℂ =
      if i = j then (lam i : ℂ) else 0 := fun i j ↦ by
    have happly := hN_pos.isSymmetric.apply_eigenvectorBasis rfl j
    calc ⟪L (b i), L (b j)⟫_ℂ
        = ⟪b i, (LinearMap.adjoint L * L) (b j)⟫_ℂ := by
            rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right]
      _ = ⟪b i, (lam j : ℂ) • b j⟫_ℂ := by
            change ⟪b i, N (b j)⟫_ℂ = _; convert congrArg (⟪b i, ·⟫_ℂ) happly
      _ = (lam j : ℂ) * ⟪b i, b j⟫_ℂ := inner_smul_right _ _ _
      _ = if i = j then (lam i : ℂ) else 0 := by
            by_cases hij : i = j
            · subst hij; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
            · simp [hij, b.orthonormal.2 hij]
  let s : Set (Fin (Module.finrank ℂ S)) := {i | 0 < lam i}
  let v : Fin (Module.finrank ℂ S) → S := fun i ↦ ((Real.sqrt (lam i))⁻¹ : ℂ) • L (b i)
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩
    change ⟪v i, v j⟫_ℂ = if (⟨i, hi⟩ : s) = ⟨j, hj⟩ then 1 else 0
    simp only [v, inner_smul_left, inner_smul_right, hL_inner i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hlam_nonneg i),
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hi))]
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h ↦ hij (Subtype.mk.inj h)
      simp [hij, hne]
  obtain ⟨w, hw⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Fintype.card_fin (Module.finrank ℂ S)).symm hv_ortho
  let eU : S ≃ₗᵢ[ℂ] S := b.equiv w (Equiv.refl _)
  let R : S →ₗ[ℂ] S := diagOnBasis b (fun i ↦ (Real.sqrt (lam i) : ℂ))
  have hL_eq : L = eU.toLinearMap * R := by
    refine b.toBasis.ext fun i ↦ ?_
    change L (b i) = eU (R (b i))
    rw [diagOnBasis_basis, map_smul]
    have heU_bi : eU (b i) = w i := by simp [eU]
    rw [heU_bi]
    by_cases hi : 0 < lam i
    · rw [hw i hi]; have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
      dsimp [v]; rw [← algebraMap_smul ℂ (Real.sqrt (lam i)), smul_smul]; simp [hne]
    · have hlam0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam_nonneg i)
      have hLbi : L (b i) = 0 := by
        have hinner0 : ⟪L (b i), L (b i)⟫_ℂ = 0 := by simpa [hlam0] using hL_inner i i
        rw [inner_self_eq_norm_sq_to_K] at hinner0
        exact norm_eq_zero.mp (by simpa using hinner0 : ‖L (b i)‖ = 0)
      simp [hlam0, hLbi]
  let K : S →ₗ[ℂ] S := conjOp eU R
  have hK_pos : K.IsPositive := by
    dsimp [K]; rw [conjOp_def]
    exact (LinearMap.isPositive_linearIsometryEquiv_conj_iff (f := eU) (T := R)).mpr
      (diagOnBasis_isPositive_of_nonneg b (fun i ↦ Real.sqrt_nonneg (lam i)))
  have hL_eq' : L = K * eU.toLinearMap := by
    rw [hL_eq]; refine LinearMap.ext fun x ↦ ?_; simp [K]
  have hK_norm : ‖K.toContinuousLinearMap‖ = ‖L.toContinuousLinearMap‖ := by
    have hclm : L.toContinuousLinearMap = K.toContinuousLinearMap ∘L (eU : S →L[ℂ] S) := by
      ext x; exact DFunLike.congr_fun hL_eq' x
    rw [hclm, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  exact ⟨K, eU, hK_pos, hK_norm, hL_eq'⟩

private lemma isRankOnePMFamily_eq_conjUnitary {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {Q Z : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)}
    (hQ : IsRankOnePMFamily Q) (hZ : IsRankOnePMFamily Z) :
    ∃ e : S ≃ₗᵢ[ℂ] S, Z = conjUnitary e Q := by
  have hexists_basis : ∀ P : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S),
      IsRankOnePMFamily P →
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S, P = ofOrthonormalBasis b := by
    intro P hP
    choose u hu hPu using fun i ↦
      exists_unit_eq_rankOne_of_isStarProjection_finrank_one
        (hP.isStarProjection i) (hP.finrank_range_eq_one i)
    have hortho : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]; intro i j
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hu i]; simp
      · rw [ite_eq_right hij]
        have hmul : (P i * P j) (u j) = 0 := by rw [hP.mul_eq_zero_of_ne hij, LinearMap.zero_apply]
        have h1 : P j (u j) = u j := by rw [hPu j]; simp [inner_self_eq_norm_sq_to_K, hu j]
        have h2 : P i (u j) = ⟪u i, u j⟫_ℂ • u i := by rw [hPu i]; simp
        rw [mul_apply_eq_comp, h1, h2, smul_eq_zero] at hmul
        rcases hmul with hinner | hu0
        · exact hinner
        · exfalso; have hn := hu i; rw [hu0, norm_zero] at hn; exact zero_ne_one hn
    have hortho_univ :
        Orthonormal ℂ ((Set.univ : Set (Fin (Module.finrank ℂ S))).domRestrict u) := by
      rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩; simp only [Set.domRestrict_apply]
      by_cases hij : i = j
      · subst hij; simpa using orthonormal_iff_ite.mp hortho i i
      · have hne : (⟨i, hi⟩ : (Set.univ : Set (Fin (Module.finrank ℂ S)))) ≠ ⟨j, hj⟩ :=
          fun h ↦ hij (Subtype.mk.inj h)
        simpa [hij, hne] using orthonormal_iff_ite.mp hortho i j
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (Fintype.card_fin (Module.finrank ℂ S)).symm (s := Set.univ) hortho_univ
    exact ⟨b, funext fun i ↦ by rw [ofOrthonormalBasis_apply, hb i (Set.mem_univ i), hPu i]⟩
  obtain ⟨bQ, rfl⟩ := hexists_basis Q hQ
  obtain ⟨bZ, rfl⟩ := hexists_basis Z hZ
  let e : S ≃ₗᵢ[ℂ] S := bQ.equiv bZ (Equiv.refl _)
  refine ⟨e, funext fun i ↦ LinearMap.ext fun x ↦ ?_⟩
  have he_bQ : e (bQ i) = bZ i := by simp [e]
  have he_symm_bZ : e.symm (bZ i) = bQ i := by simp [e]
  simp only [conjUnitary_apply, conjOp_apply, ofOrthonormalBasis_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, map_smul, he_bQ]
  rw [← he_symm_bZ, e.symm.inner_map_map]

private lemma coe_toCLM {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (T : S →ₗ[ℂ] S) : T.toContinuousLinearMap.toLinearMap = T := rfl

private lemma coe_sum_clm {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (f : ι → S →L[ℂ] S) :
    (∑ i, f i).toLinearMap = ∑ i, (f i).toLinearMap :=
  map_sum (ContinuousLinearMap.coeLM ℂ) f Finset.univ

private def adjCLMReal (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] : (S →L[ℂ] S) →ₗ[ℝ] (S →L[ℂ] S) where
  toFun U := (LinearMap.adjoint U.toLinearMap).toContinuousLinearMap
  map_add' U V := by ext x; simp
  map_smul' r U := by
    ext x; refine ext_inner_left ℂ fun y ↦ ?_
    change ⟪y, LinearMap.adjoint ((r : ℂ) • U.toLinearMap) x⟫_ℂ =
      ⟪y, r • LinearMap.adjoint U.toLinearMap x⟫_ℂ
    rw [LinearMap.adjoint_inner_right, LinearMap.smul_apply, inner_smul_left,
      Complex.conj_ofReal, ← algebraMap_smul ℂ r, inner_smul_right,
      LinearMap.adjoint_inner_right]; rfl

private def unitarySet (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] : Set (S →L[ℂ] S) :=
  {U : S →L[ℂ] S | adjCLMReal S U * U = 1}

private lemma one_mem_unitarySet (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] : (1 : S →L[ℂ] S) ∈ unitarySet S := by
  change adjCLMReal S (1 : S →L[ℂ] S) * 1 = 1; ext x; simp [adjCLMReal]

private lemma norm_apply_of_mem_unitarySet {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {U : S →L[ℂ] S}
    (hU : U ∈ unitarySet S) (x : S) : ‖U x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hU1 : (LinearMap.adjoint U.toLinearMap * U.toLinearMap) x = x := by
    simpa [adjCLMReal, mul_apply_eq_comp] using DFunLike.congr_fun hU x
  have hinner : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    calc ⟪U x, U x⟫_ℂ = ⟪x, (LinearMap.adjoint U.toLinearMap * U.toLinearMap) x⟫_ℂ := by
            rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right]; rfl
      _ = ⟪x, x⟫_ℂ := by rw [hU1]
  have hre := congrArg Complex.re hinner
  simp only [inner_self_eq_norm_sq_to_K] at hre
  exact_mod_cast hre

private lemma isCompact_unitarySet (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] : IsCompact (unitarySet S) := by
  have hfinR : FiniteDimensional ℝ (S →L[ℂ] S) :=
    Module.Finite.trans (R := ℝ) (A := ℂ) (M := S →L[ℂ] S)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_singleton.preimage
      ((adjCLMReal S).continuous_of_finiteDimensional.mul continuous_id)
  · rw [Metric.isBounded_iff_subset_closedBall (0 : S →L[ℂ] S)]
    refine ⟨1, fun U hU ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound U zero_le_one fun x ↦ ?_
    rw [one_mul, norm_apply_of_mem_unitarySet hU x]

private def equivOfMemUnitarySet {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {U : S →L[ℂ] S} (hU : U ∈ unitarySet S) : S ≃ₗᵢ[ℂ] S := by
  have hnorm := norm_apply_of_mem_unitarySet hU
  have hinj : Function.Injective U := fun x y hxy ↦ by
    have hsub : U (x - y) = U x - U y := map_sub U x y
    rw [← sub_eq_zero, ← norm_eq_zero, ← hnorm (x - y), hsub, hxy, sub_self, norm_zero]
  exact {
    toLinearEquiv := LinearEquiv.ofBijective U.toLinearMap
      ⟨hinj, U.toLinearMap.surjective_of_injective hinj⟩
    norm_map' := hnorm
  }

private lemma equivOfMemUnitarySet_toLinearMap {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {U : S →L[ℂ] S} (hU : U ∈ unitarySet S) :
    (equivOfMemUnitarySet hU).toLinearMap = U.toLinearMap := rfl

private lemma linearIsometryEquiv_mem_unitarySet {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] (e : S ≃ₗᵢ[ℂ] S) :
    e.toContinuousLinearMap ∈ unitarySet S := by
  ext x; rw [mul_apply_eq_comp, one_apply_eq_self]
  refine ext_inner_left ℂ fun z ↦ ?_
  change ⟪z, LinearMap.adjoint e.toLinearMap (e x)⟫_ℂ = ⟪z, x⟫_ℂ
  rw [LinearMap.adjoint_inner_right]
  exact e.inner_map_map z x

private lemma exists_maxOn_unitarySet {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {f : (S →L[ℂ] S) → ℝ} (hf : Continuous f) :
    ∃ U₀ ∈ unitarySet S, ∀ U ∈ unitarySet S, f U ≤ f U₀ := by
  obtain ⟨U₀, hU₀, hmax⟩ :=
    (isCompact_unitarySet S).exists_isMaxOn ⟨1, one_mem_unitarySet S⟩ hf.continuousOn
  exact ⟨U₀, hU₀, fun U hU ↦ hmax hU⟩

/-- Existence of a rank-one projective measurement maximizing
$\mathrm{Re}\,\mathrm{Tr}(\sigma\,\mathcal{Z}[\eta])$. -/
theorem exists_pm_re_trace_max {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (σ η : S →ₗ[ℂ] S)
    {Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q) :
    ∃ Z₀ : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Z₀ ∧
      ∀ Z : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Z →
        (LinearMap.trace ℂ S (σ * pmChannel Z η)).re ≤
          (LinearMap.trace ℂ S (σ * pmChannel Z₀ η)).re := by
  have hfinR : FiniteDimensional ℝ (S →L[ℂ] S) :=
    Module.Finite.trans (R := ℝ) (A := ℂ) (M := S →L[ℂ] S)
  let trCLM : (S →L[ℂ] S) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ S).comp (ContinuousLinearMap.coeLM ℂ))
  let obj : (S →L[ℂ] S) → ℝ := fun U ↦
    (trCLM (σ.toContinuousLinearMap * ∑ i,
      (U * (Q i).toContinuousLinearMap * adjCLMReal S U) * η.toContinuousLinearMap *
        (U * (Q i).toContinuousLinearMap * adjCLMReal S U))).re
  have hobj_eq : ∀ e : S ≃ₗᵢ[ℂ] S,
      obj e.toContinuousLinearMap =
        (LinearMap.trace ℂ S (σ * pmChannel (conjUnitary e Q) η)).re := fun e ↦ by
    have hsum : (∑ i, (e.toContinuousLinearMap * (Q i).toContinuousLinearMap *
        adjCLMReal S e.toContinuousLinearMap) * η.toContinuousLinearMap *
        (e.toContinuousLinearMap * (Q i).toContinuousLinearMap *
          adjCLMReal S e.toContinuousLinearMap)).toLinearMap =
        ∑ i, conjUnitary e Q i * η * conjUnitary e Q i := by
      rw [coe_sum_clm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconj : e.toLinearMap * Q i * LinearMap.adjoint e.toLinearMap = conjUnitary e Q i := by
        rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
        ext x; simp [conjUnitary_apply, conjOp_apply]
      change (e.toLinearMap * Q i * LinearMap.adjoint e.toLinearMap) * η *
        (e.toLinearMap * Q i * LinearMap.adjoint e.toLinearMap) = _
      rw [hconj]
    dsimp [obj, trCLM]
    rw [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.toLinearMap_mul, coe_toCLM, hsum,
      pmChannel_def]
  have hadj_cont : Continuous (adjCLMReal S) :=
    (adjCLMReal S).continuous_of_finiteDimensional
  have hcont_obj : Continuous obj := by
    refine Complex.continuous_re.comp (trCLM.continuous.comp
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)))
    let q : S →L[ℂ] S := (Q i).toContinuousLinearMap
    let ηc : S →L[ℂ] S := η.toContinuousLinearMap
    change Continuous (fun U : S →L[ℂ] S ↦
      (U * q * adjCLMReal S U) * ηc * (U * q * adjCLMReal S U))
    fun_prop
  obtain ⟨U₀, hU₀, hmax⟩ := exists_maxOn_unitarySet hcont_obj
  let e₀ := equivOfMemUnitarySet hU₀
  have he₀_clm : e₀.toContinuousLinearMap = U₀ := by ext x; rfl
  refine ⟨conjUnitary e₀ Q, (isRankOnePMFamily_conjUnitary_iff e₀ Q).mpr hQ, fun Z hZ ↦ ?_⟩
  obtain ⟨eZ, rfl⟩ := isRankOnePMFamily_eq_conjUnitary hQ hZ
  rw [← hobj_eq eZ, ← hobj_eq e₀, he₀_clm]
  exact hmax eZ.toContinuousLinearMap (linearIsometryEquiv_mem_unitarySet eZ)

private lemma norm_inner_pos_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {σ : S →ₗ[ℂ] S} (hσ : σ.IsPositive) (x y : S) :
    ‖⟪x, σ y⟫_ℂ‖ ≤ Real.sqrt (⟪x, σ x⟫_ℂ).re * Real.sqrt (⟪y, σ y⟫_ℂ).re := by
  set b := hσ.isSymmetric.eigenvectorBasis rfl
  set lam := hσ.isSymmetric.eigenvalues rfl
  let R : S →ₗ[ℂ] S := diagOnBasis b (fun i ↦ (Real.sqrt (lam i) : ℂ))
  have hR_sym : R.IsSymmetric := diagOnBasis_isSymmetric_of_real b (fun i ↦ Real.sqrt (lam i))
  have hRR : R * R = σ := by
    rw [diagOnBasis_mul, diagOnBasis_eigenvalues hσ.isSymmetric]
    congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (eigenvalue_nonneg_of_isPositive hσ i)]
  have hinner_eq : ∀ u v : S, ⟪u, σ v⟫_ℂ = ⟪R u, R v⟫_ℂ := fun u v ↦ by
    rw [← hRR, mul_apply_eq_comp, hR_sym u (R v)]
  rw [hinner_eq x y, hinner_eq x x, hinner_eq y y, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  have hsq : ∀ v : S, Real.sqrt ((RCLike.ofReal (K := ℂ) ‖v‖) ^ 2).re = ‖v‖ := fun v ↦ by
    change Real.sqrt (((‖v‖ : ℂ) ^ 2).re) = ‖v‖
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg v)]
  rw [hsq (R x), hsq (R y)]
  exact norm_inner_le_norm (R x) (R y)

private lemma norm_sum_trace_unitary_pm_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {σ η : S →ₗ[ℂ] S} (hσ : σ.IsPositive) (hη : η.IsPositive) (V : S ≃ₗᵢ[ℂ] S)
    {Q'' : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)} (hQ'' : IsRankOnePMFamily Q'') :
    ‖∑ i, LinearMap.trace ℂ S
        (σ * V.toLinearMap * Q'' i * η * V.toLinearMap * Q'' i)‖ ≤
      max (LinearMap.trace ℂ S (σ * pmChannel (conjUnitary V Q'') η)).re
        (LinearMap.trace ℂ S (σ * pmChannel Q'' η)).re := by
  choose u hu hQ''_eq using fun i ↦
    exists_unit_eq_rankOne_of_isStarProjection_finrank_one
      (hQ''.isStarProjection i) (hQ''.finrank_range_eq_one i)
  have hconj_eq : ∀ i, conjUnitary V Q'' i =
      (InnerProductSpace.rankOne ℂ (V (u i)) (V (u i)) : S →ₗ[ℂ] S) := fun i ↦ by
    ext x
    simp only [conjUnitary_apply, conjOp_apply, hQ''_eq i, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, map_smul]
    rw [← V.apply_symm_apply x, V.inner_map_map, V.apply_symm_apply]
  have htr_factor : ∀ i, LinearMap.trace ℂ S
      (σ * V.toLinearMap * Q'' i * η * V.toLinearMap * Q'' i) =
      ⟪u i, σ (V (u i))⟫_ℂ * ⟪u i, η (V (u i))⟫_ℂ := fun i ↦ by
    have hassoc : σ * V.toLinearMap * Q'' i * η * V.toLinearMap * Q'' i =
        (σ * V.toLinearMap) * (Q'' i * (η * V.toLinearMap) * Q'' i) := by noncomm_ring
    rw [hassoc, trace_mul_rankOne_mul_rankOne (hQ''.isStarProjection i)
      (hQ''.finrank_range_eq_one i), LinearMap.trace_mul_comm ℂ (Q'' i) (σ * V.toLinearMap),
      LinearMap.trace_mul_comm ℂ (Q'' i) (η * V.toLinearMap), hQ''_eq i,
      trace_mul_rankOne_self, trace_mul_rankOne_self]
    simp only [mul_apply_eq_comp]; rfl
  have hY : IsRankOnePMFamily (conjUnitary V Q'') :=
    (isRankOnePMFamily_conjUnitary_iff V Q'').mpr hQ''
  let a : Fin (Module.finrank ℂ S) → ℝ := fun i ↦
    Real.sqrt (LinearMap.trace ℂ S (conjUnitary V Q'' i * σ)).re *
      Real.sqrt (LinearMap.trace ℂ S (conjUnitary V Q'' i * η)).re
  let b : Fin (Module.finrank ℂ S) → ℝ := fun i ↦
    Real.sqrt (LinearMap.trace ℂ S (Q'' i * σ)).re *
      Real.sqrt (LinearMap.trace ℂ S (Q'' i * η)).re
  have hterm_le : ∀ i, ‖LinearMap.trace ℂ S
      (σ * V.toLinearMap * Q'' i * η * V.toLinearMap * Q'' i)‖ ≤ a i * b i := fun i ↦ by
    rw [htr_factor i, norm_mul]
    have h1 := norm_inner_pos_le hσ (u i) (V (u i))
    have h2 := norm_inner_pos_le hη (u i) (V (u i))
    rw [show (⟪u i, σ (u i)⟫_ℂ).re = (LinearMap.trace ℂ S (Q'' i * σ)).re from by
        rw [hQ''_eq i, LinearMap.trace_mul_comm ℂ _ σ, trace_mul_rankOne_self],
      show (⟪V (u i), σ (V (u i))⟫_ℂ).re = (LinearMap.trace ℂ S (conjUnitary V Q'' i * σ)).re from
        by rw [hconj_eq i, LinearMap.trace_mul_comm ℂ _ σ, trace_mul_rankOne_self]] at h1
    rw [show (⟪u i, η (u i)⟫_ℂ).re = (LinearMap.trace ℂ S (Q'' i * η)).re from by
        rw [hQ''_eq i, LinearMap.trace_mul_comm ℂ _ η, trace_mul_rankOne_self],
      show (⟪V (u i), η (V (u i))⟫_ℂ).re = (LinearMap.trace ℂ S (conjUnitary V Q'' i * η)).re from
        by rw [hconj_eq i, LinearMap.trace_mul_comm ℂ _ η, trace_mul_rankOne_self]] at h2
    exact (mul_le_mul h1 h2 (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by dsimp [a, b]; ring)
  have ha_sq : ∑ i, a i ^ 2 =
      (LinearMap.trace ℂ S (σ * pmChannel (conjUnitary V Q'') η)).re := by
    rw [re_trace_mul_pmChannel_eq_sum_mul hY hη σ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := re_trace_mul_nonneg_of_isPositive (hY.isPositive i) hσ
    have h2 := re_trace_mul_nonneg_of_isPositive (hY.isPositive i) hη
    simp only [a, conjUnitary_apply] at h1 h2 ⊢
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_comm]
  have hb_sq : ∑ i, b i ^ 2 = (LinearMap.trace ℂ S (σ * pmChannel Q'' η)).re := by
    rw [re_trace_mul_pmChannel_eq_sum_mul hQ'' hη σ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := re_trace_mul_nonneg_of_isPositive (hQ''.isPositive i) hσ
    have h2 := re_trace_mul_nonneg_of_isPositive (hQ''.isPositive i) hη
    dsimp [b]; rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_comm]
  have hcs : ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))),
      ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]
    exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)
  set X := (LinearMap.trace ℂ S (σ * pmChannel (conjUnitary V Q'') η)).re
  set Y := (LinearMap.trace ℂ S (σ * pmChannel Q'' η)).re
  set M := max X Y
  calc ‖∑ i, LinearMap.trace ℂ S (σ * V.toLinearMap * Q'' i * η * V.toLinearMap * Q'' i)‖
      ≤ ∑ i, a i * b i := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
    _ ≤ Real.sqrt X * Real.sqrt Y := by rwa [ha_sq, hb_sq] at hcs
    _ ≤ Real.sqrt M * Real.sqrt M :=
          mul_le_mul (Real.sqrt_le_sqrt (le_max_left _ _))
            (Real.sqrt_le_sqrt (le_max_right _ _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = M := Real.mul_self_sqrt (le_max_of_le_left (re_trace_mul_pmChannel_nonneg hY hη hσ))

end PolarAndUnitaryCompactness

/-! ### Complex Interpolation and Fourth-Power Norm Extraction -/

section FourthPowerExtraction

private def specPow {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Fintype ι]
    (b : OrthonormalBasis ι ℂ S) (μ : ι → ℝ) (z : ℂ) : S →ₗ[ℂ] S :=
  diagOnBasis b (fun k ↦ (μ k : ℂ) ^ z)

private lemma specPow_add {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S) {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) (z₁ z₂ : ℂ) :
    specPow b μ (z₁ + z₂) = specPow b μ z₁ * specPow b μ z₂ := by
  rw [specPow, specPow, specPow, diagOnBasis_mul]
  congr 1; ext k; exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hμ k).ne')

private lemma specPow_adjoint {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) (z : ℂ) :
    LinearMap.adjoint (specPow b μ z) = specPow b μ (star z) := by
  rw [specPow, diagOnBasis_adjoint, specPow]; congr 1; ext k
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hμ k).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hμ k).ne'),
    RCLike.star_def, ← Complex.exp_conj, ← Complex.ofReal_log (hμ k).le,
    map_mul, Complex.conj_ofReal]

private def equivOfSpecPowImag {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) (t : ℝ) : S ≃ₗᵢ[ℂ] S :=
  equivOfDiagOnBasis b (fun k ↦ by
    simpa only [Complex.ofReal_neg, neg_neg] using norm_cpow_neg_mul_I (hμ k) (-t))

private lemma equivOfSpecPowImag_toLinearMap {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) (t : ℝ) :
    (equivOfSpecPowImag b hμ t).toLinearMap = specPow b μ ((t : ℂ) * Complex.I) := by
  change diagOnBasis b _ = diagOnBasis b _; congr 1

private lemma weightedPM_re_trace_le_of_isPositive_pos {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {σ η : S →ₗ[ℂ] S} (hσ : σ.IsPositive) (hη : η.IsPositive)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S)
    {μ : Fin (Module.finrank ℂ S) → ℝ} (hμ0 : ∀ k, 0 < μ k) (hμ1 : ∀ k, μ k ≤ 1)
    {Q' : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)} (hQ' : IsRankOnePMFamily Q')
    {Z₀ : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)}
    (hZ₀ : ∀ Z : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Z →
      (LinearMap.trace ℂ S (σ * pmChannel Z η)).re ≤
        (LinearMap.trace ℂ S (σ * pmChannel Z₀ η)).re) :
    let P := specPow b μ 1
    (LinearMap.trace ℂ S (σ * (P * pmChannel Q' (P * η * P) * P))).re ≤
      (LinearMap.trace ℂ S (σ * pmChannel Z₀ η)).re := by
  intro P
  have hfinR : FiniteDimensional ℝ (S →L[ℂ] S) :=
    Module.Finite.trans (R := ℝ) (A := ℂ) (M := S →L[ℂ] S)
  have hadj_mul : ∀ A B : S →ₗ[ℂ] S,
      LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A :=
    fun A B ↦ star_mul A B
  let E : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S) :=
    fun k ↦ (InnerProductSpace.rankOne ℂ (b k) (b k) : S →ₗ[ℂ] S)
  let Ψ : ℂ → ℂ := fun z ↦ ∑ i,
    LinearMap.trace ℂ S
      (σ * specPow b μ z * Q' i * specPow b μ (2 - z) * η *
        specPow b μ z * Q' i * specPow b μ (2 - z))
  have hΨ_expand : Ψ = fun z ↦ ∑ i, ∑ k₄, ∑ k₃, ∑ k₂, ∑ k₁,
      ((μ k₁ : ℂ) ^ z * (μ k₂ : ℂ) ^ (2 - z) * (μ k₃ : ℂ) ^ z * (μ k₄ : ℂ) ^ (2 - z)) *
      LinearMap.trace ℂ S (σ * E k₁ * Q' i * E k₂ * η * E k₃ * Q' i * E k₄) := by
    ext z
    simp only [Ψ, specPow, diagOnBasis, E, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k₄ _ ↦
      Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ ?_
    congr 1; ring
  have hdiff_Ψ : Differentiable ℂ Ψ := by
    rw [hΨ_expand]
    have hcp : ∀ k, Differentiable ℂ (fun z : ℂ ↦ (μ k : ℂ) ^ z) := fun k ↦
      Differentiable.const_cpow differentiable_id (Or.inl (Complex.ofReal_ne_zero.mpr (hμ0 k).ne'))
    have hcp2 : ∀ k, Differentiable ℂ (fun z : ℂ ↦ (μ k : ℂ) ^ (2 - z)) := fun k ↦
      (hcp k).comp (differentiable_const 2 |>.sub differentiable_id)
    refine Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun k₄ _ ↦
      Differentiable.fun_sum fun k₃ _ ↦ Differentiable.fun_sum fun k₂ _ ↦
      Differentiable.fun_sum fun k₁ _ ↦
        ((((hcp k₁).mul (hcp2 k₂)).mul (hcp k₃)).mul (hcp2 k₄)).mul (differentiable_const _)
  have hbdd_Ψ : BddAbove ((norm ∘ Ψ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 2) := by
    refine ⟨∑ i, ∑ k₄, ∑ k₃, ∑ k₂, ∑ k₁,
      ‖LinearMap.trace ℂ S (σ * E k₁ * Q' i * E k₂ * η * E k₃ * Q' i * E k₄)‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_mem : z.re ∈ Set.Icc (0 : ℝ) 2 := hz
    have hcp_le : ∀ (k : Fin (Module.finrank ℂ S)) {w : ℂ}, 0 ≤ w.re → ‖(μ k : ℂ) ^ w‖ ≤ 1 :=
      fun k {w} hw ↦ (Complex.norm_cpow_eq_rpow_re_of_pos (hμ0 k) w).symm ▸
        Real.rpow_le_one (hμ0 k).le (hμ1 k) hw
    rw [Function.comp_apply, hΨ_expand]
    refine norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun k₄ _ ↦
      norm_sum_le_of_le _ fun k₃ _ ↦ norm_sum_le_of_le _ fun k₂ _ ↦
      norm_sum_le_of_le _ fun k₁ _ ↦ ?_
    rw [norm_mul]
    have h12 : ‖(μ k₁ : ℂ) ^ z‖ * ‖(μ k₂ : ℂ) ^ (2 - z)‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (hcp_le k₁ hz_mem.1)).trans
        (hcp_le k₂ (by simp [hz_mem.2]))
    have h123 : ‖(μ k₁ : ℂ) ^ z‖ * ‖(μ k₂ : ℂ) ^ (2 - z)‖ * ‖(μ k₃ : ℂ) ^ z‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) h12).trans (hcp_le k₃ hz_mem.1)
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) h123).trans (hcp_le k₄ (by simp [hz_mem.2])))
  let P2 : S →ₗ[ℂ] S := specPow b μ 2
  let trCLM : (S →L[ℂ] S) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ S).comp (ContinuousLinearMap.coeLM ℂ))
  have htrSum : ∀ (f : Fin (Module.finrank ℂ S) → S →L[ℂ] S)
      (g : Fin (Module.finrank ℂ S) → S →ₗ[ℂ] S),
      (∀ i, (f i).toLinearMap = g i) →
      trCLM (∑ i, f i) = ∑ i, LinearMap.trace ℂ S (g i) := fun f g hfg ↦ by
    have hsum : (∑ i, f i).toLinearMap = ∑ i, g i := by
      rw [coe_sum_clm]; exact Finset.sum_congr rfl fun i _ ↦ hfg i
    dsimp [trCLM]; rw [ContinuousLinearMap.coeLM_apply, hsum, map_sum]
  let Φ₁ : (S →L[ℂ] S) → ℝ := fun U ↦
    ‖trCLM (∑ i,
      σ.toContinuousLinearMap * P2.toContinuousLinearMap *
        (U * (Q' i).toContinuousLinearMap * adjCLMReal S U) * η.toContinuousLinearMap *
        P2.toContinuousLinearMap * (U * (Q' i).toContinuousLinearMap * adjCLMReal S U))‖
  have hadj_cont : Continuous (adjCLMReal S) := (adjCLMReal S).continuous_of_finiteDimensional
  have hcont_Φ₁ : Continuous Φ₁ := by
    refine (trCLM.continuous.comp (continuous_finsetSum Finset.univ fun i _ ↦ ?_)).norm
    let q : S →L[ℂ] S := (Q' i).toContinuousLinearMap
    let A : S →L[ℂ] S := σ.toContinuousLinearMap * P2.toContinuousLinearMap
    change Continuous (fun U : S →L[ℂ] S ↦
      A * (U * q * adjCLMReal S U) * η.toContinuousLinearMap * P2.toContinuousLinearMap *
        (U * q * adjCLMReal S U))
    fun_prop
  obtain ⟨Uε, hUε, hmax_Uε⟩ := exists_maxOn_unitarySet hcont_Φ₁
  have hbound_2 : ∀ t : ℝ, ‖Ψ (2 + Complex.I * t)‖ ≤ Φ₁ Uε := fun t ↦ by
    have hw1 : (2 : ℂ) + Complex.I * t = 2 + ((t : ℂ) * Complex.I) := by ring
    have hw2 : (2 : ℂ) - (2 + ((t : ℂ) * Complex.I)) = -((t : ℂ) * Complex.I) := by ring
    let eUt : S ≃ₗᵢ[ℂ] S := equivOfSpecPowImag b hμ0 t
    have heUt_eq : eUt.toContinuousLinearMap.toLinearMap = specPow b μ ((t : ℂ) * Complex.I) :=
      equivOfSpecPowImag_toLinearMap b hμ0 t
    have heUt_adj : LinearMap.adjoint eUt.toContinuousLinearMap.toLinearMap =
        specPow b μ (-((t : ℂ) * Complex.I)) := by
      change LinearMap.adjoint eUt.toLinearMap = _
      rw [equivOfSpecPowImag_toLinearMap, specPow_adjoint b hμ0]; congr 1; simp
    have hΨ_t : ‖Ψ (2 + Complex.I * t)‖ = Φ₁ eUt.toContinuousLinearMap := by
      have hPsi_eq : Ψ (2 + Complex.I * t) = trCLM (∑ i,
          σ.toContinuousLinearMap * P2.toContinuousLinearMap *
            (eUt.toContinuousLinearMap * (Q' i).toContinuousLinearMap *
              adjCLMReal S eUt.toContinuousLinearMap) * η.toContinuousLinearMap *
            P2.toContinuousLinearMap *
            (eUt.toContinuousLinearMap * (Q' i).toContinuousLinearMap *
              adjCLMReal S eUt.toContinuousLinearMap)) := by
        dsimp [Ψ]; symm; refine htrSum _ _ fun i ↦ ?_
        change σ * P2 * (eUt.toContinuousLinearMap.toLinearMap * Q' i *
            LinearMap.adjoint eUt.toContinuousLinearMap.toLinearMap) * η * P2 *
            (eUt.toContinuousLinearMap.toLinearMap * Q' i *
              LinearMap.adjoint eUt.toContinuousLinearMap.toLinearMap) = _
        rw [hw1, hw2, specPow_add b hμ0 2 ((t : ℂ) * Complex.I), ← heUt_eq, ← heUt_adj]
        noncomm_ring
      rw [hPsi_eq]
    rw [hΨ_t]; exact hmax_Uε eUt.toContinuousLinearMap (linearIsometryEquiv_mem_unitarySet eUt)
  have hbound_0 : ∀ t : ℝ, ‖Ψ (Complex.I * t)‖ ≤ Φ₁ Uε := fun t ↦ by
    have hconj : star (Ψ (2 + Complex.I * t)) = Ψ (Complex.I * t) := by
      dsimp [Ψ]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← LinearMap.trace_adjoint]
      have h1s : star ((2 : ℂ) - (2 + Complex.I * t)) = Complex.I * t := by simp
      have h2s : star ((2 : ℂ) + Complex.I * t) = 2 - Complex.I * t := by
        rw [sub_eq_add_neg]; simp
      have hadj_prod : LinearMap.adjoint
          (σ * specPow b μ (2 + Complex.I * t) * Q' i * specPow b μ (2 - (2 + Complex.I * t)) *
            η * specPow b μ (2 + Complex.I * t) * Q' i *
            specPow b μ (2 - (2 + Complex.I * t))) =
          (specPow b μ (Complex.I * t) * Q' i * specPow b μ (2 - Complex.I * t) * η *
            specPow b μ (Complex.I * t) * Q' i * specPow b μ (2 - Complex.I * t)) * σ := by
        simp only [hadj_mul, LinearMap.isSelfAdjoint_iff'.mp hσ.isSelfAdjoint,
          LinearMap.isSelfAdjoint_iff'.mp hη.isSelfAdjoint,
          LinearMap.isSelfAdjoint_iff'.mp (hQ'.isStarProjection i).isSelfAdjoint,
          specPow_adjoint b hμ0, h1s, h2s]
        noncomm_ring
      rw [hadj_prod, LinearMap.trace_mul_comm]; simp only [mul_assoc]
    rw [← hconj, norm_star]; exact hbound_2 t
  have hΨ1_norm : ‖Ψ 1‖ ≤ Φ₁ Uε :=
    (hadamard_three_lines_strip_two hdiff_Ψ.continuous.continuousOn hdiff_Ψ.differentiableOn
      hbdd_Ψ hbound_0 hbound_2).trans_eq (max_self _)
  have hΨ1_eq : Ψ 1 = LinearMap.trace ℂ S (σ * (P * pmChannel Q' (P * η * P) * P)) := by
    have h21 : (2 : ℂ) - 1 = 1 := by norm_num
    simp only [Ψ, h21, pmChannel_def, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  let eUε : S ≃ₗᵢ[ℂ] S := equivOfMemUnitarySet hUε
  let Q'' : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S) := conjUnitary eUε Q'
  have hQ'' : IsRankOnePMFamily Q'' := (isRankOnePMFamily_conjUnitary_iff eUε Q').mpr hQ'
  have hQ''_eq : ∀ i, Uε.toLinearMap * Q' i * LinearMap.adjoint Uε.toLinearMap =
      Q'' i := fun i ↦ by
    have hsymm : LinearMap.adjoint Uε.toLinearMap = eUε.symm.toLinearMap := by
      refine LinearMap.ext fun y ↦ ?_; obtain ⟨x, rfl⟩ := eUε.surjective y
      have hU1 : (LinearMap.adjoint Uε.toLinearMap * Uε.toLinearMap) x = x := by
        simpa [adjCLMReal, mul_apply_eq_comp] using DFunLike.congr_fun hUε x
      change (LinearMap.adjoint Uε.toLinearMap * Uε.toLinearMap) x = eUε.symm (eUε x)
      rw [eUε.symm_apply_apply x, hU1]
    ext x; change Uε (Q' i (LinearMap.adjoint Uε.toLinearMap x)) = eUε (Q' i (eUε.symm x))
    rw [hsymm]; rfl
  have hΦ₁_eq : Φ₁ Uε = ‖∑ i, LinearMap.trace ℂ S (σ * P2 * Q'' i * η * P2 * Q'' i)‖ := by
    dsimp [Φ₁]; rw [htrSum _ _ fun i ↦ ?_]
    change σ * P2 * (Uε.toLinearMap * Q' i * LinearMap.adjoint Uε.toLinearMap) * η * P2 *
      (Uε.toLinearMap * Q' i * LinearMap.adjoint Uε.toLinearMap) = _
    simp only [hQ''_eq i]
  let Φ₂ : (S →L[ℂ] S) → ℝ := fun V ↦
    ‖trCLM (∑ i,
      σ.toContinuousLinearMap * V * (Q'' i).toContinuousLinearMap * η.toContinuousLinearMap *
        V * (Q'' i).toContinuousLinearMap)‖
  have hcont_Φ₂ : Continuous Φ₂ := by
    refine (trCLM.continuous.comp (continuous_finsetSum Finset.univ fun i _ ↦ ?_)).norm
    let q : S →L[ℂ] S := (Q'' i).toContinuousLinearMap
    change Continuous (fun V : S →L[ℂ] S ↦
      σ.toContinuousLinearMap * V * q * η.toContinuousLinearMap * V * q)
    fun_prop
  obtain ⟨Vε, hVε, hmax_Vε⟩ := exists_maxOn_unitarySet hcont_Φ₂
  let eVε := equivOfMemUnitarySet hVε
  have hΦ₂_le : Φ₂ Vε ≤ (LinearMap.trace ℂ S (σ * pmChannel Z₀ η)).re := by
    have hV_eq : Φ₂ Vε = ‖∑ i, LinearMap.trace ℂ S
        (σ * eVε.toLinearMap * Q'' i * η * eVε.toLinearMap * Q'' i)‖ := by
      dsimp [Φ₂]; rw [htrSum _ _ fun i ↦ ?_]
      change σ * Vε.toLinearMap * Q'' i * η * Vε.toLinearMap * Q'' i = _
      rw [equivOfMemUnitarySet_toLinearMap hVε]
    rw [hV_eq]
    refine (norm_sum_trace_unitary_pm_le hσ hη eVε hQ'').trans (max_le ?_ ?_)
    · exact hZ₀ (conjUnitary eVε Q'') ((isRankOnePMFamily_conjUnitary_iff eVε Q'').mpr hQ'')
    · exact hZ₀ Q'' hQ''
  let ν : Fin (Module.finrank ℂ S) → ℝ := fun k ↦ μ k ^ 2
  have hν0 : ∀ k, 0 < ν k := fun k ↦ sq_pos_of_pos (hμ0 k)
  have hν1 : ∀ k, |ν k| ≤ 1 := fun k ↦ by rw [abs_of_pos (hν0 k)]; nlinarith [hμ0 k, hμ1 k]
  have hP2_diag : P2 = diagOnBasis b (fun k ↦ (ν k : ℂ)) := by
    simp only [P2, specPow, ν]; congr 1; ext k; norm_cast
  let W : ℝ → S →ₗ[ℂ] S := fun t ↦
    diagOnBasis b (fun k ↦ ((ν k : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
  let _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have hint_Q'' : ∀ i, P2 * (Q'' i * η) * P2 =
      (∫ t : ℝ, (W t * (Q'' i * η) * W t).toContinuousLinearMap
        ∂(cauchyMeasure 0 1)).toLinearMap := fun i ↦ by
    have hrep := integral_diagOnBasis_cauchyMeasure b hν1 (Q'' i * η)
    simp_rw [show diagOnBasis b (fun k ↦ if 0 ≤ ν k then (1 : ℂ) else -1) = 1 from
        (diagOnBasis_one b).symm ▸ congrArg (diagOnBasis b) (funext fun k ↦ ite_eq_left (hν0 k).le),
      one_mul, mul_one, show ∀ t : ℝ, diagOnBasis b (fun k ↦
        if (0 : ℝ) < |ν k| then ((|ν k| : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) else 0) = W t from
        fun t ↦ congrArg (diagOnBasis b)
          (funext fun k ↦ by rw [abs_of_pos (hν0 k), ite_eq_left (hν0 k)])] at hrep
    rwa [hP2_diag]
  let trMap : Fin (Module.finrank ℂ S) → (S →L[ℂ] S) →L[ℂ] ℂ := fun i ↦
    LinearMap.toContinuousLinearMap
      (((LinearMap.trace ℂ S).comp (LinearMap.mulLeft ℂ σ ∘ₗ LinearMap.mulRight ℂ (Q'' i))).comp
        (ContinuousLinearMap.coeLM ℂ))
  have htrMap_apply : ∀ i (X : S →L[ℂ] S),
      trMap i X = LinearMap.trace ℂ S (σ * X.toLinearMap * Q'' i) := fun i X ↦ by
    simp [trMap, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
  have hint_W_prod : ∀ i, Integrable
      (fun t : ℝ ↦ (W t * (Q'' i * η) * W t).toContinuousLinearMap) (cauchyMeasure 0 1) :=
    fun i ↦ integrable_diagOnBasis_sandwich_cauchyMeasure b
      (fun k ↦ (Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr (hν0 k).ne'))).continuous.comp
        (Complex.continuous_ofReal.neg.mul continuous_const))
      (fun t k ↦ (norm_cpow_neg_mul_I (hν0 k) t).le) (Q'' i * η)
  have hsum_int : ∑ i, LinearMap.trace ℂ S (σ * P2 * Q'' i * η * P2 * Q'' i) =
      ∫ t : ℝ, ∑ i, LinearMap.trace ℂ S (σ * W t * Q'' i * η * W t * Q'' i)
        ∂(cauchyMeasure 0 1) := by
    have hterm_int : ∀ i, LinearMap.trace ℂ S (σ * P2 * Q'' i * η * P2 * Q'' i) =
        ∫ t : ℝ, LinearMap.trace ℂ S (σ * W t * Q'' i * η * W t * Q'' i)
          ∂(cauchyMeasure 0 1) := fun i ↦ by
      rw [show σ * P2 * Q'' i * η * P2 * Q'' i = σ * (P2 * (Q'' i * η) * P2) * Q'' i
          by noncomm_ring, hint_Q'' i, ← htrMap_apply i,
        ← ContinuousLinearMap.integral_comp_comm (trMap i) (hint_W_prod i)]
      exact integral_congr_ae (ae_of_all _ fun t ↦ htrMap_apply i _)
    rw [Finset.sum_congr rfl fun i _ ↦ hterm_int i]
    exact (integral_finsetSum Finset.univ fun i _ ↦ (trMap i).integrable_comp (hint_W_prod i)).symm
  have hW_mem : ∀ t : ℝ, (W t).toContinuousLinearMap ∈ unitarySet S := fun t ↦ by
    let heW := equivOfDiagOnBasis b (fun k ↦ norm_cpow_neg_mul_I (hν0 k) t)
    have heq : W t = heW.toLinearMap := rfl
    rw [heq]; exact linearIsometryEquiv_mem_unitarySet heW
  have hΦ₁_le : Φ₁ Uε ≤ Φ₂ Vε := by
    have hW_eq : ∀ t : ℝ, ‖∑ i, LinearMap.trace ℂ S (σ * W t * Q'' i * η * W t * Q'' i)‖ =
        Φ₂ (W t).toContinuousLinearMap := fun t ↦ by
      dsimp [Φ₂]; congr 1
      exact (htrSum (fun i ↦ σ.toContinuousLinearMap * (W t).toContinuousLinearMap *
        (Q'' i).toContinuousLinearMap * η.toContinuousLinearMap *
        (W t).toContinuousLinearMap * (Q'' i).toContinuousLinearMap) _ fun _ ↦ rfl).symm
    rw [hΦ₁_eq, hsum_int]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hint_norm :
        Integrable (fun t : ℝ ↦ Φ₂ (W t).toContinuousLinearMap) (cauchyMeasure 0 1) := by
      simp_rw [← hW_eq]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
        (trMap i).integrable_comp (hint_W_prod i)).norm
    simp_rw [hW_eq]
    refine (MeasureTheory.integral_mono hint_norm (integrable_const (Φ₂ Vε))
      (fun t ↦ hmax_Vε (W t).toContinuousLinearMap (hW_mem t))).trans_eq ?_
    rw [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  calc (LinearMap.trace ℂ S (σ * (P * pmChannel Q' (P * η * P) * P))).re
      = (Ψ 1).re := by rw [hΨ1_eq]
    _ ≤ ‖Ψ 1‖ := Complex.re_le_norm (Ψ 1)
    _ ≤ Φ₁ Uε := hΨ1_norm
    _ ≤ Φ₂ Vε := hΦ₁_le
    _ ≤ (LinearMap.trace ℂ S (σ * pmChannel Z₀ η)).re := hΦ₂_le

/-- General positive-operator fourth-power operator-norm extraction for weighted projective
measurements: for positive operators $\sigma, \eta$ on $S$, any $L : S \to_{\mathbb{C}} S$, and
any rank-one projective measurement family $\mathcal{Q}$ on $S$, there exists a rank-one
projective measurement family $\mathcal{Z}$ on $S$ such that
$$\mathrm{Re}\,\mathrm{Tr}(\sigma \, L \mathcal{Q}[L^\dagger \eta L] L^\dagger) \le
  \|L\|_{\mathrm{op}}^4 \, \mathrm{Re}\,\mathrm{Tr}(\sigma \, \mathcal{Z}[\eta]).$$ -/
theorem exists_pm_re_trace_weightedPM_le_of_isPositive {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {σ η : S →ₗ[ℂ] S} (hσ : σ.IsPositive) (hη : η.IsPositive) (L : S →ₗ[ℂ] S)
    {Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q) :
    ∃ Z : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Z ∧
      (LinearMap.trace ℂ S
          (σ * (L * pmChannel Q (LinearMap.adjoint L * η * L) * LinearMap.adjoint L))).re ≤
        ‖L.toContinuousLinearMap‖ ^ 4 * (LinearMap.trace ℂ S (σ * pmChannel Z η)).re := by
  obtain ⟨K, eU, hK_pos, hK_norm, hL_eq⟩ := exists_polar_decomposition_pos L
  let Q' : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S) := conjUnitary eU Q
  have hQ' : IsRankOnePMFamily Q' := (isRankOnePMFamily_conjUnitary_iff eU Q).mpr hQ
  have hK_sym : K.IsSymmetric := hK_pos.isSymmetric
  have hK_adj : LinearMap.adjoint K = K :=
    LinearMap.isSelfAdjoint_iff'.mp ((LinearMap.isSymmetric_iff_isSelfAdjoint K).mp hK_sym)
  have hadj_mul : ∀ A B : S →ₗ[ℂ] S,
      LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A :=
    fun A B ↦ star_mul A B
  have hL_adj : LinearMap.adjoint L = eU.symm.toLinearMap * K := by
    rw [hL_eq, hadj_mul, hK_adj, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  have hreduce : L * pmChannel Q (LinearMap.adjoint L * η * L) * LinearMap.adjoint L =
      K * pmChannel Q' (K * η * K) * K := by
    rw [hL_adj, hL_eq]; simp only [pmChannel_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj : eU.toLinearMap * Q i * eU.symm.toLinearMap = Q' i := by
      ext x; simp [Q', conjUnitary_apply, conjOp_apply]
    rw [← hconj]; noncomm_ring
  obtain ⟨Z₀, hZ₀_pm, hZ₀_max⟩ := exists_pm_re_trace_max σ η hQ
  refine ⟨Z₀, hZ₀_pm, ?_⟩
  rw [hreduce, ← hK_norm]
  set b := hK_sym.eigenvectorBasis rfl
  set lam := hK_sym.eigenvalues rfl
  have hlam_nonneg : ∀ k, 0 ≤ lam k := fun k ↦ eigenvalue_nonneg_of_isPositive hK_pos k
  have hle_seq : ∀ n : ℕ,
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      let Kε : S →ₗ[ℂ] S := K + (ε : ℂ) • (1 : S →ₗ[ℂ] S)
      (LinearMap.trace ℂ S (σ * (Kε * pmChannel Q' (Kε * η * Kε) * Kε))).re ≤
        (‖K.toContinuousLinearMap‖ + ε) ^ 4 *
          (LinearMap.trace ℂ S (σ * pmChannel Z₀ η)).re := by
    intro n ε Kε
    have hε : 0 < ε := by positivity
    let Mε : ℝ := ‖K.toContinuousLinearMap‖ + ε
    have hMε : 0 < Mε := by positivity
    let με : Fin (Module.finrank ℂ S) → ℝ := fun k ↦ (lam k + ε) / Mε
    have hμε0 : ∀ k, 0 < με k := fun k ↦ div_pos (by linarith [hlam_nonneg k]) hMε
    have hμε1 : ∀ k, με k ≤ 1 := fun k ↦ (div_le_one hMε).mpr
      (by linarith [(le_abs_self (lam k)).trans (abs_eigenvalue_le_opNorm hK_sym k)])
    have hP_eq : Kε = (Mε : ℂ) • specPow b με 1 := by
      refine b.toBasis.ext fun k ↦ ?_
      have h1 : K (b k) = (lam k : ℂ) • b k := by convert hK_sym.apply_eigenvectorBasis rfl k
      change K (b k) + (ε : ℂ) • b k = (Mε : ℂ) • specPow b με 1 (b k)
      simp only [specPow, diagOnBasis_basis, Complex.cpow_one, smul_smul]
      rw [h1, ← add_smul]; congr 1
      have hMε_ne : (Mε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMε.ne'
      simp only [με, Complex.ofReal_div, Complex.ofReal_add]; field_simp [hMε_ne]
    have htr_scale : LinearMap.trace ℂ S (σ * (Kε * pmChannel Q' (Kε * η * Kε) * Kε)) =
        ((Mε ^ 4 : ℝ) : ℂ) * LinearMap.trace ℂ S (σ * (specPow b με 1 *
          pmChannel Q' (specPow b με 1 * η * specPow b με 1) * specPow b με 1)) := by
      rw [hP_eq]; simp only [pmChannel_def, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
        mul_smul_comm, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
    rw [htr_scale, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left
      (weightedPM_re_trace_le_of_isPositive_pos hσ hη b hμε0 hμε1 hQ' hZ₀_max) (pow_nonneg hMε.le 4)
  have hfinR : FiniteDimensional ℝ (S →L[ℂ] S) :=
    Module.Finite.trans (R := ℝ) (A := ℂ) (M := S →L[ℂ] S)
  let trCLM : (S →L[ℂ] S) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ S).comp (ContinuousLinearMap.coeLM ℂ))
  let Kclm : ℝ → S →L[ℂ] S := fun ε ↦ K.toContinuousLinearMap + (ε : ℂ) • (1 : S →L[ℂ] S)
  let F : ℝ → ℝ := fun ε ↦
    (trCLM (σ.toContinuousLinearMap * (Kclm ε *
      (∑ i, (Q' i).toContinuousLinearMap * (Kclm ε * η.toContinuousLinearMap * Kclm ε) *
        (Q' i).toContinuousLinearMap) * Kclm ε))).re
  have hF_eq : ∀ ε : ℝ, F ε = (LinearMap.trace ℂ S
      (σ * ((K + (ε : ℂ) • (1 : S →ₗ[ℂ] S)) *
        pmChannel Q' ((K + (ε : ℂ) • (1 : S →ₗ[ℂ] S)) * η *
          (K + (ε : ℂ) • (1 : S →ₗ[ℂ] S))) *
        (K + (ε : ℂ) • (1 : S →ₗ[ℂ] S))))).re := fun ε ↦ by
    have hKclm_lm : (Kclm ε).toLinearMap = K + (ε : ℂ) • (1 : S →ₗ[ℂ] S) := by ext x; simp [Kclm]
    have hsum_eq : (∑ i, (Q' i).toContinuousLinearMap *
        (Kclm ε * η.toContinuousLinearMap * Kclm ε) *
        (Q' i).toContinuousLinearMap).toLinearMap =
        pmChannel Q' ((K + (ε : ℂ) • (1 : S →ₗ[ℂ] S)) * η *
          (K + (ε : ℂ) • (1 : S →ₗ[ℂ] S))) := by
      rw [coe_sum_clm, pmChannel_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Q' i * ((Kclm ε).toLinearMap * η * (Kclm ε).toLinearMap) * Q' i = _; rw [hKclm_lm]
    dsimp [F, trCLM]
    rw [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.toLinearMap_mul,
      ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul, coe_toCLM,
      hsum_eq, hKclm_lm]
    simp only [Complex.coe_smul]
  have hcont_Kclm : Continuous Kclm := by fun_prop
  have hcont_F : Continuous F := by
    refine Complex.continuous_re.comp (trCLM.continuous.comp
      ((continuous_const.mul (hcont_Kclm.mul
        (continuous_finsetSum Finset.univ fun i _ ↦ ?_))).mul hcont_Kclm))
    let q : S →L[ℂ] S := (Q' i).toContinuousLinearMap
    change Continuous (fun ε : ℝ ↦ q * (Kclm ε * η.toContinuousLinearMap * Kclm ε) * q); fun_prop
  have hε_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [show (LinearMap.trace ℂ S (σ * (K * pmChannel Q' (K * η * K) * K))).re = F 0 from by
    rw [hF_eq 0]; simp only [Complex.ofReal_zero, zero_smul, add_zero]]
  refine le_of_tendsto_of_tendsto (hcont_F.continuousAt.tendsto.comp hε_tendsto)
    (((by simpa using tendsto_const_nhds.add hε_tendsto :
      Tendsto (fun n : ℕ ↦ ‖K.toContinuousLinearMap‖ + 1 / ((n : ℝ) + 1))
        atTop (𝓝 ‖K.toContinuousLinearMap‖)).pow 4).mul_const _)
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]; rw [hF_eq]; exact hle_seq n

/-- Density-operator fourth-power operator-norm extraction for weighted projective measurements on a
finite-dimensional Hilbert space $S$: for $\rho, \tau \in D(S)$, $L : S \to_{\mathbb{C}} S$, and a
rank-one projective measurement $\mathcal{Q}$ on $S$, there exists a rank-one projective
measurement $\mathcal{Z}$ on $S$ such that
$\mathrm{Re}\,\mathrm{Tr}(\rho \, L \mathcal{Q}[L^\dagger \tau L] L^\dagger) \le
\|L\|_{\mathrm{op}}^4 \, \mathrm{Re}\,\mathrm{Tr}(\rho \, \mathcal{Z}[\tau])$. -/
theorem exists_pm_re_trace_weightedPM_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {ρ τ : S →ₗ[ℂ] S} (hρ : IsDensityOperator ρ) (hτ : IsDensityOperator τ)
    (L : S →ₗ[ℂ] S) {Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)}
    (hQ : IsRankOnePMFamily Q) :
    ∃ Z : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Z ∧
      (LinearMap.trace ℂ S
          (ρ * (L * pmChannel Q (LinearMap.adjoint L * τ * L) * LinearMap.adjoint L))).re ≤
        ‖L.toContinuousLinearMap‖ ^ 4 * (LinearMap.trace ℂ S (ρ * pmChannel Z τ)).re :=
  exists_pm_re_trace_weightedPM_le_of_isPositive hρ.isPositive hτ.isPositive L hQ

/-- Subspace-restricted density-operator fourth-power operator-norm extraction:
for density operators $\rho, \tau$ on $H$ supported on a finite-dimensional subspace
$\mathcal{S} \le H$, $L : \mathcal{S} \to_{\mathbb{C}} \mathcal{S}$, and a rank-one projective
measurement $\mathcal{Q}$ on $\mathcal{S}$, there exists a rank-one projective measurement
$\mathcal{Z}$ on $\mathcal{S}$ whose aligned extension to $H$ satisfies
$\mathrm{Re}\,\mathrm{Tr}(\rho|_{\mathcal{S}} \,
L \mathcal{Q}[L^\dagger \tau|_{\mathcal{S}} L] L^\dagger) \le \|L\|_{\mathrm{op}}^4 \,
\mathrm{Re}\,\mathrm{Tr}(\rho \, \mathrm{subspaceExtendPM}(\mathcal{S}, \mathcal{Z})[\tau])$. -/
theorem exists_pm_re_trace_weightedPM_le_subspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    {ρ τ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ) (L : S →ₗ[ℂ] S)
    {Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q) :
    ∃ Z : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Z ∧
      (LinearMap.trace ℂ S
          (restrictSubmodule S ρ *
            (L * pmChannel Q (LinearMap.adjoint L * restrictSubmodule S τ * L) *
              LinearMap.adjoint L))).re ≤
        ‖L.toContinuousLinearMap‖ ^ 4 *
          (LinearMap.trace ℂ H (ρ * pmChannel (subspaceExtendPM S Z) τ)).re := by
  obtain ⟨Z, hZ, hle⟩ := exists_pm_re_trace_weightedPM_le
    (isDensityOperator_restrictSubmodule S hρ hρ_supp)
    (isDensityOperator_restrictSubmodule S hτ hτ_supp) L hQ
  exact ⟨Z, hZ, (re_trace_mul_pmChannel_subspaceExtendPM S Z hτ_supp ρ).symm ▸ hle⟩

end FourthPowerExtraction

end Papers.arxiv_2412_12413
