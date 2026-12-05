module

public import PaperLib.Probability.RandomMatrix.RealGaussianSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2412_12413.Defs
public import Papers.arxiv_2412_12413.Reduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Moments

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
# Concentration and Fourth-Moment Bounds for Gaussian Weight Operators

Formalization in Lean with standard axioms of the random matrix Gaussian concentration bounds,
operator variance statistic, polylogarithmic fourth-moment estimates, and dimensional-dependence
witnesses from Albert Senen-Cerda, *"The suboptimality ratio of projective measurements restricted
to low-rank subspaces"*, `arXiv:2412.12413v1` (Section 4.4).

## Main declarations

- `Papers.arxiv_2412_12413.matrixGaussianSeries_tail_le`,
  `Papers.arxiv_2412_12413.matrixGaussianSeries_lowerTail_ge`,
  `Papers.arxiv_2412_12413.matrixGaussianSeries_missing_two_erratum_witness`: Tropp's upper and
  lower operator-norm tail inequalities for square $r \times r$ real-coefficient complex matrix
  Gaussian series and an explicit witness showing necessity of the factor $2$ in the denominator
  $2 \nu(B)$.
- `Papers.arxiv_2412_12413.opVarianceStat`,
  `Papers.arxiv_2412_12413.opVarianceStat_def`,
  `Papers.arxiv_2412_12413.opVarianceStat_nonneg`,
  `Papers.arxiv_2412_12413.opVarianceStat_zero`,
  `Papers.arxiv_2412_12413.opNorm_gaussianWeightOp_eq_matrix`,
  `Papers.arxiv_2412_12413.opVarianceStat_eq_complexMatrixVarianceStat`,
  `Papers.arxiv_2412_12413.opVarianceStat_le_of_sum_mul_adjoint_eq_one`,
  `Papers.arxiv_2412_12413.opVarianceStat_le_mul_log_of_sum_mul_adjoint_eq_one`,
  `Papers.arxiv_2412_12413.opVarianceStat_equipartitionWeightOp_le`: operator variance statistic
  $\nu(\{L_t\})$, orthonormal-basis matrix bridge to `realGaussianMatrixSeries` and
  `complexMatrixVarianceStat`, and logarithmic variance bounds under partition of unity.
- `Papers.arxiv_2412_12413.gaussianWeightOp_tail_le`,
  `Papers.arxiv_2412_12413.gaussianWeightOp_lowerTail_ge`,
  `Papers.arxiv_2412_12413.integrable_opNorm_pow_four_gaussianWeightOp`,
  `Papers.arxiv_2412_12413.integral_opNorm_pow_four_gaussianWeightOp_le`,
  `Papers.arxiv_2412_12413.exists_integral_opNorm_pow_four_gaussianWeightOp_le`: operator-norm
  concentration tail bounds, fourth-power integrability, and polylogarithmic fourth-moment
  estimates $\mathbb{E}[\|\hat{L}\|_{\mathrm{op}}^4] \le C (\log r)^4$.
- `Papers.arxiv_2412_12413.gaussianWeightOp_unit_fourth_moment_lower_bound`,
  `Papers.arxiv_2412_12413.exists_gaussianWeightOp_concentration_witness`: unit-variance
  fourth-moment lower bound ($\nu(L) = 1$ with $\mathbb{E}[\|\hat{L}\|_{\mathrm{op}}^4] = 3$) and
  a concrete $\mathbb{C}^2$ non-vacuity witness.

## Source correspondence

- Source LaTeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Lemma `\ref{lem:concentration_matrix_gaussian}` (repaired):
    `matrixGaussianSeries_tail_le`, `matrixGaussianSeries_lowerTail_ge`,
    `matrixGaussianSeries_missing_two_erratum_witness`.
  - Eq. `\eqref{eqn:variance_statistic}`: `opVarianceStat`, `opVarianceStat_def`,
    `opVarianceStat_nonneg`, `opNorm_gaussianWeightOp_eq_matrix`,
    `opVarianceStat_eq_complexMatrixVarianceStat`, `opVarianceStat_le_of_sum_mul_adjoint_eq_one`,
    `opVarianceStat_le_mul_log_of_sum_mul_adjoint_eq_one`.
  - Lemma `\ref{lemma:probabilistic_bound_norm_L}`: `gaussianWeightOp_tail_le`,
    `gaussianWeightOp_lowerTail_ge`.
  - Corollary `\ref{cor:moment_bound_L_hat}`: `integrable_opNorm_pow_four_gaussianWeightOp`,
    `integral_opNorm_pow_four_gaussianWeightOp_le`,
    `exists_integral_opNorm_pow_four_gaussianWeightOp_le`.
  - Remark `\ref{remark:dimensional_dependence}`:
    `gaussianWeightOp_unit_fourth_moment_lower_bound`.

## Formalization Notes

- In `arXiv:2412.12413v1`, Lemma `\ref{lem:concentration_matrix_gaussian}` omits the factor of $2$
  in the denominator $-l^2 / (2 \nu(B))$ of Tropp's matrix Gaussian tail bound (Tropp 2015,
  Theorem 4.1.1). For $r = 2$, $T = 1$, $B_0 = I_2$ ($\nu(B) = 1$), and $l = 3$, the true tail
  probability $\mathbb{P}(\|g_0 I_2\|_{\mathrm{op}} > 3) = \mathbb{P}(|g_0| > 3) \approx 0.00270$
  strictly exceeds $4 e^{-9} \approx 0.000494$ (`matrixGaussianSeries_missing_two_erratum_witness`),
  whereas the sharp bound $4 e^{-9/2} \approx 0.0444$ holds. In Lemma
  `\ref{lemma:probabilistic_bound_norm_L}`, the existential constant $c > 0$ absorbs the factor $2$.
  All tail and fourth-moment results here formalize the sharp bounds with $2$ in the exponent
  denominator.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2412_12413

/-! ### Square Matrix Gaussian Tail Bounds -/

section MatrixGaussianTail

open scoped Matrix.Norms.L2Operator

/-- Tropp's upper operator-norm tail bound for a square complex matrix Gaussian series:
$\mathbb{P}(\|\sum_{t=1}^T g_t B_t\|_{\mathrm{op}} > l) \le 2 r \exp(-l^2 / (2 \nu(B)))$
whenever $1 \le r$, $\nu(B) > 0$, and $l \ge 0$. -/
theorem matrixGaussianSeries_tail_le {r T : ℕ} (hr : 1 ≤ r)
    (B : Fin T → Matrix (Fin r) (Fin r) ℂ)
    (hσ : 0 < complexMatrixVarianceStat B) {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure (Fin T)).real {g | l < ‖realGaussianMatrixSeries B g‖} ≤
      2 * (r : ℝ) * Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat B)) :=
  measureReal_opNorm_realGaussianMatrixSeries_fin_gt_le hr B hσ hl

/-- Tropp's lower operator-norm tail bound for a square complex matrix Gaussian series:
$1 - 2 r \exp(-l^2 / (2 \nu(B))) \le \mathbb{P}(\|\sum_{t=1}^T g_t B_t\|_{\mathrm{op}} \le l)$
whenever $1 \le r$, $\nu(B) > 0$, and $l \ge 0$. -/
theorem matrixGaussianSeries_lowerTail_ge {r T : ℕ} (hr : 1 ≤ r)
    (B : Fin T → Matrix (Fin r) (Fin r) ℂ)
    (hσ : 0 < complexMatrixVarianceStat B) {l : ℝ} (hl : 0 ≤ l) :
    1 - 2 * (r : ℝ) * Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat B)) ≤
      (realGaussianSeriesMeasure (Fin T)).real {g | ‖realGaussianMatrixSeries B g‖ ≤ l} := by
  have hmn : 2 ≤ Fintype.card (Fin r) + Fintype.card (Fin r) := by
    simp only [Fintype.card_fin]
    omega
  simpa only [Fintype.card_fin, two_mul] using
    one_sub_le_measureReal_opNorm_realGaussianMatrixSeries_le hmn B hσ hl

/-- Sharpness witness for the denominator factor $2$ in the matrix Gaussian tail exponent:
at $r = 2$, $T = 1$, $B_0 = I_2$ ($\nu(B) = 1$), and $l = 3$, omitting the factor $2$ gives
$2 r \exp(-l^2 / \nu(B)) < \mathbb{P}(\|\sum_{t=1}^T g_t B_t\|_{\mathrm{op}} > l)$. -/
theorem matrixGaussianSeries_missing_two_erratum_witness :
    let r : ℕ := 2
    let T : ℕ := 1
    let B : Fin T → Matrix (Fin r) (Fin r) ℂ := fun _ ↦ 1
    let l : ℝ := 3
    complexMatrixVarianceStat B = 1 ∧
      2 * (r : ℝ) * Real.exp (-l ^ 2 / complexMatrixVarianceStat B) <
        (realGaussianSeriesMeasure (Fin T)).real {g | l < ‖realGaussianMatrixSeries B g‖} := by
  simpa only [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num] using
    counterexample_realGaussianMatrixSeries_missing_two

end MatrixGaussianTail

/-! ### Operator Variance Statistic and Orthonormal-Basis Matrix Bridge -/

section OperatorVarianceAndBridge

open scoped Matrix.Norms.L2Operator

/-- Matrix variance statistic
$\nu(\{L_t\}_{t=1}^T) = \max\bigl(\|\sum_{t=1}^T L_t L_t^\dagger\|_{\mathrm{op}},
\|\sum_{t=1}^T L_t^\dagger L_t\|_{\mathrm{op}}\bigr)$
for a finite family of endomorphisms $L_t : S \to_{\mathbb{C}} S$. -/
def opVarianceStat {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) : ℝ :=
  max ‖(∑ t, L t * LinearMap.adjoint (L t)).toContinuousLinearMap‖
    ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖

theorem opVarianceStat_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) :
    opVarianceStat L =
      max ‖(∑ t, L t * LinearMap.adjoint (L t)).toContinuousLinearMap‖
        ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ := rfl

theorem opVarianceStat_nonneg {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) :
    0 ≤ opVarianceStat L :=
  le_trans (norm_nonneg _) (le_max_left _ _)

@[simp, grind =]
theorem opVarianceStat_zero {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T : ℕ} :
    opVarianceStat (0 : Fin T → (S →ₗ[ℂ] S)) = 0 := by
  simp [opVarianceStat_def]

private lemma opNorm_toContinuousLinearMap_eq_toMatrix {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (e : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S) (A : S →ₗ[ℂ] S) :
    ‖A.toContinuousLinearMap‖ = ‖LinearMap.toMatrix e.toBasis e.toBasis A‖ := by
  let r := Module.finrank ℂ S
  let M : Matrix (Fin r) (Fin r) ℂ := LinearMap.toMatrix e.toBasis e.toBasis A
  let U : S ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r) := e.repr
  have hact : ∀ y : EuclideanSpace ℂ (Fin r),
      Matrix.toEuclideanCLM (𝕜 := ℂ) M y = U (A (U.symm y)) := by
    let b := (EuclideanSpace.basisFun (Fin r) ℂ).toBasis
    have hlin : (Matrix.toEuclideanCLM (𝕜 := ℂ) M).toLinearMap =
        U.toLinearMap ∘ₗ A ∘ₗ U.symm.toLinearMap := by
      refine b.ext fun j ↦ ?_
      apply WithLp.ofLp_injective 2
      ext i
      simp only [b, U, M, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
        EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply, Matrix.toEuclideanCLM_apply_apply,
        LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply, e.coe_toBasis]
      have hsymm : (e.repr.symm.toLinearEquiv : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] S)
          (PiLp.single 2 j 1) = e j :=
        e.repr_symm_single j
      have hcoe : ∀ y : S,
          (e.repr.toLinearEquiv : S →ₗ[ℂ] EuclideanSpace ℂ (Fin r)) y = e.repr y :=
        fun _ ↦ rfl
      rw [hsymm, hcoe, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    intro y
    exact LinearMap.congr_fun hlin y
  have hle1 : ‖A.toContinuousLinearMap‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖A x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖x‖
    calc ‖A x‖
        = ‖U (A (U.symm (U x)))‖ := by rw [U.symm_apply_apply, U.norm_map]
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (U x)‖ := by rw [hact (U x)]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖U x‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm (U x)
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖x‖ := by rw [U.norm_map]
  have hle2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ ‖A.toContinuousLinearMap‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    rw [hact y, U.norm_map, ← U.symm.norm_map y]
    exact A.toContinuousLinearMap.le_opNorm (U.symm y)
  rw [le_antisymm hle1 hle2, Matrix.l2_opNorm_toEuclideanCLM]

private lemma toMatrix_adjoint_eq_conjTranspose {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (e : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S) (A : S →ₗ[ℂ] S) :
    LinearMap.toMatrix e.toBasis e.toBasis (LinearMap.adjoint A) =
      (LinearMap.toMatrix e.toBasis e.toBasis A)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    e.coe_toBasis_repr_apply, e.coe_toBasis_repr_apply, e.coe_toBasis,
    e.repr_apply_apply, e.repr_apply_apply, LinearMap.adjoint_inner_right]
  exact (inner_conj_symm (𝕜 := ℂ) (A (e i)) (e j)).symm

private lemma toMatrix_gaussianWeightOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {T : ℕ}
    (e : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S)
    (L : Fin T → (S →ₗ[ℂ] S)) (g : Fin T → ℝ) :
    LinearMap.toMatrix e.toBasis e.toBasis (gaussianWeightOp L g) =
      realGaussianMatrixSeries (fun t ↦ LinearMap.toMatrix e.toBasis e.toBasis (L t)) g := by
  rw [gaussianWeightOp_def, realGaussianMatrixSeries_def, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul]

/-- Isometry between the operator norm of the Gaussian weight operator
$\hat{L}(g) = \sum_{t=1}^T g_t L_t$ and the Euclidean operator norm of its matrix representation
in any orthonormal basis of $S$. -/
theorem opNorm_gaussianWeightOp_eq_matrix {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    (e : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S)
    (L : Fin T → (S →ₗ[ℂ] S)) (g : Fin T → ℝ) :
    ‖(gaussianWeightOp L g).toContinuousLinearMap‖ =
      ‖realGaussianMatrixSeries (fun t ↦ LinearMap.toMatrix e.toBasis e.toBasis (L t)) g‖ := by
  rw [opNorm_toContinuousLinearMap_eq_toMatrix e, toMatrix_gaussianWeightOp e L g]

/-- Equality between the operator variance statistic $\nu(\{L_t\})$ and the matrix variance
statistic $\nu(\{M_t\})$ of the matrix representations $M_t$ in any orthonormal basis of $S$. -/
theorem opVarianceStat_eq_complexMatrixVarianceStat {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    (e : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S)
    (L : Fin T → (S →ₗ[ℂ] S)) :
    opVarianceStat L =
      complexMatrixVarianceStat (fun t ↦ LinearMap.toMatrix e.toBasis e.toBasis (L t)) := by
  let M : Fin T → Matrix (Fin (Module.finrank ℂ S)) (Fin (Module.finrank ℂ S)) ℂ :=
    fun t ↦ LinearMap.toMatrix e.toBasis e.toBasis (L t)
  rw [opVarianceStat_def, complexMatrixVarianceStat_def,
    opNorm_toContinuousLinearMap_eq_toMatrix e, opNorm_toContinuousLinearMap_eq_toMatrix e]
  have h1 : LinearMap.toMatrix e.toBasis e.toBasis (∑ t, L t * LinearMap.adjoint (L t)) =
      ∑ t, M t * (M t)ᴴ := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [LinearMap.toMatrix_mul, toMatrix_adjoint_eq_conjTranspose]
  have h2 : LinearMap.toMatrix e.toBasis e.toBasis (∑ t, LinearMap.adjoint (L t) * L t) =
      ∑ t, (M t)ᴴ * M t := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [LinearMap.toMatrix_mul, toMatrix_adjoint_eq_conjTranspose]
  rw [h1, h2]

private lemma one_le_opVarianceStat_of_sum_mul_adjoint_eq_one {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    {L : Fin T → (S →ₗ[ℂ] S)} (hdim : 1 ≤ Module.finrank ℂ S)
    (hsum : ∑ t, L t * LinearMap.adjoint (L t) = 1) :
    1 ≤ opVarianceStat L := by
  have _ : Nontrivial S := Module.finrank_pos_iff.mp hdim
  have hid : (1 : S →ₗ[ℂ] S).toContinuousLinearMap = (1 : S →L[ℂ] S) := rfl
  rw [opVarianceStat_def, hsum, hid, norm_one]
  exact le_max_left 1 _

/-- Under the partition-of-unity condition $\sum_{t=1}^T L_t L_t^\dagger = \mathrm{id}_S$ on a
nonzero finite-dimensional Hilbert space, $\nu(\{L_t\}) \le \max(1, v)$ whenever
$\|\sum_{t=1}^T L_t^\dagger L_t\|_{\mathrm{op}} \le v$. -/
theorem opVarianceStat_le_of_sum_mul_adjoint_eq_one {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    {L : Fin T → (S →ₗ[ℂ] S)} (hdim : 1 ≤ Module.finrank ℂ S)
    (hsum : ∑ t, L t * LinearMap.adjoint (L t) = 1) {v : ℝ}
    (hv : ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤ v) :
    opVarianceStat L ≤ max 1 v := by
  have _ : Nontrivial S := Module.finrank_pos_iff.mp hdim
  have hid : (1 : S →ₗ[ℂ] S).toContinuousLinearMap = (1 : S →L[ℂ] S) := rfl
  rw [opVarianceStat_def, hsum, hid, norm_one]
  exact max_le_max_left 1 hv

/-- Logarithmic variance bound: if $\dim S = r \ge 2$,
$\sum_{t=1}^T L_t L_t^\dagger = \mathrm{id}_S$, and
$\|\sum_{t=1}^T L_t^\dagger L_t\|_{\mathrm{op}} \le c \log r$ ($c \ge 0$), then
$\nu(\{L_t\}) \le \max(c, 1 / \log 2) \log r$. -/
theorem opVarianceStat_le_mul_log_of_sum_mul_adjoint_eq_one {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    {L : Fin T → (S →ₗ[ℂ] S)} (hdim : 2 ≤ Module.finrank ℂ S)
    (hsum : ∑ t, L t * LinearMap.adjoint (L t) = 1) {c : ℝ} (hc : 0 ≤ c)
    (hv : ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
      c * Real.log (Module.finrank ℂ S)) :
    opVarianceStat L ≤ max c (1 / Real.log 2) * Real.log (Module.finrank ℂ S) := by
  have hdim1 : 1 ≤ Module.finrank ℂ S := by omega
  have h1 : opVarianceStat L ≤ max 1 (c * Real.log (Module.finrank ℂ S)) :=
    opVarianceStat_le_of_sum_mul_adjoint_eq_one hdim1 hsum hv
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_ge2 : (2 : ℝ) ≤ (Module.finrank ℂ S : ℝ) := by exact_mod_cast hdim
  have hlog_ge : Real.log 2 ≤ Real.log (Module.finrank ℂ S) :=
    Real.log_le_log (by norm_num) hr_ge2
  have hlog_pos : 0 < Real.log (Module.finrank ℂ S) := lt_of_lt_of_le hlog2_pos hlog_ge
  set c' : ℝ := max c (1 / Real.log 2)
  have hc'_ge_inv : 1 / Real.log 2 ≤ c' := le_max_right _ _
  have hc'_ge_c : c ≤ c' := le_max_left _ _
  have hc'_nn : 0 ≤ c' := le_trans hc hc'_ge_c
  have hleft : 1 ≤ c' * Real.log (Module.finrank ℂ S) := by
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ c' * Real.log (Module.finrank ℂ S) :=
          mul_le_mul hc'_ge_inv hlog_ge hlog2_pos.le hc'_nn
  have hright : c * Real.log (Module.finrank ℂ S) ≤ c' * Real.log (Module.finrank ℂ S) :=
    mul_le_mul_of_nonneg_right hc'_ge_c hlog_pos.le
  exact h1.trans (max_le hleft hright)

/-- Application of `opVarianceStat_le_of_sum_mul_adjoint_eq_one` to equipartition weight operators
$L_t^\pi(\Theta)$ and their variance operator $\mathcal{L}^\pi(\Theta)$. -/
theorem opVarianceStat_equipartitionWeightOp_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ} (hr : 1 ≤ r)
    (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S} (hv : FiniteFrame.IsParseval ℂ v)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) {bound : ℝ}
    (hbound : ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ ≤ bound) :
    opVarianceStat (equipartitionWeightOp e v π Θ) ≤ max 1 bound := by
  have hdim : 1 ≤ Module.finrank ℂ S := by
    rw [e.repr.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    exact hr
  refine opVarianceStat_le_of_sum_mul_adjoint_eq_one hdim
    (sum_equipartitionWeightOp_mul_adjoint e hv π Θ) ?_
  simpa only [equipartitionVarianceOp_def, equipartitionGramBlock_def] using hbound

end OperatorVarianceAndBridge

/-! ### Concentration and Fourth-Moment Bounds for Gaussian Weight Operators -/

section GaussianWeightConcentration

open scoped Matrix.Norms.L2Operator

private lemma exists_matrixFamily_of_gaussianWeightOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    {L : Fin T → (S →ₗ[ℂ] S)} (hdim : 2 ≤ Module.finrank ℂ S)
    (hsum : ∑ t, L t * LinearMap.adjoint (L t) = 1) {c : ℝ} (hc : 0 ≤ c)
    (hv : ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
      c * Real.log (Module.finrank ℂ S)) :
    ∃ M : Fin T → Matrix (Fin (Module.finrank ℂ S)) (Fin (Module.finrank ℂ S)) ℂ,
      0 < complexMatrixVarianceStat M ∧
      complexMatrixVarianceStat M ≤ max c (1 / Real.log 2) * Real.log (Module.finrank ℂ S) ∧
      ∀ g : Fin T → ℝ,
        ‖(gaussianWeightOp L g).toContinuousLinearMap‖ = ‖realGaussianMatrixSeries M g‖ := by
  let e := stdOrthonormalBasis ℂ S
  let M : Fin T → Matrix (Fin (Module.finrank ℂ S)) (Fin (Module.finrank ℂ S)) ℂ :=
    fun t ↦ LinearMap.toMatrix e.toBasis e.toBasis (L t)
  have hdim1 : 1 ≤ Module.finrank ℂ S := by omega
  have hvar_eq : complexMatrixVarianceStat M = opVarianceStat L :=
    (opVarianceStat_eq_complexMatrixVarianceStat e L).symm
  refine ⟨M, ?_, ?_, fun g ↦ opNorm_gaussianWeightOp_eq_matrix e L g⟩
  · rw [hvar_eq]
    exact lt_of_lt_of_le zero_lt_one (one_le_opVarianceStat_of_sum_mul_adjoint_eq_one hdim1 hsum)
  · rw [hvar_eq]
    exact opVarianceStat_le_mul_log_of_sum_mul_adjoint_eq_one hdim hsum hc hv

private lemma exp_neg_sq_div_two_le {r : ℕ} (hr : 2 ≤ r) {σsq c' l : ℝ}
    (hσ_pos : 0 < σsq) (hvar_le : σsq ≤ c' * Real.log r) :
    Real.exp (-l ^ 2 / (2 * σsq)) ≤ Real.exp (-l ^ 2 / (2 * c' * Real.log r)) := by
  refine Real.exp_le_exp.mpr ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog_pos : 0 < Real.log r :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hr_ge2)
  have hden_pos : 0 < 2 * σsq := by positivity
  have hden_le : 2 * σsq ≤ 2 * c' * Real.log r := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hvar_le (by norm_num)
  have hinv_le : (2 * c' * Real.log r)⁻¹ ≤ (2 * σsq)⁻¹ :=
    inv_anti₀ hden_pos hden_le
  have hdiv_le : l ^ 2 / (2 * c' * Real.log r) ≤ l ^ 2 / (2 * σsq) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_le (sq_nonneg l)
  linarith [show -l ^ 2 / (2 * σsq) = -(l ^ 2 / (2 * σsq)) by ring,
    show -l ^ 2 / (2 * c' * Real.log r) = -(l ^ 2 / (2 * c' * Real.log r)) by ring]

private lemma gaussianWeightOp_tail_le_of_nonneg {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    {L : Fin T → (S →ₗ[ℂ] S)} (hdim : 2 ≤ Module.finrank ℂ S)
    (hsum : ∑ t, L t * LinearMap.adjoint (L t) = 1) {c : ℝ} (hc : 0 ≤ c)
    (hv : ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
      c * Real.log (Module.finrank ℂ S))
    {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure (Fin T)).real
      {g | l < ‖(gaussianWeightOp L g).toContinuousLinearMap‖} ≤
      2 * (Module.finrank ℂ S : ℝ) *
        Real.exp (-l ^ 2 / (2 * max c (1 / Real.log 2) * Real.log (Module.finrank ℂ S))) := by
  obtain ⟨M, hvar_pos, hvar_le, hnorm⟩ :=
    exists_matrixFamily_of_gaussianWeightOp hdim hsum hc hv
  have hset : {g : Fin T → ℝ | l < ‖(gaussianWeightOp L g).toContinuousLinearMap‖} =
      {g : Fin T → ℝ | l < ‖realGaussianMatrixSeries M g‖} := by
    ext g
    simp only [Set.mem_ofPred_eq, hnorm g]
  rw [hset]
  exact (matrixGaussianSeries_tail_le (by omega : 1 ≤ Module.finrank ℂ S) M hvar_pos hl).trans
    (mul_le_mul_of_nonneg_left
      (exp_neg_sq_div_two_le hdim hvar_pos hvar_le) (by positivity))

/-- Upper operator-norm tail probability bound for $\hat{L} = \sum_{t=1}^T g_t L_t$ when
$\dim S = r \ge 2$, $\sum_{t=1}^T L_t L_t^\dagger = \mathrm{id}_S$, and
$\|\sum_{t=1}^T L_t^\dagger L_t\|_{\mathrm{op}} \le c \log r$ ($c > 0$). -/
theorem gaussianWeightOp_tail_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    {L : Fin T → (S →ₗ[ℂ] S)} (hdim : 2 ≤ Module.finrank ℂ S)
    (hsum : ∑ t, L t * LinearMap.adjoint (L t) = 1) {c : ℝ} (hc : 0 < c)
    (hv : ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
      c * Real.log (Module.finrank ℂ S))
    {l : ℝ} (hl : 0 ≤ l) :
    (realGaussianSeriesMeasure (Fin T)).real
      {g | l < ‖(gaussianWeightOp L g).toContinuousLinearMap‖} ≤
      2 * (Module.finrank ℂ S : ℝ) *
        Real.exp (-l ^ 2 / (2 * max c (1 / Real.log 2) * Real.log (Module.finrank ℂ S))) :=
  gaussianWeightOp_tail_le_of_nonneg hdim hsum hc.le hv hl

/-- Lower operator-norm tail probability bound for $\hat{L} = \sum_{t=1}^T g_t L_t$: with
$c' = \max(c, 1 / \log 2) > 0$,
$\mathbb{P}(\|\hat{L}\|_{\mathrm{op}} \le l) \ge 1 - 2 r \exp(-l^2 / (2 c' \log r))$ for all
$l \ge 0$. -/
theorem gaussianWeightOp_lowerTail_ge {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    {L : Fin T → (S →ₗ[ℂ] S)} (hdim : 2 ≤ Module.finrank ℂ S)
    (hsum : ∑ t, L t * LinearMap.adjoint (L t) = 1) {c : ℝ} (hc : 0 < c)
    (hv : ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
      c * Real.log (Module.finrank ℂ S))
    {l : ℝ} (hl : 0 ≤ l) :
    1 - 2 * (Module.finrank ℂ S : ℝ) *
        Real.exp (-l ^ 2 / (2 * max c (1 / Real.log 2) * Real.log (Module.finrank ℂ S))) ≤
      (realGaussianSeriesMeasure (Fin T)).real
        {g | ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ≤ l} := by
  obtain ⟨M, hvar_pos, hvar_le, hnorm⟩ :=
    exists_matrixFamily_of_gaussianWeightOp hdim hsum hc.le hv
  have hset : {g : Fin T → ℝ | ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ≤ l} =
      {g : Fin T → ℝ | ‖realGaussianMatrixSeries M g‖ ≤ l} := by
    ext g
    simp only [Set.mem_ofPred_eq, hnorm g]
  rw [hset]
  have hlow := matrixGaussianSeries_lowerTail_ge (by omega : 1 ≤ Module.finrank ℂ S) M hvar_pos hl
  have hmul_le : 2 * (Module.finrank ℂ S : ℝ) *
      Real.exp (-l ^ 2 / (2 * complexMatrixVarianceStat M)) ≤
      2 * (Module.finrank ℂ S : ℝ) *
        Real.exp (-l ^ 2 / (2 * max c (1 / Real.log 2) * Real.log (Module.finrank ℂ S))) :=
    mul_le_mul_of_nonneg_left
      (exp_neg_sq_div_two_le hdim hvar_pos hvar_le) (by positivity)
  linarith

/-- Integrability of the fourth power of the operator norm
$g \mapsto \|\hat{L}(g)\|_{\mathrm{op}}^4$ under `realGaussianSeriesMeasure (Fin T)`. -/
theorem integrable_opNorm_pow_four_gaussianWeightOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    (L : Fin T → (S →ₗ[ℂ] S)) :
    Integrable (fun g : Fin T → ℝ ↦ ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4)
      (realGaussianSeriesMeasure (Fin T)) := by
  let e := stdOrthonormalBasis ℂ S
  let M := fun t ↦ LinearMap.toMatrix e.toBasis e.toBasis (L t)
  refine (integrable_opNorm_pow_realGaussianMatrixSeries M 4).congr (ae_of_all _ fun g ↦ ?_)
  dsimp only [M]
  rw [opNorm_gaussianWeightOp_eq_matrix e L g]

private lemma integral_Ioi_tail_cube_exp {r : ℕ} (hr : 2 ≤ r) {σsq u₀ : ℝ}
    (hσ : 0 < σsq) (hu₀_pos : 0 < u₀) (hu₀ : u₀ ^ 2 = 4 * σsq * Real.log r) :
    let f : ℝ → ℝ := fun t ↦ 8 * (r : ℝ) * t ^ 3 * Real.exp (-t ^ 2 / (2 * σsq))
    IntegrableOn f (Set.Ioi u₀) ∧
      ∫ t in Set.Ioi u₀, f t = (32 * Real.log r + 16) * σsq ^ 2 / (r : ℝ) := by
  intro f
  set Lr : ℝ := Real.log r
  let G : ℝ → ℝ := fun t ↦
    -(8 * (r : ℝ) * σsq * (t ^ 2 + 2 * σsq) * Real.exp (-t ^ 2 / (2 * σsq)))
  have hderiv : ∀ t ∈ Set.Ici u₀, HasDerivAt G (f t) t := by
    intro t _
    have hpoly : HasDerivAt (fun x : ℝ ↦ -(8 * (r : ℝ) * σsq * (x ^ 2 + 2 * σsq)))
        (-(8 * (r : ℝ) * σsq * (2 * t))) t := by
      simpa using (((hasDerivAt_pow 2 t).add_const (2 * σsq)).const_mul
        (8 * (r : ℝ) * σsq)).fun_neg
    have hexp_arg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * σsq)) (-t / σsq) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * σsq)) (-(2 * t) / (2 * σsq)) t := by
        simpa using ((hasDerivAt_pow 2 t).fun_neg).div_const (2 * σsq)
      have hval : -(2 * t) / (2 * σsq) = -t / σsq := by
        field_simp [hσ.ne']
      rwa [hval] at h1
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σsq)))
        (Real.exp (-t ^ 2 / (2 * σsq)) * (-t / σsq)) t :=
      Real.hasDerivAt_exp _ |>.comp t hexp_arg
    have hprod := hpoly.fun_mul hexp
    have hval : -(8 * (r : ℝ) * σsq * (2 * t)) * Real.exp (-t ^ 2 / (2 * σsq)) +
        -(8 * (r : ℝ) * σsq * (t ^ 2 + 2 * σsq)) *
          (Real.exp (-t ^ 2 / (2 * σsq)) * (-t / σsq)) = f t := by
      dsimp only [f]
      field_simp [hσ.ne']
      ring
    have hG_def : G = fun x : ℝ ↦
        -(8 * (r : ℝ) * σsq * (x ^ 2 + 2 * σsq)) * Real.exp (-x ^ 2 / (2 * σsq)) := by
      ext x
      ring
    rw [hG_def]
    exact hval ▸ hprod
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hf_nn : ∀ t ∈ Set.Ioi u₀, 0 ≤ f t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have ht_pos : 0 < t := lt_trans hu₀_pos ht
    dsimp only [f]
    positivity
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have harg_lim : Tendsto (fun t : ℝ ↦ t ^ 2 / (2 * σsq)) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
    have hterm1 : Tendsto (fun t : ℝ ↦
        (t ^ 2 / (2 * σsq)) ^ 1 * Real.exp (-(t ^ 2 / (2 * σsq)))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp harg_lim
    have hterm2 : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / (2 * σsq)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp harg_lim
    have hG_eq : G = fun t : ℝ ↦ -(8 * (r : ℝ) * σsq * (2 * σsq)) *
        ((t ^ 2 / (2 * σsq)) ^ 1 * Real.exp (-(t ^ 2 / (2 * σsq))) +
          Real.exp (-(t ^ 2 / (2 * σsq)))) := by
      ext t
      dsimp only [G]
      rw [show -t ^ 2 / (2 * σsq) = -(t ^ 2 / (2 * σsq)) by ring, pow_one]
      field_simp [hσ.ne']
    rw [hG_eq]
    simpa using (hterm1.add hterm2).const_mul (-(8 * (r : ℝ) * σsq * (2 * σsq)))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hf_nn hG_lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf_nn hG_lim]
  dsimp only [G]
  have hexp_val : Real.exp (-u₀ ^ 2 / (2 * σsq)) = (r : ℝ)⁻¹ * (r : ℝ)⁻¹ := by
    have harg : -u₀ ^ 2 / (2 * σsq) = (-Lr) + (-Lr) := by
      rw [hu₀]
      field_simp [hσ.ne']
      ring
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hr_pos]
  rw [hexp_val, hu₀, zero_sub, neg_neg]
  field_simp [hr_pos.ne']
  ring

private lemma integral_opNorm_pow_four_realGaussianMatrixSeries_fin_le
    {r T : ℕ} (hr : 2 ≤ r) (M : Fin T → Matrix (Fin r) (Fin r) ℂ)
    (hσ : 0 < complexMatrixVarianceStat M) {c' : ℝ}
    (hvar : complexMatrixVarianceStat M ≤ c' * Real.log r) :
    ∫ g, ‖realGaussianMatrixSeries M g‖ ^ 4 ∂realGaussianSeriesMeasure (Fin T) ≤
      (16 + 32 / (Real.log 2) ^ 2) * c' ^ 2 * (Real.log r) ^ 4 := by
  set μ := realGaussianSeriesMeasure (Fin T)
  set σsq := complexMatrixVarianceStat M
  set Lr : ℝ := Real.log (r : ℝ)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Lr := Real.log_le_log (by norm_num) hr_ge2
  have hLr_pos : 0 < Lr := lt_of_lt_of_le hlog2_pos hlog2_le
  set X : (Fin T → ℝ) → ℝ := fun g ↦ ‖realGaussianMatrixSeries M g‖
  have hX_eq : X = fun g : Fin T → ℝ ↦ ‖∑ t, (g t : ℂ) • M t‖ := by
    ext g
    dsimp only [X]
    rw [realGaussianMatrixSeries_def]
  have hX_cont : Continuous X := by
    rw [hX_eq]
    exact (continuous_finsetSum _ fun t _ ↦
      (Complex.continuous_ofReal.comp (continuous_apply t)).smul continuous_const).norm
  have hint4 : Integrable (fun g ↦ X g ^ 4) μ :=
    integrable_opNorm_pow_realGaussianMatrixSeries M 4
  have hcake : ∫⁻ g, ENNReal.ofReal (X g ^ 4) ∂μ =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3) := by
    have hpow_eq (g : Fin T → ℝ) : ∫ t in (0 : ℝ)..X g, 4 * t ^ 3 = X g ^ 4 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      ring
    simpa only [X, hpow_eq] using lintegral_comp_eq_lintegral_meas_lt_mul μ
      (ae_of_all _ fun g ↦ norm_nonneg _) hX_cont.measurable.aemeasurable
      (fun t _ ↦ (by fun_prop : Continuous fun u : ℝ ↦ 4 * u ^ 3).intervalIntegrable 0 t)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := ht
        positivity)
  set u₀ : ℝ := 2 * Real.sqrt (σsq * Lr)
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_sq : u₀ ^ 2 = 4 * σsq * Lr := by
    dsimp only [u₀]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  set tailFn : ℝ → ℝ := fun t ↦ 8 * (r : ℝ) * t ^ 3 * Real.exp (-t ^ 2 / (2 * σsq))
  have hpt_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3) ≤
        (Set.Ioc (0 : ℝ) u₀).indicator (fun t ↦ ENNReal.ofReal (4 * t ^ 3)) t +
          (Set.Ioi u₀).indicator (fun t ↦ ENNReal.ofReal (tailFn t)) t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have hcoeff_nn : 0 ≤ 4 * t ^ 3 := by positivity
    rcases le_or_gt t u₀ with ht_le | hu₀_lt
    · have hmem : t ∈ Set.Ioc (0 : ℝ) u₀ := ⟨ht, ht_le⟩
      have hnmem : t ∉ Set.Ioi u₀ := fun h ↦ by rw [Set.mem_Ioi] at h; linarith
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem, add_zero]
      exact (mul_le_mul_of_nonneg_right (prob_le_one (μ := μ)) bot_le).trans_eq (one_mul _)
    · have hnmem : t ∉ Set.Ioc (0 : ℝ) u₀ := fun h ↦ by linarith [h.2]
      have hmem : t ∈ Set.Ioi u₀ := hu₀_lt
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem hmem, zero_add]
      have htail := matrixGaussianSeries_tail_le (by omega : 1 ≤ r) M hσ ht.le
      rw [← ofReal_measureReal]
      have hmul_eq : 2 * (r : ℝ) * Real.exp (-t ^ 2 / (2 * σsq)) * (4 * t ^ 3) = tailFn t := by
        dsimp only [tailFn]
        ring
      calc ENNReal.ofReal (μ.real {g | t < X g}) * ENNReal.ofReal (4 * t ^ 3)
          ≤ ENNReal.ofReal (2 * (r : ℝ) * Real.exp (-t ^ 2 / (2 * σsq))) *
              ENNReal.ofReal (4 * t ^ 3) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal htail) bot_le
        _ = ENNReal.ofReal (2 * (r : ℝ) * Real.exp (-t ^ 2 / (2 * σsq)) * (4 * t ^ 3)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (tailFn t) := by rw [hmul_eq]
  have hpiece1 :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          (Set.Ioc (0 : ℝ) u₀).indicator (fun t ↦ ENNReal.ofReal (4 * t ^ 3)) t =
        ENNReal.ofReal (u₀ ^ 4) := by
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ 4 * t ^ 3) (Set.Ioc 0 u₀) :=
      (by fun_prop : Continuous fun t : ℝ ↦ 4 * t ^ 3).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        positivity)]
    congr 1
    rw [← intervalIntegral.integral_of_le hu₀_pos.le, intervalIntegral.integral_const_mul,
      integral_pow]
    ring
  obtain ⟨hint_tail, heval_tail⟩ := integral_Ioi_tail_cube_exp hr hσ hu₀_pos hu₀_sq
  have hpiece2 :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          (Set.Ioi u₀).indicator (fun t ↦ ENNReal.ofReal (tailFn t)) t =
        ENNReal.ofReal ((32 * Lr + 16) * σsq ^ 2 / (r : ℝ)) := by
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi hu₀_pos.le)]
    have hnn_tail : ∀ᵐ t ∂volume.restrict (Set.Ioi u₀), 0 ≤ tailFn t :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Set.mem_Ioi] at ht
        have ht0 : 0 < t := lt_trans hu₀_pos ht
        dsimp only [tailFn]
        positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tail hnn_tail, heval_tail]
  have hlint_sum :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3) ≤
        ENNReal.ofReal (u₀ ^ 4 + (32 * Lr + 16) * σsq ^ 2 / (r : ℝ)) := by
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt_le)).trans ?_
    have hf_meas : Measurable (fun t : ℝ ↦
        (Set.Ioc (0 : ℝ) u₀).indicator (fun t ↦ ENNReal.ofReal (4 * t ^ 3)) t) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioc
    rw [lintegral_add_left hf_meas
        (fun t : ℝ ↦ (Set.Ioi u₀).indicator (fun t ↦ ENNReal.ofReal (tailFn t)) t),
      hpiece1, hpiece2, ENNReal.ofReal_add (by positivity) (by positivity)]
  have hcake' : ENNReal.ofReal (∫ g, X g ^ 4 ∂μ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {g | t < X g} * ENNReal.ofReal (4 * t ^ 3) :=
    (ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun g ↦ by positivity)).trans hcake
  have hint_le : ∫ g, X g ^ 4 ∂μ ≤ u₀ ^ 4 + (32 * Lr + 16) * σsq ^ 2 / (r : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hcake' ▸ hlint_sum)
  have hu₀_four : u₀ ^ 4 = 16 * σsq ^ 2 * Lr ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu₀_sq]
    ring
  have hσ_sq_le : σsq ^ 2 ≤ c' ^ 2 * Lr ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (by linarith) hvar
  have hterm1 : 16 * σsq ^ 2 * Lr ^ 2 ≤ 16 * c' ^ 2 * Lr ^ 4 := by
    calc 16 * σsq ^ 2 * Lr ^ 2
        ≤ 16 * (c' ^ 2 * Lr ^ 2) * Lr ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_sq_le (by positivity))
            (sq_nonneg Lr)
      _ = 16 * c' ^ 2 * Lr ^ 4 := by ring
  have hterm2 : (32 * Lr + 16) * σsq ^ 2 / (r : ℝ) ≤ (32 / (Real.log 2) ^ 2) * c' ^ 2 * Lr ^ 4 := by
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hinv_le1 : 1 / Real.log 2 ≤ 1 / (Real.log 2) ^ 2 := by
      rw [div_le_div_iff₀ hlog2_pos (sq_pos_of_pos hlog2_pos)]
      nlinarith
    have hge1 : 1 ≤ Lr / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
    have hge1_sq : 1 ≤ Lr ^ 2 / (Real.log 2) ^ 2 :=
      (one_le_div (sq_pos_of_pos hlog2_pos)).mpr (pow_le_pow_left₀ hlog2_pos.le hlog2_le 2)
    have hcoeff_r : (32 * Lr + 16) / (r : ℝ) ≤ (32 / (Real.log 2) ^ 2) * Lr ^ 2 := by
      have hdiv2 : (32 * Lr + 16) / (r : ℝ) ≤ (32 * Lr + 16) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hr_ge2
      have hLr_le : Lr ≤ Lr ^ 2 / Real.log 2 := by
        calc Lr = Lr * 1 := (mul_one Lr).symm
          _ ≤ Lr * (Lr / Real.log 2) := mul_le_mul_of_nonneg_left hge1 hLr_pos.le
          _ = Lr ^ 2 / Real.log 2 := by ring
      calc (32 * Lr + 16) / (r : ℝ)
          ≤ 16 * Lr + 8 := by linarith
        _ ≤ 16 * (Lr ^ 2 / Real.log 2) + 8 * (Lr ^ 2 / (Real.log 2) ^ 2) := by
            have h16' : 16 * Lr ≤ 16 * (Lr ^ 2 / Real.log 2) :=
              mul_le_mul_of_nonneg_left hLr_le (by norm_num : (0 : ℝ) ≤ 16)
            have h8' : (8 : ℝ) ≤ 8 * (Lr ^ 2 / (Real.log 2) ^ 2) :=
              le_mul_of_one_le_right (by norm_num) hge1_sq
            exact add_le_add h16' h8'
        _ = (16 * (1 / Real.log 2) + 8 / (Real.log 2) ^ 2) * Lr ^ 2 := by ring
        _ ≤ (16 * (1 / (Real.log 2) ^ 2) + 8 / (Real.log 2) ^ 2) * Lr ^ 2 := by
            have h16 : 16 * (1 / Real.log 2) ≤ 16 * (1 / (Real.log 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hinv_le1 (by norm_num : (0 : ℝ) ≤ 16)
            gcongr
        _ ≤ (32 / (Real.log 2) ^ 2) * Lr ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg Lr)
            have h24 : 16 * (1 / (Real.log 2) ^ 2) + 8 / (Real.log 2) ^ 2 =
                24 / (Real.log 2) ^ 2 := by ring
            rw [h24]
            exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg (Real.log 2))
    calc (32 * Lr + 16) * σsq ^ 2 / (r : ℝ)
        = ((32 * Lr + 16) / (r : ℝ)) * σsq ^ 2 := by ring
      _ ≤ ((32 / (Real.log 2) ^ 2) * Lr ^ 2) * (c' ^ 2 * Lr ^ 2) :=
          mul_le_mul hcoeff_r hσ_sq_le (sq_nonneg σsq) (by positivity)
      _ = (32 / (Real.log 2) ^ 2) * c' ^ 2 * Lr ^ 4 := by ring
  calc ∫ g, X g ^ 4 ∂μ
      ≤ u₀ ^ 4 + (32 * Lr + 16) * σsq ^ 2 / (r : ℝ) := hint_le
    _ = 16 * σsq ^ 2 * Lr ^ 2 + (32 * Lr + 16) * σsq ^ 2 / (r : ℝ) := by rw [hu₀_four]
    _ ≤ 16 * c' ^ 2 * Lr ^ 4 + (32 / (Real.log 2) ^ 2) * c' ^ 2 * Lr ^ 4 :=
        add_le_add hterm1 hterm2
    _ = (16 + 32 / (Real.log 2) ^ 2) * c' ^ 2 * Lr ^ 4 := by ring

/-- Polylogarithmic fourth-moment bound for the Gaussian weight operator
$\hat{L} = \sum_{t=1}^T g_t L_t$: when $\dim S = r \ge 2$,
$\sum_{t=1}^T L_t L_t^\dagger = \mathrm{id}_S$, and
$\|\sum_{t=1}^T L_t^\dagger L_t\|_{\mathrm{op}} \le c \log r$ ($c \ge 0$),
$\mathbb{E}[\|\hat{L}\|_{\mathrm{op}}^4] \le (16 + 32 / (\log 2)^2)
\max(c, 1 / \log 2)^2 (\log r)^4$. -/
theorem integral_opNorm_pow_four_gaussianWeightOp_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    {L : Fin T → (S →ₗ[ℂ] S)} (hdim : 2 ≤ Module.finrank ℂ S)
    (hsum : ∑ t, L t * LinearMap.adjoint (L t) = 1) {c : ℝ} (hc : 0 ≤ c)
    (hv : ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
      c * Real.log (Module.finrank ℂ S)) :
    ∫ g, ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4
      ∂realGaussianSeriesMeasure (Fin T) ≤
      (16 + 32 / (Real.log 2) ^ 2) * (max c (1 / Real.log 2)) ^ 2 *
        (Real.log (Module.finrank ℂ S)) ^ 4 := by
  obtain ⟨M, hvar_pos, hvar_le, hnorm⟩ :=
    exists_matrixFamily_of_gaussianWeightOp hdim hsum hc hv
  have heq : (fun g : Fin T → ℝ ↦ ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4) =
      fun g : Fin T → ℝ ↦ ‖realGaussianMatrixSeries M g‖ ^ 4 := by
    ext g
    rw [hnorm g]
  rw [heq]
  exact integral_opNorm_pow_four_realGaussianMatrixSeries_fin_le hdim M hvar_pos hvar_le

/-- Existential polylogarithmic fourth-moment bound for $\hat{L} = \sum_{t=1}^T g_t L_t$:
for every $c \ge 0$, there exists $C > 0$ independent of $S, T, L$ such that
$\mathbb{E}[\|\hat{L}\|_{\mathrm{op}}^4] \le C (\log \dim S)^4$ whenever $\dim S \ge 2$,
$\sum_{t=1}^T L_t L_t^\dagger = \mathrm{id}_S$, and
$\|\sum_{t=1}^T L_t^\dagger L_t\|_{\mathrm{op}} \le c \log \dim S$. -/
theorem exists_integral_opNorm_pow_four_gaussianWeightOp_le {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
        {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)),
        2 ≤ Module.finrank ℂ S →
        ∑ t, L t * LinearMap.adjoint (L t) = 1 →
        ‖(∑ t, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
          c * Real.log (Module.finrank ℂ S) →
        ∫ g, ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4
          ∂realGaussianSeriesMeasure (Fin T) ≤
          C * (Real.log (Module.finrank ℂ S)) ^ 4 := by
  refine ⟨(16 + 32 / (Real.log 2) ^ 2) * (max c (1 / Real.log 2)) ^ 2, by positivity, ?_⟩
  intro S _ _ _ T L hdim hsum hv
  exact integral_opNorm_pow_four_gaussianWeightOp_le hdim hsum hc hv

end GaussianWeightConcentration

/-! ### Dimensional Dependence and Non-Vacuity Witness -/

section DimensionalDependence

/-- Unit-variance fourth-moment lower bound: when $T = 1$, $\dim S \ge 1$, and
$L_0 = \mathrm{id}_S$, the variance statistic satisfies $\nu(L) = 1$ while
$\mathbb{E}[\|\hat{L}\|_{\mathrm{op}}^4] = \mathbb{E}[g_0^4] = 3$. -/
theorem gaussianWeightOp_unit_fourth_moment_lower_bound {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] (hdim : 1 ≤ Module.finrank ℂ S)
    (L : Fin 1 → (S →ₗ[ℂ] S)) (hL : L 0 = 1) :
    opVarianceStat L = 1 ∧
      ∫ g, ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4
        ∂realGaussianSeriesMeasure (Fin 1) = 3 := by
  have _ : Nontrivial S := Module.finrank_pos_iff.mp hdim
  have hid : (1 : S →ₗ[ℂ] S).toContinuousLinearMap = (1 : S →L[ℂ] S) := rfl
  have hsum1 : ∑ t : Fin 1, L t * LinearMap.adjoint (L t) = 1 := by
    simp [Finset.univ_unique, hL]
  have hsum2 : ∑ t : Fin 1, LinearMap.adjoint (L t) * L t = 1 := by
    simp [Finset.univ_unique, hL]
  refine ⟨?_, ?_⟩
  · rw [opVarianceStat_def, hsum1, hsum2, hid, norm_one, max_self]
  · have hpt : ∀ g : Fin 1 → ℝ,
        ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4 = (g 0 - 0) ^ 4 := by
      intro g
      have hgop : gaussianWeightOp L g = (g 0 : ℂ) • (1 : S →ₗ[ℂ] S) := by
        simp [gaussianWeightOp_def, Finset.univ_unique, hL]
      have hclm : (gaussianWeightOp L g).toContinuousLinearMap =
          (g 0 : ℂ) • (1 : S →L[ℂ] S) := by
        ext x
        simp [hgop]
      rw [hclm, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, sub_zero]
      have hpow : |g 0| ^ 4 = (g 0) ^ 4 := by
        calc |g 0| ^ 4 = (|g 0| ^ 2) ^ 2 := by ring
          _ = ((g 0) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (g 0) ^ 4 := by ring
      exact hpow
    simp_rw [hpt]
    rw [realGaussianSeriesMeasure_def]
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) (0 : Fin 1)
    have hmap := integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ (by fun_prop : Continuous fun x : ℝ ↦ (x - 0) ^ 4).aestronglyMeasurable
        (μ := gaussianReal (0 : ℝ) (1 : ℝ≥0)))
    rw [hmp.map_eq] at hmap
    rw [← hmap]
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

/-- Non-vacuity witness on $\mathbb{C}^2$ with $T = 1$ and $L_0 = \mathrm{id}_{\mathbb{C}^2}$:
all hypotheses of the concentration and fourth-moment bounds are satisfied with $\nu(L) = 1$,
$\mathbb{E}[\|\hat{L}\|_{\mathrm{op}}^4] = 3$, and explicit tail bound
$\mathbb{P}(\|\hat{L}\|_{\mathrm{op}} \le l) \ge 1 - 4 \exp(-l^2 / 2)$ for all $l \ge 0$. -/
theorem exists_gaussianWeightOp_concentration_witness :
    let S := EuclideanSpace ℂ (Fin 2)
    let L : Fin 1 → (S →ₗ[ℂ] S) := fun _ ↦ 1
    opVarianceStat L = 1 ∧
      ∫ g, ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4
        ∂realGaussianSeriesMeasure (Fin 1) = 3 ∧
      ∀ l : ℝ, 0 ≤ l →
        1 - 4 * Real.exp (-l ^ 2 / 2) ≤
          (realGaussianSeriesMeasure (Fin 1)).real
            {g | ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ≤ l} := by
  intro S L
  have hdim : 2 ≤ Module.finrank ℂ S := by simp [S]
  have hdim1 : 1 ≤ Module.finrank ℂ S := by omega
  obtain ⟨hvar, hmom⟩ := gaussianWeightOp_unit_fourth_moment_lower_bound hdim1 L rfl
  refine ⟨hvar, hmom, fun l hl ↦ ?_⟩
  have hsum : ∑ t : Fin 1, L t * LinearMap.adjoint (L t) = 1 := by
    simp [L, Finset.univ_unique]
  have hv : ‖(∑ t : Fin 1, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
      (1 / Real.log 2) * Real.log (Module.finrank ℂ S) := by
    have _ : Nontrivial S := Module.finrank_pos_iff.mp hdim1
    have hsum2 : ∑ t : Fin 1, LinearMap.adjoint (L t) * L t = 1 := by
      simp [L, Finset.univ_unique]
    have hid : (1 : S →ₗ[ℂ] S).toContinuousLinearMap = (1 : S →L[ℂ] S) := rfl
    rw [hsum2, hid, norm_one]
    have hr2 : Module.finrank ℂ S = 2 := by simp [S]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hr2]
    simp [hlog2_pos.ne']
  have hc : 0 < 1 / Real.log 2 := one_div_pos.mpr (Real.log_pos (by norm_num))
  have hlow := gaussianWeightOp_lowerTail_ge hdim hsum hc hv hl
  have hr2 : (Module.finrank ℂ S : ℝ) = 2 := by simp [S]
  have hmax : max (1 / Real.log 2) (1 / Real.log 2) = 1 / Real.log 2 := max_self _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 2 * max (1 / Real.log 2) (1 / Real.log 2) * Real.log (Module.finrank ℂ S) = 2 := by
    rw [hr2, hmax]
    field_simp [hlog2_pos.ne']
  rw [hr2] at hlow hden
  rwa [hden, show (2 : ℝ) * 2 = 4 by norm_num] at hlow

end DimensionalDependence

end Papers.arxiv_2412_12413
