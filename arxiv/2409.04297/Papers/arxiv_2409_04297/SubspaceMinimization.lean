module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v3, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import Papers.arxiv_2409_04297.SubspaceFramework
public import Papers.arxiv_2409_04297.SingularValueAnalyticity
public import Papers.arxiv_2409_04297.VariationalAbscissa
public import Papers.arxiv_2409_04297.AbscissaDerivative
public import Papers.arxiv_2409_04297.AbscissaDerivativeRemarks
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Large-Scale Subspace Minimization of the Pseudospectral Abscissa

Formalizes Section 4 of Mehrmann and Mengi (`arXiv:2409.04297`):
- Parameter-dependent projected matrix polynomials $P^V(\lambda; \nu) := P(\lambda; \nu) V$
  (`RectParamQuadraticMatrixPoly.restrictMatrix`, `ParamQuadraticMatrixPoly.restrictMatrix`),
  reduced subspace objective `eq:red_obj_pars`, and variational reformulation `eq:psa_red_opt`
- Reduced derivative and analyticity theorem, both under reduced local uniform
  boundedness and automatically via full-problem boundedness or $\epsilon w_m < \sigma_{\min}(M)$
- Large-scale subspace minimization iteration (`\label{alg:sub_fw_min}`,
  `SubspaceMinimizeTrace`) and attainment on compact domains (`exists_subspaceMinimizeTrace`)
- Hermite interpolation (`\label{thm:hermite_interpolate}`, all three parts) connecting the full
  and reduced objectives, rightmost points, singular-value simplicity, Lagrange multipliers, and
  parameter gradients at every iterate
- Global convergence upon iterate repetition and finite-dimensional
  subspace stagnation (`exists_subspace_stagnation`, `global_min_of_subspace_stagnation`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2409_04297.ParamQuadraticMatrixPoly.restrictMatrix`
- `Papers.arxiv_2409_04297.poly_red_psa_der`
- `Papers.arxiv_2409_04297.SubspaceMinimizeTrace`
- `Papers.arxiv_2409_04297.exists_subspaceMinimizeTrace`
- `Papers.arxiv_2409_04297.SubspaceMinimizeTrace.hermite_interpolate_abscissa`
- `Papers.arxiv_2409_04297.SubspaceMinimizeTrace.hermite_interpolate_rightmost`
- `Papers.arxiv_2409_04297.SubspaceMinimizeTrace.hermite_interpolate_grad`
- `Papers.arxiv_2409_04297.SubspaceMinimizeTrace.global_min_of_repeat`
- `Papers.arxiv_2409_04297.SubspaceMinimizeTrace.global_min_of_subspace_stagnation`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 4.

## Formalization Notes

- Theorems `thm:poly_red_psa_der` and `thm:hermite_interpolate` (Part 3) rely on Theorem
  `thm:poly_psa_der` and therefore inherit the local uniform boundedness requirement on
  $\Lambda_\epsilon^{\mathcal{V}}$ / $\Lambda_\epsilon$ rather than pointwise boundedness
  `ass:bounded_ps` alone; see `AbscissaDerivativeRemarks.lean` and `README.md#formalization-notes`.
- Note also that in Algorithm `alg:sub_fw_min`, for intermediate subspaces $\mathcal{V}_{k-1}$,
  $\Lambda_\epsilon^{\mathcal{V}_{k-1}}(P(\cdot; \nu))$ may be empty for some $\nu$; our trace
  formulation optimizes the extended-real abscissa `subspacePseudospectralAbscissaEReal` (so empty
  subspace pseudospectra attain `⊥`), matching `subspacePseudospectralAbscissa` whenever
  nonempty and bounded.
-/

public section

noncomputable section

open Complex Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### 1. Projected Parameter-Dependent Polynomial $P^V$ (`eq:red_obj_pars`, `eq:psa_red_opt`) -/

section RestrictedParamQMP

/-- Right-projected rectangular parameter-dependent matrix polynomial
$P^V(\lambda; \nu) := P(\lambda; \nu) V$ for $V \in \mathbb{C}^{n \times r}$. -/
def RectParamQuadraticMatrixPoly.restrictMatrix {m n r d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ) :
    RectParamQuadraticMatrixPoly m r d sm sc sk where
  domain := P.domain
  isOpen_domain := P.isOpen_domain
  MMat := fun i ↦ P.MMat i * V
  CMat := fun j ↦ P.CMat j * V
  KMat := fun l ↦ P.KMat l * V
  psi := P.psi
  zeta := P.zeta
  kappa := P.kappa
  analyticOnNhd_psi := P.analyticOnNhd_psi
  analyticOnNhd_zeta := P.analyticOnNhd_zeta
  analyticOnNhd_kappa := P.analyticOnNhd_kappa

/-- Right-projected square parameter-dependent matrix polynomial
$P^V(\lambda; \nu) := P(\lambda; \nu) V$ for $V \in \mathbb{C}^{n \times r}$. -/
def ParamQuadraticMatrixPoly.restrictMatrix {n r d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ) :
    RectParamQuadraticMatrixPoly n r d sm sc sk :=
  P.toRect.restrictMatrix V

@[simp] theorem RectParamQuadraticMatrixPoly.restrictMatrix_domain {m n r d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ) :
    (P.restrictMatrix V).domain = P.domain := by rfl

@[simp] theorem ParamQuadraticMatrixPoly.restrictMatrix_domain {n r d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ) :
    (P.restrictMatrix V).domain = P.domain := by
  rw [restrictMatrix, RectParamQuadraticMatrixPoly.restrictMatrix_domain, P.toRect_domain]

@[simp] theorem RectParamQuadraticMatrixPoly.restrictMatrix_M {m n r d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ)
    (ν : Fin d → ℝ) :
    (P.restrictMatrix V).M ν = P.M ν * V := by
  ext i k
  simp only [RectParamQuadraticMatrixPoly.M_def, restrictMatrix, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[simp] theorem RectParamQuadraticMatrixPoly.restrictMatrix_C {m n r d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ)
    (ν : Fin d → ℝ) :
    (P.restrictMatrix V).C ν = P.C ν * V := by
  ext i k
  simp only [RectParamQuadraticMatrixPoly.C_def, restrictMatrix, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[simp] theorem RectParamQuadraticMatrixPoly.restrictMatrix_K {m n r d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ)
    (ν : Fin d → ℝ) :
    (P.restrictMatrix V).K ν = P.K ν * V := by
  ext i k
  simp only [RectParamQuadraticMatrixPoly.K_def, restrictMatrix, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[simp] theorem ParamQuadraticMatrixPoly.restrictMatrix_atParam {n r d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ)
    (ν : Fin d → ℝ) :
    (P.restrictMatrix V).atParam ν = (P.atParam ν).restrictMatrix V := by
  ext i j <;> simp [restrictMatrix, RectParamQuadraticMatrixPoly.atParam_def,
    QuadraticMatrixPoly.restrictMatrix_def]

theorem ParamQuadraticMatrixPoly.restrictMatrix_evalReal_atParam {n r d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ)
    (ν : Fin d → ℝ) (s : Fin 2 → ℝ) :
    ((P.restrictMatrix V).atParam ν).evalReal s = (P.atParam ν).evalReal s * V := by
  rw [restrictMatrix_atParam, RectQuadraticMatrixPoly.evalReal_def,
    QuadraticMatrixPoly.restrictMatrix_eval, RectQuadraticMatrixPoly.evalReal_def]

theorem ParamQuadraticMatrixPoly.restrictMatrix_derivEval_atParam {n r d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ)
    (ν : Fin d → ℝ) (z : ℂ) :
    ((P.restrictMatrix V).atParam ν).derivEval z = (P.atParam ν).derivEval z * V := by
  rw [restrictMatrix_atParam, QuadraticMatrixPoly.restrictMatrix_derivEval]

/-- Identification of `((P.restrictMatrix V).atParam ν).svPseudospectrum` with
`(P.atParam ν).subspacePseudospectrum Vsub` whenever `0 < r`, `V.IsUnitaryCols`, and
`LinearMap.range V.toEuclideanLin = Vsub`. -/
theorem svPseudospectrum_restrictMatrix_atParam {n r d sm sc sk : ℕ} (hr : 0 < r)
    (P : ParamQuadraticMatrixPoly n d sm sc sk) {V : Matrix (Fin n) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub)
    (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ) :
    ((P.restrictMatrix V).atParam ν).svPseudospectrum w ε =
      (P.atParam ν).subspacePseudospectrum Vsub w ε := by
  rw [ParamQuadraticMatrixPoly.restrictMatrix_atParam]
  exact svPseudospectrum_restrictMatrix_eq_subspacePseudospectrum hr (P.atParam ν) hV hV_range w ε

/-- Identification of `((P.restrictMatrix V).atParam ν).pseudospectralAbscissaEReal` with
`(P.atParam ν).subspacePseudospectralAbscissaEReal Vsub`. -/
theorem pseudospectralAbscissaEReal_restrictMatrix_atParam {n r d sm sc sk : ℕ} (hr : 0 < r)
    (P : ParamQuadraticMatrixPoly n d sm sc sk) {V : Matrix (Fin n) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub)
    (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ) :
    ((P.restrictMatrix V).atParam ν).pseudospectralAbscissaEReal w ε =
      (P.atParam ν).subspacePseudospectralAbscissaEReal Vsub w ε := by
  rw [ParamQuadraticMatrixPoly.restrictMatrix_atParam]
  exact pseudospectralAbscissaEReal_restrictMatrix_eq_subspace hr (P.atParam ν) hV hV_range w ε

/-- Identification of `((P.restrictMatrix V).atParam ν).pseudospectralAbscissa` with
`(P.atParam ν).subspacePseudospectralAbscissa Vsub`. -/
theorem pseudospectralAbscissa_restrictMatrix_atParam {n r d sm sc sk : ℕ} (hr : 0 < r)
    (P : ParamQuadraticMatrixPoly n d sm sc sk) {V : Matrix (Fin n) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub)
    (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ) :
    ((P.restrictMatrix V).atParam ν).pseudospectralAbscissa w ε =
      (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε := by
  rw [ParamQuadraticMatrixPoly.restrictMatrix_atParam]
  exact pseudospectralAbscissa_restrictMatrix_eq_subspace hr (P.atParam ν) hV hV_range w ε

/-- Real-coordinate reduced optimization reformulation (`eq:psa_red_opt`). -/
theorem subspacePseudospectralAbscissa_eq_sSup_paramGap {n r d sm sc sk : ℕ} (hr : 0 < r)
    (P : ParamQuadraticMatrixPoly n d sm sc sk) {V : Matrix (Fin n) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub)
    (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ) :
    (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε =
      sSup { r : ℝ | ∃ s : Fin 2 → ℝ, (P.restrictMatrix V).paramGap w ε ν s ≤ 0 ∧ r = s 0 } := by
  rw [← pseudospectralAbscissa_restrictMatrix_atParam hr P hV hV_range w ε ν,
    (P.restrictMatrix V).pseudospectralAbscissa_eq_sSup_paramGap w ε ν]

end RestrictedParamQMP

/-! ### 2. Theorem 4.1 (`thm:poly_red_psa_der`, `eq:red_psa_der`, `eq:red_lagrange_mult`) -/

section ReducedDerivative

private def matMulRightCLM {m n r : ℕ} (V : Matrix (Fin n) (Fin r) ℂ) :
    Matrix (Fin m) (Fin n) ℂ →L[ℝ] Matrix (Fin m) (Fin r) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A * V
      map_add' := fun A B ↦ Matrix.add_mul A B V
      map_smul' := fun c A ↦ by
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _ }
    ‖V‖
    fun A ↦ by
      change ‖A * V‖ ≤ ‖V‖ * ‖A‖
      rw [mul_comm]
      exact Matrix.l2_opNorm_mul A V

/-- Parameter partial derivatives commute with right projection by `V`:
$\partial_{\nu_j} P^V(\nu_0, s_0) = (\partial_{\nu_j} P(\nu_0, s_0)) V$. -/
theorem partialDeriv_evalReal_restrictMatrix {n r d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (V : Matrix (Fin n) (Fin r) ℂ)
    {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain) (s₀ : Fin 2 → ℝ) (j : Fin d) :
    partialDeriv j (fun ν ↦ ((P.restrictMatrix V).atParam ν).evalReal s₀) ν₀ =
      partialDeriv j (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ * V := by
  have heval_an : AnalyticAt ℝ (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ := by
    have heq0 : (fun ν ↦ (P.atParam ν).evalReal s₀) =
        fun ν ↦ ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) ^ 2 • P.M ν +
          ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • P.C ν + P.K ν := by
      ext ν i₁ k₁
      rw [RectQuadraticMatrixPoly.evalReal_def, ParamQuadraticMatrixPoly.eval_atParam]
    rw [heq0]
    exact ((((ContinuousLinearMap.lsmul ℝ ℂ (((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) ^ 2)).analyticAt
        _).fun_comp (P.analyticOnNhd_M ν₀ hν₀)).add
      (((ContinuousLinearMap.lsmul ℝ ℂ ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).analyticAt
        _).fun_comp (P.analyticOnNhd_C ν₀ hν₀))).add (P.analyticOnNhd_K ν₀ hν₀)
  have heq : (fun ν ↦ ((P.restrictMatrix V).atParam ν).evalReal s₀) =
      fun ν ↦ matMulRightCLM V ((P.atParam ν).evalReal s₀) :=
    funext fun ν ↦ ParamQuadraticMatrixPoly.restrictMatrix_evalReal_atParam P V ν s₀
  have hcomp : HasFDerivAt (fun ν ↦ matMulRightCLM V ((P.atParam ν).evalReal s₀))
      ((matMulRightCLM V).comp (fderiv ℝ (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀)) ν₀ :=
    (matMulRightCLM V).hasFDerivAt.comp ν₀ heval_an.differentiableAt.hasFDerivAt
  rw [partialDeriv_def, heq, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← partialDeriv_def]
  rfl

/-- Unitary-column right restriction never decreases the smallest singular value (`0 < r`):
$\sigma_{\min}(A) \le \sigma_{\min}(A V)$. -/
theorem minSingularValue_le_minSingularValue_mul_of_isUnitaryCols {m n r : ℕ} (hr : 0 < r)
    {A : Matrix (Fin m) (Fin n) ℂ} {V : Matrix (Fin n) (Fin r) ℂ} (hV : V.IsUnitaryCols) :
    A.minSingularValue ≤ (A * V).minSingularValue := by
  obtain ⟨a, ha_norm, ha_eq⟩ := exists_norm_apply_eq_minSingularValue_mul hr A V
  have hVa_norm : ‖V.toEuclideanLin a‖ = 1 := by
    rwa [norm_toEuclideanLin_of_isUnitaryCols hV]
  have h := A.minSingularValue_mul_norm_le (V.toEuclideanLin a)
  rwa [hVa_norm, mul_one, ha_eq] at h

/-- **Theorem 4.1 (`thm:poly_red_psa_der`, `eq:red_psa_der`, `eq:red_lagrange_mult`)**:
At a non-degenerate point $(\widetilde{\nu}, s^{\mathcal{V}}, \mu^{\mathcal{V}})$ for the
restriction of $P(\cdot; \cdot)$ to ${\mathcal{V}} = \mathrm{range}(V)$ (`0 < r`) where
$\Lambda_\epsilon^{\mathcal{V}}(P(\cdot; \nu))$ is locally uniformly bounded near
$\widetilde{\nu}$, $p_w(\|s^{\mathcal{V}}\|) \neq 0$, and $g_s^{\mathcal{V}} \neq 0$:
1. $\nu \mapsto \alpha_\epsilon^{\mathcal{V}}(P(\cdot; \nu))$ is real-analytic at $\widetilde{\nu}$;
2. $\mu^{\mathcal{V}}$ equals (`eq:red_lagrange_mult`);
3. for every $j$, $\partial_{\nu_j} \alpha_\epsilon^{\mathcal{V}}(\widetilde{\nu})$ equals
   (`eq:red_psa_der`). -/
theorem poly_red_psa_der {n r d sm sc sk : ℕ} (hr : 0 < r)
    (P : ParamQuadraticMatrixPoly n d sm sc sk) {V : Matrix (Fin n) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub)
    (w : PerturbWeights) {ε : ℝ} {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (hbdd : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).subspacePseudospectrum Vsub w ε, ‖z‖ ≤ R)
    {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hnd : (P.restrictMatrix V).IsNonDegeneratePSAPoint w ε ν₀ s₀ μ₀)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    (hgs : fderiv ℝ (fun s ↦ (P.restrictMatrix V).paramGap w ε ν₀ s) s₀ ≠ 0)
    {u : EuclideanSpace ℂ (Fin n)} {a : EuclideanSpace ℂ (Fin r)} (ha : ‖a‖ = 1)
    (hAv : ((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).toEuclideanLin a =
      (((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).toEuclideanLin.adjoint u =
      (((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).minSingularValue : ℂ) • a) :
    AnalyticAt ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε) ν₀ ∧
      μ₀ = 1 / (Complex.re ⟪u, (((P.atParam ν₀).derivEval
          ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)) * V).toEuclideanLin a⟫_ℂ -
        ε * ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
          w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖)) ∧
      ∀ j : Fin d,
        partialDeriv j (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε) ν₀ =
          -μ₀ * Complex.re ⟪u,
            (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ * V).toEuclideanLin a⟫_ℂ := by
  have hbdd' : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ ((P.restrictMatrix V).atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R := by
    simpa only [svPseudospectrum_restrictMatrix_atParam hr P hV hV_range w ε] using hbdd
  have hmain := poly_psa_der (P.restrictMatrix V) w (P.restrictMatrix_domain V ▸ hν₀)
    hbdd' hnd hpw hgs ha hAv hAadju
  have habs_eq : (fun ν ↦ ((P.restrictMatrix V).atParam ν).pseudospectralAbscissa w ε) =
      fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε :=
    funext fun ν ↦ pseudospectralAbscissa_restrictMatrix_atParam hr P hV hV_range w ε ν
  rw [habs_eq] at hmain
  rcases hmain with ⟨han, hμ, hder⟩
  refine ⟨han, ?_, fun j ↦ ?_⟩
  · simpa only [ParamQuadraticMatrixPoly.restrictMatrix_derivEval_atParam] using hμ
  · simpa only [partialDeriv_evalReal_restrictMatrix P V hν₀ s₀ j] using hder j

/-- Specialization of `thm:poly_red_psa_der` deriving reduced local uniform boundedness from
full-problem local uniform boundedness via `thm:monotonicity`. -/
theorem poly_red_psa_der_of_bdd_full {n r d sm sc sk : ℕ} (hr : 0 < r)
    (P : ParamQuadraticMatrixPoly n d sm sc sk) {V : Matrix (Fin n) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub)
    (w : PerturbWeights) {ε : ℝ} {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (hbdd_full : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R)
    {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hnd : (P.restrictMatrix V).IsNonDegeneratePSAPoint w ε ν₀ s₀ μ₀)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    (hgs : fderiv ℝ (fun s ↦ (P.restrictMatrix V).paramGap w ε ν₀ s) s₀ ≠ 0)
    {u : EuclideanSpace ℂ (Fin n)} {a : EuclideanSpace ℂ (Fin r)} (ha : ‖a‖ = 1)
    (hAv : ((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).toEuclideanLin a =
      (((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).toEuclideanLin.adjoint u =
      (((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).minSingularValue : ℂ) • a) :
    AnalyticAt ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε) ν₀ ∧
      μ₀ = 1 / (Complex.re ⟪u, (((P.atParam ν₀).derivEval
          ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)) * V).toEuclideanLin a⟫_ℂ -
        ε * ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
          w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖)) ∧
      ∀ j : Fin d,
        partialDeriv j (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε) ν₀ =
          -μ₀ * Complex.re ⟪u,
            (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ * V).toEuclideanLin a⟫_ℂ := by
  obtain ⟨U, hU, R, hR⟩ := hbdd_full
  refine poly_red_psa_der hr P hV hV_range w hν₀
    ⟨U, hU, R, fun ν hν z hz ↦ hR ν hν z
      ((P.atParam ν).subspacePseudospectrum_subset_svPseudospectrum Vsub w ε hz)⟩
    hnd hpw hgs ha hAv hAadju

/-- Specialization of `thm:poly_red_psa_der` when $\epsilon w_m < \sigma_{\min}(M(\nu_0))$:
local uniform boundedness of $\Lambda_\epsilon^{\mathcal{V}}(P(\cdot; \nu))$ holds automatically. -/
theorem poly_red_psa_der_of_wm_lt_minSingularValue {n r d sm sc sk : ℕ} (hr : 0 < r)
    (P : ParamQuadraticMatrixPoly n d sm sc sk) {V : Matrix (Fin n) (Fin r) ℂ}
    (hV : V.IsUnitaryCols) {Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hV_range : LinearMap.range V.toEuclideanLin = Vsub)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε) {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (hM₀ : ε * w.wm < (P.M ν₀).minSingularValue) {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hnd : (P.restrictMatrix V).IsNonDegeneratePSAPoint w ε ν₀ s₀ μ₀)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    (hgs : fderiv ℝ (fun s ↦ (P.restrictMatrix V).paramGap w ε ν₀ s) s₀ ≠ 0)
    {u : EuclideanSpace ℂ (Fin n)} {a : EuclideanSpace ℂ (Fin r)} (ha : ‖a‖ = 1)
    (hAv : ((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).toEuclideanLin a =
      (((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).toEuclideanLin.adjoint u =
      (((P.restrictMatrix V).atParam ν₀ |>.evalReal s₀).minSingularValue : ℂ) • a) :
    AnalyticAt ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε) ν₀ ∧
      μ₀ = 1 / (Complex.re ⟪u, (((P.atParam ν₀).derivEval
          ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)) * V).toEuclideanLin a⟫_ℂ -
        ε * ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
          w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖)) ∧
      ∀ j : Fin d,
        partialDeriv j (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa Vsub w ε) ν₀ =
          -μ₀ * Complex.re ⟪u,
            (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ * V).toEuclideanLin a⟫_ℂ := by
  have hrn : r ≤ n := rank_cols_le_rows_of_isUnitaryCols hV
  have hM_lt : ε * w.wm < ((P.restrictMatrix V).M ν₀).minSingularValue := by
    rw [ParamQuadraticMatrixPoly.restrictMatrix, RectParamQuadraticMatrixPoly.restrictMatrix_M,
      ParamQuadraticMatrixPoly.toRect_M]
    exact hM₀.trans_le (minSingularValue_le_minSingularValue_mul_of_isUnitaryCols hr hV)
  have hbdd := (P.restrictMatrix V).exists_nhds_uniform_bounded_svPseudospectrum hr hrn w hε.le
    (P.restrictMatrix_domain V ▸ hν₀) hM_lt
  have hbddV : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).subspacePseudospectrum Vsub w ε, ‖z‖ ≤ R := by
    simpa only [svPseudospectrum_restrictMatrix_atParam hr P hV hV_range w ε] using hbdd
  exact poly_red_psa_der hr P hV hV_range w hν₀ hbddV hnd hpw hgs ha hAv hAadju

end ReducedDerivative

/-! ### 3. Algorithm 4.1 (`alg:sub_fw_min`) and Existence -/

section SubspaceMinimizationAlgorithm

/-- Non-terminating execution trace of the subspace framework for large-scale minimization
(Algorithm 4.1, `alg:sub_fw_min`) over feasible parameters $\underline{\Omega}$, initialized with
$\eta$ parameter points $\nu^{(0)}_0, \dots, \nu^{(0)}_{\eta - 1} \in \underline{\Omega}$. -/
@[ext]
structure SubspaceMinimizeTrace {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (Ωbar : Set (Fin d → ℝ))
    (w : PerturbWeights) (ε : ℝ) (η : ℕ) where
  /-- Initial samples $\nu^{(0)}_0, \dots, \nu^{(0)}_{\eta - 1} \in \underline{\Omega}$. -/
  nu0 : Fin η → Fin d → ℝ
  /-- Rightmost points $z^{(0)}_j \in \Lambda_\epsilon(P(\cdot; \nu^{(0)}_j))$. -/
  z0 : Fin η → ℂ
  /-- Minimum right singular vectors $v^{(0)}_j$ of $P(z^{(0)}_j; \nu^{(0)}_j)$. -/
  v0 : Fin η → EuclideanSpace ℂ (Fin n)
  /-- Parameter iterates $\nu^{(k)} \in \underline{\Omega}$ for $k \ge 1$. -/
  nu : ℕ → Fin d → ℝ
  /-- Full rightmost points $z^{(k)} \in \Lambda_\epsilon(P(\cdot; \nu^{(k)}))$. -/
  z : ℕ → ℂ
  /-- Minimum right singular vectors $v^{(k)}$ of $P(z^{(k)}; \nu^{(k)})$. -/
  v : ℕ → EuclideanSpace ℂ (Fin n)
  /-- Expanding subspaces ${\mathcal{V}}_k \subseteq \mathbb{C}^n$. -/
  V : ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin n))
  /-- Initialization line 1: $\nu^{(0)}_j \in \underline{\Omega}$. -/
  nu0_mem : ∀ j : Fin η, nu0 j ∈ Ωbar
  /-- Initialization line 2: $z^{(0)}_j \in \Lambda_\epsilon(P(\cdot; \nu^{(0)}_j))$. -/
  z0_mem : ∀ j : Fin η, z0 j ∈ (P.atParam (nu0 j)).svPseudospectrum w ε
  /-- Initialization line 2: $\mathrm{Re}(z^{(0)}_j) = \alpha_\epsilon(P(\cdot; \nu^{(0)}_j))$. -/
  z0_re : ∀ j : Fin η, (z0 j).re = (P.atParam (nu0 j)).pseudospectralAbscissa w ε
  /-- Initialization line 3: $v^{(0)}_j$ is a minimum right singular vector of
  $P(z^{(0)}_j; \nu^{(0)}_j)$. -/
  v0_spec : ∀ j : Fin η, IsMinRightSingularVector ((P.atParam (nu0 j)).eval (z0 j)) (v0 j)
  /-- Initialization line 4: ${\mathcal{V}}_0 = \mathrm{span}\{v^{(0)}_0, \dots\}$. -/
  V_zero_eq : V 0 = Submodule.span ℂ (Set.range v0)
  /-- Line 3: $\nu^{(k)} \in \underline{\Omega}$ for $k \ge 1$. -/
  nu_succ_mem : ∀ k : ℕ, 1 ≤ k → nu k ∈ Ωbar
  /-- Line 3: $\nu^{(k)}$ globally minimizes
  $\alpha_\epsilon^{\mathcal{V}_{k-1}}(P(\cdot; \nu))$ over $\underline{\Omega}$ in `EReal`. -/
  nu_succ_min : ∀ k : ℕ, 1 ≤ k → ∀ ν ∈ Ωbar,
    (P.atParam (nu k)).subspacePseudospectralAbscissaEReal (V (k - 1)) w ε ≤
      (P.atParam ν).subspacePseudospectralAbscissaEReal (V (k - 1)) w ε
  /-- Line 4: $z^{(k)} \in \Lambda_\epsilon(P(\cdot; \nu^{(k)}))$ for $k \ge 1$. -/
  z_succ_mem : ∀ k : ℕ, 1 ≤ k → z k ∈ (P.atParam (nu k)).svPseudospectrum w ε
  /-- Line 4: $\mathrm{Re}(z^{(k)}) = \alpha_\epsilon(P(\cdot; \nu^{(k)}))$ for $k \ge 1$. -/
  z_succ_re : ∀ k : ℕ, 1 ≤ k → (z k).re = (P.atParam (nu k)).pseudospectralAbscissa w ε
  /-- Line 6: $v^{(k)}$ is a minimum right singular vector of $P(z^{(k)}; \nu^{(k)})$ for
  $k \ge 1$. -/
  v_succ_spec : ∀ k : ℕ, 1 ≤ k → IsMinRightSingularVector ((P.atParam (nu k)).eval (z k)) (v k)
  /-- Line 6: ${\mathcal{V}}_k = {\mathcal{V}}_{k-1} + \mathrm{span}\{v^{(k)}\}$ for
  $k \ge 1$. -/
  V_succ_eq : ∀ k : ℕ, 1 ≤ k → V k = V (k - 1) ⊔ (ℂ ∙ v k)

namespace SubspaceMinimizeTrace

variable {n d sm sc sk η : ℕ} {P : ParamQuadraticMatrixPoly n d sm sc sk}
  {Ωbar : Set (Fin d → ℝ)} {w : PerturbWeights} {ε : ℝ}

/-- Nestedness ${\mathcal{V}}_\ell \le {\mathcal{V}}_k$ for all $\ell \le k$. -/
theorem V_mono (tr : SubspaceMinimizeTrace P Ωbar w ε η) {l k : ℕ} (hlk : l ≤ k) :
    tr.V l ≤ tr.V k := by
  induction k with
  | zero =>
    have hl0 : l = 0 := Nat.le_zero.mp hlk
    subst hl0; exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hlk with rfl | hlt
    · exact le_rfl
    · calc tr.V l ≤ tr.V m := ih (Nat.lt_succ_iff.mp hlt)
        _ ≤ tr.V m ⊔ (ℂ ∙ tr.v (m + 1)) := le_sup_left
        _ = tr.V (m + 1) := (tr.V_succ_eq (m + 1) (Nat.succ_pos m)).symm

/-- Every initial singular vector $v^{(0)}_j$ lies in ${\mathcal{V}}_k$ for all $k \ge 0$. -/
theorem v0_mem_V (tr : SubspaceMinimizeTrace P Ωbar w ε η) (j : Fin η) (k : ℕ) :
    tr.v0 j ∈ tr.V k := by
  refine tr.V_mono (Nat.zero_le k) ?_
  rw [tr.V_zero_eq]
  exact Submodule.subset_span (Set.mem_range_self j)

/-- For all $1 \le \ell \le k$, the singular vector $v^{(\ell)}$ lies in ${\mathcal{V}}_k$. -/
theorem v_mem_V (tr : SubspaceMinimizeTrace P Ωbar w ε η) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    tr.v l ∈ tr.V k := by
  refine tr.V_mono hlk ?_
  rw [tr.V_succ_eq l hl]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (tr.v l))

/-- When $\eta > 0$, every iterate subspace ${\mathcal{V}}_k$ is nontrivial (`tr.V k ≠ ⊥`). -/
theorem V_ne_bot (tr : SubspaceMinimizeTrace P Ωbar w ε η) (hη : 0 < η) (k : ℕ) :
    tr.V k ≠ ⊥ := by
  intro hbot
  have hmem : tr.v0 ⟨0, hη⟩ ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :=
    hbot ▸ tr.v0_mem_V ⟨0, hη⟩ k
  exact ((isMinRightSingularVector_iff _ _).mp (tr.v0_spec ⟨0, hη⟩)).1
    ((Submodule.mem_bot ℂ).mp hmem)

/-- Real-valued form of reduced optimality (`nu_succ_min`) when reduced pseudospectra are nonempty
and bounded. -/
theorem nu_succ_min_real (tr : SubspaceMinimizeTrace P Ωbar w ε η) {k : ℕ} (hk : 1 ≤ k)
    {ν : Fin d → ℝ} (hν : ν ∈ Ωbar)
    (hne_k : ((P.atParam (tr.nu k)).subspacePseudospectrum (tr.V (k - 1)) w ε).Nonempty)
    (hbdd_k : Bornology.IsBounded
      ((P.atParam (tr.nu k)).subspacePseudospectrum (tr.V (k - 1)) w ε))
    (hne_ν : ((P.atParam ν).subspacePseudospectrum (tr.V (k - 1)) w ε).Nonempty)
    (hbdd_ν : Bornology.IsBounded ((P.atParam ν).subspacePseudospectrum (tr.V (k - 1)) w ε)) :
    (P.atParam (tr.nu k)).subspacePseudospectralAbscissa (tr.V (k - 1)) w ε ≤
      (P.atParam ν).subspacePseudospectralAbscissa (tr.V (k - 1)) w ε := by
  rw [← EReal.coe_le_coe_iff,
    (P.atParam (tr.nu k)).coe_subspacePseudospectralAbscissa_eq_EReal hne_k hbdd_k,
    (P.atParam ν).coe_subspacePseudospectralAbscissa_eq_EReal hne_ν hbdd_ν]
  exact tr.nu_succ_min k hk ν hν

end SubspaceMinimizeTrace

/-- Whenever every parameter in `Ωbar` has the same `EReal` subspace pseudospectral abscissa as
the supremum over the strict open condition `‖P(z; ν) v‖ < ε p_w(|z|)`, the map
`ν ↦ (P.atParam ν).subspacePseudospectralAbscissaEReal Vsub w ε` is lower semicontinuous on `Ωbar`.
-/
theorem lowerSemicontinuousOn_subspacePseudospectralAbscissaEReal_of_strict {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (Ωbar : Set (Fin d → ℝ))
    (hΩ : Ωbar ⊆ P.domain) (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (w : PerturbWeights)
    (ε : ℝ)
    (hstrict : ∀ ν ∈ Ωbar,
      (P.atParam ν).subspacePseudospectralAbscissaEReal Vsub w ε =
        ⨆ (z : ℂ) (_ : ∃ v ∈ Vsub, ‖v‖ = 1 ∧
          ‖((P.atParam ν).eval z).toEuclideanLin v‖ < ε * w.scalingFun ‖z‖), (z.re : EReal)) :
    LowerSemicontinuousOn
      (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissaEReal Vsub w ε) Ωbar := by
  intro ν₀ hν₀ a ha
  dsimp only at ha
  rw [hstrict ν₀ hν₀] at ha
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp ha
  obtain ⟨⟨v, hv_mem, hv_norm, hv_lt⟩, haz⟩ := lt_iSup_iff.mp hz
  have hcont : ContinuousAt (fun ν ↦ ‖((P.atParam ν).eval z).toEuclideanLin v‖) ν₀ := by
    have heval : ContinuousAt (fun ν ↦ (P.atParam ν).eval z) ν₀ := by
      have heq0 : (fun ν ↦ (P.atParam ν).eval z) =
          fun ν ↦ z ^ 2 • P.M ν + z • P.C ν + P.K ν := by
        ext ν i₁ k₁; rw [ParamQuadraticMatrixPoly.eval_atParam]
      rw [heq0]
      exact (((ContinuousLinearMap.lsmul ℝ ℂ (z ^ 2)).continuous.continuousAt.comp
          (P.analyticOnNhd_M ν₀ (hΩ hν₀)).continuousAt).add
        ((ContinuousLinearMap.lsmul ℝ ℂ z).continuous.continuousAt.comp
          (P.analyticOnNhd_C ν₀ (hΩ hν₀)).continuousAt)).add
        (P.analyticOnNhd_K ν₀ (hΩ hν₀)).continuousAt
    let applyVecCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] EuclideanSpace ℂ (Fin n) :=
      LinearMap.mkContinuous
        { toFun := fun A ↦ A.toEuclideanLin v
          map_add' := fun A B ↦ by
            ext i; change ((A + B) *ᵥ v.ofLp) i = (A *ᵥ v.ofLp) i + (B *ᵥ v.ofLp) i
            simp [Matrix.add_mulVec]
          map_smul' := fun (c : ℝ) A ↦ by
            ext i; change ((c • A) *ᵥ v.ofLp) i = c • (A *ᵥ v.ofLp) i
            simp [Matrix.smul_mulVec, Complex.real_smul] }
        ‖v‖ fun A ↦ by
          change ‖A.toEuclideanLin v‖ ≤ ‖v‖ * ‖A‖
          rw [mul_comm]
          exact A.l2_opNorm_mulVec v
    exact (continuous_norm.continuousAt.comp applyVecCLM.continuous.continuousAt).comp heval
  have hev : ∀ᶠ ν in 𝓝[Ωbar] ν₀,
      ‖((P.atParam ν).eval z).toEuclideanLin v‖ < ε * w.scalingFun ‖z‖ :=
    nhdsWithin_le_nhds (hcont.eventually (isOpen_Iio.mem_nhds hv_lt))
  refine hev.mono fun ν hν ↦ lt_of_lt_of_le haz ?_
  have hz_mem : z ∈ (P.atParam ν).subspacePseudospectrum Vsub w ε :=
    ((P.atParam ν).mem_subspacePseudospectrum_iff Vsub w ε z).mpr ⟨v, hv_mem, hv_norm, hν.le⟩
  dsimp only
  rw [QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_def]
  exact le_iSup₂_of_le z hz_mem le_rfl

/-- **Existence of Algorithm 4.1 (`alg:sub_fw_min`) trace**: whenever `0 < n`, `0 < η`, `Ωbar`
is nonempty and compact, every parameter `ν ∈ Ωbar` has nonempty and bounded full
$\epsilon$-pseudospectrum, and every nontrivial subspace `Vsub ≠ ⊥` yields a lower
semicontinuous extended-real reduced abscissa on `Ωbar`, a complete execution trace
`SubspaceMinimizeTrace P Ωbar w ε η` exists. -/
theorem exists_subspaceMinimizeTrace {n d sm sc sk η : ℕ} (hn : 0 < n) (hη : 0 < η)
    (P : ParamQuadraticMatrixPoly n d sm sc sk) {Ωbar : Set (Fin d → ℝ)}
    (w : PerturbWeights) (ε : ℝ) (hΩ_ne : Ωbar.Nonempty) (hΩ_comp : IsCompact Ωbar)
    (hfull_ne : ∀ ν ∈ Ωbar, ((P.atParam ν).svPseudospectrum w ε).Nonempty)
    (hfull_bdd : ∀ ν ∈ Ωbar, Bornology.IsBounded ((P.atParam ν).svPseudospectrum w ε))
    (hlsc : ∀ Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n)), Vsub ≠ ⊥ →
      LowerSemicontinuousOn
        (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissaEReal Vsub w ε) Ωbar) :
    Nonempty (SubspaceMinimizeTrace P Ωbar w ε η) := by
  let ν_init : Fin d → ℝ := hΩ_ne.some
  have hν_init : ν_init ∈ Ωbar := hΩ_ne.some_mem
  let nu0 : Fin η → Fin d → ℝ := fun _ ↦ ν_init
  have hz0_ex : ∀ j : Fin η, ∃ z ∈ (P.atParam (nu0 j)).svPseudospectrum w ε,
      z.re = (P.atParam (nu0 j)).pseudospectralAbscissa w ε := fun j ↦ by
    obtain ⟨z, hz, hre, _⟩ := (P.atParam (nu0 j)).exists_rightmost_mem_svPseudospectrum
      (hfull_ne (nu0 j) hν_init) (hfull_bdd (nu0 j) hν_init)
    exact ⟨z, hz, hre⟩
  let z0 : Fin η → ℂ := fun j ↦ (hz0_ex j).choose
  let v0 : Fin η → EuclideanSpace ℂ (Fin n) := fun j ↦
    (exists_unit_isMinRightSingularVector hn ((P.atParam (nu0 j)).eval (z0 j))).choose
  let V₀ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range v0)
  have hV₀_ne : V₀ ≠ ⊥ := by
    intro hbot
    have hv_spec : IsMinRightSingularVector ((P.atParam (nu0 ⟨0, hη⟩)).eval (z0 ⟨0, hη⟩))
        (v0 ⟨0, hη⟩) :=
      (exists_unit_isMinRightSingularVector hn _).choose_spec.2
    have hmem : v0 ⟨0, hη⟩ ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :=
      hbot ▸ Submodule.subset_span (Set.mem_range_self ⟨0, hη⟩)
    exact ((isMinRightSingularVector_iff _ _).mp hv_spec).1 ((Submodule.mem_bot ℂ).mp hmem)
  let hex_min : ∀ (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin n))), Vsub ≠ ⊥ →
      ∃ ν ∈ Ωbar, ∀ ν' ∈ Ωbar,
        (P.atParam ν).subspacePseudospectralAbscissaEReal Vsub w ε ≤
          (P.atParam ν').subspacePseudospectralAbscissaEReal Vsub w ε := fun Vsub hVsub ↦ by
    obtain ⟨ν, hν, hmin⟩ := (hlsc Vsub hVsub).exists_isMinOn hΩ_ne hΩ_comp
    exact ⟨ν, hν, fun ν' hν' ↦ hmin hν'⟩
  let State := (ν : Fin d → ℝ) × (z : ℂ) × (v : EuclideanSpace ℂ (Fin n)) ×
    { V : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // V ≠ ⊥ }
  let step : State → State := fun s ↦
    let hmin := hex_min s.2.2.2.1 s.2.2.2.2
    let ν' := hmin.choose
    let hν'_mem : ν' ∈ Ωbar := hmin.choose_spec.1
    let hz' := (P.atParam ν').exists_rightmost_mem_svPseudospectrum
      (hfull_ne ν' hν'_mem) (hfull_bdd ν' hν'_mem)
    let z' := hz'.choose
    let v' := (exists_unit_isMinRightSingularVector hn ((P.atParam ν').eval z')).choose
    let hV'_ne : s.2.2.2.1 ⊔ (ℂ ∙ v') ≠ ⊥ := fun hbot ↦
      s.2.2.2.2 (le_bot_iff.mp (le_sup_left.trans_eq hbot))
    ⟨ν', z', v', ⟨s.2.2.2.1 ⊔ (ℂ ∙ v'), hV'_ne⟩⟩
  let seq : ℕ → State :=
    Nat.rec ⟨ν_init, z0 ⟨0, hη⟩, v0 ⟨0, hη⟩, ⟨V₀, hV₀_ne⟩⟩ (fun _ s ↦ step s)
  let tr : SubspaceMinimizeTrace P Ωbar w ε η := {
    nu0 := nu0
    z0 := z0
    v0 := v0
    nu := fun k ↦ (seq k).1
    z := fun k ↦ (seq k).2.1
    v := fun k ↦ (seq k).2.2.1
    V := fun k ↦ (seq k).2.2.2.1
    nu0_mem := fun _ ↦ hν_init
    z0_mem := fun j ↦ (hz0_ex j).choose_spec.1
    z0_re := fun j ↦ (hz0_ex j).choose_spec.2
    v0_spec := fun j ↦ (exists_unit_isMinRightSingularVector hn _).choose_spec.2
    V_zero_eq := rfl
    nu_succ_mem := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact (hex_min (seq m).2.2.2.1 (seq m).2.2.2.2).choose_spec.1
    nu_succ_min := fun k hk ν hν ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact (hex_min (seq m).2.2.2.1 (seq m).2.2.2.2).choose_spec.2 ν hν
    z_succ_mem := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      let ν' := (hex_min (seq m).2.2.2.1 (seq m).2.2.2.2).choose
      let hν' := (hex_min (seq m).2.2.2.1 (seq m).2.2.2.2).choose_spec.1
      exact ((P.atParam ν').exists_rightmost_mem_svPseudospectrum
        (hfull_ne ν' hν') (hfull_bdd ν' hν')).choose_spec.1
    z_succ_re := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      let ν' := (hex_min (seq m).2.2.2.1 (seq m).2.2.2.2).choose
      let hν' := (hex_min (seq m).2.2.2.1 (seq m).2.2.2.2).choose_spec.1
      exact ((P.atParam ν').exists_rightmost_mem_svPseudospectrum
        (hfull_ne ν' hν') (hfull_bdd ν' hν')).choose_spec.2.1
    v_succ_spec := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact (exists_unit_isMinRightSingularVector hn
        ((P.atParam (seq (m + 1)).1).eval (seq (m + 1)).2.1)).choose_spec.2
    V_succ_eq := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rfl
  }
  exact ⟨tr⟩

end SubspaceMinimizationAlgorithm

/-! ### 4. Theorem 4.2 (`thm:hermite_interpolate`, Hermite Interpolation) -/

section HermiteInterpolation

namespace SubspaceMinimizeTrace

variable {n d sm sc sk η : ℕ} {P : ParamQuadraticMatrixPoly n d sm sc sk}
  {Ωbar : Set (Fin d → ℝ)} {w : PerturbWeights} {ε : ℝ}

private theorem z_mem_subspacePseudospectrum (tr : SubspaceMinimizeTrace P Ωbar w ε η)
    (hn : 0 < n) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    tr.z l ∈ (P.atParam (tr.nu l)).subspacePseudospectrum (tr.V k) w ε := by
  obtain ⟨hv_ne, hnorm⟩ := (isMinRightSingularVector_iff_norm_apply_eq hn
    ((P.atParam (tr.nu l)).eval (tr.z l)) (tr.v l)).mp (tr.v_succ_spec l hl)
  have hv_pos : 0 < ‖tr.v l‖ := norm_pos_iff.mpr hv_ne
  let v₁ : EuclideanSpace ℂ (Fin n) := ((‖tr.v l‖⁻¹ : ℝ) : ℂ) • tr.v l
  have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hv₁_mem : v₁ ∈ tr.V k := (tr.V k).smul_mem _ (tr.v_mem_V hl hlk)
  have hle : ‖((P.atParam (tr.nu l)).eval (tr.z l)).toEuclideanLin v₁‖ ≤
      ε * w.scalingFun ‖tr.z l‖ := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      hnorm, mul_comm ‖tr.v l‖⁻¹ _, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
    exact (RectQuadraticMatrixPoly.mem_svPseudospectrum_iff _ _ _ _).mp (tr.z_succ_mem l hl)
  exact ((P.atParam (tr.nu l)).mem_subspacePseudospectrum_iff _ _ _ _).mpr
    ⟨v₁, hv₁_mem, hv₁_norm, hle⟩

/-- **Theorem 4.2 (`thm:hermite_interpolate`), Part 1 (`EReal` form)**: for $1 \le \ell \le k$,
$\alpha_\epsilon^{{\mathcal{V}}_k}(P(\cdot; \nu^{(\ell)})) =
\alpha_\epsilon(P(\cdot; \nu^{(\ell)}))$. -/
theorem hermite_interpolate_abscissaEReal (tr : SubspaceMinimizeTrace P Ωbar w ε η)
    (hn : 0 < n) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (hbdd : Bornology.IsBounded ((P.atParam (tr.nu l)).svPseudospectrum w ε)) :
    (P.atParam (tr.nu l)).subspacePseudospectralAbscissaEReal (tr.V k) w ε =
      (P.atParam (tr.nu l)).pseudospectralAbscissaEReal w ε :=
  ((P.atParam (tr.nu l)).subspacePseudospectralAbscissaEReal_eq_iff hn (tr.V k) w ε
    ⟨tr.z l, tr.z_succ_mem l hl⟩ hbdd).mpr
    ⟨tr.z l, tr.z_succ_mem l hl, tr.z_succ_re l hl, tr.v l, tr.v_mem_V hl hlk,
      tr.v_succ_spec l hl⟩

/-- **Theorem 4.2 (`thm:hermite_interpolate`), Part 1 (`ℝ` form)**: for $1 \le \ell \le k$,
$\alpha_\epsilon^{{\mathcal{V}}_k}(P(\cdot; \nu^{(\ell)})) =
\alpha_\epsilon(P(\cdot; \nu^{(\ell)}))$. -/
theorem hermite_interpolate_abscissa (tr : SubspaceMinimizeTrace P Ωbar w ε η)
    (hn : 0 < n) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (hbdd : Bornology.IsBounded ((P.atParam (tr.nu l)).svPseudospectrum w ε)) :
    (P.atParam (tr.nu l)).subspacePseudospectralAbscissa (tr.V k) w ε =
      (P.atParam (tr.nu l)).pseudospectralAbscissa w ε := by
  have hneV : ((P.atParam (tr.nu l)).subspacePseudospectrum (tr.V k) w ε).Nonempty :=
    ⟨tr.z l, tr.z_mem_subspacePseudospectrum hn hl hlk⟩
  have hbddV : Bornology.IsBounded
      ((P.atParam (tr.nu l)).subspacePseudospectrum (tr.V k) w ε) :=
    hbdd.subset ((P.atParam (tr.nu l)).subspacePseudospectrum_subset_svPseudospectrum _ w ε)
  exact EReal.coe_injective
    (((P.atParam (tr.nu l)).coe_subspacePseudospectralAbscissa_eq_EReal hneV hbddV).trans
      ((tr.hermite_interpolate_abscissaEReal hn hl hlk hbdd).trans
        ((P.atParam (tr.nu l)).coe_pseudospectralAbscissa_eq_EReal
          ⟨tr.z l, tr.z_succ_mem l hl⟩ hbdd).symm))

/-- **Theorem 4.2 (`thm:hermite_interpolate`), Part 2**: for $1 \le \ell \le k$, $z^{(\ell)}$ is
a rightmost point in $\Lambda_\epsilon^{{\mathcal{V}}_k}(P(\cdot; \nu^{(\ell)}))$. -/
theorem hermite_interpolate_rightmost (tr : SubspaceMinimizeTrace P Ωbar w ε η)
    (hn : 0 < n) {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (hbdd : Bornology.IsBounded ((P.atParam (tr.nu l)).svPseudospectrum w ε)) :
    tr.z l ∈ (P.atParam (tr.nu l)).subspacePseudospectrum (tr.V k) w ε ∧
      (tr.z l).re = (P.atParam (tr.nu l)).subspacePseudospectralAbscissa (tr.V k) w ε :=
  ⟨tr.z_mem_subspacePseudospectrum hn hl hlk,
    (tr.z_succ_re l hl).trans (tr.hermite_interpolate_abscissa hn hl hlk hbdd).symm⟩

/-- Consistency between `(P.restrictMatrix Vk).psaMultiplier` and the explicit singular-vector
formula (`eq:red_lagrange_mult`) for any consistent singular vectors `(u, a)` of `P^{Vk}`. -/
theorem psaMultiplier_restrictMatrix_eq {r : ℕ} (P : ParamQuadraticMatrixPoly n d sm sc sk)
    (Vk : Matrix (Fin n) (Fin r) ℂ) (w : PerturbWeights) (ε : ℝ) (ν₀ : Fin d → ℝ)
    (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < (((P.restrictMatrix Vk).atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue (((P.restrictMatrix Vk).atParam ν₀).evalReal s₀) (r - 1))
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    {u : EuclideanSpace ℂ (Fin n)} {a : EuclideanSpace ℂ (Fin r)} (ha : ‖a‖ = 1)
    (hAv : (((P.restrictMatrix Vk).atParam ν₀).evalReal s₀).toEuclideanLin a =
      ((((P.restrictMatrix Vk).atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : (((P.restrictMatrix Vk).atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      ((((P.restrictMatrix Vk).atParam ν₀).evalReal s₀).minSingularValue : ℂ) • a) :
    (P.restrictMatrix Vk).psaMultiplier w ε ν₀ s₀ =
      1 / (Complex.re ⟪u, (((P.atParam ν₀).derivEval
          ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)) * Vk).toEuclideanLin a⟫_ℂ -
        ε * ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
          w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖)) := by
  have hpw_rt : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0 := by
    rwa [← norm_real_add_mul_I]
  rw [RectParamQuadraticMatrixPoly.psaMultiplier_apply, one_div,
    partialDeriv_paramGap_s_zero_rect (P.restrictMatrix Vk) w ε ν₀ s₀ hσ_pos hsimp hpw_rt ha
      hAv hAadju,
    ParamQuadraticMatrixPoly.restrictMatrix_derivEval_atParam, norm_real_add_mul_I]

/-- **Theorem 4.2 (`thm:hermite_interpolate`), Part 3**: at a non-degenerate point $\nu^{(\ell)}$
(with local uniform boundedness of $\Lambda_\epsilon(P(\cdot; \nu))$ near $\nu^{(\ell)}$), if
$p_w(\|\widehat{z}^{(\ell)}\|) \neq 0$, $g_s(\widehat{z}^{(\ell)}; \nu^{(\ell)}) \neq 0$, and
the reduced Lagrangian Hessian $\mathcal{L}^{{\mathcal{V}}_k}_{yy}(\nu^{(\ell)},
\widehat{z}^{(\ell)}, \mu^{{\mathcal{V}}_k}(\nu^{(\ell)}))$ is invertible, then both
$\alpha_\epsilon$ and $\alpha_\epsilon^{{\mathcal{V}}_k}$ are real-analytic (hence
differentiable) at $\nu^{(\ell)}$ with identical gradients and partial derivatives. -/
theorem hermite_interpolate_grad (tr : SubspaceMinimizeTrace P Ωbar w ε η)
    {l k r : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (hν_dom : tr.nu l ∈ P.domain)
    (hbdd : ∃ U ∈ 𝓝 (tr.nu l), ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R)
    {Vk : Matrix (Fin n) (Fin r) ℂ} (hVk : Vk.IsUnitaryCols)
    (hVk_range : LinearMap.range Vk.toEuclideanLin = tr.V k)
    {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hnd : P.toRect.IsNonDegeneratePSAPoint w ε (tr.nu l) s₀ μ₀)
    (hpw : w.scalingFun ‖tr.z l‖ ≠ 0)
    (hgs : fderiv ℝ (fun s ↦ P.paramGap w ε (tr.nu l) s) ![(tr.z l).re, (tr.z l).im] ≠ 0)
    (hhessVk : (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦
        fderiv ℝ ((P.restrictMatrix Vk).psaLagrangian w ε (tr.nu l)) y)
      (![(tr.z l).re, (tr.z l).im],
        (P.restrictMatrix Vk).psaMultiplier w ε (tr.nu l)
          ![(tr.z l).re, (tr.z l).im])).IsInvertible) :
    AnalyticAt ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) (tr.nu l) ∧
      AnalyticAt ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V k) w ε) (tr.nu l) ∧
      DifferentiableAt ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) (tr.nu l) ∧
      DifferentiableAt ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V k) w ε)
        (tr.nu l) ∧
      (∀ j : Fin d,
        partialDeriv j (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V k) w ε)
          (tr.nu l) =
          partialDeriv j (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) (tr.nu l)) ∧
      fderiv ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V k) w ε) (tr.nu l) =
        fderiv ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) (tr.nu l) := by
  have hnd_copy := hnd
  rw [RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff,
    RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff] at hnd_copy
  rcases hnd_copy with ⟨hopt_full, hsimp_full, hkkt_full, _⟩
  let sz : Fin 2 → ℝ := ![(tr.z l).re, (tr.z l).im]
  have hsz_c : (sz 0 : ℂ) + (sz 1 : ℂ) * Complex.I = tr.z l := by
    simp [sz, Complex.re_add_im]
  have hsz_gap : P.toRect.paramGap w ε (tr.nu l) sz ≤ 0 := by
    rw [RectParamQuadraticMatrixPoly.paramGap_eq_pseudospectrumGap, hsz_c,
      ParamQuadraticMatrixPoly.toRect_atParam,
      ← RectQuadraticMatrixPoly.mem_svPseudospectrum_iff_gap_nonpos]
    exact tr.z_succ_mem l hl
  have hsz_re : sz 0 = s₀ 0 := by
    change (tr.z l).re = s₀ 0
    rw [tr.z_succ_re l hl]
    have hopt_u : P.toRect.IsUniquePSAOptimizer w ε (tr.nu l) s₀ :=
      (RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff
        P.toRect w ε (tr.nu l) s₀).mpr hopt_full
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using hopt_u.pseudospectralAbscissa_eq
  have hs₀_eq : s₀ = sz := ((hopt_full.2 sz hsz_gap).2 hsz_re).symm
  subst hs₀_eq
  have hv_mem : tr.v l ∈ LinearMap.range Vk.toEuclideanLin := by
    rw [hVk_range]; exact tr.v_mem_V hl hlk
  have hv_min : IsMinRightSingularVector ((P.atParam (tr.nu l)).eval (tr.z l)) (tr.v l) :=
    tr.v_succ_spec l hl
  obtain ⟨w0, hw0_eq⟩ := hv_mem
  have hw0_ne : w0 ≠ 0 := fun h0 ↦
    ((isMinRightSingularVector_iff _ _).mp hv_min).1 (by simp [← hw0_eq, h0])
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    exact hw0_ne (Subsingleton.elim _ _)
  have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0_ne
  let a₁ : EuclideanSpace ℂ (Fin r) := ((‖w0‖⁻¹ : ℝ) : ℂ) • w0
  let v₁ : EuclideanSpace ℂ (Fin n) := Vk.toEuclideanLin a₁
  have ha₁_norm : ‖a₁‖ = 1 := by simp [a₁, norm_smul, inv_mul_cancel₀ hw0_pos.ne']
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [show v₁ = Vk.toEuclideanLin a₁ from rfl, norm_toEuclideanLin_of_isUnitaryCols hVk, ha₁_norm]
  have hv₁_min : IsMinRightSingularVector ((P.atParam (tr.nu l)).eval (tr.z l)) v₁ := by
    rw [show v₁ = ((‖w0‖⁻¹ : ℝ) : ℂ) • tr.v l by simp [v₁, a₁, map_smul, hw0_eq]]
    exact hv_min.smul (Complex.ofReal_ne_zero.mpr (inv_ne_zero hw0_pos.ne'))
  have hev_P : (P.toRect.atParam (tr.nu l)).evalReal sz =
      (P.atParam (tr.nu l)).eval (tr.z l) := by
    rw [ParamQuadraticMatrixPoly.toRect_atParam, RectQuadraticMatrixPoly.evalReal_def, hsz_c]
  have hev_PV : ((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal sz =
      ((P.atParam (tr.nu l)).restrictMatrix Vk).eval (tr.z l) := by
    rw [ParamQuadraticMatrixPoly.restrictMatrix_atParam, RectQuadraticMatrixPoly.evalReal_def,
      hsz_c]
  have hσ_pos : 0 < ((P.atParam (tr.nu l)).eval (tr.z l)).minSingularValue := by
    rw [← hev_P, minSingularValue_eq_singularValues]; exact hsimp_full.pos
  have hsimp_z : IsSimpleSingularValue ((P.atParam (tr.nu l)).eval (tr.z l)) (n - 1) := by
    rwa [← hev_P]
  have hval : (((P.atParam (tr.nu l)).restrictMatrix Vk).eval (tr.z l)).minSingularValue =
      ((P.atParam (tr.nu l)).eval (tr.z l)).minSingularValue :=
    (P.atParam (tr.nu l)).hermite_interp_minSingularValue hVk ⟨w0, hw0_eq⟩ hv_min
  have hsimpVk_z : IsSimpleSingularValue
      (((P.atParam (tr.nu l)).restrictMatrix Vk).eval (tr.z l)) (r - 1) :=
    (P.atParam (tr.nu l)).hermite_interp_isSimple hVk ⟨w0, hw0_eq⟩ hv_min hsimp_z
  have hsimpVk : IsSimpleSingularValue
      (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal sz) (r - 1) := by
    rwa [hev_PV]
  have hσVk_pos : 0 < (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal sz).minSingularValue := by
    rw [hev_PV, hval]; exact hσ_pos
  set σ := ((P.atParam (tr.nu l)).eval (tr.z l)).minSingularValue
  let u₁ : EuclideanSpace ℂ (Fin n) :=
    ((σ⁻¹ : ℝ) : ℂ) • ((P.atParam (tr.nu l)).eval (tr.z l)).toEuclideanLin v₁
  have hAv₁ : ((P.atParam (tr.nu l)).eval (tr.z l)).toEuclideanLin v₁ = (σ : ℂ) • u₁ := by
    simp only [u₁, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hσ_pos.ne', Complex.ofReal_one, one_smul]
  have hAadju₁ :
      ((P.atParam (tr.nu l)).eval (tr.z l)).toEuclideanLin.adjoint u₁ = (σ : ℂ) • v₁ := by
    simp only [u₁, map_smul]
    have hcomp : ((P.atParam (tr.nu l)).eval (tr.z l)).toEuclideanLin.adjoint
        (((P.atParam (tr.nu l)).eval (tr.z l)).toEuclideanLin v₁) =
        (((P.atParam (tr.nu l)).eval (tr.z l))ᴴ *
          ((P.atParam (tr.nu l)).eval (tr.z l))).toEuclideanLin v₁ := by
      rw [← LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      ext i
      change (((P.atParam (tr.nu l)).eval (tr.z l))ᴴ *ᵥ
        (((P.atParam (tr.nu l)).eval (tr.z l)) *ᵥ v₁.ofLp)) i = _
      rw [Matrix.mulVec_mulVec]; rfl
    rw [hcomp, ((isMinRightSingularVector_iff _ _).mp hv₁_min).2, smul_smul]
    congr 1
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    calc ((σ⁻¹ : ℝ) : ℂ) * ((σ ^ 2 : ℝ) : ℂ)
        = (σ : ℂ)⁻¹ * (σ : ℂ) ^ 2 := by rw [Complex.ofReal_inv, Complex.ofReal_pow]
      _ = (σ : ℂ) := by field_simp [hσc]
  have hAv₁_s : ((P.toRect.atParam (tr.nu l)).evalReal sz).toEuclideanLin v₁ =
      (((P.toRect.atParam (tr.nu l)).evalReal sz).minSingularValue : ℂ) • u₁ := by
    simpa only [hev_P] using hAv₁
  have hAadju₁_s : ((P.toRect.atParam (tr.nu l)).evalReal sz).toEuclideanLin.adjoint u₁ =
      (((P.toRect.atParam (tr.nu l)).evalReal sz).minSingularValue : ℂ) • v₁ := by
    simpa only [hev_P] using hAadju₁
  have hPVa₁ : (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal sz).toEuclideanLin a₁ =
      ((((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal sz).minSingularValue : ℂ) • u₁ := by
    rw [hev_PV, hval, QuadraticMatrixPoly.restrictMatrix_eval]
    have hmul : (((P.atParam (tr.nu l)).eval (tr.z l) * Vk).toEuclideanLin a₁) =
        ((P.atParam (tr.nu l)).eval (tr.z l)).toEuclideanLin v₁ := by
      ext i; change ((_ * Vk) *ᵥ a₁.ofLp) i = (_ *ᵥ (Vk *ᵥ a₁.ofLp)) i
      rw [Matrix.mulVec_mulVec]
    rw [hmul]; exact hAv₁
  have hPVadju₁ :
      (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal sz).toEuclideanLin.adjoint u₁ =
      ((((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal sz).minSingularValue : ℂ) • a₁ := by
    rw [hev_PV, hval, QuadraticMatrixPoly.restrictMatrix_eval,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_mul]
    have hmul : (Vkᴴ * ((P.atParam (tr.nu l)).eval (tr.z l))ᴴ).toEuclideanLin u₁ =
        Vkᴴ.toEuclideanLin (((P.atParam (tr.nu l)).eval (tr.z l)).toEuclideanLin.adjoint u₁) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      ext i; change ((Vkᴴ * _) *ᵥ u₁.ofLp) i = (Vkᴴ *ᵥ (_ *ᵥ u₁.ofLp)) i
      rw [Matrix.mulVec_mulVec]
    rw [hmul, hAadju₁, map_smul]
    congr 1
    ext i
    change (Vkᴴ *ᵥ (Vk *ᵥ a₁.ofLp)) i = a₁.ofLp i
    rw [Matrix.mulVec_mulVec, Matrix.isUnitaryCols_iff.mp hVk, Matrix.one_mulVec]
  have hpw_c : w.scalingFun ‖(sz 0 : ℂ) + (sz 1 : ℂ) * Complex.I‖ ≠ 0 := by
    simpa only [hsz_c] using hpw
  have hpw_rt : w.scalingFun (Real.sqrt (sz 0 ^ 2 + sz 1 ^ 2)) ≠ 0 := by
    rwa [← norm_real_add_mul_I]
  have hg_an_full : AnalyticAt ℝ (fun s ↦ P.toRect.paramGap w ε (tr.nu l) s) sz :=
    (analyticAt_paramGap_rect P.toRect w ε (P.toRect_domain.symm ▸ hν_dom) sz
      (by simpa only [hev_P] using hσ_pos) hsimp_full hpw_rt).fun_comp
      (analyticAt_const.prod analyticAt_id)
  have hg_an_Vk : AnalyticAt ℝ (fun s ↦ (P.restrictMatrix Vk).paramGap w ε (tr.nu l) s) sz :=
    (analyticAt_paramGap_rect (P.restrictMatrix Vk) w ε (P.restrictMatrix_domain Vk ▸ hν_dom) sz
      hσVk_pos hsimpVk hpw_rt).fun_comp (analyticAt_const.prod analyticAt_id)
  have hgap_eq_at : ∀ s : Fin 2 → ℝ,
      P.toRect.paramGap w ε (tr.nu l) s =
        ((P.toRect.atParam (tr.nu l)).evalReal s).minSingularValue -
        ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) := fun s ↦
    P.toRect.paramGap_def w ε (tr.nu l) s
  have hgapVk_eq_at : ∀ s : Fin 2 → ℝ,
      (P.restrictMatrix Vk).paramGap w ε (tr.nu l) s =
        (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal s).minSingularValue -
        ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) := fun s ↦
    (P.restrictMatrix Vk).paramGap_def w ε (tr.nu l) s
  have hpd_min_eq : ∀ j : Fin 2,
      partialDeriv j
        (fun s ↦ (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal s).minSingularValue) sz =
      partialDeriv j (fun s ↦ ((P.toRect.atParam (tr.nu l)).evalReal s).minSingularValue) sz := by
    intro j
    have heq1 : (fun s ↦ (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal s).minSingularValue) =
        fun s ↦ (((P.atParam (tr.nu l)).restrictMatrix Vk).evalReal s).minSingularValue := by
      ext s; rw [ParamQuadraticMatrixPoly.restrictMatrix_atParam]
    have heq2 : (fun s ↦ ((P.toRect.atParam (tr.nu l)).evalReal s).minSingularValue) =
        fun s ↦ ((P.atParam (tr.nu l)).evalReal s).minSingularValue := by
      ext s; rw [ParamQuadraticMatrixPoly.toRect_atParam]
    rw [heq1, heq2]
    exact (P.atParam (tr.nu l)).hermite_interp_partialDeriv hVk ⟨w0, hw0_eq⟩ hv_min hsimp_z j
  have hpd_gap_eq : ∀ j : Fin 2,
      partialDeriv j (fun s ↦ (P.restrictMatrix Vk).paramGap w ε (tr.nu l) s) sz =
        partialDeriv j (fun s ↦ P.toRect.paramGap w ε (tr.nu l) s) sz := by
    intro j
    have hpos_full : 0 < ((P.toRect.atParam (tr.nu l)).evalReal sz).toEuclideanLin.singularValues
        (n - 1) := by
      rw [← minSingularValue_eq_singularValues, hev_P]; exact hσ_pos
    have hσ_full_an : AnalyticAt ℝ
        (fun s ↦ ((P.toRect.atParam (tr.nu l)).evalReal s).minSingularValue) sz :=
      (analyticAt_singularValues_of_isSimple (analyticAt_evalReal_s_rect _ sz)
        hpos_full hsimp_full).congr
        (Eventually.of_forall fun s ↦ (minSingularValue_eq_singularValues _).symm)
    have hσ_Vk_an : AnalyticAt ℝ
        (fun s ↦ (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal s).minSingularValue) sz :=
      (analyticAt_singularValues_of_isSimple (analyticAt_evalReal_s_rect _ sz)
        (by simpa only [minSingularValue_eq_singularValues] using hσVk_pos) hsimpVk).congr
        (Eventually.of_forall fun s ↦ (minSingularValue_eq_singularValues _).symm)
    have hpw_an := (w.analyticAt_scalingFun_norm hpw_rt).differentiableAt.const_mul ε
    rw [show (fun s ↦ (P.restrictMatrix Vk).paramGap w ε (tr.nu l) s) = _ from funext hgapVk_eq_at,
      show (fun s ↦ P.toRect.paramGap w ε (tr.nu l) s) = _ from funext hgap_eq_at,
      partialDeriv_sub hσ_Vk_an.differentiableAt hpw_an,
      partialDeriv_sub hσ_full_an.differentiableAt hpw_an, hpd_min_eq j]
  obtain ⟨hgap0_full, hμ₀_ne, hg0_ne, hμ₀_eq, hg1_eq⟩ :=
    kkt_stationarity_imp_equations P.toRect w ε (tr.nu l) hg_an_full.differentiableAt hkkt_full
  have hgap0_Vk : (P.restrictMatrix Vk).paramGap w ε (tr.nu l) sz = 0 := by
    have hσ_eq : (((P.restrictMatrix Vk).atParam (tr.nu l)).evalReal sz).minSingularValue =
        ((P.toRect.atParam (tr.nu l)).evalReal sz).minSingularValue := by
      rw [hev_PV, hval]
      dsimp only [σ]
      rw [← hev_P]
    rw [hgapVk_eq_at, hσ_eq, ← hgap_eq_at, hgap0_full]
  have hμ_eq_Vk : (P.restrictMatrix Vk).psaMultiplier w ε (tr.nu l) sz = μ₀ := by
    rw [RectParamQuadraticMatrixPoly.psaMultiplier_apply, hpd_gap_eq 0,
      ← P.toRect.psaMultiplier_apply, hμ₀_eq]
  have hkkt_Vk : fderiv ℝ ((P.restrictMatrix Vk).psaLagrangian w ε (tr.nu l)) (sz, μ₀) = 0 := by
    rw [fderiv_psaLagrangian_eq_zero_iff _ _ _ _ _ hg_an_Vk.differentiableAt]
    refine ⟨hgap0_Vk, ?_, ?_⟩
    · rw [hpd_gap_eq 0]
      exact (fderiv_psaLagrangian_eq_zero_iff _ _ _ _ _
        hg_an_full.differentiableAt).mp hkkt_full |>.2.1
    · rw [hpd_gap_eq 1, hg1_eq, mul_zero]
  have hopt_Vk : (P.restrictMatrix Vk).IsUniquePSAOptimizer w ε (tr.nu l) sz := by
    rw [RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff]
    refine ⟨hgap0_Vk.le, fun s hs ↦ ?_⟩
    have hz_memV : ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ∈
        (P.atParam (tr.nu l)).subspacePseudospectrum (tr.V k) w ε := by
      rw [← svPseudospectrum_restrictMatrix_atParam hr P hVk hVk_range w ε,
        RectQuadraticMatrixPoly.mem_svPseudospectrum_iff_gap_nonpos,
        ← (P.restrictMatrix Vk).paramGap_eq_pseudospectrumGap]
      exact hs
    have hz_mem : ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ∈
        (P.atParam (tr.nu l)).svPseudospectrum w ε :=
      (P.atParam (tr.nu l)).subspacePseudospectrum_subset_svPseudospectrum _ w ε hz_memV
    have hs_full : P.toRect.paramGap w ε (tr.nu l) s ≤ 0 := by
      rw [P.toRect.paramGap_eq_pseudospectrumGap, ParamQuadraticMatrixPoly.toRect_atParam,
        ← RectQuadraticMatrixPoly.mem_svPseudospectrum_iff_gap_nonpos]
      exact hz_mem
    exact hopt_full.2 s hs_full
  have hgs_full' : fderiv ℝ (fun s ↦ P.toRect.paramGap w ε (tr.nu l) s) sz ≠ 0 := by
    simpa only [ParamQuadraticMatrixPoly.toRect_paramGap] using hgs
  have hgs_Vk : fderiv ℝ (fun s ↦ (P.restrictMatrix Vk).paramGap w ε (tr.nu l) s) sz ≠ 0 := by
    intro h0
    apply hgs_full'
    ext ds
    conv_lhs => rw [fin2_vec_decomp ds]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← partialDeriv_def,
      ← partialDeriv_def, ← hpd_gap_eq 0, ← hpd_gap_eq 1, partialDeriv_def, partialDeriv_def, h0]
    simp
  have hnd_Vk : (P.restrictMatrix Vk).IsNonDegeneratePSAPoint w ε (tr.nu l) sz μ₀ := by
    rw [RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff]
    exact ⟨hopt_Vk, hsimpVk, hkkt_Vk, hμ_eq_Vk ▸ hhessVk⟩
  have hbdd_full' : ∃ U ∈ 𝓝 (tr.nu l), ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.toRect.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R := by
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using hbdd
  obtain ⟨han_full, _, hder_full⟩ := poly_psa_der P.toRect w
    (P.toRect_domain.symm ▸ hν_dom) hbdd_full' hnd hpw_c hgs_full' hv₁_norm hAv₁_s hAadju₁_s
  obtain ⟨han_red, _, hder_red⟩ := poly_red_psa_der_of_bdd_full hr P hVk hVk_range w
    hν_dom hbdd hnd_Vk hpw_c hgs_Vk ha₁_norm hPVa₁ hPVadju₁
  simp only [ParamQuadraticMatrixPoly.toRect_atParam] at han_full hder_full
  have hpd_nu : ∀ j : Fin d,
      partialDeriv j (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V k) w ε)
        (tr.nu l) =
      partialDeriv j (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) (tr.nu l) := fun j ↦ by
    rw [hder_red j, hder_full j]
    have hmul : (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal sz) (tr.nu l) * Vk).toEuclideanLin
        a₁ =
        (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal sz) (tr.nu l)).toEuclideanLin v₁ := by
      ext i
      change ((_ * Vk) *ᵥ a₁.ofLp) i = (_ *ᵥ (Vk *ᵥ a₁.ofLp)) i
      rw [Matrix.mulVec_mulVec]
    have heq_eval : (fun ν ↦ (P.toRect.atParam ν).evalReal sz) =
        fun ν ↦ (P.atParam ν).evalReal sz := by
      ext ν i₁ j₁; rw [ParamQuadraticMatrixPoly.toRect_atParam]
    rw [hmul, ← heq_eval]
  have hfderiv_nu :
      fderiv ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V k) w ε) (tr.nu l) =
        fderiv ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) (tr.nu l) := by
    ext x
    have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← partialDeriv_def, ← partialDeriv_def,
      hpd_nu j]
  exact ⟨han_full, han_red, han_full.differentiableAt, han_red.differentiableAt, hpd_nu,
    hfderiv_nu⟩

end SubspaceMinimizeTrace

end HermiteInterpolation

/-! ### 5. Theorem 4.3 (`thm:convergence`) and Subspace Stagnation -/

section GlobalConvergenceAndStagnation

namespace SubspaceMinimizeTrace

variable {n d sm sc sk η : ℕ} {P : ParamQuadraticMatrixPoly n d sm sc sk}
  {Ωbar : Set (Fin d → ℝ)} {w : PerturbWeights} {ε : ℝ}

/-- **Theorem 4.3 (`thm:convergence`, `EReal` form)**: if $\nu^{(\ell)} = \nu^{(k)}$ for some
$1 \le \ell < k$, then $\nu^{(\ell)}$ is a global minimizer of $\alpha_\epsilon$ over
$\underline{\Omega}$. -/
theorem global_min_of_repeat_EReal (tr : SubspaceMinimizeTrace P Ωbar w ε η) (hn : 0 < n)
    {l k : ℕ} (hl : 1 ≤ l) (hlk : l < k) (hrep : tr.nu l = tr.nu k)
    (hbdd_l : Bornology.IsBounded ((P.atParam (tr.nu l)).svPseudospectrum w ε))
    {ν : Fin d → ℝ} (hν : ν ∈ Ωbar) :
    (P.atParam (tr.nu l)).pseudospectralAbscissaEReal w ε ≤
      (P.atParam ν).pseudospectralAbscissaEReal w ε := by
  have hk : 1 ≤ k := hl.trans hlk.le
  have hlk_sub : l ≤ k - 1 := Nat.le_sub_one_of_lt hlk
  calc (P.atParam (tr.nu l)).pseudospectralAbscissaEReal w ε
      = (P.atParam (tr.nu l)).subspacePseudospectralAbscissaEReal (tr.V (k - 1)) w ε :=
        (tr.hermite_interpolate_abscissaEReal hn hl hlk_sub hbdd_l).symm
    _ = (P.atParam (tr.nu k)).subspacePseudospectralAbscissaEReal (tr.V (k - 1)) w ε := by
        rw [hrep]
    _ ≤ (P.atParam ν).subspacePseudospectralAbscissaEReal (tr.V (k - 1)) w ε :=
        tr.nu_succ_min k hk ν hν
    _ ≤ (P.atParam ν).pseudospectralAbscissaEReal w ε :=
        (P.atParam ν).subspacePseudospectralAbscissaEReal_le_pseudospectralAbscissaEReal _ w ε

/-- **Theorem 4.3 (`thm:convergence`, `ℝ` form)**: if $\nu^{(\ell)} = \nu^{(k)}$ for some
$1 \le \ell < k$, then $\alpha_\epsilon(P(\cdot; \nu^{(\ell)})) \le
\alpha_\epsilon(P(\cdot; \nu))$ for all $\nu \in \underline{\Omega}$. -/
theorem global_min_of_repeat (tr : SubspaceMinimizeTrace P Ωbar w ε η) (hn : 0 < n)
    {l k : ℕ} (hl : 1 ≤ l) (hlk : l < k) (hrep : tr.nu l = tr.nu k)
    (hbdd_l : Bornology.IsBounded ((P.atParam (tr.nu l)).svPseudospectrum w ε))
    {ν : Fin d → ℝ} (hν : ν ∈ Ωbar)
    (hne_ν : ((P.atParam ν).svPseudospectrum w ε).Nonempty)
    (hbdd_ν : Bornology.IsBounded ((P.atParam ν).svPseudospectrum w ε)) :
    (P.atParam (tr.nu l)).pseudospectralAbscissa w ε ≤
      (P.atParam ν).pseudospectralAbscissa w ε := by
  rw [← EReal.coe_le_coe_iff,
    (P.atParam (tr.nu l)).coe_pseudospectralAbscissa_eq_EReal ⟨tr.z l, tr.z_succ_mem l hl⟩ hbdd_l,
    (P.atParam ν).coe_pseudospectralAbscissa_eq_EReal hne_ν hbdd_ν]
  exact tr.global_min_of_repeat_EReal hn hl hlk hrep hbdd_l hν

/-- Finite-dimensional subspace stagnation: every trace satisfies ${\mathcal{V}}_k =
{\mathcal{V}}_{k-1}$ for some $1 \le k \le n + 1$. -/
theorem exists_subspace_stagnation (tr : SubspaceMinimizeTrace P Ωbar w ε η) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ tr.V k = tr.V (k - 1) := by
  by_contra hno; push Not at hno
  have hlt : ∀ k : ℕ, k ≤ n + 1 → k ≤ Module.finrank ℂ (tr.V k) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm_lt : tr.V m < tr.V (m + 1) :=
        lt_of_le_of_ne (tr.V_mono (Nat.le_succ m)) (Ne.symm (hno (m + 1) (Nat.succ_pos m) hk))
      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hm_lt
      have hm_le := ih (Nat.le_of_succ_le hk)
      omega
  have hle_n : Module.finrank ℂ (tr.V (n + 1)) ≤ n :=
    (Submodule.finrank_le (tr.V (n + 1))).trans_eq finrank_euclideanSpace_fin
  have hge := hlt (n + 1) le_rfl
  omega

/-- Finite-dimensional subspace stagnation when $0 < \eta$: since ${\mathcal{V}}_0 \neq \{0\}$,
stagnation occurs by step $n$, i.e. ${\mathcal{V}}_k = {\mathcal{V}}_{k-1}$ for some
$1 \le k \le n$. -/
theorem exists_subspace_stagnation_of_pos (tr : SubspaceMinimizeTrace P Ωbar w ε η)
    (hη : 0 < η) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ tr.V k = tr.V (k - 1) := by
  by_contra hno; push Not at hno
  have hfin0 : 1 ≤ Module.finrank ℂ (tr.V 0) := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr (tr.V_ne_bot hη 0))
    simpa only [finrank_bot] using Nat.succ_le_of_lt hlt
  have hlt : ∀ k : ℕ, k ≤ n → k + 1 ≤ Module.finrank ℂ (tr.V k) := by
    intro k hk
    induction k with
    | zero => simpa using hfin0
    | succ m ih =>
      have hm_lt : tr.V m < tr.V (m + 1) :=
        lt_of_le_of_ne (tr.V_mono (Nat.le_succ m)) (Ne.symm (hno (m + 1) (Nat.succ_pos m) hk))
      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hm_lt
      have hm_le := ih (Nat.le_of_succ_le hk)
      omega
  have hle_n : Module.finrank ℂ (tr.V n) ≤ n :=
    (Submodule.finrank_le (tr.V n)).trans_eq finrank_euclideanSpace_fin
  have hge := hlt n le_rfl
  omega

/-- Whenever the subspace stagnates at step $k \ge 1$ (${\mathcal{V}}_k = {\mathcal{V}}_{k-1}$),
the iterate $\nu^{(k)}$ is a global minimizer of $\alpha_\epsilon$ over $\underline{\Omega}$
(`EReal` form). -/
theorem global_min_of_subspace_stagnation_EReal (tr : SubspaceMinimizeTrace P Ωbar w ε η)
    (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (hstag : tr.V k = tr.V (k - 1))
    (hbdd_k : Bornology.IsBounded ((P.atParam (tr.nu k)).svPseudospectrum w ε))
    {ν : Fin d → ℝ} (hν : ν ∈ Ωbar) :
    (P.atParam (tr.nu k)).pseudospectralAbscissaEReal w ε ≤
      (P.atParam ν).pseudospectralAbscissaEReal w ε := by
  have hv_mem : tr.v k ∈ tr.V (k - 1) := by
    rw [← hstag]
    exact tr.v_mem_V hk le_rfl
  have heq_k : (P.atParam (tr.nu k)).subspacePseudospectralAbscissaEReal (tr.V (k - 1)) w ε =
      (P.atParam (tr.nu k)).pseudospectralAbscissaEReal w ε :=
    ((P.atParam (tr.nu k)).subspacePseudospectralAbscissaEReal_eq_iff hn (tr.V (k - 1)) w ε
      ⟨tr.z k, tr.z_succ_mem k hk⟩ hbdd_k).mpr
      ⟨tr.z k, tr.z_succ_mem k hk, tr.z_succ_re k hk, tr.v k, hv_mem, tr.v_succ_spec k hk⟩
  calc (P.atParam (tr.nu k)).pseudospectralAbscissaEReal w ε
      = (P.atParam (tr.nu k)).subspacePseudospectralAbscissaEReal (tr.V (k - 1)) w ε := heq_k.symm
    _ ≤ (P.atParam ν).subspacePseudospectralAbscissaEReal (tr.V (k - 1)) w ε :=
        tr.nu_succ_min k hk ν hν
    _ ≤ (P.atParam ν).pseudospectralAbscissaEReal w ε :=
        (P.atParam ν).subspacePseudospectralAbscissaEReal_le_pseudospectralAbscissaEReal _ w ε

/-- Whenever the subspace stagnates at step $k \ge 1$ (${\mathcal{V}}_k = {\mathcal{V}}_{k-1}$),
the iterate $\nu^{(k)}$ is a global minimizer of $\alpha_\epsilon$ over $\underline{\Omega}$
(`ℝ` form). -/
theorem global_min_of_subspace_stagnation (tr : SubspaceMinimizeTrace P Ωbar w ε η)
    (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (hstag : tr.V k = tr.V (k - 1))
    (hbdd_k : Bornology.IsBounded ((P.atParam (tr.nu k)).svPseudospectrum w ε))
    {ν : Fin d → ℝ} (hν : ν ∈ Ωbar)
    (hne_ν : ((P.atParam ν).svPseudospectrum w ε).Nonempty)
    (hbdd_ν : Bornology.IsBounded ((P.atParam ν).svPseudospectrum w ε)) :
    (P.atParam (tr.nu k)).pseudospectralAbscissa w ε ≤
      (P.atParam ν).pseudospectralAbscissa w ε := by
  rw [← EReal.coe_le_coe_iff,
    (P.atParam (tr.nu k)).coe_pseudospectralAbscissa_eq_EReal ⟨tr.z k, tr.z_succ_mem k hk⟩ hbdd_k,
    (P.atParam ν).coe_pseudospectralAbscissa_eq_EReal hne_ν hbdd_ν]
  exact tr.global_min_of_subspace_stagnation_EReal hn hk hstag hbdd_k hν

/-- Finite termination guarantee: under standing nonemptiness and boundedness on
$\underline{\Omega}$, every trace attains a global minimizer at some step
$1 \le k \le n + 1$. -/
theorem exists_global_minimizer_iter (tr : SubspaceMinimizeTrace P Ωbar w ε η) (hn : 0 < n)
    (hne : ∀ ν ∈ Ωbar, ((P.atParam ν).svPseudospectrum w ε).Nonempty)
    (hbdd : ∀ ν ∈ Ωbar, Bornology.IsBounded ((P.atParam ν).svPseudospectrum w ε)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ tr.V k = tr.V (k - 1) ∧ ∀ ν ∈ Ωbar,
      (P.atParam (tr.nu k)).pseudospectralAbscissa w ε ≤
        (P.atParam ν).pseudospectralAbscissa w ε := by
  obtain ⟨k, hk1, hk_le, hstag⟩ := tr.exists_subspace_stagnation
  refine ⟨k, hk1, hk_le, hstag, fun ν hν ↦ tr.global_min_of_subspace_stagnation hn hk1 hstag
    (hbdd _ (tr.nu_succ_mem k hk1)) hν (hne ν hν) (hbdd ν hν)⟩

end SubspaceMinimizeTrace

end GlobalConvergenceAndStagnation

end Papers.arxiv_2409_04297
