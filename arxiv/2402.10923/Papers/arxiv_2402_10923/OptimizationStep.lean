module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Wu, "Simulating Irregular Symmetry
   Breaking in Gut Cross Sections Using a Novel Energy-Optimization Approach in
   Growth-Elasticity", arXiv:2402.10923, https://arxiv.org/abs/2402.10923. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Iterative Energy Optimization, Step-Size Bounds, and Contraction Analysis

Euclidean optimization framework for non-convex energies `E : EuclideanSpace ℝ ι → ℝ` on canonical
shared carriers (`TauCeti.hessianOperator`, `Optimization.hessianMat`,
`Matrix.IsSymm.minEigenvalue`, `Matrix.IsSymm.maxEigenvalue`, `Optimization.steepestDescentStep`,
and `Optimization.pureNewtonStep`), proved under standard Lean axioms.

## Main declarations
- Contraction factor: `lambdaBound`, `lambdaBound_def`, `lambdaBound_nonneg`,
  `opNorm_id_sub_smul_eq_lambdaBound`.
- Guarded step sizes, Newton identity, and two-stage search: `iterateWhileGradGt`,
  `iterateWhileGradGt_zero`, `iterateWhileGradGt_succ`, `iterateWhileGradGt_of_norm_gradient_le`,
  `iterateWhileGradGt_of_step_eq_self`, `hessianOperator_pureNewtonStep_sub`, `hessianSymmMat`,
  `isSymm_hessianSymmMat`, `stableStepSize`, `optStepSize`, `adaptiveStepSize`,
  `optContractionRate`, `adaptiveStepSize_pos`, `adaptiveStepSize_eq_optStepSize`,
  `adaptiveStepSize_le_stableStepSize_of_pos`, `adaptiveStepSize_eq_stableStepSize_of_neg`,
  `adaptiveStepSize_eq_of_nonpos`, `adaptiveGradStep`, `adaptiveGradStep_def`,
  `adaptiveGradStep_eq_of_isSymm`, `adaptiveGradStep_of_gradient_eq_zero`, `twoStageSearch`,
  `twoStageSearch_def`, `twoStageSearch_of_norm_gradient_le`, `twoStageSearch_of_gradient_eq_zero`.
- Stability, Taylor decrease, multi-step descent, and saddle escape:
  `quadratic_stability_of_maxEigenvalue_nonpos`, `forall_quadratic_stability_iff_le_stableStepSize`,
  `quadratic_stability_adaptiveStepSize`, `hasDerivAt_energy_steepestDescent`,
  `iteratedDeriv_two_energy_steepestDescent`, `energy_second_order_taylor_isLittleO`,
  `exists_energy_steepestDescentStep_lt`, `gradient_sub_eq_integral_hessianOperator`,
  `steepestDescentStep_sub_eq_integral`, `exists_energy_lt_along_neg_eigenvector`,
  `energy_add_le_of_maxEigenvalue_le`, `energy_steepestDescentStep_le_of_maxEigenvalue_le`,
  `energy_iterateWhileGradGt_steepestDescentStep_le`, `exists_stageOne_saddleEscape_energy_lt`.
- Contraction and optimality: `norm_steepestDescentStep_sub_le`,
  `norm_steepestDescentStep_sub_div_le`, `one_lt_lambdaBound_of_minEigenvalue_neg`,
  `optContractionRate_le_lambdaBound`, `lambdaBound_optStepSize`,
  `optContractionRate_lt_one_of_posDef`, `lambdaBound_eq_optContractionRate_iff`,
  `optStepSize_lt_stableStepSize`.
- Two-dimensional witnesses: `anisoQuadEnergy`, `anisoQuadEnergy_witness`, `saddleEnergy`,
  `saddleEnergy_witness`.

## Source correspondence
`elsarticle-template-harv_hidden.tex` (`arXiv:2402.10923`):
- Section 3.3 (`\label{algo}`,
  lines 380–419): steepest-descent/Newton steps (`Optimization.steepestDescentStep`,
  `Optimization.pureNewtonStep`, `hessianOperator_pureNewtonStep_sub`), adaptive step-size rules
  (`stableStepSize`, `optStepSize`, `adaptiveStepSize`, `optContractionRate`,
  `adaptiveStepSize_pos`, `quadratic_stability_adaptiveStepSize`), two-stage loop
  (`adaptiveGradStep`, `iterateWhileGradGt`, `twoStageSearch`,
  `energy_iterateWhileGradGt_steepestDescentStep_le`), and saddle-point escape
  (`exists_energy_lt_along_neg_eigenvector`, `exists_stageOne_saddleEscape_energy_lt`,
  `saddleEnergy_witness`).
- Appendix B (`\label{iter_rule}`,
  lines 604–674): Taylor expansion (`energy_second_order_taylor_isLittleO`,
  `hasDerivAt_energy_steepestDescent`, `iteratedDeriv_two_energy_steepestDescent`,
  `exists_energy_steepestDescentStep_lt`), quadratic stability (`quadratic_stability_*`,
  `forall_quadratic_stability_iff_le_stableStepSize`, `energy_steepestDescentStep_le_*`),
  Lipschitz-Hessian bounds (`gradient_sub_eq_integral_hessianOperator`,
  `steepestDescentStep_sub_eq_integral`, `norm_steepestDescentStep_sub_le`,
  `norm_steepestDescentStep_sub_div_le`), and optimal step-size minimization (`lambdaBound`,
  `opNorm_id_sub_smul_eq_lambdaBound`, `one_lt_lambdaBound_of_minEigenvalue_neg`,
  `optContractionRate_le_lambdaBound`, `lambdaBound_optStepSize`,
  `optContractionRate_lt_one_of_posDef`, `lambdaBound_eq_optContractionRate_iff`,
  `optStepSize_lt_stableStepSize`, `adaptiveStepSize_*`).

## Formalization Notes
None.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2402_10923

/-! ### 1. Private Bridge Helpers and Spectral Contraction Factor -/

section BridgeAndSpectral

private lemma toEuclideanLin_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : EuclideanSpace ℝ ι → ℝ) (φ v : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (Optimization.hessianMat E φ) v = TauCeti.hessianOperator E φ v :=
  WithLp.ofLp_injective 2 (Optimization.hessianMat_mulVec E φ v)

private lemma toContinuousLinearMap_toEuclideanLin_hessianMat {ι : Type*} [Fintype ι]
    [DecidableEq ι] (E : EuclideanSpace ℝ ι → ℝ) (φ : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanLin (Optimization.hessianMat E φ)).toContinuousLinearMap =
      TauCeti.hessianOperator E φ := by
  ext v i; exact congrFun (congrArg WithLp.ofLp (toEuclideanLin_hessianMat E φ v)) i

private lemma hessianMat_eq_inner_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : EuclideanSpace ℝ ι → ℝ) (φ : EuclideanSpace ℝ ι) (i j : ι) :
    Optimization.hessianMat E φ i j =
      ⟪EuclideanSpace.single i 1, TauCeti.hessianOperator E φ (EuclideanSpace.single j 1)⟫_ℝ := by
  rw [Optimization.hessianMat_apply, ← TauCeti.inner_hessianOperator_left, real_inner_comm]

private lemma dotProduct_ofLp_self {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma inner_toEuclideanLin_le_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (v : EuclideanSpace ℝ ι) :
    ⟪v, Matrix.toEuclideanLin H v⟫_ℝ ≤ hH.maxEigenvalue * ‖v‖ ^ 2 := by
  have hdot : ⟪v, Matrix.toEuclideanLin H v⟫_ℝ = dotProduct v.ofLp (H *ᵥ v.ofLp) := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdot, ← dotProduct_ofLp_self]
  exact hH.dotProduct_mulVec_le_maxEigenvalue_mul v.ofLp

private lemma unit_euclidean_of_dotProduct_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} {μ : ℝ} {c : ι → ℝ} (hc : dotProduct c c = 1) (heig : H *ᵥ c = μ • c) :
    ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ι)‖ = 1 ∧
      Matrix.toEuclideanLin H (WithLp.toLp 2 c) = μ • WithLp.toLp 2 c := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  have hv_sq : ‖v‖ ^ 2 = 1 := by rw [← dotProduct_ofLp_self v]; exact hc
  refine ⟨by nlinarith [norm_nonneg v], WithLp.ofLp_injective 2 ?_⟩
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using heig

private lemma minEigenvalue_congr {ι : Type*} [Fintype ι] {H₁ H₂ : Matrix ι ι ℝ} (h : H₁ = H₂)
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm) : h₁.minEigenvalue = h₂.minEigenvalue := by subst h; rfl

private lemma maxEigenvalue_congr {ι : Type*} [Fintype ι] {H₁ H₂ : Matrix ι ι ℝ} (h : H₁ = H₂)
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm) : h₁.maxEigenvalue = h₂.maxEigenvalue := by subst h; rfl

private lemma minEigenvalue_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) :
    (Matrix.isSymm_diagonal d).minEigenvalue = Finset.univ.inf' Finset.univ_nonempty d := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro i _
    have hlow := (Matrix.isSymm_diagonal d).minEigenvalue_mul_dotProduct_le (Pi.single i 1)
    have h1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1) = 1 := by
      simp [dotProduct, Pi.single_apply]
    have h2 : dotProduct (Pi.single i (1 : ℝ)) (Matrix.diagonal d *ᵥ Pi.single i 1) = d i := by
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rwa [h1, mul_one, h2] at hlow
  · refine (Matrix.isSymm_diagonal d).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have := Finset.inf'_le d (Finset.mem_univ i); nlinarith [sq_nonneg (c i)]

private lemma maxEigenvalue_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) :
    (Matrix.isSymm_diagonal d).maxEigenvalue = Finset.univ.sup' Finset.univ_nonempty d := by
  apply le_antisymm
  · refine (Matrix.isSymm_diagonal d).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have := Finset.le_sup' d (Finset.mem_univ i); nlinarith [sq_nonneg (c i)]
  · rw [Finset.sup'_le_iff]; intro i _
    have hhi := (Matrix.isSymm_diagonal d).dotProduct_mulVec_le_maxEigenvalue_mul (Pi.single i 1)
    have h1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1) = 1 := by
      simp [dotProduct, Pi.single_apply]
    have h2 : dotProduct (Pi.single i (1 : ℝ)) (Matrix.diagonal d *ᵥ Pi.single i 1) = d i := by
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rwa [h1, mul_one, h2] at hhi

/-- Spectral contraction factor `max |1 - Δs * λ_min(H)| |1 - Δs * λ_max(H)|` of the linearized
steepest-descent operator `I - Δs • H`. -/
noncomputable def lambdaBound {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (Δs : ℝ) : ℝ :=
  max |1 - Δs * hH.minEigenvalue| |1 - Δs * hH.maxEigenvalue|

/-- Definitional expansion of `lambdaBound`. -/
theorem lambdaBound_def {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm) (Δs : ℝ) :
    lambdaBound hH Δs = max |1 - Δs * hH.minEigenvalue| |1 - Δs * hH.maxEigenvalue| := by
  unfold lambdaBound; rfl

/-- Nonnegativity of `lambdaBound hH Δs`. -/
theorem lambdaBound_nonneg {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm) (Δs : ℝ) :
    0 ≤ lambdaBound hH Δs := by
  rw [lambdaBound_def]; exact (abs_nonneg _).trans (le_max_left _ _)

private lemma abs_one_sub_mul_le_lambdaBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (Δs : ℝ) (i : ι) :
    |1 - Δs * (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i| ≤ lambdaBound hH Δs := by
  have hmin : hH.minEigenvalue ≤ (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i := by
    rw [Matrix.IsSymm.minEigenvalue_def]; exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  have hmax : (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i ≤ hH.maxEigenvalue := by
    rw [Matrix.IsSymm.maxEigenvalue_def]; exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  rw [lambdaBound_def]
  have hL1 : -max |1 - Δs * hH.minEigenvalue| |1 - Δs * hH.maxEigenvalue| ≤
      1 - Δs * hH.minEigenvalue := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
  have hL2 : -max |1 - Δs * hH.minEigenvalue| |1 - Δs * hH.maxEigenvalue| ≤
      1 - Δs * hH.maxEigenvalue := (neg_le_neg (le_max_right _ _)).trans (neg_abs_le _)
  have hU1 : 1 - Δs * hH.minEigenvalue ≤
      max |1 - Δs * hH.minEigenvalue| |1 - Δs * hH.maxEigenvalue| :=
    (le_abs_self _).trans (le_max_left _ _)
  have hU2 : 1 - Δs * hH.maxEigenvalue ≤
      max |1 - Δs * hH.minEigenvalue| |1 - Δs * hH.maxEigenvalue| :=
    (le_abs_self _).trans (le_max_right _ _)
  rw [abs_le]; rcases le_or_gt 0 Δs with hΔ | hΔ <;> exact ⟨by nlinarith, by nlinarith⟩

/-- Exact Euclidean operator-norm / spectral-radius identity for the linearized gradient-descent
operator `I - Δs • H` of a real symmetric matrix `H`. -/
theorem opNorm_id_sub_smul_eq_lambdaBound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (Δs : ℝ) :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) -
        Δs • (Matrix.toEuclideanLin H).toContinuousLinearMap‖ =
      lambdaBound hH Δs := by
  set T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) -
      Δs • (Matrix.toEuclideanLin H).toContinuousLinearMap
  set hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  set b := hHerm.eigenvectorBasis
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  apply le_antisymm
  · refine T.opNorm_le_bound (lambdaBound_nonneg hH Δs) fun v ↦ ?_
    have hinner (j : ι) : ⟪b j, T v⟫_ℝ = (1 - Δs * hHerm.eigenvalues j) * ⟪b j, v⟫_ℝ := by
      have heig : Matrix.toEuclideanLin H (b j) = hHerm.eigenvalues j • b j :=
        WithLp.ofLp_injective 2 (by
          simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hHerm.mulVec_eigenvectorBasis j)
      change ⟪b j, v - Δs • Matrix.toEuclideanLin H v⟫_ℝ = _
      rw [inner_sub_right, inner_smul_right, ← hsymm (b j) v, heig, real_inner_smul_left]; ring
    have hsq : ‖T v‖ ^ 2 ≤ (lambdaBound hH Δs * ‖v‖) ^ 2 :=
      calc ‖T v‖ ^ 2 = ∑ j : ι, ⟪b j, T v⟫_ℝ ^ 2 := (b.sum_sq_inner_right (T v)).symm
        _ = ∑ j : ι, (1 - Δs * hHerm.eigenvalues j) ^ 2 * ⟪b j, v⟫_ℝ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hinner j, mul_pow]
        _ ≤ ∑ j : ι, lambdaBound hH Δs ^ 2 * ⟪b j, v⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by
              rw [← sq_abs (1 - Δs * hHerm.eigenvalues j)]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_one_sub_mul_le_lambdaBound hH Δs j) 2)
              (sq_nonneg _)
        _ = (lambdaBound hH Δs * ‖v‖) ^ 2 := by
            rw [← Finset.mul_sum, b.sum_sq_inner_right v, mul_pow]
    have hrhs : 0 ≤ lambdaBound hH Δs * ‖v‖ := mul_nonneg (lambdaBound_nonneg hH Δs) (norm_nonneg v)
    nlinarith [norm_nonneg (T v)]
  · rw [lambdaBound_def]; refine max_le ?_ ?_
    · obtain ⟨c, hc1, heig⟩ := hH.exists_unit_eigenvector_minEigenvalue
      obtain ⟨hvn, hve⟩ := unit_euclidean_of_dotProduct_eigenvector hc1 heig
      have hTv : T (WithLp.toLp 2 c) = (1 - Δs * hH.minEigenvalue) • WithLp.toLp 2 c := by
        change WithLp.toLp 2 c - Δs • Matrix.toEuclideanLin H (WithLp.toLp 2 c) = _
        rw [hve, smul_smul, sub_smul, one_smul]
      calc |1 - Δs * hH.minEigenvalue|
          = ‖(1 - Δs * hH.minEigenvalue) • (WithLp.toLp 2 c : EuclideanSpace ℝ ι)‖ := by
              rw [norm_smul, Real.norm_eq_abs, hvn, mul_one]
        _ = ‖T (WithLp.toLp 2 c)‖ := by rw [hTv]
        _ ≤ ‖T‖ := by simpa [hvn] using T.le_opNorm (WithLp.toLp 2 c)
    · obtain ⟨c, hc1, heig⟩ := hH.exists_unit_eigenvector_maxEigenvalue
      obtain ⟨hvn, hve⟩ := unit_euclidean_of_dotProduct_eigenvector hc1 heig
      have hTv : T (WithLp.toLp 2 c) = (1 - Δs * hH.maxEigenvalue) • WithLp.toLp 2 c := by
        change WithLp.toLp 2 c - Δs • Matrix.toEuclideanLin H (WithLp.toLp 2 c) = _
        rw [hve, smul_smul, sub_smul, one_smul]
      calc |1 - Δs * hH.maxEigenvalue|
          = ‖(1 - Δs * hH.maxEigenvalue) • (WithLp.toLp 2 c : EuclideanSpace ℝ ι)‖ := by
              rw [norm_smul, Real.norm_eq_abs, hvn, mul_one]
        _ = ‖T (WithLp.toLp 2 c)‖ := by rw [hTv]
        _ ≤ ‖T‖ := by simpa [hvn] using T.le_opNorm (WithLp.toLp 2 c)

end BridgeAndSpectral

/-! ### 2. Guarded Step Sizes, Newton System Identity, and Two-Stage Search -/

section Algorithms

/-- Bounded while-loop executing up to `maxIter` updates of `step` while `tol < ‖gradient E φ‖`. -/
noncomputable def iterateWhileGradGt {ι : Type*} [Fintype ι] (E : EuclideanSpace ℝ ι → ℝ)
    (step : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (tol : ℝ) :
    ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  | 0, φ => φ
  | k + 1, φ => if tol < ‖gradient E φ‖ then iterateWhileGradGt E step tol k (step φ) else φ

/-- Base case (`maxIter = 0`) of `iterateWhileGradGt`. -/
@[simp, grind =]
theorem iterateWhileGradGt_zero {ι : Type*} [Fintype ι] (E : EuclideanSpace ℝ ι → ℝ)
    (step : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (tol : ℝ) (φ : EuclideanSpace ℝ ι) :
    iterateWhileGradGt E step tol 0 φ = φ := by unfold iterateWhileGradGt; rfl

/-- One-step recursion equation for `iterateWhileGradGt`. -/
theorem iterateWhileGradGt_succ {ι : Type*} [Fintype ι] (E : EuclideanSpace ℝ ι → ℝ)
    (step : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (tol : ℝ) (k : ℕ) (φ : EuclideanSpace ℝ ι) :
    iterateWhileGradGt E step tol (k + 1) φ =
      if tol < ‖gradient E φ‖ then iterateWhileGradGt E step tol k (step φ) else φ := by
  conv_lhs => unfold iterateWhileGradGt

/-- `iterateWhileGradGt` halts immediately whenever `‖gradient E φ‖ ≤ tol`. -/
theorem iterateWhileGradGt_of_norm_gradient_le {ι : Type*} [Fintype ι]
    {E : EuclideanSpace ℝ ι → ℝ} (step : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {tol : ℝ}
    (k : ℕ) {φ : EuclideanSpace ℝ ι} (h : ‖gradient E φ‖ ≤ tol) :
    iterateWhileGradGt E step tol k φ = φ := by
  cases k with
  | zero => exact iterateWhileGradGt_zero E step tol φ
  | succ k => rw [iterateWhileGradGt_succ]; split_ifs <;> [linarith; rfl]

/-- Any fixed point of `step` is preserved by `iterateWhileGradGt` for every iteration budget. -/
theorem iterateWhileGradGt_of_step_eq_self {ι : Type*} [Fintype ι] (E : EuclideanSpace ℝ ι → ℝ)
    {step : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (tol : ℝ) (k : ℕ)
    {φ : EuclideanSpace ℝ ι} (h : step φ = φ) :
    iterateWhileGradGt E step tol k φ = φ := by
  induction k with
  | zero => exact iterateWhileGradGt_zero E step tol φ
  | succ k ih => rw [iterateWhileGradGt_succ]; split_ifs <;> [rw [h, ih]; rfl]

/-- Wherever `Optimization.hessianMat E φ` is invertible, `Optimization.pureNewtonStep E φ - φ`
solves `TauCeti.hessianOperator E φ (Optimization.pureNewtonStep E φ - φ) = -gradient E φ`. -/
theorem hessianOperator_pureNewtonStep_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : EuclideanSpace ℝ ι → ℝ} {φ : EuclideanSpace ℝ ι}
    (hdet : IsUnit (Optimization.hessianMat E φ).det) :
    TauCeti.hessianOperator E φ (Optimization.pureNewtonStep E φ - φ) = -gradient E φ := by
  rw [Optimization.pureNewtonStep_sub_self, map_neg]; congr 1
  apply WithLp.ofLp_injective 2; rw [← Optimization.hessianMat_mulVec]
  simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]

private lemma pureNewtonStep_of_gradient_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : EuclideanSpace ℝ ι → ℝ} {φ : EuclideanSpace ℝ ι} (h : gradient E φ = 0) :
    Optimization.pureNewtonStep E φ = φ := by simp [Optimization.pureNewtonStep_def, h]

/-- Symmetrized Hessian matrix `(1 / 2) • (H + Hᵀ)` used for adaptive step-size evaluation. -/
noncomputable def hessianSymmMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : EuclideanSpace ℝ ι → ℝ) (φ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (2⁻¹ : ℝ) • (Optimization.hessianMat E φ + (Optimization.hessianMat E φ)ᵀ)

/-- Symmetry of `hessianSymmMat E φ`. -/
theorem isSymm_hessianSymmMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : EuclideanSpace ℝ ι → ℝ) (φ : EuclideanSpace ℝ ι) : (hessianSymmMat E φ).IsSymm := by
  unfold hessianSymmMat; exact (Matrix.isSymm_add_transpose_self _).smul _

private lemma hessianSymmMat_eq_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : EuclideanSpace ℝ ι → ℝ} {φ : EuclideanSpace ℝ ι}
    (hH : (Optimization.hessianMat E φ).IsSymm) :
    hessianSymmMat E φ = Optimization.hessianMat E φ := by
  ext i j
  simp only [hessianSymmMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    hH.apply i j, smul_eq_mul]
  ring

section StepSizes

variable {ι : Type*} [Fintype ι]

/-- Energy-stability step-size bound `2 / hH.maxEigenvalue` for a symmetric matrix `H`. -/
noncomputable def stableStepSize {H : Matrix ι ι ℝ} (hH : H.IsSymm) : ℝ := 2 / hH.maxEigenvalue

/-- First-order optimal step size `2 / (hH.maxEigenvalue + hH.minEigenvalue)` for symmetric `H`. -/
noncomputable def optStepSize {H : Matrix ι ι ℝ} (hH : H.IsSymm) : ℝ :=
  2 / (hH.maxEigenvalue + hH.minEigenvalue)

/-- Guarded adaptive steepest-descent step size: uses `min (optStepSize hH) (stableStepSize hH)`
when `0 < hH.maxEigenvalue` and `0 ≤ hH.minEigenvalue`, caps at `stableStepSize hH` when
`hH.minEigenvalue < 0 < hH.maxEigenvalue`, and falls back to `ΔsInc` when `hH.maxEigenvalue ≤ 0`. -/
noncomputable def adaptiveStepSize {H : Matrix ι ι ℝ} (hH : H.IsSymm) (ΔsInc : ℝ) : ℝ :=
  if 0 < hH.maxEigenvalue then
    if 0 ≤ hH.minEigenvalue then min (optStepSize hH) (stableStepSize hH) else stableStepSize hH
  else ΔsInc

/-- Optimal first-order contraction rate
`(hH.maxEigenvalue - hH.minEigenvalue) / (hH.maxEigenvalue + hH.minEigenvalue)`. -/
noncomputable def optContractionRate {H : Matrix ι ι ℝ} (hH : H.IsSymm) : ℝ :=
  (hH.maxEigenvalue - hH.minEigenvalue) / (hH.maxEigenvalue + hH.minEigenvalue)

/-- Definitional expansion of `stableStepSize`. -/
theorem stableStepSize_def {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    stableStepSize hH = 2 / hH.maxEigenvalue := by unfold stableStepSize; rfl

/-- Definitional expansion of `optStepSize`. -/
theorem optStepSize_def {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    optStepSize hH = 2 / (hH.maxEigenvalue + hH.minEigenvalue) := by unfold optStepSize; rfl

/-- Definitional expansion of `adaptiveStepSize`. -/
theorem adaptiveStepSize_def {H : Matrix ι ι ℝ} (hH : H.IsSymm) (ΔsInc : ℝ) :
    adaptiveStepSize hH ΔsInc =
      if 0 < hH.maxEigenvalue then
        if 0 ≤ hH.minEigenvalue then min (optStepSize hH) (stableStepSize hH)
        else stableStepSize hH
      else ΔsInc := by unfold adaptiveStepSize; rfl

/-- Definitional expansion of `optContractionRate`. -/
theorem optContractionRate_def {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    optContractionRate hH =
      (hH.maxEigenvalue - hH.minEigenvalue) / (hH.maxEigenvalue + hH.minEigenvalue) := by
  unfold optContractionRate; rfl

private lemma adaptiveStepSize_congr {H₁ H₂ : Matrix ι ι ℝ} (h : H₁ = H₂)
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm) (ΔsInc : ℝ) :
    adaptiveStepSize h₁ ΔsInc = adaptiveStepSize h₂ ΔsInc := by subst h; rfl

/-- Strict positivity of `adaptiveStepSize hH ΔsInc` whenever `0 < ΔsInc`. -/
theorem adaptiveStepSize_pos {H : Matrix ι ι ℝ} (hH : H.IsSymm) {ΔsInc : ℝ} (hInc : 0 < ΔsInc) :
    0 < adaptiveStepSize hH ΔsInc := by
  rw [adaptiveStepSize_def]; split_ifs with hmax hmin
  · rw [optStepSize_def, stableStepSize_def]
    exact lt_min (div_pos two_pos (by linarith)) (div_pos two_pos hmax)
  · rw [stableStepSize_def]; exact div_pos two_pos hmax
  · exact hInc

private lemma adaptiveStepSize_nonneg {H : Matrix ι ι ℝ} (hH : H.IsSymm) {ΔsInc : ℝ}
    (hInc : 0 ≤ ΔsInc) : 0 ≤ adaptiveStepSize hH ΔsInc := by
  rw [adaptiveStepSize_def]; split_ifs with hmax hmin
  · rw [optStepSize_def, stableStepSize_def]
    exact le_min (div_nonneg zero_le_two (by linarith)) (div_nonneg zero_le_two hmax.le)
  · rw [stableStepSize_def]; exact div_nonneg zero_le_two hmax.le
  · exact hInc

/-- When `0 ≤ hH.minEigenvalue` and `0 < hH.maxEigenvalue`, `adaptiveStepSize` equals
`optStepSize`. -/
theorem adaptiveStepSize_eq_optStepSize {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmin : 0 ≤ hH.minEigenvalue) (hmax : 0 < hH.maxEigenvalue) (ΔsInc : ℝ) :
    adaptiveStepSize hH ΔsInc = optStepSize hH := by
  rw [adaptiveStepSize_def]; split_ifs
  rw [min_eq_left_iff, optStepSize_def, stableStepSize_def]
  exact div_le_div_of_nonneg_left zero_le_two hmax (by linarith)

/-- When `0 < hH.maxEigenvalue`, `adaptiveStepSize hH ΔsInc ≤ stableStepSize hH`. -/
theorem adaptiveStepSize_le_stableStepSize_of_pos {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmax : 0 < hH.maxEigenvalue) (ΔsInc : ℝ) :
    adaptiveStepSize hH ΔsInc ≤ stableStepSize hH := by
  rw [adaptiveStepSize_def]; split_ifs <;> [exact min_le_right _ _; exact le_rfl]

/-- In the indefinite regime (`hH.minEigenvalue < 0 < hH.maxEigenvalue`),
`adaptiveStepSize hH ΔsInc = stableStepSize hH`. -/
theorem adaptiveStepSize_eq_stableStepSize_of_neg {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmin : hH.minEigenvalue < 0) (hmax : 0 < hH.maxEigenvalue) (ΔsInc : ℝ) :
    adaptiveStepSize hH ΔsInc = stableStepSize hH := by
  rw [adaptiveStepSize_def]; split_ifs <;> linarith

/-- When `hH.maxEigenvalue ≤ 0`, `adaptiveStepSize hH ΔsInc = ΔsInc`. -/
theorem adaptiveStepSize_eq_of_nonpos {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmax : hH.maxEigenvalue ≤ 0) (ΔsInc : ℝ) :
    adaptiveStepSize hH ΔsInc = ΔsInc := by
  rw [adaptiveStepSize_def]; split_ifs <;> linarith

section DecidableAlgos

/-- Single guarded adaptive steepest-descent update at `φ` with fallback step size `ΔsInc`. -/
noncomputable def adaptiveGradStep [DecidableEq ι] (E : EuclideanSpace ℝ ι → ℝ) (ΔsInc : ℝ)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Optimization.steepestDescentStep φ (gradient E φ)
    (adaptiveStepSize (isSymm_hessianSymmMat E φ) ΔsInc)

/-- Definitional expansion of `adaptiveGradStep`. -/
theorem adaptiveGradStep_def [DecidableEq ι] (E : EuclideanSpace ℝ ι → ℝ) (ΔsInc : ℝ)
    (φ : EuclideanSpace ℝ ι) :
    adaptiveGradStep E ΔsInc φ =
      Optimization.steepestDescentStep φ (gradient E φ)
        (adaptiveStepSize (isSymm_hessianSymmMat E φ) ΔsInc) := by unfold adaptiveGradStep; rfl

/-- Whenever `Optimization.hessianMat E φ` is symmetric, `adaptiveGradStep E ΔsInc φ` uses
`adaptiveStepSize hH ΔsInc`. -/
theorem adaptiveGradStep_eq_of_isSymm [DecidableEq ι] {E : EuclideanSpace ℝ ι → ℝ}
    {φ : EuclideanSpace ℝ ι} (hH : (Optimization.hessianMat E φ).IsSymm) (ΔsInc : ℝ) :
    adaptiveGradStep E ΔsInc φ =
      Optimization.steepestDescentStep φ (gradient E φ) (adaptiveStepSize hH ΔsInc) := by
  rw [adaptiveGradStep_def,
    adaptiveStepSize_congr (hessianSymmMat_eq_of_isSymm hH) (isSymm_hessianSymmMat E φ) hH ΔsInc]

/-- Any critical point (`gradient E φ = 0`) is a fixed point of `adaptiveGradStep E ΔsInc`. -/
theorem adaptiveGradStep_of_gradient_eq_zero {E : EuclideanSpace ℝ ι → ℝ} {φ : EuclideanSpace ℝ ι}
    [DecidableEq ι] (ΔsInc : ℝ) (h : gradient E φ = 0) : adaptiveGradStep E ΔsInc φ = φ := by
  rw [adaptiveGradStep_def, h, Optimization.steepestDescentStep_zero_dir]

/-- Two-stage optimization protocol: up to `maxIter₁` guarded `adaptiveGradStep` iterations
followed by up to `maxIter₂` `Optimization.pureNewtonStep` iterations while
`tol < ‖gradient E φ‖`. -/
noncomputable def twoStageSearch [DecidableEq ι] (E : EuclideanSpace ℝ ι → ℝ) (ΔsInc tol : ℝ)
    (maxIter₁ maxIter₂ : ℕ) (φ₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let φ₁ := iterateWhileGradGt E (adaptiveGradStep E ΔsInc) tol maxIter₁ φ₀
  iterateWhileGradGt E (Optimization.pureNewtonStep E) tol maxIter₂ φ₁

/-- Definitional expansion of `twoStageSearch`. -/
theorem twoStageSearch_def [DecidableEq ι] (E : EuclideanSpace ℝ ι → ℝ) (ΔsInc tol : ℝ)
    (maxIter₁ maxIter₂ : ℕ) (φ₀ : EuclideanSpace ℝ ι) :
    twoStageSearch E ΔsInc tol maxIter₁ maxIter₂ φ₀ =
      iterateWhileGradGt E (Optimization.pureNewtonStep E) tol maxIter₂
        (iterateWhileGradGt E (adaptiveGradStep E ΔsInc) tol maxIter₁ φ₀) := by
  unfold twoStageSearch; rfl

/-- Immediate termination of `twoStageSearch` when `‖gradient E φ₀‖ ≤ tol`. -/
theorem twoStageSearch_of_norm_gradient_le [DecidableEq ι] {E : EuclideanSpace ℝ ι → ℝ}
    (ΔsInc : ℝ) {tol : ℝ} (maxIter₁ maxIter₂ : ℕ) {φ₀ : EuclideanSpace ℝ ι}
    (h : ‖gradient E φ₀‖ ≤ tol) : twoStageSearch E ΔsInc tol maxIter₁ maxIter₂ φ₀ = φ₀ := by
  rw [twoStageSearch_def, iterateWhileGradGt_of_norm_gradient_le _ _ h,
    iterateWhileGradGt_of_norm_gradient_le _ _ h]

/-- Critical points (`gradient E φ₀ = 0`) are fixed points of `twoStageSearch`. -/
theorem twoStageSearch_of_gradient_eq_zero [DecidableEq ι] {E : EuclideanSpace ℝ ι → ℝ}
    (ΔsInc tol : ℝ) (maxIter₁ maxIter₂ : ℕ) {φ₀ : EuclideanSpace ℝ ι}
    (h : gradient E φ₀ = 0) : twoStageSearch E ΔsInc tol maxIter₁ maxIter₂ φ₀ = φ₀ := by
  rw [twoStageSearch_def,
    iterateWhileGradGt_of_step_eq_self E tol maxIter₁ (adaptiveGradStep_of_gradient_eq_zero _ h),
    iterateWhileGradGt_of_step_eq_self E tol maxIter₂ (pureNewtonStep_of_gradient_eq_zero h)]

end DecidableAlgos
end StepSizes
end Algorithms

/-! ### 3. Quadratic Energy Stability, Taylor Decrease, Multi-Step Descent, and Saddle Escape -/

section QuadraticStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_norm_sq_le_inner_sub_half_smul {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    {Δs : ℝ} (hΔs : 0 ≤ Δs) (g : EuclideanSpace ℝ ι) :
    (1 - Δs * hH.maxEigenvalue / 2) * ‖g‖ ^ 2 ≤
      ⟪g, g - (Δs / 2) • Matrix.toEuclideanLin H g⟫_ℝ := by
  have hquad := inner_toEuclideanLin_le_maxEigenvalue hH g
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [mul_le_mul_of_nonneg_left hquad (show 0 ≤ Δs / 2 by linarith)]

/-- When `hH.maxEigenvalue ≤ 0`, `0 ≤ ⟪g, g - (Δs / 2) • H g⟫_ℝ` for all `g` and `0 ≤ Δs`. -/
theorem quadratic_stability_of_maxEigenvalue_nonpos {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmax : hH.maxEigenvalue ≤ 0) {Δs : ℝ} (hΔs : 0 ≤ Δs) (g : EuclideanSpace ℝ ι) :
    0 ≤ ⟪g, g - (Δs / 2) • Matrix.toEuclideanLin H g⟫_ℝ := by
  have hfac : 0 ≤ 1 - Δs * hH.maxEigenvalue / 2 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hΔs hmax]
  exact (mul_nonneg hfac (sq_nonneg ‖g‖)).trans (mul_norm_sq_le_inner_sub_half_smul hH hΔs g)

/-- Sharp characterization of quadratic stability for `0 < hH.maxEigenvalue` and `0 ≤ Δs`. -/
theorem forall_quadratic_stability_iff_le_stableStepSize [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hpos : 0 < hH.maxEigenvalue) {Δs : ℝ} (hΔs : 0 ≤ Δs) :
    (∀ g : EuclideanSpace ℝ ι, 0 ≤ ⟪g, g - (Δs / 2) • Matrix.toEuclideanLin H g⟫_ℝ) ↔
      Δs ≤ stableStepSize hH := by
  rw [stableStepSize_def]; refine ⟨fun hall ↦ ?_, fun hle g ↦ ?_⟩
  · obtain ⟨c, hc1, heig_c⟩ := hH.exists_unit_eigenvector_maxEigenvalue
    obtain ⟨hv_norm, hv_eig⟩ := unit_euclidean_of_dotProduct_eigenvector hc1 heig_c
    have hv := hall (WithLp.toLp 2 c)
    rw [inner_sub_right, inner_smul_right, hv_eig, inner_smul_right, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one] at hv
    exact (le_div_iff₀ hpos).mpr (by linarith)
  · have hmul : Δs * hH.maxEigenvalue ≤ 2 := (le_div_iff₀ hpos).mp hle
    exact (mul_nonneg (by linarith) (sq_nonneg ‖g‖)).trans
      (mul_norm_sq_le_inner_sub_half_smul hH hΔs g)

/-- Unconditional quadratic stability of `adaptiveStepSize hH ΔsInc` for every `0 ≤ ΔsInc`. -/
theorem quadratic_stability_adaptiveStepSize {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    {ΔsInc : ℝ} (hInc : 0 ≤ ΔsInc) (g : EuclideanSpace ℝ ι) :
    0 ≤ ⟪g, g - (adaptiveStepSize hH ΔsInc / 2) • Matrix.toEuclideanLin H g⟫_ℝ := by
  rcases lt_or_ge 0 hH.maxEigenvalue with hpos | hnonpos
  · have hmul : adaptiveStepSize hH ΔsInc * hH.maxEigenvalue ≤ 2 :=
      (le_div_iff₀ hpos).mp (adaptiveStepSize_le_stableStepSize_of_pos hH hpos ΔsInc)
    exact (mul_nonneg (by linarith) (sq_nonneg ‖g‖)).trans
      (mul_norm_sq_le_inner_sub_half_smul hH (adaptiveStepSize_nonneg hH hInc) g)
  · rw [adaptiveStepSize_eq_of_nonpos hH hnonpos ΔsInc]
    exact quadratic_stability_of_maxEigenvalue_nonpos hH hnonpos hInc g

end QuadraticStability

section TaylorAndEscape

variable {ι : Type*} [Fintype ι]

private lemma sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hle : ∀ t ∈ Ioo a b, f' t ≤ C) :
    f b - f a ≤ C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Icc a b) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hle c hc)

private lemma abs_sub_le_of_abs_hasDerivAt_le {f f' : ℝ → ℝ} {b C : ℝ} (hb : 0 ≤ b)
    (hderiv : ∀ t ∈ Icc 0 b, HasDerivAt f (f' t) t) (hle : ∀ t ∈ Ioo 0 b, |f' t| ≤ C) :
    |f b - f 0| ≤ C * b := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have hneg := sub_le_of_hasDerivAt_le hb (fun t ht ↦ (hderiv t ht).neg)
      (fun t ht ↦ neg_le_neg (neg_le_of_abs_le (hle t ht)))
    simp only [Pi.neg_apply, neg_neg, sub_zero] at hneg; linarith
  · simpa only [sub_zero] using sub_le_of_hasDerivAt_le hb hderiv
      (fun t ht ↦ (le_abs_self _).trans (hle t ht))

private lemma hasDerivAt_affine_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ v : V) (s : ℝ) : HasDerivAt (fun r : ℝ ↦ φ + r • v) v s := by
  simpa using ((hasDerivAt_id' s).smul_const v).const_add φ

private lemma hasDerivAt_line_energy {E : EuclideanSpace ℝ ι → ℝ}
    (φ v : EuclideanSpace ℝ ι) (s : ℝ) (hE : DifferentiableAt ℝ E (φ + s • v)) :
    HasDerivAt (fun r : ℝ ↦ E (φ + r • v)) ⟪gradient E (φ + s • v), v⟫_ℝ s := by
  have hd := hE.hasGradientAt.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_affine_line φ v s)
  rwa [toDual_apply_apply] at hd

private lemma hasDerivAt_line_gradient_inner {E : EuclideanSpace ℝ ι → ℝ}
    (φ v w : EuclideanSpace ℝ ι) (s : ℝ) (hE : ContDiffAt ℝ 2 E (φ + s • v)) :
    HasDerivAt (fun r : ℝ ↦ ⟪gradient E (φ + r • v), w⟫_ℝ)
      ⟪TauCeti.hessianOperator E (φ + s • v) v, w⟫_ℝ s := by
  exact ((hE.hasDerivAt_gradient_comp (hasDerivAt_affine_line φ v s)).inner ℝ
    (hasDerivAt_const s w)).congr_deriv (by simp only [inner_zero_right, zero_add])

private lemma hasDerivAt_sq_div_two (s : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s :=
  ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)

/-- First directional derivative of `s ↦ E (Optimization.steepestDescentStep φ (gradient E φ) s)`
at `s = 0`. -/
theorem hasDerivAt_energy_steepestDescent {E : EuclideanSpace ℝ ι → ℝ} {φ : EuclideanSpace ℝ ι}
    (hE : DifferentiableAt ℝ E φ) :
    HasDerivAt (fun s : ℝ ↦ E (Optimization.steepestDescentStep φ (gradient E φ) s))
      (-‖gradient E φ‖ ^ 2) 0 := by
  have hEq : (fun s : ℝ ↦ E (Optimization.steepestDescentStep φ (gradient E φ) s)) =
      fun s : ℝ ↦ E (φ + s • (-gradient E φ)) := by
    ext s; simp [Optimization.steepestDescentStep_def, sub_eq_add_neg]
  rw [hEq]
  have hd := hasDerivAt_line_energy φ (-gradient E φ) 0 (by simpa using hE)
  simpa only [zero_smul, add_zero, inner_neg_right, real_inner_self_eq_norm_sq] using hd

/-- Second derivative at `s = 0` of `s ↦ E (Optimization.steepestDescentStep φ (gradient E φ) s)`
for `E` of class `C²` at `φ`. -/
theorem iteratedDeriv_two_energy_steepestDescent {E : EuclideanSpace ℝ ι → ℝ}
    {φ : EuclideanSpace ℝ ι} (hE : ContDiffAt ℝ 2 E φ) :
    iteratedDeriv 2 (fun s : ℝ ↦ E (Optimization.steepestDescentStep φ (gradient E φ) s)) 0 =
      ⟪gradient E φ, TauCeti.hessianOperator E φ (gradient E φ)⟫_ℝ := by
  set g := gradient E φ
  set ψ : ℝ → ℝ := fun s ↦ E (Optimization.steepestDescentStep φ g s)
  have hψ_eq : ψ = fun s : ℝ ↦ E (φ + s • (-g)) := by
    ext s; simp [ψ, Optimization.steepestDescentStep_def, sub_eq_add_neg]
  have hev_c2 : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℝ 2 E (φ + s • (-g)) := by
    have hev := hE.eventually (by simp)
    rw [show φ = φ + (0 : ℝ) • (-g) by simp] at hev
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually hev
  have hderiv_ev : deriv ψ =ᶠ[𝓝 0] fun s ↦ ⟪gradient E (φ + s • (-g)), -g⟫_ℝ := by
    filter_upwards [hev_c2] with s hs
    rw [hψ_eq]; exact (hasDerivAt_line_energy φ (-g) s (hs.differentiableAt (by norm_num))).deriv
  have h2 : HasDerivAt (fun s : ℝ ↦ ⟪gradient E (φ + s • (-g)), -g⟫_ℝ)
      ⟪TauCeti.hessianOperator E φ (-g), -g⟫_ℝ 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_line_gradient_inner φ (-g) (-g) 0 (by simpa using hE)
  have hderiv2 : HasDerivAt (deriv ψ) ⟪g, TauCeti.hessianOperator E φ g⟫_ℝ 0 := by
    refine (h2.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hderiv2.deriv

/-- Multivariate second-order Peano Taylor expansion of `E` at `φ` in Euclidean space:
`E (φ + h) - E φ - ⟪gradient E φ, h⟫_ℝ - (1 / 2) * ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ =
o(‖h‖ ^ 2)`. -/
theorem energy_second_order_taylor_isLittleO {E : EuclideanSpace ℝ ι → ℝ} {φ : EuclideanSpace ℝ ι}
    (hE : ContDiffAt ℝ 2 E φ) :
    (fun h : EuclideanSpace ℝ ι ↦
      E (φ + h) - E φ - ⟪gradient E φ, h⟫_ℝ -
        (1 / 2) * ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ ι ↦ ‖h‖ ^ 2) := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp (hE.eventually (by simp))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (hE.contDiffAt_hessianOperator (m := 0) (by norm_num)).continuousAt ε hε
  refine Metric.eventually_nhds_iff_ball.mpr ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun h hh ↦ ?_⟩
  rw [mem_ball_zero_iff] at hh
  have hball₁ : ∀ r ∈ Icc (0 : ℝ) 1, φ + r • h ∈ Metric.ball φ δ₁ := fun r hr ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) hr.2).trans_lt (hh.trans_le (min_le_left _ _))
  have hball₂ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖TauCeti.hessianOperator E (φ + r • h) - TauCeti.hessianOperator E φ‖ ≤ ε := fun r hr ↦ by
    have hdist : dist (φ + r • h) φ < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hr.2).trans_lt (hh.trans_le (min_le_right _ _))
    rw [← dist_eq_norm]; exact (hδ₂ hdist).le
  set F : ℝ → ℝ := fun s ↦ E (φ + s • h) - E φ - s * ⟪gradient E φ, h⟫_ℝ -
    (s ^ 2 / 2) * ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ
  set F' : ℝ → ℝ := fun s ↦ ⟪gradient E (φ + s • h), h⟫_ℝ - ⟪gradient E φ, h⟫_ℝ -
    s * ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hd1 := hasDerivAt_line_energy φ h s
      ((hδ₁ (φ + s • h) (hball₁ s hs)).differentiableAt (by norm_num))
    have hd2 : HasDerivAt (fun r : ℝ ↦ r * ⟪gradient E φ, h⟫_ℝ) ⟪gradient E φ, h⟫_ℝ s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const ⟪gradient E φ, h⟫_ℝ
    have hd3 := (hasDerivAt_sq_div_two s).mul_const ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ
    exact (((hd1.sub (hasDerivAt_const s (E φ))).sub hd2).sub hd3).congr_deriv (by simp [F'])
  have hF'_bound : ∀ s ∈ Ioo (0 : ℝ) 1, |F' s| ≤ ε * ‖h‖ ^ 2 := fun s hs ↦ by
    have hs_le : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs.2.le
    set G : ℝ → ℝ := fun r ↦ ⟪gradient E (φ + r • h), h⟫_ℝ -
      r * ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ
    set G' : ℝ → ℝ := fun r ↦
      ⟪(TauCeti.hessianOperator E (φ + r • h) - TauCeti.hessianOperator E φ) h, h⟫_ℝ
    have hG_deriv : ∀ r ∈ Icc 0 s, HasDerivAt G (G' r) r := fun r hr ↦ by
      have hd1 := hasDerivAt_line_gradient_inner φ h h r (hδ₁ (φ + r • h) (hball₁ r (hs_le hr)))
      have hd2 : HasDerivAt (fun t : ℝ ↦ t * ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ)
          ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ r := by
        simpa only [one_mul] using (hasDerivAt_id' r).mul_const ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp only [G']
      rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_left,
        real_inner_comm h (TauCeti.hessianOperator E φ h)]
    have hG'_bound : ∀ r ∈ Ioo 0 s, |G' r| ≤ ε * ‖h‖ ^ 2 := fun r hr ↦
      calc |G' r|
          ≤ ‖(TauCeti.hessianOperator E (φ + r • h) - TauCeti.hessianOperator E φ) h‖ * ‖h‖ :=
            abs_real_inner_le_norm ..
        _ ≤ (‖TauCeti.hessianOperator E (φ + r • h) - TauCeti.hessianOperator E φ‖ * ‖h‖) *
              ‖h‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h)
        _ ≤ (ε * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hball₂ r (hs_le (Ioo_subset_Icc_self hr))) (norm_nonneg h))
            (norm_nonneg h)
        _ = ε * ‖h‖ ^ 2 := by ring
    have hGs := abs_sub_le_of_abs_hasDerivAt_le hs.1.le hG_deriv hG'_bound
    have hGs_eq : G s - G 0 = F' s := by simp [G, F']; ring
    rw [hGs_eq] at hGs; exact hGs.trans (mul_le_of_le_one_right (by positivity) hs.2.le)
  have hF1 := abs_sub_le_of_abs_hasDerivAt_le zero_le_one hF_deriv hF'_bound
  have hF1_eq : F 1 - F 0 = E (φ + h) - E φ - ⟪gradient E φ, h⟫_ℝ -
      (1 / 2) * ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ := by simp [F]
  rw [hF1_eq, mul_one] at hF1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)] using hF1

/-- Local strict energy decrease along steepest descent: at any non-critical point
(`gradient E φ ≠ 0`) where `E` is `C²`, there exists `s₀ > 0` such that
`E (Optimization.steepestDescentStep φ (gradient E φ) s) < E φ` for all `s ∈ (0, s₀)`. -/
theorem exists_energy_steepestDescentStep_lt {E : EuclideanSpace ℝ ι → ℝ} {φ : EuclideanSpace ℝ ι}
    (hE : ContDiffAt ℝ 2 E φ) (hg : gradient E φ ≠ 0) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ →
      E (Optimization.steepestDescentStep φ (gradient E φ) s) < E φ := by
  have hg_pos : 0 < ‖gradient E φ‖ := norm_pos_iff.mpr hg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp (energy_second_order_taylor_isLittleO hE)
      (c := 1 / 2) (by norm_num))
  let Hnorm := ‖TauCeti.hessianOperator E φ‖
  refine ⟨min (δ / ‖gradient E φ‖) (1 / (Hnorm + 1)),
    lt_min (div_pos hδ_pos hg_pos) (div_pos one_pos (by positivity)), fun s hs_pos hs_lt ↦ ?_⟩
  let h := -(s • gradient E φ)
  have hh_norm : ‖h‖ = s * ‖gradient E φ‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  have hrem := hδ h (by
    rw [Metric.mem_ball, dist_zero_right, hh_norm]
    exact (lt_div_iff₀ hg_pos).mp (hs_lt.trans_le (min_le_left _ _)))
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)] at hrem
  have hquad_le : (1 / 2) * ⟪h, TauCeti.hessianOperator E φ h⟫_ℝ ≤ (1 / 2) * Hnorm * ‖h‖ ^ 2 := by
    have h1 := (le_abs_self _).trans ((abs_real_inner_le_norm h _).trans
      (mul_le_mul_of_nonneg_left ((TauCeti.hessianOperator E φ).le_opNorm h) (norm_nonneg h)))
    linarith [show (1 / 2) * (‖h‖ * (Hnorm * ‖h‖)) = (1 / 2) * Hnorm * ‖h‖ ^ 2 by ring]
  have hs_bound : s * (Hnorm + 1) < 1 :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < Hnorm + 1)).mp (hs_lt.trans_le (min_le_right _ _))
  have hlin : ⟪gradient E φ, h⟫_ℝ = -s * ‖gradient E φ‖ ^ 2 := by
    rw [show h = -(s • gradient E φ) from rfl, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  have hstep : φ + h = Optimization.steepestDescentStep φ (gradient E φ) s := by
    simp [h, Optimization.steepestDescentStep_def, sub_eq_add_neg]
  rw [hstep, hlin] at hrem
  have hrem_upper := (le_abs_self _).trans hrem
  have hnorm_sq : ‖h‖ ^ 2 = s ^ 2 * ‖gradient E φ‖ ^ 2 := by rw [hh_norm, mul_pow]
  rw [hnorm_sq] at hrem_upper hquad_le
  have hstrict : s ^ 2 * (Hnorm + 1) * ‖gradient E φ‖ ^ 2 < s * ‖gradient E φ‖ ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hs_bound hs_pos, sq_pos_of_pos hg_pos]
  nlinarith

/-- Fundamental-theorem-of-calculus integral formula for gradient differences along the segment
between `φ` and `φStar`. -/
theorem gradient_sub_eq_integral_hessianOperator {E : EuclideanSpace ℝ ι → ℝ}
    (hE : ContDiff ℝ 2 E) (φ φStar : EuclideanSpace ℝ ι) :
    gradient E φ - gradient E φStar =
      ∫ r in (0 : ℝ)..1, TauCeti.hessianOperator E (φ + r • (φStar - φ)) (φ - φStar) := by
  have hcontH : Continuous (TauCeti.hessianOperator E) :=
    (hE.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  let γ : ℝ → EuclideanSpace ℝ ι := fun r ↦ φ + r • (φStar - φ)
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (gradient E ∘ γ) (TauCeti.hessianOperator E (γ r) (φStar - φ)) r := fun r _ ↦
    (hE.contDiffAt (x := γ r)).hasDerivAt_gradient_comp (hasDerivAt_affine_line φ (φStar - φ) r)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hcontH.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).intervalIntegrable 0 1)
  calc gradient E φ - gradient E φStar
      = -((gradient E ∘ γ) 1 - (gradient E ∘ γ) 0) := by simp [γ]
    _ = -(∫ r in (0 : ℝ)..1, TauCeti.hessianOperator E (γ r) (φStar - φ)) := by rw [hint]
    _ = ∫ r in (0 : ℝ)..1, TauCeti.hessianOperator E (γ r) (φ - φStar) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun r _ ↦ by rw [← map_neg, neg_sub]

/-- Exact integral decomposition of
`Optimization.steepestDescentStep φ (gradient E φ) Δs - φStar` at a critical point `φStar`. -/
theorem steepestDescentStep_sub_eq_integral {E : EuclideanSpace ℝ ι → ℝ} (hE : ContDiff ℝ 2 E)
    {φStar : EuclideanSpace ℝ ι} (hStar : gradient E φStar = 0)
    (Δs : ℝ) (φ : EuclideanSpace ℝ ι) :
    Optimization.steepestDescentStep φ (gradient E φ) Δs - φStar =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - Δs • TauCeti.hessianOperator E φ)
          (φ - φStar) -
        Δs • ∫ r in (0 : ℝ)..1,
          (TauCeti.hessianOperator E (φ + r • (φStar - φ)) - TauCeti.hessianOperator E φ)
            (φ - φStar) := by
  have hcontH := (hE.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  have hint1 : IntervalIntegrable
      (fun r : ℝ ↦ TauCeti.hessianOperator E (φ + r • (φStar - φ)) (φ - φStar)) volume 0 1 :=
    ((hcontH.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).intervalIntegrable 0 1
  have hdiff_int : (∫ r in (0 : ℝ)..1,
        (TauCeti.hessianOperator E (φ + r • (φStar - φ)) - TauCeti.hessianOperator E φ)
          (φ - φStar)) =
      (gradient E φ - gradient E φStar) - TauCeti.hessianOperator E φ (φ - φStar) := by
    simp only [FunLike.coe_sub, Pi.sub_apply]
    rw [intervalIntegral.integral_sub hint1 (continuous_const.intervalIntegrable 0 1),
      ← gradient_sub_eq_integral_hessianOperator hE φ φStar, intervalIntegral.integral_const,
      sub_zero, one_smul]
  rw [hdiff_int, hStar, sub_zero, Optimization.steepestDescentStep_def]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_sub]
  abel

/-- Saddle-point escape lemma: if `gradient E φ = 0` and `TauCeti.hessianOperator E φ v = lam • v`
with `v ≠ 0` and `lam < 0`, then small nonzero `φ + γ • v` strictly lower `E`. -/
theorem exists_energy_lt_along_neg_eigenvector {E : EuclideanSpace ℝ ι → ℝ}
    {φ v : EuclideanSpace ℝ ι} {lam : ℝ} (hE : ContDiffAt ℝ 2 E φ)
    (hcrit : gradient E φ = 0) (hv : v ≠ 0) (heig : TauCeti.hessianOperator E φ v = lam • v)
    (hlam : lam < 0) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ → E (φ + γ • v) < E φ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp (energy_second_order_taylor_isLittleO hE)
      (c := (-lam) / 4) (by linarith))
  refine ⟨δ / ‖v‖, div_pos hδ_pos hv_pos, fun γ hγ_pos hγ_lt ↦ ?_⟩
  have hrem := hδ (γ • v) (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact (lt_div_iff₀ hv_pos).mp hγ_lt)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖γ • v‖), hcrit, inner_zero_left,
    sub_zero] at hrem
  have hquad : ⟪γ • v, TauCeti.hessianOperator E φ (γ • v)⟫_ℝ = lam * (γ ^ 2 * ‖v‖ ^ 2) := by
    rw [map_smul, heig, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  have hnorm_sq : ‖γ • v‖ ^ 2 = γ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hquad, hnorm_sq] at hrem
  have hupper := (le_abs_self _).trans hrem
  have hgv_pos : 0 < γ ^ 2 * ‖v‖ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (abs_pos.mp hγ_pos)) (sq_pos_of_pos hv_pos)
  nlinarith

section MultiStepDescent

variable [DecidableEq ι]

/-- Global Descent Lemma for `C²` energies with uniformly bounded maximum Hessian eigenvalue
`∀ x, (Optimization.isSymm_hessianMat hE.contDiffAt).maxEigenvalue ≤ M`:
`E (φ + h) ≤ E φ + ⟪gradient E φ, h⟫_ℝ + (M / 2) * ‖h‖ ^ 2`. -/
theorem energy_add_le_of_maxEigenvalue_le {E : EuclideanSpace ℝ ι → ℝ} (hE : ContDiff ℝ 2 E)
    {M : ℝ}
    (hM : ∀ x, (Optimization.isSymm_hessianMat (f := E) (x := x) hE.contDiffAt).maxEigenvalue ≤ M)
    (φ h : EuclideanSpace ℝ ι) :
    E (φ + h) ≤ E φ + ⟪gradient E φ, h⟫_ℝ + (M / 2) * ‖h‖ ^ 2 := by
  set F : ℝ → ℝ := fun s ↦
    E (φ + s • h) - E φ - s * ⟪gradient E φ, h⟫_ℝ - (s ^ 2 / 2) * (M * ‖h‖ ^ 2)
  set F' : ℝ → ℝ := fun s ↦
    ⟪gradient E (φ + s • h), h⟫_ℝ - ⟪gradient E φ, h⟫_ℝ - s * (M * ‖h‖ ^ 2)
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' s) s := fun s _ ↦ by
    have hd1 := hasDerivAt_line_energy φ h s
      ((hE.contDiffAt (x := φ + s • h)).differentiableAt (by norm_num))
    have hd2 : HasDerivAt (fun r : ℝ ↦ r * ⟪gradient E φ, h⟫_ℝ) ⟪gradient E φ, h⟫_ℝ s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const ⟪gradient E φ, h⟫_ℝ
    exact (((hd1.sub (hasDerivAt_const s (E φ))).sub hd2).sub
      ((hasDerivAt_sq_div_two s).mul_const (M * ‖h‖ ^ 2))).congr_deriv (by simp [F'])
  have hF'_nonpos : ∀ s ∈ Ioo (0 : ℝ) 1, F' s ≤ 0 := fun s hs ↦ by
    set G : ℝ → ℝ := fun r ↦ ⟪gradient E (φ + r • h), h⟫_ℝ - r * (M * ‖h‖ ^ 2)
    set G' : ℝ → ℝ := fun r ↦ ⟪TauCeti.hessianOperator E (φ + r • h) h, h⟫_ℝ - M * ‖h‖ ^ 2
    have hG_deriv : ∀ r ∈ Icc 0 s, HasDerivAt G (G' r) r := fun r _ ↦ by
      have hd1 := hasDerivAt_line_gradient_inner φ h h r (hE.contDiffAt (x := φ + r • h))
      have hd2 : HasDerivAt (fun t : ℝ ↦ t * (M * ‖h‖ ^ 2)) (M * ‖h‖ ^ 2) r := by
        simpa only [one_mul] using (hasDerivAt_id' r).mul_const (M * ‖h‖ ^ 2)
      exact (hd1.sub hd2).congr_deriv rfl
    have hG'_nonpos : ∀ r ∈ Ioo 0 s, G' r ≤ 0 := fun r _ ↦ by
      have hquad : ⟪TauCeti.hessianOperator E (φ + r • h) h, h⟫_ℝ ≤ M * ‖h‖ ^ 2 := by
        rw [real_inner_comm, ← toEuclideanLin_hessianMat]
        exact (inner_toEuclideanLin_le_maxEigenvalue
          (Optimization.isSymm_hessianMat (f := E) (x := φ + r • h) hE.contDiffAt) h).trans
          (mul_le_mul_of_nonneg_right (hM (φ + r • h)) (sq_nonneg ‖h‖))
      linarith [G']
    have hGs := sub_le_of_hasDerivAt_le hs.1.le hG_deriv hG'_nonpos
    have hGs_eq : G s - G 0 = F' s := by simp [G, F']; ring
    linarith
  have hF1 := sub_le_of_hasDerivAt_le zero_le_one hF_deriv hF'_nonpos
  have hF1_eq : F 1 - F 0 = E (φ + h) - E φ - ⟪gradient E φ, h⟫_ℝ - (M / 2) * ‖h‖ ^ 2 := by
    simp [F]; ring
  linarith

/-- Global non-asymptotic energy stability of steepest descent for `0 ≤ Δs ≤ 2 / M`. -/
theorem energy_steepestDescentStep_le_of_maxEigenvalue_le {E : EuclideanSpace ℝ ι → ℝ}
    (hE : ContDiff ℝ 2 E) {M Δs : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x, (Optimization.isSymm_hessianMat (f := E) (x := x) hE.contDiffAt).maxEigenvalue ≤ M)
    (hΔs_nonneg : 0 ≤ Δs) (hΔs_le : Δs ≤ 2 / M) (φ : EuclideanSpace ℝ ι) :
    E (Optimization.steepestDescentStep φ (gradient E φ) Δs) ≤ E φ := by
  have hdesc := energy_add_le_of_maxEigenvalue_le hE hM φ (-(Δs • gradient E φ))
  have hstep : φ + -(Δs • gradient E φ) = Optimization.steepestDescentStep φ (gradient E φ) Δs := by
    simp [Optimization.steepestDescentStep_def, sub_eq_add_neg]
  have hinner : ⟪gradient E φ, -(Δs • gradient E φ)⟫_ℝ = -Δs * ‖gradient E φ‖ ^ 2 := by
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖-(Δs • gradient E φ)‖ ^ 2 = Δs ^ 2 * ‖gradient E φ‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hstep, hinner, hnorm] at hdesc
  have hMΔ : Δs * M ≤ 2 := (le_div_iff₀ hM_pos).mp hΔs_le
  have hfac : 0 ≤ Δs * (1 - Δs * M / 2) * ‖gradient E φ‖ ^ 2 :=
    mul_nonneg (mul_nonneg hΔs_nonneg (by linarith)) (sq_nonneg _)
  linarith

/-- Multi-step Stage-1 energy monotonicity of `iterateWhileGradGt` with steepest-descent steps
for `0 ≤ Δs ≤ 2 / M`. -/
theorem energy_iterateWhileGradGt_steepestDescentStep_le {E : EuclideanSpace ℝ ι → ℝ}
    (hE : ContDiff ℝ 2 E) {M Δs : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x, (Optimization.isSymm_hessianMat (f := E) (x := x) hE.contDiffAt).maxEigenvalue ≤ M)
    (hΔs_nonneg : 0 ≤ Δs) (hΔs_le : Δs ≤ 2 / M) (tol : ℝ) (k : ℕ)
    (φ₀ : EuclideanSpace ℝ ι) :
    E (iterateWhileGradGt E (fun x ↦ Optimization.steepestDescentStep x (gradient E x) Δs)
      tol k φ₀) ≤ E φ₀ := by
  induction k generalizing φ₀ with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterateWhileGradGt_succ]; split_ifs
    · exact (ih _).trans
        (energy_steepestDescentStep_le_of_maxEigenvalue_le hE hM_pos hM hΔs_nonneg hΔs_le φ₀)
    · exact le_rfl

/-- Multi-step Stage-1 saddle-point escape: perturbing `φ` along a negative Hessian eigenvector `v`
and running `maxIter₁` energy-stable steepest-descent steps yields `φ₁ ≠ φ` with `E φ₁ < E φ`. -/
theorem exists_stageOne_saddleEscape_energy_lt {E : EuclideanSpace ℝ ι → ℝ}
    (hE : ContDiff ℝ 2 E) {M Δs : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x, (Optimization.isSymm_hessianMat (f := E) (x := x) hE.contDiffAt).maxEigenvalue ≤ M)
    (hΔs_nonneg : 0 ≤ Δs) (hΔs_le : Δs ≤ 2 / M) (tol : ℝ) (maxIter₁ : ℕ)
    {φ v : EuclideanSpace ℝ ι} {lam : ℝ} (hcrit : gradient E φ = 0) (hv : v ≠ 0)
    (heig : TauCeti.hessianOperator E φ v = lam • v) (hlam : lam < 0) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ →
      let φ₁ := iterateWhileGradGt E
        (fun x ↦ Optimization.steepestDescentStep x (gradient E x) Δs) tol maxIter₁ (φ + γ • v)
      E φ₁ ≤ E (φ + γ • v) ∧ E φ₁ < E φ ∧ φ₁ ≠ φ := by
  obtain ⟨γ₀, hγ₀_pos, hpert⟩ :=
    exists_energy_lt_along_neg_eigenvector hE.contDiffAt hcrit hv heig hlam
  refine ⟨γ₀, hγ₀_pos, fun γ hγ0 hγlt ↦ ?_⟩; intro φ₁
  have hle := energy_iterateWhileGradGt_steepestDescentStep_le hE hM_pos hM hΔs_nonneg hΔs_le tol
    maxIter₁ (φ + γ • v)
  have hlt := hle.trans_lt (hpert γ hγ0 hγlt)
  exact ⟨hle, hlt, fun heq ↦ hlt.ne (congrArg E heq)⟩

end MultiStepDescent
end TaylorAndEscape

/-! ### 4. Lipschitz-Hessian Contraction and Optimal Step-Size Minimization -/

section ContractionAndOptimality

variable {ι : Type*} [Fintype ι]

/-- Unnormalized Lipschitz-Hessian contraction estimate for steepest descent. -/
theorem norm_steepestDescentStep_sub_le [DecidableEq ι] [Nonempty ι]
    {E : EuclideanSpace ℝ ι → ℝ} (hE : ContDiff ℝ 2 E)
    {φStar : EuclideanSpace ℝ ι} (hStar : gradient E φStar = 0) {L : ℝ}
    (hLip : ∀ x y, ‖TauCeti.hessianOperator E x - TauCeti.hessianOperator E y‖ ≤ L * ‖x - y‖)
    {Δs : ℝ} (hΔs : 0 ≤ Δs) (φ : EuclideanSpace ℝ ι) :
    ‖Optimization.steepestDescentStep φ (gradient E φ) Δs - φStar‖ ≤
      lambdaBound (Optimization.isSymm_hessianMat (f := E) (x := φ) hE.contDiffAt) Δs *
          ‖φ - φStar‖ +
        (Δs * L / 2) * ‖φ - φStar‖ ^ 2 := by
  rw [steepestDescentStep_sub_eq_integral hE hStar Δs φ]
  set hH := Optimization.isSymm_hessianMat (f := E) (x := φ) hE.contDiffAt
  set T := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - Δs • TauCeti.hessianOperator E φ
  set I := ∫ r in (0 : ℝ)..1,
    (TauCeti.hessianOperator E (φ + r • (φStar - φ)) - TauCeti.hessianOperator E φ) (φ - φStar)
  have hT_norm : ‖T‖ = lambdaBound hH Δs := by
    simpa only [T, toContinuousLinearMap_toEuclideanLin_hessianMat] using
      opNorm_id_sub_smul_eq_lambdaBound hH Δs
  have hT_vec : ‖T (φ - φStar)‖ ≤ lambdaBound hH Δs * ‖φ - φStar‖ := by
    rw [← hT_norm]; exact T.le_opNorm (φ - φStar)
  have hI_bound : ‖I‖ ≤ (L / 2) * ‖φ - φStar‖ ^ 2 := by
    let g : ℝ → ℝ := fun r ↦ r * (L * ‖φ - φStar‖ ^ 2)
    have hg_int : IntervalIntegrable g volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    have hg_val : ∫ r in (0 : ℝ)..1, g r = (L / 2) * ‖φ - φStar‖ ^ 2 := by
      let G : ℝ → ℝ := fun r ↦ (r ^ 2 / 2) * (L * ‖φ - φStar‖ ^ 2)
      have hG : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g r) r := fun r _ ↦
        (hasDerivAt_sq_div_two r).mul_const (L * ‖φ - φStar‖ ^ 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hg_int]; simp [G]; ring
    rw [← hg_val]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun r hr ↦ ?_) hg_int
    calc ‖(TauCeti.hessianOperator E (φ + r • (φStar - φ)) - TauCeti.hessianOperator E φ)
            (φ - φStar)‖
        ≤ ‖TauCeti.hessianOperator E (φ + r • (φStar - φ)) - TauCeti.hessianOperator E φ‖ *
            ‖φ - φStar‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖(φ + r • (φStar - φ)) - φ‖) * ‖φ - φStar‖ :=
          mul_le_mul_of_nonneg_right (hLip _ _) (norm_nonneg _)
      _ = r * (L * ‖φ - φStar‖ ^ 2) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1.le,
            norm_sub_rev]; ring
  calc ‖T (φ - φStar) - Δs • I‖
      ≤ ‖T (φ - φStar)‖ + Δs * ‖I‖ := by
        simpa [norm_smul, abs_of_nonneg hΔs] using norm_sub_le (T (φ - φStar)) (Δs • I)
    _ ≤ lambdaBound hH Δs * ‖φ - φStar‖ + Δs * ((L / 2) * ‖φ - φStar‖ ^ 2) :=
        add_le_add hT_vec (mul_le_mul_of_nonneg_left hI_bound hΔs)
    _ = lambdaBound hH Δs * ‖φ - φStar‖ + (Δs * L / 2) * ‖φ - φStar‖ ^ 2 := by ring

/-- First-order convergence-rate bound under a Lipschitz-continuous Hessian. -/
theorem norm_steepestDescentStep_sub_div_le [DecidableEq ι] [Nonempty ι]
    {E : EuclideanSpace ℝ ι → ℝ} (hE : ContDiff ℝ 2 E)
    {φStar : EuclideanSpace ℝ ι} (hStar : gradient E φStar = 0) {L : ℝ}
    (hLip : ∀ x y, ‖TauCeti.hessianOperator E x - TauCeti.hessianOperator E y‖ ≤ L * ‖x - y‖)
    {Δs : ℝ} (hΔs : 0 ≤ Δs) {φ : EuclideanSpace ℝ ι} (hφ : φ ≠ φStar) :
    ‖Optimization.steepestDescentStep φ (gradient E φ) Δs - φStar‖ / ‖φ - φStar‖ ≤
      lambdaBound (Optimization.isSymm_hessianMat (f := E) (x := φ) hE.contDiffAt) Δs +
        (Δs * L / 2) * ‖φ - φStar‖ := by
  rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hφ))]
  set hH := Optimization.isSymm_hessianMat (f := E) (x := φ) hE.contDiffAt
  linarith [norm_steepestDescentStep_sub_le hE hStar hLip hΔs φ,
    show (lambdaBound hH Δs + (Δs * L / 2) * ‖φ - φStar‖) * ‖φ - φStar‖ =
      lambdaBound hH Δs * ‖φ - φStar‖ + (Δs * L / 2) * ‖φ - φStar‖ ^ 2 by ring]

/-- Indefinite obstruction to linear gradient-descent contraction: if `hH.minEigenvalue < 0`, then
`1 < lambdaBound hH Δs` for every positive `0 < Δs`. -/
theorem one_lt_lambdaBound_of_minEigenvalue_neg {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmin : hH.minEigenvalue < 0) {Δs : ℝ} (hΔs : 0 < Δs) : 1 < lambdaBound hH Δs := by
  have hgt : 1 < 1 - Δs * hH.minEigenvalue := by linarith [mul_neg_of_pos_of_neg hΔs hmin]
  rw [lambdaBound_def]; exact hgt.trans_le ((le_abs_self _).trans (le_max_left _ _))

/-- Global optimality of `optStepSize hH`: for `0 ≤ hH.minEigenvalue` and `0 < hH.maxEigenvalue`,
`optContractionRate hH ≤ lambdaBound hH Δs`. -/
theorem optContractionRate_le_lambdaBound {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmin : 0 ≤ hH.minEigenvalue) (hmax : 0 < hH.maxEigenvalue) (Δs : ℝ) :
    optContractionRate hH ≤ lambdaBound hH Δs := by
  have hsum : 0 < hH.maxEigenvalue + hH.minEigenvalue := by linarith
  have h1 : 1 - Δs * hH.minEigenvalue ≤ lambdaBound hH Δs := by
    rw [lambdaBound_def]; exact (le_abs_self _).trans (le_max_left _ _)
  have h2 : Δs * hH.maxEigenvalue - 1 ≤ lambdaBound hH Δs := by
    rw [lambdaBound_def]
    exact (neg_sub (1 : ℝ) (Δs * hH.maxEigenvalue) ▸ neg_le_abs _).trans (le_max_right _ _)
  rw [optContractionRate_def, div_le_iff₀ hsum]
  nlinarith [mul_le_mul_of_nonneg_left h1 hmax.le, mul_le_mul_of_nonneg_left h2 hmin]

section NonemptyOptimality

variable [Nonempty ι]

/-- Evaluating `lambdaBound hH` at `optStepSize hH` yields `optContractionRate hH`. -/
theorem lambdaBound_optStepSize {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmin : 0 ≤ hH.minEigenvalue) (hmax : 0 < hH.maxEigenvalue) :
    lambdaBound hH (optStepSize hH) = optContractionRate hH := by
  have hsum : 0 < hH.maxEigenvalue + hH.minEigenvalue := by linarith
  have hrate_nonneg : 0 ≤ optContractionRate hH := by
    rw [optContractionRate_def]
    exact div_nonneg (sub_nonneg.mpr hH.minEigenvalue_le_maxEigenvalue) hsum.le
  have h1 : 1 - optStepSize hH * hH.minEigenvalue = optContractionRate hH := by
    rw [optStepSize_def, optContractionRate_def]; field_simp; ring
  have h2 : 1 - optStepSize hH * hH.maxEigenvalue = -optContractionRate hH := by
    rw [optStepSize_def, optContractionRate_def]; field_simp; ring
  rw [lambdaBound_def, h1, h2, abs_neg, abs_of_nonneg hrate_nonneg, max_self]

/-- When `0 < hH.minEigenvalue` (`H.PosDef`), `optContractionRate hH < 1`. -/
theorem optContractionRate_lt_one_of_posDef {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmin : 0 < hH.minEigenvalue) : optContractionRate hH < 1 := by
  have hmax : 0 < hH.maxEigenvalue := hmin.trans_le hH.minEigenvalue_le_maxEigenvalue
  rw [optContractionRate_def, div_lt_one (by linarith)]; linarith

/-- Strict unique global minimizer: when `0 < hH.minEigenvalue`,
`lambdaBound hH Δs = optContractionRate hH ↔ Δs = optStepSize hH`. -/
theorem lambdaBound_eq_optContractionRate_iff {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmin : 0 < hH.minEigenvalue) (Δs : ℝ) :
    lambdaBound hH Δs = optContractionRate hH ↔ Δs = optStepSize hH := by
  have hmax : 0 < hH.maxEigenvalue := hmin.trans_le hH.minEigenvalue_le_maxEigenvalue
  have hsum : 0 < hH.maxEigenvalue + hH.minEigenvalue := by linarith
  refine ⟨fun heq ↦ ?_, fun hΔ ↦ hΔ ▸ lambdaBound_optStepSize hH hmin.le hmax⟩
  have h1 : 1 - Δs * hH.minEigenvalue ≤ optContractionRate hH := by
    rw [← heq, lambdaBound_def]; exact (le_abs_self _).trans (le_max_left _ _)
  have h2 : Δs * hH.maxEigenvalue - 1 ≤ optContractionRate hH := by
    rw [← heq, lambdaBound_def]
    exact (neg_sub (1 : ℝ) (Δs * hH.maxEigenvalue) ▸ neg_le_abs _).trans (le_max_right _ _)
  rw [optContractionRate_def, le_div_iff₀ hsum] at h1 h2
  apply le_antisymm
  · rw [optStepSize_def, le_div_iff₀ hsum]; nlinarith [mul_le_mul_of_nonneg_left h2 hmax.le]
  · rw [optStepSize_def, div_le_iff₀ hsum]; nlinarith [mul_le_mul_of_nonneg_left h1 hmin.le]

/-- When `0 < hH.minEigenvalue`, `optStepSize hH < stableStepSize hH`. -/
theorem optStepSize_lt_stableStepSize {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmin : 0 < hH.minEigenvalue) : optStepSize hH < stableStepSize hH := by
  have hmax : 0 < hH.maxEigenvalue := hmin.trans_le hH.minEigenvalue_le_maxEigenvalue
  rw [optStepSize_def, stableStepSize_def]; exact div_lt_div_of_pos_left two_pos hmax (by linarith)

end NonemptyOptimality
end ContractionAndOptimality

/-! ### 5. Concrete Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section FinTwoWitnesses

/-- Anisotropic positive-definite quadratic energy `E(x, y) = (1 / 2) x² + 2 y²` on `ℝ²`. -/
noncomputable def anisoQuadEnergy (φ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (φ 0) ^ 2 + 2 * (φ 1) ^ 2

/-- Definitional expansion of `anisoQuadEnergy`. -/
theorem anisoQuadEnergy_def :
    anisoQuadEnergy = fun φ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * (φ 0) ^ 2 + 2 * (φ 1) ^ 2 := by
  unfold anisoQuadEnergy; rfl

/-- Pointwise evaluation of `anisoQuadEnergy`. -/
@[simp, grind =]
theorem anisoQuadEnergy_apply (φ : EuclideanSpace ℝ (Fin 2)) :
    anisoQuadEnergy φ = (1 / 2) * (φ 0) ^ 2 + 2 * (φ 1) ^ 2 := by unfold anisoQuadEnergy; rfl

/-- Smoothness (`C²`) of `anisoQuadEnergy`. -/
theorem contDiff_anisoQuadEnergy : ContDiff ℝ 2 anisoQuadEnergy := by
  rw [anisoQuadEnergy_def]
  exact (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)).add
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))

private lemma gradient_anisoQuadEnergy_eq (φ : EuclideanSpace ℝ (Fin 2)) :
    gradient anisoQuadEnergy φ = WithLp.toLp 2 ![φ 0, 4 * φ 1] := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  refine (((p₀.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).add
    ((p₁.hasFDerivAt.pow 2).const_mul (2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, p₀, p₁, EuclideanSpace.coe_proj]
  ring

private lemma hessianMat_anisoQuadEnergy_eq (φ : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat anisoQuadEnergy φ = Matrix.diagonal ![1, 4] := by
  let L := (Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 4])).toContinuousLinearMap
  have hgrad : gradient anisoQuadEnergy = ⇑L := by
    ext x i; fin_cases i <;>
      simp [gradient_anisoQuadEnergy_eq, L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  ext i j; rw [hessianMat_eq_inner_single, ← TauCeti.fderiv_gradient, hgrad, L.fderiv]
  fin_cases i <;> fin_cases j <;> simp [L, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]

private lemma minEigenvalue_diag2 {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) {a b : ℝ}
    (hab : a ≤ b) (hmat : H = Matrix.diagonal ![a, b]) : hH.minEigenvalue = a := by
  rw [minEigenvalue_congr hmat hH (Matrix.isSymm_diagonal ![a, b]), minEigenvalue_diagonal]
  apply le_antisymm
  · exact Finset.inf'_le ![a, b] (Finset.mem_univ (0 : Fin 2))
  · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> [exact le_rfl; exact hab]

private lemma maxEigenvalue_diag2 {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) {a b : ℝ}
    (hab : a ≤ b) (hmat : H = Matrix.diagonal ![a, b]) : hH.maxEigenvalue = b := by
  rw [maxEigenvalue_congr hmat hH (Matrix.isSymm_diagonal ![a, b]), maxEigenvalue_diagonal]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> [exact hab; exact le_rfl]
  · exact Finset.le_sup' ![a, b] (Finset.mem_univ (1 : Fin 2))

/-- Complete `Fin 2` anisotropic positive-definite witness on `anisoQuadEnergy`. -/
theorem anisoQuadEnergy_witness :
    let φ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ContDiff ℝ 2 anisoQuadEnergy ∧
      gradient anisoQuadEnergy 0 = 0 ∧
      (∀ φ,
        let hH := Optimization.isSymm_hessianMat (f := anisoQuadEnergy) (x := φ)
          contDiff_anisoQuadEnergy.contDiffAt
        (Optimization.hessianMat anisoQuadEnergy φ).PosDef ∧
          hH.minEigenvalue = 1 ∧ hH.maxEigenvalue = 4 ∧
          optStepSize hH = 2 / 5 ∧ stableStepSize hH = 1 / 2 ∧
          adaptiveStepSize hH (1 / 10) = 2 / 5 ∧
          0 < optStepSize hH ∧ optStepSize hH < stableStepSize hH ∧
          optContractionRate hH = 3 / 5 ∧ optContractionRate hH < 1) ∧
      anisoQuadEnergy
          (Optimization.steepestDescentStep φ₀ (gradient anisoQuadEnergy φ₀) (2 / 5)) <
        anisoQuadEnergy φ₀ ∧
      Optimization.pureNewtonStep anisoQuadEnergy φ₀ = 0 ∧
      anisoQuadEnergy e₁ <
        anisoQuadEnergy (Optimization.steepestDescentStep e₁ (gradient anisoQuadEnergy e₁) 1) := by
  intro φ₀ e₁; refine ⟨contDiff_anisoQuadEnergy, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [gradient_anisoQuadEnergy_eq]
  · intro φ hH
    have hmat := hessianMat_anisoQuadEnergy_eq φ
    have hpd : (Optimization.hessianMat anisoQuadEnergy φ).PosDef := by
      rw [hmat, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
    have hmin := minEigenvalue_diag2 hH (by norm_num) hmat
    have hmax := maxEigenvalue_diag2 hH (by norm_num) hmat
    have hopt : optStepSize hH = 2 / 5 := by rw [optStepSize_def, hmax, hmin]; norm_num
    have hstab : stableStepSize hH = 1 / 2 := by rw [stableStepSize_def, hmax]; norm_num
    have hadapt : adaptiveStepSize hH (1 / 10) = 2 / 5 := by
      rw [adaptiveStepSize_eq_optStepSize hH (by linarith) (by linarith), hopt]
    have hrate : optContractionRate hH = 3 / 5 := by
      rw [optContractionRate_def, hmax, hmin]; norm_num
    exact ⟨hpd, hmin, hmax, hopt, hstab, hadapt, by linarith, by linarith, hrate, by linarith⟩
  · simp only [anisoQuadEnergy_apply, Optimization.steepestDescentStep_def,
      gradient_anisoQuadEnergy_eq, φ₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [Optimization.pureNewtonStep_def, hessianMat_anisoQuadEnergy_eq, gradient_anisoQuadEnergy_eq]
    have hmul : Matrix.diagonal ![(1 : ℝ), 4] * Matrix.diagonal ![(1 : ℝ), 4⁻¹] = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [Matrix.inv_eq_right_inv hmul]; ext i; fin_cases i <;> simp [φ₀, Matrix.mulVec_diagonal]
  · simp only [anisoQuadEnergy_apply, Optimization.steepestDescentStep_def,
      gradient_anisoQuadEnergy_eq, e₁, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Non-convex double-well saddle energy `E(x, y) = -(1 / 2) x² + (1 / 4) x⁴ + y²` on `ℝ²`. -/
noncomputable def saddleEnergy (φ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2) * (φ 0) ^ 2 + (1 / 4) * (φ 0) ^ 4 + (φ 1) ^ 2

/-- Definitional expansion of `saddleEnergy`. -/
theorem saddleEnergy_def :
    saddleEnergy = fun φ : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / 2) * (φ 0) ^ 2 + (1 / 4) * (φ 0) ^ 4 + (φ 1) ^ 2 := by unfold saddleEnergy; rfl

/-- Pointwise evaluation of `saddleEnergy`. -/
@[simp, grind =]
theorem saddleEnergy_apply (φ : EuclideanSpace ℝ (Fin 2)) :
    saddleEnergy φ = -(1 / 2) * (φ 0) ^ 2 + (1 / 4) * (φ 0) ^ 4 + (φ 1) ^ 2 := by
  unfold saddleEnergy; rfl

/-- Smoothness (`C²`) of `saddleEnergy`. -/
theorem contDiff_saddleEnergy : ContDiff ℝ 2 saddleEnergy := by
  rw [saddleEnergy_def]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := 2)
  exact ((contDiff_const.mul (h0.pow 2)).add (contDiff_const.mul (h0.pow 4))).add (h1.pow 2)

private lemma gradient_saddleEnergy_eq (φ : EuclideanSpace ℝ (Fin 2)) :
    gradient saddleEnergy φ = WithLp.toLp 2 ![-φ 0 + (φ 0) ^ 3, 2 * φ 1] := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  refine ((((p₀.hasFDerivAt.pow 2).const_mul (-(1 / 2 : ℝ))).add
    ((p₀.hasFDerivAt.pow 4).const_mul (1 / 4 : ℝ))).add (p₁.hasFDerivAt.pow 2)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, p₀, p₁, EuclideanSpace.coe_proj]
  ring

private lemma hessianOperator_saddleEnergy_eq (φ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator saddleEnergy φ =
      (Matrix.toEuclideanLin (Matrix.diagonal ![-1 + 3 * (φ 0) ^ 2, 2])).toContinuousLinearMap := by
  rw [← TauCeti.fderiv_gradient]
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hgrad : gradient saddleEnergy = fun x ↦ (-p₀ x + (p₀ x) ^ 3) • e₀ + (2 * p₁ x) • e₁ := by
    ext x i; fin_cases i <;> simp [gradient_saddleEnergy_eq, p₀, p₁, e₀, e₁]
  rw [hgrad]
  have hd0 := ((p₀.hasFDerivAt (x := φ)).neg.add ((p₀.hasFDerivAt (x := φ)).pow 3)).smul_const e₀
  have hd1 := ((p₁.hasFDerivAt (x := φ)).const_mul (2 : ℝ)).smul_const e₁
  refine HasFDerivAt.fderiv ((hd0.add hd1).congr_fderiv ?_)
  ext v i; fin_cases i
  · simp [p₀, p₁, e₀, e₁, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; ring
  · simp [p₀, p₁, e₀, e₁, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private lemma hessianMat_saddleEnergy_eq (φ : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat saddleEnergy φ = Matrix.diagonal ![-1 + 3 * (φ 0) ^ 2, 2] := by
  ext i j; rw [hessianMat_eq_inner_single, hessianOperator_saddleEnergy_eq]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]

/-- Complete `Fin 2` saddle-point escape and guarded adaptive step-size witness on
`saddleEnergy`. -/
theorem saddleEnergy_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let φp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
    let hH0 := Optimization.isSymm_hessianMat (f := saddleEnergy) (x := 0)
      contDiff_saddleEnergy.contDiffAt
    ContDiff ℝ 2 saddleEnergy ∧
      gradient saddleEnergy 0 = 0 ∧
      Optimization.hessianMat saddleEnergy 0 = Matrix.diagonal ![-1, 2] ∧
      hH0.minEigenvalue = -1 ∧ hH0.maxEigenvalue = 2 ∧
      adaptiveStepSize hH0 (1 / 10) = 1 ∧
      TauCeti.hessianOperator saddleEnergy 0 e₀ = (-1 : ℝ) • e₀ ∧
      (∀ γ : ℝ, 0 < |γ| → |γ| < 1 → saddleEnergy (0 + γ • e₀) < saddleEnergy 0) ∧
      saddleEnergy (adaptiveGradStep saddleEnergy (1 / 10) e₁) ≤ saddleEnergy e₁ ∧
      saddleEnergy (adaptiveGradStep saddleEnergy (1 / 10) φp) < saddleEnergy φp ∧
      gradient saddleEnergy e₀ = 0 ∧
      saddleEnergy e₀ < saddleEnergy 0 := by
  intro e₀ e₁ φp hH0
  have hmat0 : Optimization.hessianMat saddleEnergy 0 = Matrix.diagonal ![-1, 2] := by
    simpa using hessianMat_saddleEnergy_eq 0
  have hmin0 := minEigenvalue_diag2 hH0 (by norm_num) hmat0
  have hmax0 := maxEigenvalue_diag2 hH0 (by norm_num) hmat0
  have hadapt0 : adaptiveStepSize hH0 (1 / 10) = 1 := by
    rw [adaptiveStepSize_eq_stableStepSize_of_neg hH0 (by linarith) (by linarith),
      stableStepSize_def, hmax0]; norm_num
  refine ⟨contDiff_saddleEnergy, ?_, hmat0, hmin0, hmax0, hadapt0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [gradient_saddleEnergy_eq]
  · rw [hessianOperator_saddleEnergy_eq]; ext i; fin_cases i <;> simp [e₀, Matrix.toLpLin_apply]
  · intro γ hγ0 hγ1
    simp only [saddleEnergy_apply, zero_add, PiLp.smul_apply, e₀, PiLp.single_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero, PiLp.zero_apply]
    have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hγ0)
    have hγ2_lt : γ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg γ]
    have hγ4 : γ ^ 4 = γ ^ 2 * γ ^ 2 := by ring
    nlinarith
  · let hHe₁ := Optimization.isSymm_hessianMat (f := saddleEnergy) (x := e₁)
      contDiff_saddleEnergy.contDiffAt
    have hmate₁ : Optimization.hessianMat saddleEnergy e₁ = Matrix.diagonal ![-1, 2] := by
      simpa [e₁] using hessianMat_saddleEnergy_eq e₁
    rw [adaptiveGradStep_eq_of_isSymm hHe₁,
      adaptiveStepSize_congr (hmate₁.trans hmat0.symm) hHe₁ hH0 (1 / 10), hadapt0]
    simp only [saddleEnergy_apply, Optimization.steepestDescentStep_def, gradient_saddleEnergy_eq,
      e₁, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · let hHφp := Optimization.isSymm_hessianMat (f := saddleEnergy) (x := φp)
      contDiff_saddleEnergy.contDiffAt
    have hmatφp : Optimization.hessianMat saddleEnergy φp = Matrix.diagonal ![-1 / 4, 2] := by
      rw [hessianMat_saddleEnergy_eq]; congr 1; ext i; fin_cases i
      · simp [φp]; norm_num
      · simp
    have hminφp := minEigenvalue_diag2 hHφp (by norm_num) hmatφp
    have hmaxφp := maxEigenvalue_diag2 hHφp (by norm_num) hmatφp
    have hadaptφp : adaptiveStepSize hHφp (1 / 10) = 1 := by
      rw [adaptiveStepSize_eq_stableStepSize_of_neg hHφp (by linarith) (by linarith),
        stableStepSize_def, hmaxφp]; norm_num
    rw [adaptiveGradStep_eq_of_isSymm hHφp, hadaptφp]
    simp only [saddleEnergy_apply, Optimization.steepestDescentStep_def, gradient_saddleEnergy_eq,
      φp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · ext i; fin_cases i <;> simp [e₀, gradient_saddleEnergy_eq]
  · simp [saddleEnergy_apply, e₀]; norm_num

end FinTwoWitnesses
end Papers.arxiv_2402_10923
