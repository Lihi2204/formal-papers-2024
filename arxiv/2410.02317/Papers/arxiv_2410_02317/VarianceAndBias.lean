module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeru Matsuda, Yuji Nakatsukasa,
   "Polynomial approximation of noisy functions", arXiv:2410.02317,
   https://arxiv.org/abs/2410.02317v2, DOI: https://doi.org/10.1007/s00211-025-01485-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02317.WeightedLeastSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Pointwise Variance, Smoother Bounds, and Bias Analysis (`NoisyChebtrunc`)

This module formalizes Section 3 of Matsuda and Nakatsukasa, *"Polynomial approximation of noisy
functions"* (`arXiv:2410.02317v2`), establishing the unweighted least-squares smoother
representation, normal-equation optimality, exact covariance quadratic form (`eq:varexact`), and
Christoffel/operator-norm variance bound (`eq:vars`), and then specializing to Chebyshev–Lobatto
nodes to establish operator-norm bounds on $D T$ and $D^2 T$, the $L^2$ (`norm_s`) and sharp
Christoffel bounds on $\mathbf{s}(x)$, the $L^2$-to-$L^\infty$ ratio bound, the pointwise variance
bound (`eq:varsD`), the mean-squared-error bias–variance decomposition, the bias identity
(`eq:bias`), and the uniform bias bound.

## Main declarations

* `unweightedLSSmootherVec`, `christoffelNormSq`, `unweightedLS_estimator_eq_dotProduct`,
  `unweightedLS_minimizer_eq_normalEq`, `variance_dotProduct_eq_quadForm`,
  `quadForm_le_norm_sq_mul_opNorm`, `norm_unweightedLSSmootherVec_le`, `variance_unweightedLS_le`:
  Section 3.1 unweighted least-squares smoother, optimality, and variance bounds (`eq:px`,
  `eq:varexact`, `eq:vars`).
* `opNorm_chebyshevWeightMatrix_mul_vandermonde_le`, `opNorm_diagonal_weight_mul_vandermonde_le`,
  `opNorm_chebyshevGram_inv_le`, `norm_chebyshevSmootherVec_le`, `sum_sq_chebyshevSmootherVec_le`,
  `sum_sq_chebyshevSmootherVec_le_sharp`, `sup_abs_chebyshevSmootherVec_pos`,
  `sum_sq_chebyshevSmootherVec_le_mul_sup`: Section 3.2 smoother matrix/vector norm bounds
  (`norm_s`).
* `variance_noisyChebtruncPoly_eval_eq`, `variance_noisyChebtruncPoly_eval_le`,
  `variance_noisyChebtruncPoly_eval_le_of_isotropic`,
  `mse_noisyChebtruncPoly_eval_eq_variance_add_bias_sq`, `bias_noisyChebtruncPoly_eval_eq`,
  `abs_bias_noisyChebtruncPoly_eval_le`: Section 3.2 variance (`eq:varsD`), MSE split, and bias
  (`eq:bias`) bounds.

## Source correspondence

* `noisy_chebfun_arxiv_v2.tex` Section 3.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory
open scoped Matrix Polynomial Real

namespace Papers.arxiv_2410_02317

/-! ### Unweighted Least Squares Smoother, Christoffel Function, and Variance -/

/-- The linear smoother vector
$\mathbf{s}(x) = \mathbf{V}(\mathbf{V}^{\mathsf{T}} \mathbf{V})^{-1} \boldsymbol{\phi}(x)
\in \mathbb{R}^m$ for unweighted least-squares regression. -/
noncomputable def unweightedLSSmootherVec {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ)
    (phi : Fin k → ℝ) : Fin m → ℝ :=
  (V * (Vᵀ * V)⁻¹) *ᵥ phi

/-- Definitional formula for `unweightedLSSmootherVec`. -/
theorem unweightedLSSmootherVec_def {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) (phi : Fin k → ℝ) :
    unweightedLSSmootherVec V phi = (V * (Vᵀ * V)⁻¹) *ᵥ phi := by
  rfl

/-- Coordinate evaluation of `unweightedLSSmootherVec`. -/
@[simp, grind =]
theorem unweightedLSSmootherVec_apply {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) (phi : Fin k → ℝ)
    (i : Fin m) :
    unweightedLSSmootherVec V phi i = ((V * (Vᵀ * V)⁻¹) *ᵥ phi) i := by
  rfl

/-- Squared Euclidean norm $\|\boldsymbol{\phi}(x)\|_2^2 = \sum_{j=0}^n \phi_j(x)^2$ (reciprocal
Christoffel function). -/
noncomputable def christoffelNormSq {k : ℕ} (phi : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, (phi j) ^ 2

/-- Definitional formula for `christoffelNormSq`. -/
theorem christoffelNormSq_def {k : ℕ} (phi : Fin k → ℝ) :
    christoffelNormSq phi = ∑ j : Fin k, (phi j) ^ 2 := by
  rfl

/-- Equivalence between `christoffelNormSq phi` and the squared $L^2$ norm
$\|\boldsymbol{\phi}\|_2^2$. -/
@[simp, grind =]
theorem christoffelNormSq_eq_norm_sq {k : ℕ} (phi : Fin k → ℝ) :
    christoffelNormSq phi = ‖WithLp.toLp 2 phi‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, christoffelNormSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Linear estimator representation
$\boldsymbol{\phi}(x)^{\mathsf{T}} \hat{\mathbf{c}} = \mathbf{s}(x)^{\mathsf{T}} \mathbf{y}$ for
unweighted least squares. -/
theorem unweightedLS_estimator_eq_dotProduct {Ω : Type*} {m k : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (phi : Fin k → ℝ) (Y : Ω → Fin m → ℝ) (ω : Ω) :
    phi ⬝ᵥ ((Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ Y ω)) =
      dotProduct (unweightedLSSmootherVec V phi) (Y ω) := by
  rw [unweightedLSSmootherVec_def]
  conv_rhs => rw [← Matrix.mulVec_mulVec]
  calc phi ⬝ᵥ ((Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ Y ω))
      = (phi ᵥ* (Vᵀ * V)⁻¹) ⬝ᵥ (Vᵀ *ᵥ Y ω) := by
        rw [Matrix.dotProduct_mulVec]
    _ = ((phi ᵥ* (Vᵀ * V)⁻¹) ᵥ* Vᵀ) ⬝ᵥ Y ω := by
        rw [Matrix.dotProduct_mulVec]
    _ = (V *ᵥ ((Vᵀ * V)⁻¹ *ᵥ phi)) ⬝ᵥ Y ω := by
        congr 1
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsymm : ((Vᵀ * V)⁻¹) j l = ((Vᵀ * V)⁻¹) l j := by
          have hT : ((Vᵀ * V)⁻¹)ᵀ = (Vᵀ * V)⁻¹ := by
            rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
          exact congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M l j) hT
        rw [hsymm]
        ring

/-- Normal-equation and unique least-squares optimality theorem for
$\hat{\mathbf{c}} = (\mathbf{V}^{\mathsf{T}}\mathbf{V})^{-1}\mathbf{V}^{\mathsf{T}}\mathbf{y}$
under full column rank (`Function.Injective V.mulVecLin`), guarding Mathlib's totalized matrix
inverse $(\mathbf{V}^{\mathsf{T}}\mathbf{V})^{-1}$. -/
theorem unweightedLS_minimizer_eq_normalEq {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ)
    (hV : Function.Injective V.mulVecLin) (y : Fin m → ℝ) :
    let cHat : Fin k → ℝ := (Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ y)
    (Vᵀ * V).PosDef ∧ IsUnit (Vᵀ * V).det ∧ (Vᵀ * V) *ᵥ cHat = Vᵀ *ᵥ y ∧
      (∀ c : Fin k → ℝ,
        ‖WithLp.toLp 2 (V *ᵥ c - y)‖ ^ 2 =
          ‖WithLp.toLp 2 (V *ᵥ cHat - y)‖ ^ 2 +
            ‖WithLp.toLp 2 (V *ᵥ (c - cHat))‖ ^ 2) ∧
      (∀ c : Fin k → ℝ,
        ‖WithLp.toLp 2 (V *ᵥ cHat - y)‖ ^ 2 ≤ ‖WithLp.toLp 2 (V *ᵥ c - y)‖ ^ 2) ∧
      (∀ c : Fin k → ℝ,
        ‖WithLp.toLp 2 (V *ᵥ c - y)‖ ^ 2 = ‖WithLp.toLp 2 (V *ᵥ cHat - y)‖ ^ 2 → c = cHat) := by
  intro cHat
  have hsymm : (Vᵀ * V).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  have hquad : ∀ x : Fin k → ℝ,
      x ⬝ᵥ ((Vᵀ * V) *ᵥ x) = ∑ i : Fin m, (V *ᵥ x) i ^ 2 := by
    intro x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Vᵀ (V *ᵥ x), Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  have hpd : (Vᵀ * V).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun x hx ↦ ?_⟩
    simp only [star_trivial]
    rw [hquad x]
    have hVx_ne : V *ᵥ x ≠ 0 := by
      intro h0
      exact hx (hV (by simpa [Matrix.mulVecLin_apply] using h0))
    have hex : ∃ i : Fin m, (V *ᵥ x) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hVx_ne (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ((V *ᵥ x) i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_iff.mpr hi₀⟩
  have hunit : IsUnit (Vᵀ * V).det := hpd.det_pos.ne'.isUnit
  have hmul_inv : (Vᵀ * V) * (Vᵀ * V)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hnormEq : (Vᵀ * V) *ᵥ cHat = Vᵀ *ᵥ y := by
    dsimp [cHat]
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hpyth : ∀ c : Fin k → ℝ,
      ‖WithLp.toLp 2 (V *ᵥ c - y)‖ ^ 2 =
        ‖WithLp.toLp 2 (V *ᵥ cHat - y)‖ ^ 2 + ‖WithLp.toLp 2 (V *ᵥ (c - cHat))‖ ^ 2 := by
    intro c
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have horth : ∑ i : Fin m, (V *ᵥ cHat - y) i * (V *ᵥ (c - cHat)) i = 0 := by
      have h1 : ∑ i : Fin m, (V *ᵥ cHat - y) i * (V *ᵥ (c - cHat)) i =
          (Vᵀ *ᵥ (V *ᵥ cHat - y)) ⬝ᵥ (c - cHat) := by
        change (V *ᵥ cHat - y) ⬝ᵥ (V *ᵥ (c - cHat)) = _
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h2 : Vᵀ *ᵥ (V *ᵥ cHat - y) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnormEq, sub_self]
      rw [h1, h2, zero_dotProduct]
    have hexpand : ∀ i : Fin m,
        ‖(WithLp.toLp 2 (V *ᵥ c - y)).ofLp i‖ ^ 2 =
          ‖(WithLp.toLp 2 (V *ᵥ cHat - y)).ofLp i‖ ^ 2 +
            ‖(WithLp.toLp 2 (V *ᵥ (c - cHat))).ofLp i‖ ^ 2 +
            2 * ((V *ᵥ cHat - y) i * (V *ᵥ (c - cHat)) i) := by
      intro i
      simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      have hsplit : (V *ᵥ c) i - y i = ((V *ᵥ cHat) i - y i) + (V *ᵥ (c - cHat)) i := by
        rw [Matrix.mulVec_sub]
        simp only [Pi.sub_apply]
        ring
      rw [hsplit]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  refine ⟨hpd, hunit, hnormEq, hpyth, ?_, ?_⟩
  · intro c
    rw [hpyth c]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro c heq
    rw [hpyth c] at heq
    have hzero : ‖WithLp.toLp 2 (V *ᵥ (c - cHat))‖ ^ 2 = 0 := by linarith
    have hVzero : V *ᵥ (c - cHat) = 0 := by
      have hn0 : ‖WithLp.toLp 2 (V *ᵥ (c - cHat))‖ = 0 := sq_eq_zero_iff.mp hzero
      have htp : WithLp.toLp 2 (V *ᵥ (c - cHat)) = 0 := norm_eq_zero.mp hn0
      ext i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) htp
    exact sub_eq_zero.mp (hV (by simpa [Matrix.mulVecLin_apply] using hVzero))

/-- Exact variance identity
$\mathrm{Var}[\mathbf{s}^{\mathsf{T}} \mathbf{Y}] = \mathbf{s}^{\mathsf{T}} \Sigma_\epsilon
\mathbf{s}$ for a linear smoother applied to noisy observations $\mathbf{Y} = \mathbf{f} +
\boldsymbol{\epsilon}$. -/
theorem variance_dotProduct_eq_quadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (s f_vec : Fin m → ℝ) {ε : Ω → Fin m → ℝ}
    (hε : ∀ i : Fin m, MemLp (fun ω ↦ ε ω i) 2 P) {Y : Ω → Fin m → ℝ}
    (hY : ∀ ω, Y ω = fun i ↦ f_vec i + ε ω i) {covMat : Matrix (Fin m) (Fin m) ℝ}
    (hcov : ∀ i j : Fin m,
      covMat i j = ProbabilityTheory.covariance (fun ω ↦ ε ω i) (fun ω ↦ ε ω j) P) :
    ProbabilityTheory.variance (fun ω ↦ dotProduct s (Y ω)) P = s ⬝ᵥ (covMat *ᵥ s) := by
  have hsplit : (fun ω ↦ dotProduct s (Y ω)) =
      fun ω ↦ (∑ i : Fin m, s i * ε ω i) + (∑ i : Fin m, s i * f_vec i) := by
    ext ω
    simp only [hY ω, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  have hmem : ∀ i : Fin m, MemLp (fun ω ↦ s i * ε ω i) 2 P :=
    fun i ↦ (hε i).const_mul (s i)
  have haes : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin m, s i * ε ω i) P :=
    (MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ hmem i).aestronglyMeasurable
  rw [hsplit, ProbabilityTheory.variance_add_const haes]
  have hsum_fn : (fun ω ↦ ∑ i : Fin m, s i * ε ω i) = ∑ i : Fin m, fun ω ↦ s i * ε ω i := by
    ext ω; simp
  rw [hsum_fn, ProbabilityTheory.variance_sum hmem]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
    ← hcov i j]
  ring

/-- Operator-norm bound $\mathbf{s}^{\mathsf{T}} \Sigma_\epsilon \mathbf{s} \le
\|\mathbf{s}\|_2^2 \|\Sigma_\epsilon\|_2$ for a real square matrix $\Sigma_\epsilon$. -/
theorem quadForm_le_norm_sq_mul_opNorm {m : ℕ} (covMat : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) :
    s ⬝ᵥ (covMat *ᵥ s) ≤
      ‖WithLp.toLp 2 s‖ ^ 2 *
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin covMat)‖ := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 s
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin covMat)
  have hinner : s ⬝ᵥ (covMat *ᵥ s) = inner ℝ (T x) x := by
    simp only [T, LinearMap.coe_toContinuousLinearMap', x, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change s i * (covMat *ᵥ s) i = s i * (covMat.mulVecLin s) i
    simp
  calc s ⬝ᵥ (covMat *ᵥ s)
      = inner ℝ (T x) x := hinner
    _ ≤ |inner ℝ (T x) x| := le_abs_self _
    _ ≤ ‖T x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm T x) (norm_nonneg _)
    _ = ‖WithLp.toLp 2 s‖ ^ 2 * ‖T‖ := by
        dsimp [x]; ring

/-- Operator-norm bound $\|\mathbf{s}(x)\|_2 \le \|\mathbf{V}(\mathbf{V}^{\mathsf{T}}
\mathbf{V})^{-1}\|_2 \|\boldsymbol{\phi}(x)\|_2$ for the unweighted least-squares smoother. -/
theorem norm_unweightedLSSmootherVec_le {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ)
    (phi : Fin k → ℝ) :
    ‖WithLp.toLp 2 (unweightedLSSmootherVec V phi)‖ ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * (Vᵀ * V)⁻¹))‖ *
        ‖WithLp.toLp 2 phi‖ := by
  have hvec : WithLp.toLp 2 (unweightedLSSmootherVec V phi) =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * (Vᵀ * V)⁻¹))
        (WithLp.toLp 2 phi) := by
    ext i
    simp [LinearMap.coe_toContinuousLinearMap', unweightedLSSmootherVec_apply]
  rw [hvec]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Operator-norm variance bound
$\mathrm{Var}[\mathbf{s}(x)^{\mathsf{T}} \mathbf{Y}] \le
\|\mathbf{V}(\mathbf{V}^{\mathsf{T}} \mathbf{V})^{-1}\|_2^2 \|\boldsymbol{\phi}(x)\|_2^2
\|\Sigma_\epsilon\|_2$ for unweighted least squares. -/
theorem variance_unweightedLS_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ) (phi : Fin k → ℝ)
    (f_vec : Fin m → ℝ) {ε : Ω → Fin m → ℝ} (hε : ∀ i : Fin m, MemLp (fun ω ↦ ε ω i) 2 P)
    {Y : Ω → Fin m → ℝ} (hY : ∀ ω, Y ω = fun i ↦ f_vec i + ε ω i)
    {covMat : Matrix (Fin m) (Fin m) ℝ}
    (hcov : ∀ i j : Fin m,
      covMat i j = ProbabilityTheory.covariance (fun ω ↦ ε ω i) (fun ω ↦ ε ω j) P) :
    ProbabilityTheory.variance (fun ω ↦ dotProduct (unweightedLSSmootherVec V phi) (Y ω)) P ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * (Vᵀ * V)⁻¹))‖ ^ 2 *
        christoffelNormSq phi *
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin covMat)‖ := by
  rw [variance_dotProduct_eq_quadForm (unweightedLSSmootherVec V phi) f_vec hε hY hcov]
  have hnorm_sq : ‖WithLp.toLp 2 (unweightedLSSmootherVec V phi)‖ ^ 2 ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * (Vᵀ * V)⁻¹))‖ ^ 2 *
        christoffelNormSq phi := by
    have h1 := norm_unweightedLSSmootherVec_le V phi
    have h2 : ‖WithLp.toLp 2 (unweightedLSSmootherVec V phi)‖ ^ 2 ≤
        (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * (Vᵀ * V)⁻¹))‖ *
          ‖WithLp.toLp 2 phi‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [christoffelNormSq_eq_norm_sq]
    have hsq1 :
        (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * (Vᵀ * V)⁻¹))‖ *
          ‖WithLp.toLp 2 phi‖) ^ 2 =
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * (Vᵀ * V)⁻¹))‖ ^ 2 *
          ‖WithLp.toLp 2 phi‖ ^ 2 := by
      ring
    linarith [h2, hsq1]
  calc unweightedLSSmootherVec V phi ⬝ᵥ (covMat *ᵥ unweightedLSSmootherVec V phi)
      ≤ ‖WithLp.toLp 2 (unweightedLSSmootherVec V phi)‖ ^ 2 *
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin covMat)‖ :=
        quadForm_le_norm_sq_mul_opNorm covMat _
    _ ≤ (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * (Vᵀ * V)⁻¹))‖ ^ 2 *
          christoffelNormSq phi) *
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin covMat)‖ :=
        mul_le_mul_of_nonneg_right hnorm_sq (norm_nonneg _)

/-! ### `NoisyChebtrunc` Smoother Norm Bounds, Variance, and Bias -/

/-- Weighted least-squares matrix-vector representation
$\mathbf{s}(x) = \mathbf{D}^2 \mathbf{T}(\mathbf{T}^{\mathsf{T}} \mathbf{D}^2
\mathbf{T})^{-1} \mathbf{t}(x)$ of `chebyshevSmootherVec N n x` for $1 \le N$ and $n < N$. -/
theorem chebyshevSmootherVec_eq_mulVec {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) (x : ℝ) :
    chebyshevSmootherVec N n x =
      (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *
        Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *
        ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)ᵀ *
          Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *
          Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)⁻¹) *ᵥ
        (fun j : Fin (n + 1) ↦ (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) := by
  obtain ⟨_, _, hinv, _⟩ := chebyshevHatMatrix_gram_inv hN hn
  rw [hinv]
  ext i
  rw [chebyshevSmootherVec_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_le : j.1 ≤ N := by omega
  have hj_last : (⟨j.1, Nat.lt_succ_of_le hj_le⟩ : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
    have := congrArg (fun z : Fin (N + 1) ↦ z.1) h
    simp [Fin.last] at this
    omega
  have hj0_iff : j = 0 ↔ (⟨j.1, Nat.lt_succ_of_le hj_le⟩ : Fin (N + 1)) = 0 :=
    ⟨fun h ↦ by subst h; rfl, fun h ↦ Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.1) h)⟩
  rw [dite_eq_left hj_le, Polynomial.Chebyshev.chebyshevLobattoNormFactor_def]
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨fun h0 ↦ hj0 (hj0_iff.mpr h0), hj_last⟩),
      ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
    ring

private lemma chebyshevLobattoWeight_le_one (N : ℕ) (i : Fin (N + 1)) :
    Polynomial.Chebyshev.chebyshevLobattoWeight N i ≤ 1 := by
  rw [Polynomial.Chebyshev.chebyshevLobattoWeight_def]
  split_ifs <;> norm_num

private lemma chebyshevLobattoWeight_sq_le (N : ℕ) (i : Fin (N + 1)) :
    (Polynomial.Chebyshev.chebyshevLobattoWeight N i) ^ 2 ≤
      Polynomial.Chebyshev.chebyshevLobattoWeight N i := by
  have hw0 := (Polynomial.Chebyshev.chebyshevLobattoWeight_pos N i).le
  have hw1 := chebyshevLobattoWeight_le_one N i
  nlinarith

private lemma sum_chebyshevLobattoWeight_mul_sq_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    (u : Fin (n + 1) → ℝ) :
    ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
      ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *ᵥ u) i) ^ 2 ≤
      (N : ℝ) * ∑ j : Fin (n + 1), (u j) ^ 2 := by
  let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N n
  let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
  have hquad : ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
      ((V *ᵥ u) i) ^ 2 = u ⬝ᵥ ((Vᵀ * W * V) *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Vᵀ,
      Matrix.vecMul_transpose]
    simp only [W, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad,
    Polynomial.Chebyshev.chebyshevLobattoVandermonde_trunc_transpose_mul_diagonal_mul_self hN hn]
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  split_ifs
  · linarith [sq_nonneg (u j)]
  · nlinarith [sq_nonneg (u j)]

/-- Operator-norm bound $\|\mathbf{D}\mathbf{T}\|_2 \le \sqrt{N}$ for $1 \le N$ and $n < N$. -/
theorem opNorm_chebyshevWeightMatrix_mul_vandermonde_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (chebyshevWeightMatrix N * Polynomial.Chebyshev.chebyshevLobattoVandermonde N n))‖ ≤
      Real.sqrt (N : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  have hsq :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (chebyshevWeightMatrix N * Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)) u‖ ^ 2 ≤
      (Real.sqrt (N : ℝ) * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), PiLp.norm_sq_eq_of_L2]
    have hsum :
        (∑ i : Fin (N + 1),
          ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
            (chebyshevWeightMatrix N *
              Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)) u).ofLp
            i‖ ^ 2) =
        ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
          ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *ᵥ u.ofLp) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply',
        Matrix.mulVecLin_apply, Real.norm_eq_abs, sq_abs]
      rw [← Matrix.mulVec_mulVec, chebyshevWeightMatrix_def, Matrix.mulVec_diagonal, mul_pow,
        Real.sq_sqrt (Polynomial.Chebyshev.chebyshevLobattoWeight_pos N i).le]
    rw [hsum]
    simpa [Real.norm_eq_abs, sq_abs] using sum_chebyshevLobattoWeight_mul_sq_le hN hn u.ofLp
  nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (chebyshevWeightMatrix N * Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)) u),
    mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (norm_nonneg u)]

/-- Operator-norm bound $\|\mathbf{D}^2\mathbf{T}\|_2 \le \sqrt{N}$ for $1 \le N$ and $n < N$. -/
theorem opNorm_diagonal_weight_mul_vandermonde_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *
        Polynomial.Chebyshev.chebyshevLobattoVandermonde N n))‖ ≤ Real.sqrt (N : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  have hsq :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *
          Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)) u‖ ^ 2 ≤
      (Real.sqrt (N : ℝ) * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), PiLp.norm_sq_eq_of_L2]
    have hsum :
        (∑ i : Fin (N + 1),
          ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
            (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *
              Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)) u).ofLp i‖ ^ 2) =
        ∑ i : Fin (N + 1), (Polynomial.Chebyshev.chebyshevLobattoWeight N i) ^ 2 *
          ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *ᵥ u.ofLp) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply',
        Matrix.mulVecLin_apply, Real.norm_eq_abs, sq_abs]
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, mul_pow]
    rw [hsum]
    have hle_w :
        (∑ i : Fin (N + 1), (Polynomial.Chebyshev.chebyshevLobattoWeight N i) ^ 2 *
          ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *ᵥ u.ofLp) i) ^ 2) ≤
        ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
          ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *ᵥ u.ofLp) i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (chebyshevLobattoWeight_sq_le N i) (sq_nonneg _)
    exact hle_w.trans (by
      simpa [Real.norm_eq_abs, sq_abs] using sum_chebyshevLobattoWeight_mul_sq_le hN hn u.ofLp)
  nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *
      Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)) u),
    mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (norm_nonneg u)]

/-- Operator-norm bound $\|(\mathbf{T}^{\mathsf{T}} \mathbf{D}^2 \mathbf{T})^{-1}\|_2 \le 2 / N$
for $1 \le N$ and $n < N$. -/
theorem opNorm_chebyshevGram_inv_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)ᵀ *
        Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *
        Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)⁻¹))‖ ≤ 2 / (N : ℝ) := by
  obtain ⟨_, _, hinv, _⟩ := chebyshevHatMatrix_gram_inv hN hn
  rw [hinv]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N : 0 ≤ 2 / (N : ℝ) := div_nonneg (by norm_num) hNR.le
  refine ContinuousLinearMap.opNorm_le_bound _ h2N fun u ↦ ?_
  have hsq :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Matrix.diagonal (fun j : Fin (n + 1) ↦
          if j = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹))) u‖ ^ 2 ≤
        ((2 / (N : ℝ)) * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs
    · have hle : (N : ℝ)⁻¹ ≤ 2 / (N : ℝ) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by norm_num) hNR.le
      exact pow_le_pow_left₀ (inv_nonneg.mpr hNR.le) hle 2
    · have heq : ((N : ℝ) / 2)⁻¹ = 2 / (N : ℝ) := by field_simp [hNR.ne']
      rw [heq]
  nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (Matrix.diagonal (fun j : Fin (n + 1) ↦
      if j = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹))) u),
    mul_nonneg h2N (norm_nonneg u)]

/-- Smoother $L^2$ norm bound $\|\mathbf{s}(x)\|_2 \le 2\sqrt{(n + 1)/N}$ for $1 \le N$, $n < N$,
and $x \in [-1, 1]$. -/
theorem norm_chebyshevSmootherVec_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖WithLp.toLp 2 (chebyshevSmootherVec N n x)‖ ≤
      2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  let t : Fin (n + 1) → ℝ := fun j ↦ (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x
  have ht_norm : ‖WithLp.toLp 2 t‖ ≤ Real.sqrt ((n : ℝ) + 1) := by
    have hsq : ‖WithLp.toLp 2 t‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by positivity)]
      calc (∑ j : Fin (n + 1), ‖(WithLp.toLp 2 t).ofLp j‖ ^ 2)
          ≤ ∑ _j : Fin (n + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simp only [Real.norm_eq_abs, sq_abs, t]
            have hT := Polynomial.Chebyshev.abs_eval_T_real_le_one (j : ℕ) hx_abs
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hT 2).trans_eq (one_pow 2)
        _ = (n : ℝ) + 1 := by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 t), Real.sqrt_nonneg ((n : ℝ) + 1)]
  let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
  let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N n
  have hvec : WithLp.toLp 2 (chebyshevSmootherVec N n x) =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W * V))
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Vᵀ * W * V)⁻¹)
          (WithLp.toLp 2 t)) := by
    ext i
    rw [chebyshevSmootherVec_eq_mulVec hN hn x]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply, W, V, t]
    rw [Matrix.mulVec_mulVec]
  rw [hvec]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W * V))
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Vᵀ * W * V)⁻¹)
          (WithLp.toLp 2 t))‖
      ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W * V))‖ *
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Vᵀ * W * V)⁻¹)
            (WithLp.toLp 2 t)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.sqrt (N : ℝ) *
          (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Vᵀ * W * V)⁻¹)‖ *
            ‖WithLp.toLp 2 t‖) :=
        mul_le_mul (opNorm_diagonal_weight_mul_vandermonde_le hN hn)
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (N : ℝ) * ((2 / (N : ℝ)) * Real.sqrt ((n : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact mul_le_mul (opNorm_chebyshevGram_inv_le hN hn) ht_norm (norm_nonneg _)
          (div_nonneg (by norm_num) hNR.le)
    _ = 2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) := by
        rw [Real.sqrt_div (by positivity)]
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR.le
        field_simp [hNR.ne', (Real.sqrt_pos.mpr hNR).ne']
        nlinarith [hsqN]

/-- Squared Euclidean norm bound $\|\mathbf{s}(x)\|_2^2 \le 4(n + 1)/N$ for $1 \le N$, $n < N$,
and $x \in [-1, 1]$. -/
theorem sum_sq_chebyshevSmootherVec_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 ≤
      4 * ((n : ℝ) + 1) / (N : ℝ) := by
  have h1 := norm_chebyshevSmootherVec_le hN hn hx
  have h2 : ‖WithLp.toLp 2 (chebyshevSmootherVec N n x)‖ ^ 2 ≤
      (2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)] at h2
  have hsum :
      (∑ i : Fin (N + 1), ‖(WithLp.toLp 2 (chebyshevSmootherVec N n x)).ofLp i‖ ^ 2) =
      ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |chebyshevSmootherVec N n x i| ^ 2 = (chebyshevSmootherVec N n x i) ^ 2
    exact sq_abs _
  rw [hsum] at h2
  linarith [show (2 : ℝ) ^ 2 * (((n : ℝ) + 1) / (N : ℝ)) = 4 * ((n : ℝ) + 1) / (N : ℝ) by ring]

/-- Sharp Christoffel-kernel bound $\|\mathbf{s}(x)\|_2^2 \le (2n + 1)/N$ for $1 \le N$, $n < N$,
and $x \in [-1, 1]$. -/
theorem sum_sq_chebyshevSmootherVec_le_sharp {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 ≤
      (2 * (n : ℝ) + 1) / (N : ℝ) := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  let invNF : Fin (n + 1) → ℝ :=
    fun j ↦ 1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩
  let a : Fin (n + 1) → ℝ :=
    fun j ↦ invNF j * (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x
  have hs_eq : ∀ i : Fin (N + 1),
      chebyshevSmootherVec N n x i = Polynomial.Chebyshev.chebyshevLobattoWeight N i *
        ∑ j : Fin (n + 1), a j *
          (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode N i) := by
    intro i
    rw [chebyshevSmootherVec_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : j.1 ≤ N := by omega
    rw [dite_eq_left hj_le]
    dsimp [a, invNF]
    ring
  have hstep1 :
      (∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2) ≤
      ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
        (∑ j : Fin (n + 1), a j *
          (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode N i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hs_eq i, mul_pow]
    exact mul_le_mul_of_nonneg_right (chebyshevLobattoWeight_sq_le N i) (sq_nonneg _)
  have horth :
      (∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
        (∑ j : Fin (n + 1), a j *
          (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode N i)) ^ 2) =
      ∑ j : Fin (n + 1), a j ^ 2 *
        Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner :
        (∑ k : Fin (n + 1), ∑ i : Fin (N + 1),
          Polynomial.Chebyshev.chebyshevLobattoWeight N i *
            (a j * (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
              (Polynomial.Chebyshev.clenshawCurtisNode N i) *
            (a k * (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
              (Polynomial.Chebyshev.clenshawCurtisNode N i)))) =
        ∑ k : Fin (n + 1), (a j * a k) *
          if (⟨j.1, by omega⟩ : Fin (N + 1)) = ⟨k.1, by omega⟩ then
            Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.Chebyshev.sum_chebyshevLobattoWeight_mul_eval_T hN
        ⟨j.1, by omega⟩ ⟨k.1, by omega⟩, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hinner]
    have hdiag :
        (∑ k : Fin (n + 1), (a j * a k) *
          if (⟨j.1, by omega⟩ : Fin (N + 1)) = ⟨k.1, by omega⟩ then
            Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩
          else 0) =
        ∑ k : Fin (n + 1), if k = j then
          a j ^ 2 * Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩
        else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [sq]
      · have hne : (⟨j.1, by omega⟩ : Fin (N + 1)) ≠ ⟨k.1, by omega⟩ := fun h ↦
          hkj (Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.1) h).symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hkj, mul_zero]
    rw [hdiag, Finset.sum_ite_eq']
    simp [sq]
  have hdiag_simplify :
      (∑ j : Fin (n + 1), a j ^ 2 *
        Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩) =
      ∑ j : Fin (n + 1), invNF j * ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnf_ne :
        Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ ≠ 0 :=
      (Polynomial.Chebyshev.chebyshevLobattoNormFactor_pos hN ⟨j.1, by omega⟩).ne'
    dsimp [a, invNF]
    field_simp [hnf_ne]
  have hbound :
      (∑ j : Fin (n + 1), invNF j * ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2) ≤
      (2 * (n : ℝ) + 1) / (N : ℝ) := by
    have hT_le :
        (∑ j : Fin (n + 1), invNF j * ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2) ≤
        ∑ j : Fin (n + 1), invNF j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hinv0 : 0 ≤ invNF j := div_nonneg zero_le_one
        (Polynomial.Chebyshev.chebyshevLobattoNormFactor_pos hN ⟨j.1, by omega⟩).le
      have hT1 : ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2 ≤ 1 := by
        have hT := Polynomial.Chebyshev.abs_eval_T_real_le_one (j : ℕ) hx_abs
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hT 2).trans_eq (one_pow 2)
      nlinarith
    have hsum_inv : (∑ j : Fin (n + 1), invNF j) = (2 * (n : ℝ) + 1) / (N : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have h0 : invNF 0 = 1 / (N : ℝ) := by
        dsimp [invNF]
        rw [Polynomial.Chebyshev.chebyshevLobattoNormFactor_zero]
      have herase :
          (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), invNF j) = (n : ℝ) * (2 / (N : ℝ)) := by
        have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcongr :
            (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), invNF j) =
            ∑ _j ∈ Finset.univ.erase (0 : Fin (n + 1)), (2 / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hj_ne0 : (⟨j.1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h ↦
            hj0 (Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.1) h))
          have hj_last : (⟨j.1, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
            have := congrArg (fun z : Fin (N + 1) ↦ z.1) h
            simp [Fin.last] at this
            omega
          dsimp [invNF]
          rw [Polynomial.Chebyshev.chebyshevLobattoNormFactor_of_ne hj_ne0 hj_last]
          field_simp [hNR]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [h0, herase]
      ring
    exact hT_le.trans_eq hsum_inv
  exact hstep1.trans ((horth.trans hdiag_simplify).trans_le hbound)

/-- Positivity of the $L^\infty$ norm $\|\mathbf{s}(x)\|_\infty = \max_i |s_i(x)|$ for $1 \le N$
and $n \le N$. -/
theorem sup_abs_chebyshevSmootherVec_pos {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) (x : ℝ) :
    0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (N + 1) ↦ |chebyshevSmootherVec N n x i|) := by
  by_contra hle
  push Not at hle
  have hzero : ∀ i : Fin (N + 1), chebyshevSmootherVec N n x i = 0 := by
    intro i
    have hi : |chebyshevSmootherVec N n x i| ≤ 0 :=
      (Finset.le_sup' (fun k : Fin (N + 1) ↦ |chebyshevSmootherVec N n x k|)
        (Finset.mem_univ i)).trans hle
    exact abs_nonpos_iff.mp hi
  have hone : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ n := by
    rw [Polynomial.mem_degreeLE]
    exact le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (Nat.zero_le n))
  have hprod := chebyshevSmootherVec_dotProduct_poly hN hn hone x
  have hsum0 : dotProduct (chebyshevSmootherVec N n x)
      (fun i ↦ (1 : ℝ[X]).eval (Polynomial.Chebyshev.clenshawCurtisNode N i)) = 0 := by
    simp only [dotProduct]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, zero_mul]
  rw [hsum0] at hprod
  simp at hprod

private lemma sum_chebyshevLobattoWeight_eq {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i = (N : ℝ) := by
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
    have := congrArg (fun z : Fin (N + 1) ↦ z.1) h
    simp [Fin.last] at this
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (N + 1))),
    ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (N + 1))) _
      (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩)]
  have hmid :
      (∑ i ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase (Fin.last N),
        Polynomial.Chebyshev.chebyshevLobattoWeight N i) = (N : ℝ) - 1 := by
    have hcongr :
        (∑ i ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase (Fin.last N),
          Polynomial.Chebyshev.chebyshevLobattoWeight N i) =
        ∑ _i ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase (Fin.last N), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 := Finset.mem_erase.mp hi
      have hi0 := Finset.mem_erase.mp hi1.2
      exact Polynomial.Chebyshev.chebyshevLobattoWeight_of_ne hi0.1 hi1.1
    rw [hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have h1N : 1 ≤ N + 1 - 1 := by omega
    rw [Nat.cast_sub h1N, Nat.add_sub_cancel, Nat.cast_one]
  rw [Polynomial.Chebyshev.chebyshevLobattoWeight_zero,
    Polynomial.Chebyshev.chebyshevLobattoWeight_last, hmid]
  ring

/-- $L^2$-to-$L^\infty$ ratio bound
$\|\mathbf{s}(x)\|_2^2 \le (2n + 1) \|\mathbf{s}(x)\|_\infty$ for $1 \le N$, $n < N$, and
$x \in [-1, 1]$. -/
theorem sum_sq_chebyshevSmootherVec_le_mul_sup {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 ≤
      (2 * (n : ℝ) + 1) * Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (N + 1) ↦ |chebyshevSmootherVec N n x i|) := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (N + 1) ↦ |chebyshevSmootherVec N n x i|)
  have habs_i : ∀ i : Fin (N + 1),
      |chebyshevSmootherVec N n x i| ≤
        Polynomial.Chebyshev.chebyshevLobattoWeight N i * ((2 * (n : ℝ) + 1) / (N : ℝ)) := by
    intro i
    rw [chebyshevSmootherVec_apply, abs_mul,
      abs_of_pos (Polynomial.Chebyshev.chebyshevLobattoWeight_pos N i)]
    refine mul_le_mul_of_nonneg_left ?_
      (Polynomial.Chebyshev.chebyshevLobattoWeight_pos N i).le
    have htri :
        |∑ j : Fin (n + 1),
          if hj : j.1 ≤ N then
            (1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, Nat.lt_succ_of_le hj⟩) *
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x
          else 0| ≤
        ∑ j : Fin (n + 1),
          1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hj_le : j.1 ≤ N := by omega
      rw [dite_eq_left hj_le, abs_mul, abs_mul]
      have hnf_pos := Polynomial.Chebyshev.chebyshevLobattoNormFactor_pos hN ⟨j.1, by omega⟩
      rw [abs_of_pos (one_div_pos.mpr hnf_pos)]
      have hnode_abs : |Polynomial.Chebyshev.clenshawCurtisNode N i| ≤ 1 := by
        rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
        exact Real.abs_cos_le_one _
      have hT1 := Polynomial.Chebyshev.abs_eval_T_real_le_one (j : ℕ) hnode_abs
      have hT2 := Polynomial.Chebyshev.abs_eval_T_real_le_one (j : ℕ) hx_abs
      have hmul12 :
          |(Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
              (Polynomial.Chebyshev.clenshawCurtisNode N i)| *
            |(Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x| ≤ 1 * 1 :=
        mul_le_mul hT1 hT2 (abs_nonneg _) zero_le_one
      calc (1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩) *
            |(Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
              (Polynomial.Chebyshev.clenshawCurtisNode N i)| *
            |(Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x|
          = (1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩) *
              (|(Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                  (Polynomial.Chebyshev.clenshawCurtisNode N i)| *
                |(Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x|) := by ring
        _ ≤ (1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩) * (1 * 1) :=
            mul_le_mul_of_nonneg_left hmul12 (one_div_pos.mpr hnf_pos).le
        _ = 1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ := by ring
    have hsum_nf :
        (∑ j : Fin (n + 1),
          1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩) =
        (2 * (n : ℝ) + 1) / (N : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have h0 : 1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨(0 : Fin (n + 1)).1,
          by omega⟩ = 1 / (N : ℝ) := by
        have hzero_eq : (⟨(0 : Fin (n + 1)).1, by omega⟩ : Fin (N + 1)) = 0 := rfl
        rw [hzero_eq, Polynomial.Chebyshev.chebyshevLobattoNormFactor_zero]
      have herase :
          (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
            1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩) =
          (n : ℝ) * (2 / (N : ℝ)) := by
        have hcongr :
            (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
              1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩) =
            ∑ _j ∈ Finset.univ.erase (0 : Fin (n + 1)), (2 / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hj_ne0 : (⟨j.1, by omega⟩ : Fin (N + 1)) ≠ 0 := fun h ↦
            hj0 (Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.1) h))
          have hj_last : (⟨j.1, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
            have := congrArg (fun z : Fin (N + 1) ↦ z.1) h
            simp [Fin.last] at this
            omega
          rw [Polynomial.Chebyshev.chebyshevLobattoNormFactor_of_ne hj_ne0 hj_last]
          field_simp [hNR]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [h0, herase]
      ring
    exact htri.trans_eq hsum_nf
  have hsum_abs : (∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i|) ≤ 2 * (n : ℝ) + 1 := by
    calc (∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i|)
        ≤ ∑ i : Fin (N + 1),
            Polynomial.Chebyshev.chebyshevLobattoWeight N i * ((2 * (n : ℝ) + 1) / (N : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ habs_i i
      _ = (∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i) *
            ((2 * (n : ℝ) + 1) / (N : ℝ)) := by rw [← Finset.sum_mul]
      _ = (N : ℝ) * ((2 * (n : ℝ) + 1) / (N : ℝ)) := by rw [sum_chebyshevLobattoWeight_eq hN]
      _ = 2 * (n : ℝ) + 1 := by field_simp [hNR]
  calc (∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2)
      = ∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i| * |chebyshevSmootherVec N n x i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sq, sq_abs]
    _ ≤ ∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i| * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k : Fin (N + 1) ↦ |chebyshevSmootherVec N n x k|)
            (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i|) * M := by rw [← Finset.sum_mul]
    _ ≤ (2 * (n : ℝ) + 1) * M :=
        mul_le_mul_of_nonneg_right hsum_abs (sup_abs_chebyshevSmootherVec_pos hN (le_of_lt hn) x).le

/-- Exact pointwise variance formula
$\mathrm{Var}[p_n(x)] = \mathbf{s}(x)^{\mathsf{T}} \Sigma_\epsilon \mathbf{s}(x)$ for
`noisyChebtruncPoly`. -/
theorem variance_noisyChebtruncPoly_eval_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N n : ℕ} (hn : n ≤ N) (f : ℝ → ℝ) {ε : Ω → Fin (N + 1) → ℝ}
    (hε : ∀ i : Fin (N + 1), MemLp (fun ω ↦ ε ω i) 2 P) {Y : Ω → Fin (N + 1) → ℝ}
    (hY : ∀ ω, Y ω = noisySamples N f (ε ω)) {covMat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hcov : ∀ i j : Fin (N + 1),
      covMat i j = ProbabilityTheory.covariance (fun ω ↦ ε ω i) (fun ω ↦ ε ω j) P) (x : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ (noisyChebtruncPoly N n (Y ω)).eval x) P =
      chebyshevSmootherVec N n x ⬝ᵥ (covMat *ᵥ chebyshevSmootherVec N n x) := by
  have heq : (fun ω ↦ (noisyChebtruncPoly N n (Y ω)).eval x) =
      fun ω ↦ dotProduct (chebyshevSmootherVec N n x) (Y ω) := by
    ext ω
    exact noisyChebtruncPoly_eval_eq_dotProduct hn (Y ω) x
  rw [heq]
  exact variance_dotProduct_eq_quadForm (chebyshevSmootherVec N n x)
    (fun i ↦ f (Polynomial.Chebyshev.clenshawCurtisNode N i)) hε
    (fun ω ↦ by ext i; simp [hY ω, noisySamples_apply]) hcov

/-- Pointwise variance bound
$\mathrm{Var}[p_n(x)] \le \frac{4(n + 1)}{N} \|\Sigma_\epsilon\|_2$ for $1 \le N$, $n < N$, and
$x \in [-1, 1]$. -/
theorem variance_noisyChebtruncPoly_eval_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) (f : ℝ → ℝ)
    {ε : Ω → Fin (N + 1) → ℝ} (hε : ∀ i : Fin (N + 1), MemLp (fun ω ↦ ε ω i) 2 P)
    {Y : Ω → Fin (N + 1) → ℝ} (hY : ∀ ω, Y ω = noisySamples N f (ε ω))
    {covMat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hcov : ∀ i j : Fin (N + 1),
      covMat i j = ProbabilityTheory.covariance (fun ω ↦ ε ω i) (fun ω ↦ ε ω j) P) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (fun ω ↦ (noisyChebtruncPoly N n (Y ω)).eval x) P ≤
      (4 * ((n : ℝ) + 1) / (N : ℝ)) *
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin covMat)‖ := by
  rw [variance_noisyChebtruncPoly_eval_eq (Nat.le_of_lt hn) f hε hY hcov x]
  have hnorm_sq : ‖WithLp.toLp 2 (chebyshevSmootherVec N n x)‖ ^ 2 ≤
      4 * ((n : ℝ) + 1) / (N : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum :
        (∑ i : Fin (N + 1), ‖(WithLp.toLp 2 (chebyshevSmootherVec N n x)).ofLp i‖ ^ 2) =
        ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |chebyshevSmootherVec N n x i| ^ 2 = (chebyshevSmootherVec N n x i) ^ 2
      exact sq_abs _
    rw [hsum]
    exact sum_sq_chebyshevSmootherVec_le hN hn hx
  calc chebyshevSmootherVec N n x ⬝ᵥ (covMat *ᵥ chebyshevSmootherVec N n x)
      ≤ ‖WithLp.toLp 2 (chebyshevSmootherVec N n x)‖ ^ 2 *
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin covMat)‖ :=
        quadForm_le_norm_sq_mul_opNorm covMat _
    _ ≤ (4 * ((n : ℝ) + 1) / (N : ℝ)) *
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin covMat)‖ :=
        mul_le_mul_of_nonneg_right hnorm_sq (norm_nonneg _)

/-- Isotropic uncorrelated noise specialization
$\mathrm{Var}[p_n(x)] \le \frac{4(n + 1)}{N} \sigma^2$ for $1 \le N$, $n < N$, and
$x \in [-1, 1]$. -/
theorem variance_noisyChebtruncPoly_eval_le_of_isotropic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) (f : ℝ → ℝ)
    {ε : Ω → Fin (N + 1) → ℝ} {sigmaSq : ℝ}
    (hε : ProbabilityTheory.HasIsotropicCov ε 0 sigmaSq P) {Y : Ω → Fin (N + 1) → ℝ}
    (hY : ∀ ω, Y ω = noisySamples N f (ε ω)) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (fun ω ↦ (noisyChebtruncPoly N n (Y ω)).eval x) P ≤
      (4 * ((n : ℝ) + 1) / (N : ℝ)) * sigmaSq := by
  let covMat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.diagonal (fun _ : Fin (N + 1) ↦ sigmaSq)
  have hcov : ∀ i j : Fin (N + 1),
      covMat i j = ProbabilityTheory.covariance (fun ω ↦ ε ω i) (fun ω ↦ ε ω j) P := by
    intro i j
    rw [hε.covariance_eq i j]
    simp [covMat, Matrix.diagonal_apply]
  rw [variance_noisyChebtruncPoly_eval_eq (Nat.le_of_lt hn) f hε.memLp hY hcov x]
  have hquad : chebyshevSmootherVec N n x ⬝ᵥ (covMat *ᵥ chebyshevSmootherVec N n x) =
      sigmaSq * ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 := by
    simp only [covMat, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_sq_chebyshevSmootherVec_le hN hn hx) hε.sigmaSq_nonneg

/-- Pointwise mean-squared-error bias–variance decomposition
$\mathbb{E}[(p_n(x) - f(x))^2] = \mathrm{Var}[p_n(x)] + (\mathbb{E}[p_n(x)] - f(x))^2$. -/
theorem mse_noisyChebtruncPoly_eval_eq_variance_add_bias_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hn : n ≤ N) (f : ℝ → ℝ)
    {ε : Ω → Fin (N + 1) → ℝ} (hε : ∀ i : Fin (N + 1), MemLp (fun ω ↦ ε ω i) 2 P)
    {Y : Ω → Fin (N + 1) → ℝ} (hY : ∀ ω, Y ω = noisySamples N f (ε ω)) (x : ℝ) :
    ∫ ω, ((noisyChebtruncPoly N n (Y ω)).eval x - f x) ^ 2 ∂P =
      ProbabilityTheory.variance (fun ω ↦ (noisyChebtruncPoly N n (Y ω)).eval x) P +
        ((∫ ω, (noisyChebtruncPoly N n (Y ω)).eval x ∂P) - f x) ^ 2 := by
  let Z : Ω → ℝ := fun ω ↦ (noisyChebtruncPoly N n (Y ω)).eval x
  have hZ_eq : Z = fun ω ↦ ∑ i : Fin (N + 1),
      chebyshevSmootherVec N n x i *
        (f (Polynomial.Chebyshev.clenshawCurtisNode N i) + ε ω i) := by
    ext ω
    dsimp [Z]
    rw [noisyChebtruncPoly_eval_eq_dotProduct hn (Y ω) x, hY ω]
    simp [dotProduct, noisySamples_apply]
  have hZ_mem : MemLp Z 2 P := by
    rw [hZ_eq]
    refine MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((memLp_const _).add (hε i)).const_mul _
  have hZ_int : Integrable Z P := hZ_mem.integrable one_le_two
  let μ : ℝ := ∫ ω, Z ω ∂P
  have hvar : ProbabilityTheory.variance Z P = ∫ ω, (Z ω - μ) ^ 2 ∂P :=
    ProbabilityTheory.variance_eq_integral hZ_mem.aestronglyMeasurable.aemeasurable
  have hdiff_mem : MemLp (fun ω ↦ Z ω - μ) 2 P := hZ_mem.sub (memLp_const μ)
  have hsq_int : Integrable (fun ω ↦ (Z ω - μ) ^ 2) P :=
    (memLp_two_iff_integrable_sq hdiff_mem.aestronglyMeasurable).mp hdiff_mem
  have hcross_int : Integrable (fun ω ↦ 2 * (μ - f x) * (Z ω - μ)) P :=
    (hZ_int.sub (integrable_const μ)).const_mul _
  have hconst_int : Integrable (fun _ : Ω ↦ (μ - f x) ^ 2) P := integrable_const _
  have hexpand : (fun ω ↦ (Z ω - f x) ^ 2) =
      fun ω ↦ (Z ω - μ) ^ 2 + 2 * (μ - f x) * (Z ω - μ) + (μ - f x) ^ 2 := by
    ext ω; ring
  have hcross0 : ∫ ω, 2 * (μ - f x) * (Z ω - μ) ∂P = 0 := by
    rw [integral_const_mul, integral_sub hZ_int (integrable_const μ), integral_const]
    simp [μ]
  have hconst_eq : ∫ _ : Ω, (μ - f x) ^ 2 ∂P = (μ - f x) ^ 2 := by
    rw [integral_const]
    simp
  change ∫ ω, (Z ω - f x) ^ 2 ∂P = ProbabilityTheory.variance Z P + (μ - f x) ^ 2
  rw [hexpand]
  calc ∫ ω, ((Z ω - μ) ^ 2 + 2 * (μ - f x) * (Z ω - μ) + (μ - f x) ^ 2) ∂P
      = (∫ ω, ((Z ω - μ) ^ 2 + 2 * (μ - f x) * (Z ω - μ)) ∂P) +
          ∫ _ : Ω, (μ - f x) ^ 2 ∂P := integral_add (hsq_int.add hcross_int) hconst_int
    _ = ((∫ ω, (Z ω - μ) ^ 2 ∂P) + ∫ ω, 2 * (μ - f x) * (Z ω - μ) ∂P) +
          ∫ _ : Ω, (μ - f x) ^ 2 ∂P := by
        rw [integral_add hsq_int hcross_int]
    _ = ProbabilityTheory.variance Z P + (μ - f x) ^ 2 := by
        rw [hvar, hcross0, hconst_eq, add_zero]

/-- Exact bias representation
$\mathbb{E}[p_n(x)] - f(x) = \mathbf{s}(x)^{\mathsf{T}} \mathbf{r}_n - r_n(x)$ when $f = p^* + r$
with $\deg(p^*) \le n$ and zero-mean integrable noise. -/
theorem bias_noisyChebtruncPoly_eval_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) (f : ℝ → ℝ)
    {ε : Ω → Fin (N + 1) → ℝ} (hε_int : ∀ i : Fin (N + 1), Integrable (fun ω ↦ ε ω i) P)
    (hε_zero : ∀ i : Fin (N + 1), ∫ ω, ε ω i ∂P = 0) {Y : Ω → Fin (N + 1) → ℝ}
    (hY : ∀ ω, Y ω = noisySamples N f (ε ω)) {pStar : ℝ[X]}
    (hpStar : pStar ∈ Polynomial.degreeLE ℝ n) (r : ℝ → ℝ)
    (hdecomp : ∀ z : ℝ, f z = pStar.eval z + r z) (x : ℝ) :
    (∫ ω, (noisyChebtruncPoly N n (Y ω)).eval x ∂P) - f x =
      dotProduct (chebyshevSmootherVec N n x)
        (fun i ↦ r (Polynomial.Chebyshev.clenshawCurtisNode N i)) - r x := by
  have hint :
      (∫ ω, (noisyChebtruncPoly N n (Y ω)).eval x ∂P) =
      dotProduct (chebyshevSmootherVec N n x)
        (fun i ↦ f (Polynomial.Chebyshev.clenshawCurtisNode N i)) := by
    have hfun : (fun ω ↦ (noisyChebtruncPoly N n (Y ω)).eval x) =
        fun ω ↦ ∑ i : Fin (N + 1), chebyshevSmootherVec N n x i *
          (f (Polynomial.Chebyshev.clenshawCurtisNode N i) + ε ω i) := by
      ext ω
      rw [noisyChebtruncPoly_eval_eq_dotProduct (Nat.le_of_lt hn) (Y ω) x, hY ω]
      simp [dotProduct, noisySamples_apply]
    rw [hfun]
    let g : Fin (N + 1) → Ω → ℝ := fun i ω ↦
      chebyshevSmootherVec N n x i * (f (Polynomial.Chebyshev.clenshawCurtisNode N i) + ε ω i)
    have hg_int : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), Integrable (g i) P := fun i _ ↦
      ((integrable_const _).add (hε_int i)).const_mul _
    change ∫ ω, (∑ i : Fin (N + 1), g i ω) ∂P = _
    rw [MeasureTheory.integral_finsetSum Finset.univ hg_int]
    simp only [dotProduct, g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_add (integrable_const _) (hε_int i), integral_const,
      hε_zero i]
    simp
  have hsplit_dot :
      dotProduct (chebyshevSmootherVec N n x)
        (fun i ↦ f (Polynomial.Chebyshev.clenshawCurtisNode N i)) =
      dotProduct (chebyshevSmootherVec N n x)
        (fun i ↦ pStar.eval (Polynomial.Chebyshev.clenshawCurtisNode N i)) +
      dotProduct (chebyshevSmootherVec N n x)
        (fun i ↦ r (Polynomial.Chebyshev.clenshawCurtisNode N i)) := by
    simp only [dotProduct, hdecomp, mul_add, Finset.sum_add_distrib]
  rw [hint, hsplit_dot,
    chebyshevSmootherVec_dotProduct_poly hN (Nat.le_of_lt hn) hpStar x, hdecomp x]
  ring

/-- Uniform bias bound
$|\mathbb{E}[p_n(x)] - f(x)| \le \bigl(2\sqrt{n + 1}\sqrt{1 + 1/N} + 1\bigr) R_\infty$ for
$x \in [-1, 1]$ when $|r(z)| \le R_\infty$ on $[-1, 1]$. -/
theorem abs_bias_noisyChebtruncPoly_eval_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) (f : ℝ → ℝ)
    {ε : Ω → Fin (N + 1) → ℝ} (hε_int : ∀ i : Fin (N + 1), Integrable (fun ω ↦ ε ω i) P)
    (hε_zero : ∀ i : Fin (N + 1), ∫ ω, ε ω i ∂P = 0) {Y : Ω → Fin (N + 1) → ℝ}
    (hY : ∀ ω, Y ω = noisySamples N f (ε ω)) {pStar : ℝ[X]}
    (hpStar : pStar ∈ Polynomial.degreeLE ℝ n) (r : ℝ → ℝ)
    (hdecomp : ∀ z : ℝ, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(∫ ω, (noisyChebtruncPoly N n (Y ω)).eval x ∂P) - f x| ≤
      (2 * Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 + 1 / (N : ℝ)) + 1) * R_inf := by
  rw [bias_noisyChebtruncPoly_eval_eq hN hn f hε_int hε_zero hY hpStar r hdecomp x]
  let rVec : Fin (N + 1) → ℝ := fun i ↦ r (Polynomial.Chebyshev.clenshawCurtisNode N i)
  have hrVec_norm : ‖WithLp.toLp 2 rVec‖ ≤ Real.sqrt ((N : ℝ) + 1) * R_inf := by
    have hsq : ‖WithLp.toLp 2 rVec‖ ^ 2 ≤ (Real.sqrt ((N : ℝ) + 1) * R_inf) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ i : Fin (N + 1), ‖(WithLp.toLp 2 rVec).ofLp i‖ ^ 2)
          ≤ ∑ _i : Fin (N + 1), R_inf ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hnode : Polynomial.Chebyshev.clenshawCurtisNode N i ∈ Set.Icc (-1 : ℝ) 1 := by
              rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
              exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
            have hri : |rVec i| ≤ R_inf := hR _ hnode
            simp only [Real.norm_eq_abs, sq_abs]
            rw [← sq_abs (rVec i)]
            exact pow_le_pow_left₀ (abs_nonneg _) hri 2
        _ = ((N : ℝ) + 1) * R_inf ^ 2 := by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 rVec),
      mul_nonneg (Real.sqrt_nonneg ((N : ℝ) + 1)) hR0]
  have hcs : |dotProduct (chebyshevSmootherVec N n x) rVec| ≤
      ‖WithLp.toLp 2 (chebyshevSmootherVec N n x)‖ * ‖WithLp.toLp 2 rVec‖ := by
    have hinner : dotProduct (chebyshevSmootherVec N n x) rVec =
        inner ℝ (WithLp.toLp 2 (chebyshevSmootherVec N n x)) (WithLp.toLp 2 rVec) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    exact abs_real_inner_le_norm _ _
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_id :
      Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) + 1) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 + 1 / (N : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hNR.ne']
  have hprod_le : |dotProduct (chebyshevSmootherVec N n x) rVec| ≤
      2 * Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 + 1 / (N : ℝ)) * R_inf := by
    calc |dotProduct (chebyshevSmootherVec N n x) rVec|
        ≤ ‖WithLp.toLp 2 (chebyshevSmootherVec N n x)‖ * ‖WithLp.toLp 2 rVec‖ := hcs
      _ ≤ (2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) * (Real.sqrt ((N : ℝ) + 1) * R_inf) :=
          mul_le_mul (norm_chebyshevSmootherVec_le hN hn hx) hrVec_norm (norm_nonneg _)
            (by positivity)
      _ = 2 * (Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) + 1)) * R_inf := by ring
      _ = 2 * Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 + 1 / (N : ℝ)) * R_inf := by
          rw [hsqrt_id]; ring
  calc |dotProduct (chebyshevSmootherVec N n x) rVec - r x|
      ≤ |dotProduct (chebyshevSmootherVec N n x) rVec| + |r x| := abs_sub _ _
    _ ≤ 2 * Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 + 1 / (N : ℝ)) * R_inf + R_inf :=
        add_le_add hprod_le (hR x hx)
    _ = (2 * Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 + 1 / (N : ℝ)) + 1) * R_inf := by ring

end Papers.arxiv_2410_02317
