module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Carini, Isabella Furci, Sara
   Sommariva, "Sparse optimization for estimating the cross-power spectrum in linear inverse
   models : from theory to the application in brain connectivity", arXiv:2411.19225 (v1),
   https://arxiv.org/abs/2411.19225. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2411_19225.CrossPowerSpectrum
public import Papers.arxiv_2411_19225.SmartKronecker

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Two-Step Benchmark and FISTA One-Step Cross-Power Spectrum Estimation

This module formalizes Section 3 (`sec:fista`) of Carini, Furci, and Sommariva
(`arXiv:2411.19225v1`), proved under standard Lean axioms.

## Main declarations

- `card_fwdBlockMatrix_rows`, `card_fwdBlockMatrix_cols`,
  `kronecker_self_mulVec_eq_smartKronMulVec`, `fwdBlockMatrix_mulVec_sumElim_eq_smartKronMulVec`:
  dimensions ($2m^2 \times 2n^2$) of `fwdBlockMatrix` and its `smartKronMulVec` bridge.
- `tikhonovObj`, `tikhonovMatrix`, `posDef_tikhonovMatrix`, `tikhonovEstimate`,
  `isUniqueMin_tikhonovObj`, `twoStepTimeSeries`: Tikhonov inverse problem and unique minimizer.
- `segmentDFT`, `hammingWindow`, `windowPower`, `welchCrossPowerSpectrum`, `twoStepWelchEstimator`,
  `welchCrossPowerSpectrum_isHermitian`, `welchCrossPowerSpectrum_posSemidef`: Hamming-windowed
  Welch cross-power spectrum estimator with Hermitian and positive semidefinite guarantees.
- `l1Norm`, `oneStepSmoothObj`, `oneStepGrad`, `oneStepLassoObj`, `shrinkageOp`,
  `shrinkageOp_eq_cases`, `shrinkageOp_eq_posPart_sign`: one-step $\ell_1$-regularized objective,
  smooth gradient, and soft-thresholding shrinkage operator.
- `maxEigenvalue`, `dotProduct_mulVec_le_maxEigenvalue`, `exists_unit_eigenvector_maxEigenvalue`,
  `maxEigenvalue_fwdBlockMatrix_gram`, `oneStepLipschitz`, `hasLipschitzGrad_oneStepSmoothObj`,
  `oneStepLipschitz_sharp`: spectral formula and sharpness of $L = 2 [\lambda_{\max}(G^\top G)]^2$.
- `prop_shrinkage_operator_symm`, `prop_shrinkage_operator_antisymm`, `Alg1State`, `alg1Init`,
  `alg1Step`, `alg1Seq`, `alg1Run`, `alg1Step_smart_eq`, `alg1Seq_isSymm_antisymm`: symmetry and
  antisymmetry preservation under soft thresholding and throughout Algorithm 1.
- `proxGradStep_oneStepLasso_eq_shrinkage`, `fista_oneStepLasso_convergence`: equivalence with
  `TauCeti.fistaX` (`TauCeti.nesterovWeight`, $t_0 = 1$) and $O(1/k^2)$ convergence.
- `witness_oneStepLipschitz_pos`, `witness_nonvacuity`: non-vacuity witness on
  `witnessForwardMatrix`.

## Source correspondence

Corresponds to `template.tex` Section `\label{sec:fista}`:
`\eqref{eq:def_fwd_matrix}` (`fwdBlockMatrix`, `kronecker_self_mulVec_eq_smartKronMulVec`);
Section `\label{sec:two_step}` & `\eqref{eq:mne_onestep}` (`tikhonovObj`, `tikhonovEstimate`,
`isUniqueMin_tikhonovObj`, `twoStepTimeSeries`, `welchCrossPowerSpectrum`,
`twoStepWelchEstimator`); `\eqref{eq:l1_opt_pb}`–`\eqref{eq:def_L}` & Remark 3.1
(`oneStepSmoothObj`, `oneStepGrad`, `oneStepLassoObj`, `shrinkageOp`, `oneStepLipschitz`,
`hasLipschitzGrad_oneStepSmoothObj`, `oneStepLipschitz_sharp`); Proposition 3.1, Algorithm 1,
and Theorem 3.1
(`prop_shrinkage_operator_symm`, `prop_shrinkage_operator_antisymm`, `alg1Seq`, `alg1Run`,
`alg1Seq_isSymm_antisymm`, `fista_oneStepLasso_convergence`).

## Formalization Notes

None. Algorithm 1 initializes $t_0 = 0$ (so $t_1 = 1$ and $(t_0 - 1)/t_1 = -1$) with guard
$k \le K$ and $e \le \varepsilon$; `alg1Seq` and `alg1Run` follow the algorithm verbatim and
Theorem 3.1 (`alg1Seq_isSymm_antisymm`) holds verbatim for $t_0 = 0$, while
`fista_oneStepLasso_convergence` uses `TauCeti.nesterovWeight` with $t_0 = 1$.
-/

@[expose] public section

namespace PaperLib
end PaperLib

open PaperLib
open scoped ComplexOrder Kronecker Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19225

/-! ### 1. Forward Block Matrix Dimensions and Smart Kronecker Bridge -/

section ForwardMatrixBridge

private lemma card_sum_prod_self (ι : Type*) [Fintype ι] :
    Fintype.card ((ι × ι) ⊕ (ι × ι)) = 2 * (Fintype.card ι) ^ 2 := by
  rw [Fintype.card_sum, Fintype.card_prod]; ring

/-- Row dimension cardinality $2 m^2$ of `fwdBlockMatrix G` for $G \in \mathbb{R}^{m \times n}$. -/
theorem card_fwdBlockMatrix_rows (m : ℕ) :
    Fintype.card ((Fin m × Fin m) ⊕ (Fin m × Fin m)) = 2 * m ^ 2 := by
  simpa only [Fintype.card_fin] using card_sum_prod_self (Fin m)

/-- Column dimension cardinality $2 n^2$ of `fwdBlockMatrix G`. -/
theorem card_fwdBlockMatrix_cols (n : ℕ) :
    Fintype.card ((Fin n × Fin n) ⊕ (Fin n × Fin n)) = 2 * n ^ 2 := by
  simpa only [Fintype.card_fin] using card_sum_prod_self (Fin n)

/-- Bridge between `(G ⊗ₖ G) *ᵥ v` on product coordinates and `smartKronMulVec`. -/
theorem kronecker_self_mulVec_eq_smartKronMulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (v : Fin n × Fin n → R) :
    (G ⊗ₖ G) *ᵥ v = (smartKronMulVec G (v ∘ finProdFinEquiv.symm)) ∘ finProdFinEquiv := by
  rw [smartKronMulVec_eq_mulVec, flatKron_mulVec]
  have hv : (v ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = v := by ext p; simp
  rw [hv]; ext p; simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Bridge between `(Gᵀ ⊗ₖ Gᵀ) *ᵥ w` on product coordinates and `smartKronMulVec Gᵀ`. -/
theorem kronecker_transpose_mulVec_eq_smartKronMulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (w : Fin m × Fin m → R) :
    (Gᵀ ⊗ₖ Gᵀ) *ᵥ w = (smartKronMulVec Gᵀ (w ∘ finProdFinEquiv.symm)) ∘ finProdFinEquiv :=
  kronecker_self_mulVec_eq_smartKronMulVec Gᵀ w

/-- Bridge between `(G ⊗ₖ G)ᵀ *ᵥ w` on product coordinates and `smartKronMulVec Gᵀ`. -/
theorem transpose_kronecker_self_mulVec_eq_smartKronMulVec {m n : ℕ} {R : Type*} [Semiring R]
    (G : Matrix (Fin m) (Fin n) R) (w : Fin m × Fin m → R) :
    (G ⊗ₖ G)ᵀ *ᵥ w = (smartKronMulVec Gᵀ (w ∘ finProdFinEquiv.symm)) ∘ finProdFinEquiv := by
  rw [Matrix.transpose_kronecker]; exact kronecker_transpose_mulVec_eq_smartKronMulVec G w

/-- Matrix-vector action of `fwdBlockMatrix G` on stacked blocks via `smartKronMulVec`. -/
theorem fwdBlockMatrix_mulVec_sumElim_eq_smartKronMulVec {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (v₁ v₂ : Fin n × Fin n → ℝ) :
    fwdBlockMatrix G *ᵥ Sum.elim v₁ v₂ =
      Sum.elim ((smartKronMulVec G (v₁ ∘ finProdFinEquiv.symm)) ∘ finProdFinEquiv)
        ((smartKronMulVec G (v₂ ∘ finProdFinEquiv.symm)) ∘ finProdFinEquiv) := by
  rw [fwdBlockMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    kronecker_self_mulVec_eq_smartKronMulVec]

/-- Matrix-vector action of `(fwdBlockMatrix G)ᵀ` on stacked blocks via `smartKronMulVec Gᵀ`. -/
theorem transpose_fwdBlockMatrix_mulVec_sumElim_eq_smartKronMulVec {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (w₁ w₂ : Fin m × Fin m → ℝ) :
    (fwdBlockMatrix G)ᵀ *ᵥ Sum.elim w₁ w₂ =
      Sum.elim ((smartKronMulVec Gᵀ (w₁ ∘ finProdFinEquiv.symm)) ∘ finProdFinEquiv)
        ((smartKronMulVec Gᵀ (w₂ ∘ finProdFinEquiv.symm)) ∘ finProdFinEquiv) := by
  rw [fwdBlockMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    transpose_kronecker_self_mulVec_eq_smartKronMulVec]

end ForwardMatrixBridge

/-! ### 2. Classical Two-Step Benchmark (Tikhonov & Welch) -/

section TikhonovBenchmark

/-- Tikhonov regularized least-squares objective $\|G x - y\|_2^2 + \lambda \|x\|_2^2$. -/
noncomputable def tikhonovObj {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (y : EuclideanSpace ℝ ι₂) (lam : ℝ) (x : EuclideanSpace ℝ ι₁) : ℝ :=
  ‖WithLp.toLp 2 (G *ᵥ x.ofLp) - y‖ ^ 2 + lam * ‖x‖ ^ 2

/-- Definitional equality for `tikhonovObj`. -/
lemma tikhonovObj_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (y : EuclideanSpace ℝ ι₂) (lam : ℝ) :
    tikhonovObj G y lam =
      fun x : EuclideanSpace ℝ ι₁ ↦ ‖WithLp.toLp 2 (G *ᵥ x.ofLp) - y‖ ^ 2 + lam * ‖x‖ ^ 2 := rfl

/-- Evaluation formula for `tikhonovObj`. -/
@[simp, grind =]
lemma tikhonovObj_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (y : EuclideanSpace ℝ ι₂) (lam : ℝ) (x : EuclideanSpace ℝ ι₁) :
    tikhonovObj G y lam x = ‖WithLp.toLp 2 (G *ᵥ x.ofLp) - y‖ ^ 2 + lam * ‖x‖ ^ 2 := rfl

/-- Normal matrix $G^\top G + \lambda I$ for the Tikhonov regularized inverse problem. -/
def tikhonovMatrix {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (lam : ℝ) : Matrix ι₁ ι₁ ℝ := Gᵀ * G + lam • 1

/-- Definitional equality for `tikhonovMatrix`. -/
lemma tikhonovMatrix_def {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (lam : ℝ) : tikhonovMatrix G lam = Gᵀ * G + lam • 1 := rfl

/-- For $\lambda > 0$, the Tikhonov normal matrix $G^\top G + \lambda I$ is positive definite. -/
theorem posDef_tikhonovMatrix {ι₁ ι₂ : Type*} [Finite ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) {lam : ℝ} (hlam : 0 < lam) : (tikhonovMatrix G lam).PosDef := by
  have hgram : (Gᵀ * G).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self G
  rw [tikhonovMatrix_def]; exact Matrix.PosDef.posSemidef_add hgram (Matrix.PosDef.one.smul hlam)

/-- Closed-form Tikhonov estimator $(G^\top G + \lambda I)^{-1} G^\top y$. -/
noncomputable def tikhonovEstimate {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (y : EuclideanSpace ℝ ι₂) (lam : ℝ) : EuclideanSpace ℝ ι₁ :=
  WithLp.toLp 2 ((tikhonovMatrix G lam)⁻¹ *ᵥ (Gᵀ *ᵥ y.ofLp))

/-- Definitional equality for `tikhonovEstimate`. -/
lemma tikhonovEstimate_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (y : EuclideanSpace ℝ ι₂) (lam : ℝ) :
    tikhonovEstimate G y lam = WithLp.toLp 2 ((tikhonovMatrix G lam)⁻¹ *ᵥ (Gᵀ *ᵥ y.ofLp)) := rfl

/-- Exact quadratic expansion of `tikhonovObj` around `tikhonovEstimate` for $0 < \lambda$. -/
theorem tikhonovObj_eq_add_norm_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (y : EuclideanSpace ℝ ι₂) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι₁) :
    tikhonovObj G y lam x = tikhonovObj G y lam (tikhonovEstimate G y lam) +
      ‖WithLp.toLp 2 (G *ᵥ (x - tikhonovEstimate G y lam).ofLp)‖ ^ 2 +
      lam * ‖x - tikhonovEstimate G y lam‖ ^ 2 := by
  set xStar := tikhonovEstimate G y lam; set d := x - xStar
  have hx : x = xStar + d := by simp [d]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_tikhonovMatrix G hlam).isUnit
  have hnormal : tikhonovMatrix G lam *ᵥ xStar.ofLp = Gᵀ *ᵥ y.ofLp := by
    dsimp only [xStar]; rw [tikhonovEstimate_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hgrad0 : Gᵀ *ᵥ (G *ᵥ xStar.ofLp - y.ofLp) + lam • xStar.ofLp = 0 := by
    have h1 : tikhonovMatrix G lam *ᵥ xStar.ofLp = Gᵀ *ᵥ (G *ᵥ xStar.ofLp) + lam • xStar.ofLp := by
      rw [tikhonovMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [h1] at hnormal; rw [Matrix.mulVec_sub]; ext i; have hi := congrFun hnormal i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have hcross : ⟪WithLp.toLp 2 (G *ᵥ xStar.ofLp) - y, WithLp.toLp 2 (G *ᵥ d.ofLp)⟫ +
      lam * ⟪xStar, d⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    have hdot1 : (WithLp.toLp 2 (G *ᵥ d.ofLp)).ofLp ⬝ᵥ (WithLp.toLp 2 (G *ᵥ xStar.ofLp) - y).ofLp =
        d.ofLp ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ xStar.ofLp - y.ofLp)) := by
      rw [WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]; rfl
    have hdot2 : lam * (d.ofLp ⬝ᵥ xStar.ofLp) = d.ofLp ⬝ᵥ (lam • xStar.ofLp) := by
      rw [dotProduct_smul, smul_eq_mul]
    rw [hdot1, hdot2, ← dotProduct_add, hgrad0, dotProduct_zero]
  have hres : WithLp.toLp 2 (G *ᵥ x.ofLp) - y =
      (WithLp.toLp 2 (G *ᵥ xStar.ofLp) - y) + WithLp.toLp 2 (G *ᵥ d.ofLp) := by
    ext i; have hmul : G *ᵥ x.ofLp = G *ᵥ xStar.ofLp + G *ᵥ d.ofLp := by
      rw [hx, WithLp.ofLp_add, Matrix.mulVec_add]
    simp [hmul]; ring
  have hx_norm : ‖x‖ ^ 2 = ‖xStar‖ ^ 2 + 2 * ⟪xStar, d⟫ + ‖d‖ ^ 2 := by
    conv_lhs => rw [hx, norm_add_sq_real]
  rw [tikhonovObj_apply, hres, norm_add_sq_real, hx_norm, tikhonovObj_apply]; linarith

/-- Strict global optimality of `tikhonovEstimate` for $0 < \lambda$ at every distinct point. -/
theorem tikhonovObj_tikhonovEstimate_lt {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] (G : Matrix ι₂ ι₁ ℝ) (y : EuclideanSpace ℝ ι₂) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι₁} (hx : x ≠ tikhonovEstimate G y lam) :
    tikhonovObj G y lam (tikhonovEstimate G y lam) < tikhonovObj G y lam x := by
  rw [tikhonovObj_eq_add_norm_sq G y hlam x]
  have hpos := mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))
  have hsq : 0 ≤ ‖WithLp.toLp 2 (G *ᵥ (x - tikhonovEstimate G y lam).ofLp)‖ ^ 2 := sq_nonneg _
  linarith

/-- Exact global optimality and uniqueness characterization of `tikhonovEstimate` ($0 < \lambda$).
-/
theorem isUniqueMin_tikhonovObj {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (y : EuclideanSpace ℝ ι₂) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι₁) :
    (∀ x' : EuclideanSpace ℝ ι₁, tikhonovObj G y lam x ≤ tikhonovObj G y lam x') ↔
      x = tikhonovEstimate G y lam := by
  refine ⟨fun hmin ↦ ?_, fun h x' ↦ ?_⟩
  · by_contra hne
    linarith [tikhonovObj_tikhonovEstimate_lt G y hlam hne, hmin (tikhonovEstimate G y lam)]
  · subst h; rw [tikhonovObj_eq_add_norm_sq G y hlam x']
    have h1 : 0 ≤ ‖WithLp.toLp 2 (G *ᵥ (x' - tikhonovEstimate G y lam).ofLp)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ lam * ‖x' - tikhonovEstimate G y lam‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    linarith

/-- Step 1 reconstructed source time series
$t \mapsto \arg\min_x (\|G x - y(t)\|_2^2 + \lambda \|x\|_2^2)$. -/
noncomputable def twoStepTimeSeries {ι₁ ι₂ T : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (y : T → EuclideanSpace ℝ ι₂) (lam : ℝ) (t : T) :
    EuclideanSpace ℝ ι₁ := tikhonovEstimate G (y t) lam

/-- Definitional equality for `twoStepTimeSeries`. -/
lemma twoStepTimeSeries_def {ι₁ ι₂ T : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (y : T → EuclideanSpace ℝ ι₂) (lam : ℝ) (t : T) :
    twoStepTimeSeries G y lam t = tikhonovEstimate G (y t) lam := rfl

end TikhonovBenchmark

section WelchEstimator

/-- Windowed segment discrete Fourier transform
$\hat{x}^{(p)}(f) = \frac{1}{L} \sum_{\tau=0}^{L-1} x^{(p)}(\tau) w(\tau) e^{-2\pi i \tau f / L}$.
-/
noncomputable def segmentDFT {ι : Type*} (L : ℕ) (w : Fin L → ℝ) (xSeg : Fin L → (ι → ℝ))
    (f : ℝ) (j : ι) : ℂ :=
  (1 / (L : ℂ)) * ∑ τ : Fin L, (xSeg τ j : ℂ) * (w τ : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (τ : ℕ) * f / (L : ℂ))

/-- Definitional equality for `segmentDFT`. -/
lemma segmentDFT_def {ι : Type*} (L : ℕ) (w : Fin L → ℝ) (xSeg : Fin L → (ι → ℝ)) (f : ℝ) :
    segmentDFT L w xSeg f = fun j ↦ (1 / (L : ℂ)) * ∑ τ : Fin L, (xSeg τ j : ℂ) * (w τ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (τ : ℕ) * f / (L : ℂ)) := rfl

/-- Entrywise evaluation of `segmentDFT`. -/
@[simp, grind =]
lemma segmentDFT_apply {ι : Type*} (L : ℕ) (w : Fin L → ℝ) (xSeg : Fin L → (ι → ℝ)) (f : ℝ)
    (j : ι) : segmentDFT L w xSeg f j = (1 / (L : ℂ)) * ∑ τ : Fin L, (xSeg τ j : ℂ) * (w τ : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (τ : ℕ) * f / (L : ℂ)) := rfl

/-- Symmetric Hamming window of length $L$: $1$ for $L \le 1$, and
$0.54 - 0.46 \cos(2\pi \tau / (L - 1))$ for $L \ge 2$. -/
noncomputable def hammingWindow (L : ℕ) (τ : Fin L) : ℝ :=
  if L ≤ 1 then 1 else (27 / 50 : ℝ) - (23 / 50 : ℝ) * Real.cos (2 * Real.pi * τ / ((L : ℝ) - 1))

/-- Definitional equality for `hammingWindow`. -/
lemma hammingWindow_def (L : ℕ) (τ : Fin L) :
    hammingWindow L τ = if L ≤ 1 then 1 else
      (27 / 50 : ℝ) - (23 / 50 : ℝ) * Real.cos (2 * Real.pi * τ / ((L : ℝ) - 1)) := rfl

/-- Every entry of the Hamming window is strictly positive. -/
theorem hammingWindow_pos (L : ℕ) (τ : Fin L) : 0 < hammingWindow L τ := by
  rw [hammingWindow_def]; split_ifs
  · norm_num
  · linarith [Real.cos_le_one (2 * Real.pi * τ / ((L : ℝ) - 1))]

/-- Mean squared window power $W = \frac{1}{L} \sum_{\tau=0}^{L-1} w(\tau)^2$. -/
noncomputable def windowPower (L : ℕ) (w : Fin L → ℝ) : ℝ := (1 / (L : ℝ)) * ∑ τ : Fin L, w τ ^ 2

/-- Definitional equality for `windowPower`. -/
lemma windowPower_def (L : ℕ) (w : Fin L → ℝ) :
    windowPower L w = (1 / (L : ℝ)) * ∑ τ : Fin L, w τ ^ 2 := rfl

/-- Mean squared window power is always nonnegative. -/
theorem windowPower_nonneg (L : ℕ) (w : Fin L → ℝ) : 0 ≤ windowPower L w :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For any positive segment length $0 < L$, the Hamming window has strictly positive power. -/
theorem windowPower_hammingWindow_pos {L : ℕ} (hL : 0 < L) :
    0 < windowPower L (hammingWindow L) := by
  rw [windowPower_def]
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hL))
    (Finset.sum_pos (fun τ _ ↦ sq_pos_of_pos (hammingWindow_pos L τ)) ⟨⟨0, hL⟩, Finset.mem_univ _⟩)

/-- Welch cross-power spectrum estimator
$S(f) = \frac{L}{P W} \sum_{p=1}^P \hat{x}^{(p)}(f) \hat{x}^{(p)}(f)^H$. -/
noncomputable def welchCrossPowerSpectrum {ι : Type*} (L P : ℕ) (w : Fin L → ℝ)
    (xSeg : Fin P → Fin L → (ι → ℝ)) (f : ℝ) : Matrix ι ι ℂ :=
  (((L : ℝ) / ((P : ℝ) * windowPower L w) : ℝ) : ℂ) •
    ∑ p : Fin P, Matrix.vecMulVec (segmentDFT L w (xSeg p) f) (star (segmentDFT L w (xSeg p) f))

/-- Definitional equality for `welchCrossPowerSpectrum`. -/
lemma welchCrossPowerSpectrum_def {ι : Type*} (L P : ℕ) (w : Fin L → ℝ)
    (xSeg : Fin P → Fin L → (ι → ℝ)) (f : ℝ) :
    welchCrossPowerSpectrum L P w xSeg f =
      (((L : ℝ) / ((P : ℝ) * windowPower L w) : ℝ) : ℂ) • ∑ p : Fin P,
        Matrix.vecMulVec (segmentDFT L w (xSeg p) f) (star (segmentDFT L w (xSeg p) f)) := rfl

/-- Entrywise evaluation of `welchCrossPowerSpectrum`. -/
@[simp, grind =]
lemma welchCrossPowerSpectrum_apply {ι : Type*} (L P : ℕ) (w : Fin L → ℝ)
    (xSeg : Fin P → Fin L → (ι → ℝ)) (f : ℝ) (j k : ι) :
    welchCrossPowerSpectrum L P w xSeg f j k =
      (((L : ℝ) / ((P : ℝ) * windowPower L w) : ℝ) : ℂ) *
        ∑ p : Fin P, segmentDFT L w (xSeg p) f j * star (segmentDFT L w (xSeg p) f k) := by
  rw [welchCrossPowerSpectrum_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl

/-- Welch's cross-power spectrum estimator is always Hermitian. -/
theorem welchCrossPowerSpectrum_isHermitian {ι : Type*} [Finite ι] (L P : ℕ) (w : Fin L → ℝ)
    (xSeg : Fin P → Fin L → (ι → ℝ)) (f : ℝ) :
    (welchCrossPowerSpectrum L P w xSeg f).IsHermitian := by
  rw [welchCrossPowerSpectrum_def]
  have hsum : (∑ p : Fin P, Matrix.vecMulVec (segmentDFT L w (xSeg p) f)
      (star (segmentDFT L w (xSeg p) f))).IsHermitian :=
    (Matrix.posSemidef_sum Finset.univ fun p _ ↦
      Matrix.posSemidef_vecMulVec_self_star (segmentDFT L w (xSeg p) f)).isHermitian
  have hsc : IsSelfAdjoint (((L : ℝ) / ((P : ℝ) * windowPower L w) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  exact hsc.smul hsum

/-- For $0 < L$, $0 < P$, and $0 < W$, Welch's cross-power spectrum estimator is positive
semidefinite. -/
theorem welchCrossPowerSpectrum_posSemidef {ι : Type*} [Finite ι] (L P : ℕ) (hL : 0 < L)
    (hP : 0 < P) {w : Fin L → ℝ} (hW : 0 < windowPower L w)
    (xSeg : Fin P → Fin L → (ι → ℝ)) (f : ℝ) :
    (welchCrossPowerSpectrum L P w xSeg f).PosSemidef := by
  rw [welchCrossPowerSpectrum_def]
  have hsum := Matrix.posSemidef_sum Finset.univ fun p : Fin P ↦ fun _ ↦
    Matrix.posSemidef_vecMulVec_self_star (segmentDFT L w (xSeg p) f)
  have hc_real : 0 ≤ (L : ℝ) / ((P : ℝ) * windowPower L w) :=
    div_nonneg (Nat.cast_pos.mpr hL).le (mul_nonneg (Nat.cast_pos.mpr hP).le hW.le)
  exact hsum.smul (RCLike.nonneg_iff.mpr
    ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hc_real,
      Complex.ofReal_im ((L : ℝ) / ((P : ℝ) * windowPower L w))⟩)

/-- Full two-step Welch estimator: Tikhonov source reconstruction followed by Welch estimation. -/
noncomputable def twoStepWelchEstimator {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (L P : ℕ) (w : Fin L → ℝ)
    (ySeg : Fin P → Fin L → EuclideanSpace ℝ ι₂) (lam f : ℝ) : Matrix ι₁ ι₁ ℂ :=
  welchCrossPowerSpectrum L P w (fun p τ ↦ (twoStepTimeSeries G (ySeg p) lam τ).ofLp) f

/-- Definitional equality for `twoStepWelchEstimator`. -/
lemma twoStepWelchEstimator_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (G : Matrix ι₂ ι₁ ℝ) (L P : ℕ) (w : Fin L → ℝ)
    (ySeg : Fin P → Fin L → EuclideanSpace ℝ ι₂) (lam f : ℝ) :
    twoStepWelchEstimator G L P w ySeg lam f =
      welchCrossPowerSpectrum L P w (fun p τ ↦ (twoStepTimeSeries G (ySeg p) lam τ).ofLp) f := rfl

/-- The two-step Welch estimator matrix is Hermitian. -/
theorem twoStepWelchEstimator_isHermitian {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] (G : Matrix ι₂ ι₁ ℝ) (L P : ℕ) (w : Fin L → ℝ)
    (ySeg : Fin P → Fin L → EuclideanSpace ℝ ι₂) (lam f : ℝ) :
    (twoStepWelchEstimator G L P w ySeg lam f).IsHermitian :=
  welchCrossPowerSpectrum_isHermitian L P w _ f

/-- For $0 < L$, $0 < P$, and $0 < W$, the two-step Welch estimator is positive semidefinite. -/
theorem twoStepWelchEstimator_posSemidef {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] (G : Matrix ι₂ ι₁ ℝ) (L P : ℕ) (hL : 0 < L) (hP : 0 < P)
    {w : Fin L → ℝ} (hW : 0 < windowPower L w)
    (ySeg : Fin P → Fin L → EuclideanSpace ℝ ι₂) (lam f : ℝ) :
    (twoStepWelchEstimator G L P w ySeg lam f).PosSemidef :=
  welchCrossPowerSpectrum_posSemidef L P hL hP hW _ f

end WelchEstimator

/-! ### 3. One-Step L1 Problem, Shrinkage Operator, and Lipschitz Constant -/

section OneStepObjectivesAndShrinkage

variable {ι ι₁ ι₂ : Type*}

/-- Euclidean $\ell_1$ norm $\|v\|_1 = \sum_i |v_i|$ on `EuclideanSpace ℝ ι`. -/
def l1Norm [Fintype ι] (v : EuclideanSpace ℝ ι) : ℝ := ∑ i : ι, |v i|

/-- Definitional equality for `l1Norm`. -/
lemma l1Norm_def [Fintype ι] (v : EuclideanSpace ℝ ι) : l1Norm v = ∑ i : ι, |v i| := rfl

/-- `l1Norm` is always nonnegative. -/
theorem l1Norm_nonneg [Fintype ι] (v : EuclideanSpace ℝ ι) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Norm` vanishes at `0`. -/
@[simp, grind =]
theorem l1Norm_zero [Fintype ι] : l1Norm (0 : EuclideanSpace ℝ ι) = 0 := by simp [l1Norm_def]

/-- `l1Norm` is even: `l1Norm (-v) = l1Norm v`. -/
@[simp, grind =]
theorem l1Norm_neg [Fintype ι] (v : EuclideanSpace ℝ ι) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm_def, abs_neg]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Nonnegative homogeneity of `l1Norm`. -/
theorem l1Norm_smul_of_nonneg [Fintype ι] {a : ℝ} (ha : 0 ≤ a) (v : EuclideanSpace ℝ ι) :
    l1Norm (a • v) = a * l1Norm v := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, Finset.mul_sum]

/-- `l1Norm` is continuous on `EuclideanSpace ℝ ι`. -/
@[continuity, fun_prop]
theorem continuous_l1Norm [Fintype ι] : Continuous (l1Norm : EuclideanSpace ℝ ι → ℝ) := by
  rw [show (l1Norm : EuclideanSpace ℝ ι → ℝ) = fun v ↦ ∑ i : ι, |v i| from funext l1Norm_def]
  fun_prop

/-- `l1Norm` is globally convex on `EuclideanSpace ℝ ι`. -/
theorem convexOn_l1Norm [Fintype ι] : ConvexOn ℝ Set.univ (l1Norm : EuclideanSpace ℝ ι → ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩; simp only [smul_eq_mul]
  exact (l1Norm_add_le (a • u) (b • v)).trans_eq
    (by rw [l1Norm_smul_of_nonneg ha, l1Norm_smul_of_nonneg hb])

section OneStepObjs

variable [Fintype ι₁] [Fintype ι₂] (G : Matrix ι₂ ι₁ ℝ)
  (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂)))

/-- Smooth quadratic data-fidelity objective $f(s) = \|\mathcal{G} s - b\|_2^2$. -/
noncomputable def oneStepSmoothObj (s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) : ℝ :=
  ‖WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp - b.ofLp)‖ ^ 2

/-- Definitional equality for `oneStepSmoothObj`. -/
lemma oneStepSmoothObj_def : oneStepSmoothObj G b =
    fun s ↦ ‖WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp - b.ofLp)‖ ^ 2 := rfl

/-- Evaluation formula for `oneStepSmoothObj`. -/
@[simp, grind =]
lemma oneStepSmoothObj_apply (s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) :
    oneStepSmoothObj G b s = ‖WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp - b.ofLp)‖ ^ 2 := rfl

/-- `oneStepSmoothObj` equals twice `Optimization.leastSquaresObj` applied to `fwdBlockMatrix G`.
-/
theorem oneStepSmoothObj_eq_two_mul_leastSquaresObj [DecidableEq ι₁]
    (s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) :
    oneStepSmoothObj G b s =
      2 * Optimization.leastSquaresObj
        (fwdBlockMatrix G).toEuclideanLin.toContinuousLinearMap b s := by
  classical
  rw [oneStepSmoothObj_apply, Optimization.leastSquaresObj_apply]
  have hsub : WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp - b.ofLp) =
      (fwdBlockMatrix G).toEuclideanLin.toContinuousLinearMap s - b := by ext p; rfl
  rw [hsub]; ring

/-- Gradient of `oneStepSmoothObj`, namely $\nabla f(s) = 2 \mathcal{G}^\top (\mathcal{G} s - b)$.
-/
noncomputable def oneStepGrad (s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) :
    EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)) :=
  WithLp.toLp 2 ((2 : ℝ) • ((fwdBlockMatrix G)ᵀ *ᵥ (fwdBlockMatrix G *ᵥ s.ofLp - b.ofLp)))

/-- Definitional equality for `oneStepGrad`. -/
lemma oneStepGrad_def : oneStepGrad G b = fun s ↦
    WithLp.toLp 2 ((2 : ℝ) • ((fwdBlockMatrix G)ᵀ *ᵥ (fwdBlockMatrix G *ᵥ s.ofLp - b.ofLp))) := rfl

/-- Coordinate evaluation of `oneStepGrad`. -/
@[simp, grind =]
lemma oneStepGrad_apply (s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)))
    (p : (ι₁ × ι₁) ⊕ (ι₁ × ι₁)) :
    oneStepGrad G b s p =
      2 * ((fwdBlockMatrix G)ᵀ *ᵥ (fwdBlockMatrix G *ᵥ s.ofLp - b.ofLp)) p := rfl

/-- Full one-step $\ell_1$-regularized objective $\|\mathcal{G} s - b\|_2^2 + \lambda \|s\|_1$. -/
noncomputable def oneStepLassoObj (lam : ℝ) (s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) : ℝ :=
  oneStepSmoothObj G b s + lam * l1Norm s

/-- Definitional equality for `oneStepLassoObj`. -/
lemma oneStepLassoObj_def (lam : ℝ) :
    oneStepLassoObj G b lam = fun s ↦ oneStepSmoothObj G b s + lam * l1Norm s := rfl

/-- Evaluation formula for `oneStepLassoObj`. -/
@[simp, grind =]
lemma oneStepLassoObj_apply (lam : ℝ) (s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) :
    oneStepLassoObj G b lam s = oneStepSmoothObj G b s + lam * l1Norm s := rfl

end OneStepObjs

/-- Coordinatewise soft-thresholding shrinkage operator $\mathcal{T}_\alpha$. -/
noncomputable def shrinkageOp (α : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  EuclideanSpace.softThreshold α x

/-- Definitional equality for `shrinkageOp`. -/
lemma shrinkageOp_def (α : ℝ) (x : EuclideanSpace ℝ ι) :
    shrinkageOp α x = EuclideanSpace.softThreshold α x := rfl

/-- Coordinatewise evaluation of `shrinkageOp`. -/
@[simp, grind =]
lemma shrinkageOp_apply (α : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    shrinkageOp α x i = Real.softThreshold α (x i) := by
  rw [shrinkageOp_def, EuclideanSpace.softThreshold_apply]

/-- Piecewise three-branch formula for `shrinkageOp` when $0 \le \alpha$. -/
theorem shrinkageOp_eq_cases {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ ι) (i : ι) :
    (x i ≥ α → shrinkageOp α x i = x i - α) ∧ (|x i| ≤ α → shrinkageOp α x i = 0) ∧
      (x i ≤ -α → shrinkageOp α x i = x i + α) :=
  ⟨fun hge ↦ by rw [shrinkageOp_apply, Real.softThreshold_of_ge hα hge],
   fun habs ↦ by rw [shrinkageOp_apply, Real.softThreshold_of_abs_le habs],
   fun hle ↦ by rw [shrinkageOp_apply, Real.softThreshold_of_le_neg hα hle]⟩

/-- Equivalent positive-part and sign formula
$\mathcal{T}_\alpha(x)_i = \max(|x_i| - \alpha, 0)\, \mathrm{sign}(x_i)$ for $0 \le \alpha$. -/
theorem shrinkageOp_eq_posPart_sign {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ ι) (i : ι) :
    shrinkageOp α x i = max (|x i| - α) 0 * Real.sign (x i) := by
  rcases le_or_gt |x i| α with habs | habs
  · rw [shrinkageOp_apply, Real.softThreshold_of_abs_le habs, max_eq_right (by linarith), zero_mul]
  · rcases lt_abs.mp habs with hpos | hneg
    · have hx_pos : 0 < x i := by linarith
      rw [shrinkageOp_apply, Real.softThreshold_of_ge hα hpos.le, Real.sign_of_pos hx_pos, mul_one,
        abs_of_pos hx_pos, max_eq_left (by linarith)]
    · have hx_neg : x i < 0 := by linarith
      rw [shrinkageOp_apply, Real.softThreshold_of_le_neg hα (by linarith),
        Real.sign_of_neg hx_neg, abs_of_neg hx_neg, max_eq_left (by linarith)]; ring

end OneStepObjectivesAndShrinkage

section SpectralLipschitz

/-- Any real Gram matrix $G^\top G$ is Hermitian. -/
theorem isHermitian_transpose_mul_self {ι₁ ι₂ : Type*} [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) : (Gᵀ * G).IsHermitian := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_self G

/-- Any real Gram matrix $G^\top G$ is positive semidefinite. -/
theorem posSemidef_transpose_mul_self {ι₁ ι₂ : Type*} [Finite ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) : (Gᵀ * G).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self G

/-- Largest eigenvalue $\lambda_{\max}(H)$ of a real Hermitian matrix $H$ on a nonempty finite
index type. -/
noncomputable def maxEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Definitional equality for `maxEigenvalue`. -/
lemma maxEigenvalue_def {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    maxEigenvalue hH = Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues := rfl

/-- Every eigenvalue of a Hermitian matrix is bounded above by `maxEigenvalue`. -/
theorem eigenvalues_le_maxEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (i : ι) : hH.eigenvalues i ≤ maxEigenvalue hH :=
  Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)

/-- If $H$ is positive semidefinite, then `0 ≤ maxEigenvalue hH`. -/
theorem maxEigenvalue_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (hpsd : H.PosSemidef) : 0 ≤ maxEigenvalue hH := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hpsd.eigenvalues_nonneg i).trans (eigenvalues_le_maxEigenvalue hH i)

private lemma toEuclideanLin_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (i : ι) :
    H.toEuclideanLin (hH.eigenvectorBasis i) = (hH.eigenvalues i) • (hH.eigenvectorBasis i) := by
  rw [Matrix.toLpLin_apply, hH.mulVec_eigenvectorBasis i]; rfl

private lemma rayleigh_le_of_orthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (ob : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (ev : κ → ℝ)
    (heig : ∀ k : κ, H.toEuclideanLin (ob k) = ev k • ob k) {M : ℝ} (hM : ∀ k : κ, ev k ≤ M)
    (x : ι → ℝ) : x ⬝ᵥ (H *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hv_sum : v = ∑ k : κ, ob.repr v k • ob k := (ob.sum_repr v).symm
  have hHv : H.toEuclideanLin v = ∑ k : κ, (ob.repr v k * ev k) • ob k := by
    conv_lhs => rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, heig k, smul_smul]
  have hdot_eq : x ⬝ᵥ (H *ᵥ x) = ∑ k : κ, ev k * (ob.repr v k) ^ 2 := by
    have hinner : x ⬝ᵥ (H *ᵥ x) = ⟪v, H.toEuclideanLin v⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [hinner, hHv, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [real_inner_smul_right, ob.repr_apply_apply, real_inner_comm]; ring
  have hnorm_eq : x ⬝ᵥ x = ∑ k : κ, (ob.repr v k) ^ 2 := by
    have h1 : x ⬝ᵥ x = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq, v]
    exact h1.trans (Eq.symm (by simpa only [ob.repr_apply_apply] using ob.sum_sq_inner_right v))
  rw [hdot_eq, hnorm_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hM k) (sq_nonneg _)

/-- Rayleigh quotient upper bound $x^\top H x \le \lambda_{\max}(H) (x^\top x)$ for every real
Hermitian matrix $H$. -/
theorem dotProduct_mulVec_le_maxEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (H *ᵥ x) ≤ maxEigenvalue hH * (x ⬝ᵥ x) :=
  rayleigh_le_of_orthonormalBasis hH.eigenvectorBasis hH.eigenvalues
    (toEuclideanLin_eigenvectorBasis hH) (eigenvalues_le_maxEigenvalue hH) x

/-- Operator norm bound $\|H x\|_2 \le \lambda_{\max}(H) \|x\|_2$ for positive semidefinite
matrices $H$. -/
theorem norm_toEuclideanLin_le_maxEigenvalue_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (hpsd : H.PosSemidef)
    (v : EuclideanSpace ℝ ι) : ‖H.toEuclideanLin v‖ ≤ maxEigenvalue hH * ‖v‖ := by
  let b := hH.eigenvectorBasis
  have hv_sum : v = ∑ i : ι, b.repr v i • b i := (b.sum_repr v).symm
  have hHv : H.toEuclideanLin v = ∑ i : ι, (hH.eigenvalues i * b.repr v i) • b i := by
    conv_lhs => rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, toEuclideanLin_eigenvectorBasis hH i, smul_smul, mul_comm]
  have hsq : ‖H.toEuclideanLin v‖ ^ 2 = ∑ i : ι, (hH.eigenvalues i * b.repr v i) ^ 2 := by
    rw [hHv, ← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, b.inner_eq_one, mul_one]
    · intro j _ hji; rw [real_inner_smul_right, b.inner_eq_zero hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : ι, (b.repr v i) ^ 2 := by
    simpa only [b.repr_apply_apply] using (b.sum_sq_inner_right v).symm
  have hle_sq : ‖H.toEuclideanLin v‖ ^ 2 ≤ (maxEigenvalue hH * ‖v‖) ^ 2 := by
    rw [hsq, mul_pow, hnorm_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hpsd.eigenvalues_nonneg i) (eigenvalues_le_maxEigenvalue hH i) 2)
      (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (maxEigenvalue_nonneg_of_posSemidef hH hpsd) (norm_nonneg v))).mp hle_sq

/-- Existence of a unit eigenvector attaining `maxEigenvalue`. -/
theorem exists_unit_eigenvector_maxEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ H *ᵥ u.ofLp = (maxEigenvalue hH) • u.ofLp := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  refine ⟨hH.eigenvectorBasis i, hH.eigenvectorBasis.norm_eq_one i, ?_⟩
  rw [maxEigenvalue_def, hi]; exact hH.mulVec_eigenvectorBasis i

private lemma transpose_fwdBlockMatrix_mul_self {ι₁ ι₂ : Type*} [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) :
    (fwdBlockMatrix G)ᵀ * fwdBlockMatrix G =
      Matrix.fromBlocks ((Gᵀ * G) ⊗ₖ (Gᵀ * G)) 0 0 ((Gᵀ * G) ⊗ₖ (Gᵀ * G)) := by
  classical
  rw [fwdBlockMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_kronecker,
    ← Matrix.mul_kronecker_mul]

private lemma unit_norm_dotProduct_eq_one {ι : Type*} [Fintype ι] {u : EuclideanSpace ℝ ι}
    (hu : ‖u‖ = 1) : u.ofLp ⬝ᵥ u.ofLp = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at hsq; simpa only [dotProduct, sq] using hsq

private lemma kronecker_gram_dotProduct_mulVec_le {n : ℕ} [Nonempty (Fin n)] {m : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (z : Fin n × Fin n → ℝ) :
    z ⬝ᵥ (((Gᵀ * G) ⊗ₖ (Gᵀ * G)) *ᵥ z) ≤
      (maxEigenvalue (isHermitian_transpose_mul_self G)) ^ 2 * (z ⬝ᵥ z) := by
  let A := Gᵀ * G; let hA := isHermitian_transpose_mul_self G
  let hA_psd := posSemidef_transpose_mul_self G; let b := hA.eigenvectorBasis
  let e : Fin n × Fin n → EuclideanSpace ℝ (Fin n × Fin n) :=
    fun ij ↦ WithLp.toLp 2 (fun pq ↦ (b ij.1) pq.1 * (b ij.2) pq.2)
  have he_inner : ∀ p q : Fin n × Fin n, ⟪e p, e q⟫ = ⟪b p.1, b q.1⟫ * ⟪b p.2, b q.2⟫ := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [e, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Fintype.sum_prod_type]
    have hl : (∑ x : Fin n, ∑ y : Fin n, (b i₂ x * b j₂ y) * (b i₁ x * b j₁ y)) =
        (∑ x : Fin n, b i₂ x * b i₁ x) * (∑ y : Fin n, b j₂ y * b j₁ y) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hl]; congr 1
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro p q; rw [he_inner, b.inner_eq_ite, b.inner_eq_ite]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2]
  let obE : OrthonormalBasis (Fin n × Fin n) ℝ (EuclideanSpace ℝ (Fin n × Fin n)) :=
    (basisOfLinearIndependentOfCardEqFinrank he_orth.linearIndependent (by simp)).toOrthonormalBasis
      (by simpa using he_orth)
  have he_eig : ∀ p : Fin n × Fin n,
      (A ⊗ₖ A).toEuclideanLin (obE p) = (hA.eigenvalues p.1 * hA.eigenvalues p.2) • obE p := by
    intro ⟨i, j⟩
    rw [show obE (i, j) = e (i, j) by simp [obE]]
    ext pq; rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    exact congrFun (Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul
      (hA.mulVec_eigenvectorBasis i) (hA.mulVec_eigenvectorBasis j)) pq
  refine rayleigh_le_of_orthonormalBasis obE (fun p ↦ hA.eigenvalues p.1 * hA.eigenvalues p.2)
    he_eig (fun p ↦ ?_) z
  rw [sq]
  exact mul_le_mul (eigenvalues_le_maxEigenvalue hA p.1) (eigenvalues_le_maxEigenvalue hA p.2)
    (hA_psd.eigenvalues_nonneg p.2) (maxEigenvalue_nonneg_of_posSemidef hA hA_psd)

/-- Eigenvalue square identity for `fwdBlockMatrix G` when `[Nonempty (Fin n)]`:
$\lambda_{\max}(\mathcal{G}^\top \mathcal{G}) = [\lambda_{\max}(G^\top G)]^2$. -/
theorem maxEigenvalue_fwdBlockMatrix_gram_of_nonempty {m n : ℕ} [Nonempty (Fin n)]
    (G : Matrix (Fin m) (Fin n) ℝ) :
    maxEigenvalue (isHermitian_transpose_mul_self (fwdBlockMatrix G)) =
      (maxEigenvalue (isHermitian_transpose_mul_self G)) ^ 2 := by
  set M := (fwdBlockMatrix G)ᵀ * fwdBlockMatrix G
  set hM := isHermitian_transpose_mul_self (fwdBlockMatrix G)
  set A := Gᵀ * G; set hA := isHermitian_transpose_mul_self G
  have hM_form : M = Matrix.fromBlocks (A ⊗ₖ A) 0 0 (A ⊗ₖ A) := transpose_fwdBlockMatrix_mul_self G
  have hdot_split : ∀ x₁ x₂ y₁ y₂ : Fin n × Fin n → ℝ,
      Sum.elim x₁ x₂ ⬝ᵥ Sum.elim y₁ y₂ = x₁ ⬝ᵥ y₁ + x₂ ⬝ᵥ y₂ := fun _ _ _ _ ↦ by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_maxEigenvalue hM
    have hv_dot := unit_norm_dotProduct_eq_one hv_norm
    let v₁ := v.ofLp ∘ Sum.inl; let v₂ := v.ofLp ∘ Sum.inr
    have hv_elim : v.ofLp = Sum.elim v₁ v₂ := by ext p; cases p <;> rfl
    have hme_eq : maxEigenvalue hM = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    have hquad : v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = v₁ ⬝ᵥ ((A ⊗ₖ A) *ᵥ v₁) + v₂ ⬝ᵥ ((A ⊗ₖ A) *ᵥ v₂) := by
      rw [hv_elim, hM_form, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
      exact hdot_split _ _ _ _
    have hv_norm_split : v.ofLp ⬝ᵥ v.ofLp = v₁ ⬝ᵥ v₁ + v₂ ⬝ᵥ v₂ := by
      rw [hv_elim]; exact hdot_split _ _ _ _
    rw [hme_eq, hquad]
    calc v₁ ⬝ᵥ ((A ⊗ₖ A) *ᵥ v₁) + v₂ ⬝ᵥ ((A ⊗ₖ A) *ᵥ v₂)
        ≤ (maxEigenvalue hA) ^ 2 * (v₁ ⬝ᵥ v₁) + (maxEigenvalue hA) ^ 2 * (v₂ ⬝ᵥ v₂) :=
          add_le_add (kronecker_gram_dotProduct_mulVec_le G v₁)
            (kronecker_gram_dotProduct_mulVec_le G v₂)
      _ = (maxEigenvalue hA) ^ 2 := by rw [← mul_add, ← hv_norm_split, hv_dot, mul_one]
  · obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_maxEigenvalue hA
    have hu_dot := unit_norm_dotProduct_eq_one hu_norm
    let t : Fin n × Fin n → ℝ := fun ij ↦ u.ofLp ij.1 * u.ofLp ij.2
    have ht_dot : t ⬝ᵥ t = 1 := by
      simp only [t, dotProduct, Fintype.sum_prod_type]
      have hmul : (∑ i : Fin n, ∑ j : Fin n, (u.ofLp i * u.ofLp j) * (u.ofLp i * u.ofLp j)) =
          (∑ i : Fin n, u.ofLp i * u.ofLp i) * (∑ j : Fin n, u.ofLp j * u.ofLp j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]; change (u.ofLp ⬝ᵥ u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp) = 1; rw [hu_dot, mul_one]
    have ht_eig : (A ⊗ₖ A) *ᵥ t = (maxEigenvalue hA) ^ 2 • t := by
      rw [sq]; exact Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul hu_eig hu_eig
    let w : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ := Sum.elim t 0
    have hw_dot : w ⬝ᵥ w = 1 := by
      simpa only [w, dotProduct_zero, add_zero, ht_dot] using hdot_split t 0 t 0
    have hw_eig : M *ᵥ w = (maxEigenvalue hA) ^ 2 • w := by
      rw [hM_form]; simp only [w, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, add_zero, Matrix.mulVec_zero, ht_eig]
      ext p; rcases p with p | p <;> simp
    have hray := dotProduct_mulVec_le_maxEigenvalue hM w
    rw [hw_eig, dotProduct_smul, smul_eq_mul] at hray; simpa only [hw_dot, mul_one] using hray

/-- Eigenvalue square identity for `fwdBlockMatrix G` when $0 < n$. -/
theorem maxEigenvalue_fwdBlockMatrix_gram {m n : ℕ} (hn : 0 < n) (G : Matrix (Fin m) (Fin n) ℝ) :
    @maxEigenvalue _ _ ⟨Sum.inl (⟨0, hn⟩, ⟨0, hn⟩)⟩ _ _
        (isHermitian_transpose_mul_self (fwdBlockMatrix G)) =
      (@maxEigenvalue _ _ (Fin.pos_iff_nonempty.mp hn) _ _
        (isHermitian_transpose_mul_self G)) ^ 2 := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact maxEigenvalue_fwdBlockMatrix_gram_of_nonempty G

/-- Exact Lipschitz constant $L = 2 [\lambda_{\max}(G^\top G)]^2$ (and $0$ when $n = 0$). -/
noncomputable def oneStepLipschitz {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then 2 * (@maxEigenvalue _ _ (Fin.pos_iff_nonempty.mp hn) _ _
    (isHermitian_transpose_mul_self G)) ^ 2 else 0

/-- Definitional equality for `oneStepLipschitz` when $0 < n$. -/
theorem oneStepLipschitz_of_pos {m n : ℕ} (hn : 0 < n) (G : Matrix (Fin m) (Fin n) ℝ) :
    oneStepLipschitz G = 2 * (@maxEigenvalue _ _ (Fin.pos_iff_nonempty.mp hn) _ _
      (isHermitian_transpose_mul_self G)) ^ 2 := by rw [oneStepLipschitz]; split_ifs; rfl

/-- `oneStepLipschitz` vanishes when $n = 0$. -/
@[simp, grind =]
theorem oneStepLipschitz_zero {m : ℕ} (G : Matrix (Fin m) (Fin 0) ℝ) :
    oneStepLipschitz G = 0 := by
  rw [oneStepLipschitz]; split_ifs with h'
  · exact absurd h' (lt_irrefl 0)
  · rfl

/-- `oneStepLipschitz` is always nonnegative. -/
theorem oneStepLipschitz_nonneg {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ oneStepLipschitz G := by
  by_cases hn : 0 < n
  · rw [oneStepLipschitz_of_pos hn G]; positivity
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0; rw [oneStepLipschitz_zero]

/-- For every nonzero matrix $G \in \mathbb{R}^{m \times n}$ with $0 < n$,
$0 < \lambda_{\max}(G^\top G)$ and hence $0 < \mathrm{oneStepLipschitz}(G)$. -/
theorem oneStepLipschitz_pos_of_ne_zero {m n : ℕ} (hn : 0 < n) {G : Matrix (Fin m) (Fin n) ℝ}
    (hG : G ≠ 0) : 0 < oneStepLipschitz G := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨i, j, hij⟩ : ∃ (i : Fin m) (j : Fin n), G i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hG (Matrix.ext hall)
  let e : Fin n → ℝ := Pi.single j 1
  have he_dot : e ⬝ᵥ e = 1 := by
    simp only [e, dotProduct]; rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hgram_pos : 0 < e ⬝ᵥ ((Gᵀ * G) *ᵥ e) := by
    have hmul_eq : e ⬝ᵥ ((Gᵀ * G) *ᵥ e) = ∑ r : Fin m, (G r j) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [e, Matrix.mulVec_single_one, dotProduct, Matrix.col_apply, sq]
    rw [hmul_eq]; exact Finset.sum_pos' (fun r _ ↦ sq_nonneg (G r j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hij⟩
  have hray := dotProduct_mulVec_le_maxEigenvalue (isHermitian_transpose_mul_self G) e
  rw [he_dot, mul_one] at hray; rw [oneStepLipschitz_of_pos hn G]
  exact mul_pos two_pos (sq_pos_of_pos (hgram_pos.trans_le hray))

/-- Exact smoothness theorem: `oneStepSmoothObj G b` has `oneStepLipschitz G`-Lipschitz gradient
`oneStepGrad G b`. -/
theorem hasLipschitzGrad_oneStepSmoothObj {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ ((Fin m × Fin m) ⊕ (Fin m × Fin m))) :
    TauCeti.HasLipschitzGrad (oneStepLipschitz G) (oneStepSmoothObj G b) (oneStepGrad G b) := by
  refine ⟨oneStepLipschitz_nonneg G, fun s ↦ ?_, fun x y ↦ ?_⟩
  · let M := fwdBlockMatrix G; let A := M.toEuclideanLin.toContinuousLinearMap
    have hf := ((Optimization.hasLipschitzGrad_matrixLeastSquares M b).hasFDerivAt s).const_mul 2
    have hfun : (fun z ↦ 2 * Optimization.leastSquaresObj A b z) = oneStepSmoothObj G b := by
      ext z; exact (oneStepSmoothObj_eq_two_mul_leastSquaresObj G b z).symm
    rw [hfun] at hf; refine hf.congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ← real_inner_smul_left]; rfl
  · by_cases hn : 0 < n
    · have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      set H := (fwdBlockMatrix G)ᵀ * fwdBlockMatrix G
      have hsub : oneStepGrad G b x - oneStepGrad G b y = (2 : ℝ) • H.toEuclideanLin (x - y) := by
        ext p
        have hdiff : fwdBlockMatrix G *ᵥ x.ofLp - b.ofLp - (fwdBlockMatrix G *ᵥ y.ofLp - b.ofLp) =
            fwdBlockMatrix G *ᵥ (x - y).ofLp := by
          rw [WithLp.ofLp_sub, Matrix.mulVec_sub]; ext q; simp
        simp only [oneStepGrad_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.toLpLin_apply, H]
        rw [← mul_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub, hdiff, Matrix.mulVec_mulVec]
      have hnorm : ‖oneStepGrad G b x - oneStepGrad G b y‖ = 2 * ‖H.toEuclideanLin (x - y)‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hbound := norm_toEuclideanLin_le_maxEigenvalue_mul
        (isHermitian_transpose_mul_self (fwdBlockMatrix G))
        (posSemidef_transpose_mul_self (fwdBlockMatrix G)) (x - y)
      rw [hnorm, oneStepLipschitz_of_pos hn G, ← maxEigenvalue_fwdBlockMatrix_gram_of_nonempty G,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound (by norm_num)
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0
      have hxy : x = y := Subsingleton.elim x y
      rw [hxy, sub_self, sub_self, norm_zero, mul_zero]

/-- Sharpness of `oneStepLipschitz G`: for $0 < n$, distinct vectors attain equality. -/
theorem oneStepLipschitz_sharp {m n : ℕ} (hn : 0 < n) (G : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ ((Fin m × Fin m) ⊕ (Fin m × Fin m))) :
    ∃ u v : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ (Fin n × Fin n)),
      u ≠ v ∧ ‖oneStepGrad G b u - oneStepGrad G b v‖ = oneStepLipschitz G * ‖u - v‖ := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  set H := (fwdBlockMatrix G)ᵀ * fwdBlockMatrix G
  set hH := isHermitian_transpose_mul_self (fwdBlockMatrix G)
  obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_maxEigenvalue hH
  refine ⟨u, 0, fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm, ?_⟩
  have hdiff : oneStepGrad G b u - oneStepGrad G b 0 = (oneStepLipschitz G) • u := by
    rw [oneStepLipschitz_of_pos hn G, ← maxEigenvalue_fwdBlockMatrix_gram_of_nonempty G]; ext p
    have h0 : fwdBlockMatrix G *ᵥ (0 : EuclideanSpace ℝ _).ofLp = 0 := Matrix.mulVec_zero _
    have hsub : fwdBlockMatrix G *ᵥ u.ofLp - b.ofLp - (0 - b.ofLp) =
        fwdBlockMatrix G *ᵥ u.ofLp := by ext q; simp
    have heig : ((fwdBlockMatrix G)ᵀ *ᵥ (fwdBlockMatrix G *ᵥ u.ofLp)) p =
        maxEigenvalue hH * u.ofLp p := by
      rw [Matrix.mulVec_mulVec]; simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hu_eig p
    have hgrad_diff : (oneStepGrad G b u - oneStepGrad G b 0) p =
        2 * (((fwdBlockMatrix G)ᵀ *ᵥ (fwdBlockMatrix G *ᵥ u.ofLp - b.ofLp)) p -
          ((fwdBlockMatrix G)ᵀ *ᵥ (0 - b.ofLp)) p) := by
      rw [PiLp.sub_apply, oneStepGrad_apply, oneStepGrad_apply, h0, mul_sub]
    rw [hgrad_diff, ← Pi.sub_apply, ← Matrix.mulVec_sub, hsub, heig]
    change 2 * (maxEigenvalue hH * u.ofLp p) = (2 * maxEigenvalue hH) * u.ofLp p; ring
  rw [sub_zero, hdiff, norm_smul, Real.norm_of_nonneg (oneStepLipschitz_nonneg G)]

/-- No constant strictly smaller than `oneStepLipschitz G` is a Lipschitz constant for
`oneStepGrad G b` when $0 < n$. -/
theorem not_hasLipschitzGrad_oneStepSmoothObj_of_lt {m n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ ((Fin m × Fin m) ⊕ (Fin m × Fin m)))
    {L : ℝ} (hL : L < oneStepLipschitz G) :
    ¬ TauCeti.HasLipschitzGrad L (oneStepSmoothObj G b) (oneStepGrad G b) := by
  intro h; obtain ⟨u, v, huv, heq⟩ := oneStepLipschitz_sharp hn G b
  have hlip := h.lipschitz u v; rw [heq] at hlip
  linarith [le_of_mul_le_mul_right hlip (norm_pos_iff.mpr (sub_ne_zero.mpr huv))]

end SpectralLipschitz

/-! ### 4. Symmetry Preservation, Algorithm 1, and FISTA Convergence -/

section ShrinkageSymmetry

/-- Soft thresholding preserves symmetry of vectorized symmetric matrices. -/
theorem prop_shrinkage_operator_symm {ι : Type*} (α : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ((Matrix.vecLinearEquiv ℝ ι ι).symm (shrinkageOp α (WithLp.toLp 2 A.vec)).ofLp).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.vecLinearEquiv_symm_apply, shrinkageOp_apply,
    Matrix.vec, hA.apply i j]

/-- Existential formulation of symmetry preservation under soft thresholding. -/
theorem exists_isSymm_vec_eq_shrinkageOp {ι : Type*} (α : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∃ B : Matrix ι ι ℝ, B.IsSymm ∧ shrinkageOp α (WithLp.toLp 2 A.vec) = WithLp.toLp 2 B.vec := by
  refine ⟨(Matrix.vecLinearEquiv ℝ ι ι).symm (shrinkageOp α (WithLp.toLp 2 A.vec)).ofLp,
    prop_shrinkage_operator_symm α hA, ?_⟩
  ext ⟨j, i⟩; simp only [shrinkageOp_apply, Matrix.vec, Matrix.vecLinearEquiv_symm_apply]

/-- Soft thresholding preserves antisymmetry of vectorized antisymmetric matrices. -/
theorem prop_shrinkage_operator_antisymm {ι : Type*} (α : ℝ) {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) :
    ((Matrix.vecLinearEquiv ℝ ι ι).symm (shrinkageOp α (WithLp.toLp 2 A.vec)).ofLp)ᵀ =
      -((Matrix.vecLinearEquiv ℝ ι ι).symm (shrinkageOp α (WithLp.toLp 2 A.vec)).ofLp) := by
  ext i j
  have hij : A j i = -A i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.vecLinearEquiv_symm_apply,
    shrinkageOp_apply, Matrix.vec, hij, Real.softThreshold_neg]

/-- Existential formulation of antisymmetry preservation under soft thresholding. -/
theorem exists_antisymm_vec_eq_shrinkageOp {ι : Type*} (α : ℝ) {A : Matrix ι ι ℝ}
    (hA : Aᵀ = -A) :
    ∃ B : Matrix ι ι ℝ, Bᵀ = -B ∧ shrinkageOp α (WithLp.toLp 2 A.vec) = WithLp.toLp 2 B.vec := by
  refine ⟨(Matrix.vecLinearEquiv ℝ ι ι).symm (shrinkageOp α (WithLp.toLp 2 A.vec)).ofLp,
    prop_shrinkage_operator_antisymm α hA, ?_⟩
  ext ⟨j, i⟩; simp only [shrinkageOp_apply, Matrix.vec, Matrix.vecLinearEquiv_symm_apply]

end ShrinkageSymmetry

section Algorithm1

/-- Iteration state `(s_{k,1}, s_{k,2}, w_{k,1}, w_{k,2}, t_k, k, e_k)` of the FISTA spectral
algorithm. -/
structure Alg1State (ι : Type*) where
  /-- Current primal real-part block vector `s_{k,1}`. -/
  s₁ : EuclideanSpace ℝ (ι × ι)
  /-- Current primal imaginary-part block vector `s_{k,2}`. -/
  s₂ : EuclideanSpace ℝ (ι × ι)
  /-- Current extrapolated real-part block vector `w_{k,1}`. -/
  w₁ : EuclideanSpace ℝ (ι × ι)
  /-- Current extrapolated imaginary-part block vector `w_{k,2}`. -/
  w₂ : EuclideanSpace ℝ (ι × ι)
  /-- Current momentum weight `t_k`. -/
  t : ℝ
  /-- Iteration counter `k`. -/
  step : ℕ
  /-- Current relative $\ell_1$ iterate change `e_k`. -/
  relErr : ℝ

/-- Initial state with `k = 0`, `t_0 = 0`, and `w_0 = s_0 = (Re(vec(S_0)), Im(vec(S_0)))`. -/
noncomputable def alg1Init {ι : Type*} (S0 : Matrix ι ι ℂ) : Alg1State ι :=
  { s₁ := WithLp.toLp 2 (S0.map Complex.re).vec, s₂ := WithLp.toLp 2 (S0.map Complex.im).vec
    w₁ := WithLp.toLp 2 (S0.map Complex.re).vec, w₂ := WithLp.toLp 2 (S0.map Complex.im).vec
    t := 0, step := 0, relErr := 0 }

/-- Definitional equality for `alg1Init`. -/
lemma alg1Init_def {ι : Type*} (S0 : Matrix ι ι ℂ) :
    alg1Init S0 =
      { s₁ := WithLp.toLp 2 (S0.map Complex.re).vec, s₂ := WithLp.toLp 2 (S0.map Complex.im).vec
        w₁ := WithLp.toLp 2 (S0.map Complex.re).vec, w₂ := WithLp.toLp 2 (S0.map Complex.im).vec
        t := 0, step := 0, relErr := 0 } := rfl

/-- Single proximal-gradient and Nesterov-extrapolation step updating `(k, s_k, t_k, w_k, e_k)`.
-/
noncomputable def alg1Step {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (SY : Matrix ι₂ ι₂ ℂ) (lam L : ℝ) (st : Alg1State ι₁) : Alg1State ι₁ :=
  let gk := G ⊗ₖ G
  let s₁' := shrinkageOp (lam / L)
    (st.w₁ - (2 / L) • WithLp.toLp 2 (gkᵀ *ᵥ (gk *ᵥ st.w₁.ofLp - (SY.map Complex.re).vec)))
  let s₂' := shrinkageOp (lam / L)
    (st.w₂ - (2 / L) • WithLp.toLp 2 (gkᵀ *ᵥ (gk *ᵥ st.w₂.ofLp - (SY.map Complex.im).vec)))
  let t' := (1 + Real.sqrt (1 + 4 * st.t ^ 2)) / 2; let β := (st.t - 1) / t'
  { s₁ := s₁', s₂ := s₂', w₁ := s₁' + β • (s₁' - st.s₁), w₂ := s₂' + β • (s₂' - st.s₂)
    t := t', step := st.step + 1
    relErr := (l1Norm (s₁' - st.s₁) + l1Norm (s₂' - st.s₂)) / (l1Norm s₁' + l1Norm s₂') }

/-- Definitional equality for `alg1Step`. -/
lemma alg1Step_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (SY : Matrix ι₂ ι₂ ℂ) (lam L : ℝ) (st : Alg1State ι₁) :
    alg1Step G SY lam L st =
      let gk := G ⊗ₖ G
      let s₁' := shrinkageOp (lam / L)
        (st.w₁ - (2 / L) • WithLp.toLp 2 (gkᵀ *ᵥ (gk *ᵥ st.w₁.ofLp - (SY.map Complex.re).vec)))
      let s₂' := shrinkageOp (lam / L)
        (st.w₂ - (2 / L) • WithLp.toLp 2 (gkᵀ *ᵥ (gk *ᵥ st.w₂.ofLp - (SY.map Complex.im).vec)))
      let t' := (1 + Real.sqrt (1 + 4 * st.t ^ 2)) / 2; let β := (st.t - 1) / t'
      { s₁ := s₁', s₂ := s₂', w₁ := s₁' + β • (s₁' - st.s₁), w₂ := s₂' + β • (s₂' - st.s₂)
        t := t', step := st.step + 1
        relErr := (l1Norm (s₁' - st.s₁) + l1Norm (s₂' - st.s₂)) / (l1Norm s₁' + l1Norm s₂') } :=
  rfl

/-- Bounded loop with iteration and relative-change guard `st.step ≤ K ∧ st.relErr ≤ eps`. -/
noncomputable def alg1Loop {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (SY : Matrix ι₂ ι₂ ℂ) (lam L : ℝ) (K : ℕ) (eps : ℝ)
    (st : Alg1State ι₁) : Alg1State ι₁ :=
  if _h : st.step ≤ K ∧ st.relErr ≤ eps then
    alg1Loop G SY lam L K eps (alg1Step G SY lam L st)
  else st
termination_by K + 1 - st.step
decreasing_by
  change K + 1 - (st.step + 1) < K + 1 - st.step
  exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le _h.1) (Nat.lt_succ_self _)

section Alg1SeqDefs

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  (G : Matrix ι₂ ι₁ ℝ) (SY : Matrix ι₂ ι₂ ℂ) (S0 : Matrix ι₁ ι₁ ℂ) (lam L : ℝ)

/-- Sequence of FISTA spectral iterates indexed by step count `k : ℕ`. -/
noncomputable def alg1Seq : ℕ → Alg1State ι₁
  | 0 => alg1Init S0
  | k + 1 => alg1Step G SY lam L (alg1Seq k)

/-- Initial iterate `alg1Seq ... 0 = alg1Init S0`. -/
@[simp, grind =] lemma alg1Seq_zero : alg1Seq G SY S0 lam L 0 = alg1Init S0 := rfl

/-- Successor iterate `alg1Seq ... (k + 1) = alg1Step ... (alg1Seq ... k)`. -/
@[simp, grind =] lemma alg1Seq_succ (k : ℕ) :
    alg1Seq G SY S0 lam L (k + 1) = alg1Step G SY lam L (alg1Seq G SY S0 lam L k) := rfl

/-- Exact step counter along `alg1Seq`. -/
@[simp, grind =] lemma alg1Seq_step (k : ℕ) : (alg1Seq G SY S0 lam L k).step = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [alg1Seq_succ, alg1Step_def]; dsimp only; rw [ih]

/-- Full bounded execution starting from `alg1Init S0`. -/
noncomputable def alg1Run (K : ℕ) (eps : ℝ) : Alg1State ι₁ :=
  alg1Loop G SY lam L K eps (alg1Init S0)

/-- Definitional equality for `alg1Run`. -/
lemma alg1Run_def (K : ℕ) (eps : ℝ) :
    alg1Run G SY S0 lam L K eps = alg1Loop G SY lam L K eps (alg1Init S0) := rfl

/-- Every step of `alg1Loop` started on `alg1Seq ... k` lands on some `alg1Seq ... m`. -/
theorem alg1Loop_eq_alg1Seq (K : ℕ) (eps : ℝ) :
    ∀ (d k : ℕ), K + 1 - k = d → ∃ m : ℕ, m ≤ max k (K + 1) ∧
      alg1Loop G SY lam L K eps (alg1Seq G SY S0 lam L k) = alg1Seq G SY S0 lam L m := by
  intro d; induction d with
  | zero =>
    intro k hd; refine ⟨k, le_max_left _ _, ?_⟩; rw [alg1Loop]; split_ifs with hk
    · have hk1 := hk.1; rw [alg1Seq_step] at hk1; omega
    · rfl
  | succ d ih =>
    intro k hd; rw [alg1Loop]; split_ifs with hk
    · rw [← alg1Seq_succ]; have hk1 := hk.1; rw [alg1Seq_step] at hk1
      obtain ⟨m, hm_le, hm_eq⟩ := ih (k + 1) (by omega)
      exact ⟨m, hm_le.trans (max_le (by omega) (le_max_right _ _)), hm_eq⟩
    · exact ⟨k, le_max_left _ _, rfl⟩

/-- Output of `alg1Run` coincides with some iterate `alg1Seq ... m` (`m ≤ K + 1`). -/
theorem alg1Run_eq_alg1Seq (K : ℕ) (eps : ℝ) :
    ∃ m : ℕ, m ≤ K + 1 ∧ alg1Run G SY S0 lam L K eps = alg1Seq G SY S0 lam L m := by
  simpa only [alg1Run_def, alg1Seq_zero, zero_le, max_eq_right] using
    alg1Loop_eq_alg1Seq G SY S0 lam L K eps (K + 1) 0 (by omega)

end Alg1SeqDefs

/-- Matrix-free evaluation of the two primal blocks in `alg1Step` via `smartKronMulVec`. -/
theorem alg1Step_smart_eq {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (SY : Matrix (Fin m) (Fin m) ℂ)
    (lam L : ℝ) (st : Alg1State (Fin n)) :
    (alg1Step G SY lam L st).s₁ = shrinkageOp (lam / L) (st.w₁ - (2 / L) • WithLp.toLp 2
      ((smartKronMulVec Gᵀ ((smartKronMulVec G (st.w₁.ofLp ∘ finProdFinEquiv.symm)) -
        ((SY.map Complex.re).vec ∘ finProdFinEquiv.symm))) ∘ finProdFinEquiv)) ∧
    (alg1Step G SY lam L st).s₂ = shrinkageOp (lam / L) (st.w₂ - (2 / L) • WithLp.toLp 2
      ((smartKronMulVec Gᵀ ((smartKronMulVec G (st.w₂.ofLp ∘ finProdFinEquiv.symm)) -
        ((SY.map Complex.im).vec ∘ finProdFinEquiv.symm))) ∘ finProdFinEquiv)) := by
  have hblock (w : EuclideanSpace ℝ (Fin n × Fin n)) (r : Fin m × Fin m → ℝ) :
      (G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ w.ofLp - r) =
        (smartKronMulVec Gᵀ ((smartKronMulVec G (w.ofLp ∘ finProdFinEquiv.symm)) -
          (r ∘ finProdFinEquiv.symm))) ∘ finProdFinEquiv := by
    rw [kronecker_self_mulVec_eq_smartKronMulVec G w.ofLp,
      transpose_kronecker_self_mulVec_eq_smartKronMulVec G]
    congr 2; ext k; simp only [Pi.sub_apply, Function.comp_apply, Equiv.apply_symm_apply]
  refine ⟨?_, ?_⟩ <;> simp only [alg1Step_def, hblock]

private lemma symm_grad_matrix {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) {W : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hW : W.IsSymm) (hB : B.IsSymm) (c : ℝ) :
    (W - c • (Gᵀ * (G * W * Gᵀ - B) * G)).IsSymm := by
  have hGWG : (G * W * Gᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hW.eq, Matrix.mul_assoc]
  have hconj : (Gᵀ * (G * W * Gᵀ - B) * G).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hGWG.sub hB).eq, ← Matrix.mul_assoc]
  exact hW.sub (hconj.smul c)

private lemma antisymm_grad_matrix {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) {W : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hW : Wᵀ = -W) (hB : Bᵀ = -B) (c : ℝ) :
    (W - c • (Gᵀ * (G * W * Gᵀ - B) * G))ᵀ = -(W - c • (Gᵀ * (G * W * Gᵀ - B) * G)) := by
  have hGWG : (G * W * Gᵀ)ᵀ = -(G * W * Gᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have hdiff : (G * W * Gᵀ - B)ᵀ = -(G * W * Gᵀ - B) := by
    rw [Matrix.transpose_sub, hGWG, hB]; ext i j; simp; ring
  have hconj : (Gᵀ * (G * W * Gᵀ - B) * G)ᵀ = -(Gᵀ * (G * W * Gᵀ - B) * G) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hdiff,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  rw [Matrix.transpose_sub, Matrix.transpose_smul, hW, hconj]; ext i j; simp; ring

/-- Symmetry and antisymmetry invariance of the FISTA cross-power spectrum algorithm: whenever
$S^y$ and $S_0$ are Hermitian, for every $k \ge 0$ (including verbatim $t_0 = 0$), `s₁` and `w₁`
unvectorize to symmetric matrices, and `s₂` and `w₂` to antisymmetric matrices. -/
theorem alg1Seq_isSymm_antisymm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) {SY : Matrix ι₂ ι₂ ℂ} {S0 : Matrix ι₁ ι₁ ℂ}
    (hSY : SY.IsHermitian) (hS0 : S0.IsHermitian) (lam L : ℝ) (k : ℕ) :
    let st := alg1Seq G SY S0 lam L k
    ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.s₁.ofLp).IsSymm ∧
      ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.s₂.ofLp)ᵀ =
        -((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.s₂.ofLp) ∧
      ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.w₁.ofLp).IsSymm ∧
      ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.w₂.ofLp)ᵀ =
        -((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.w₂.ofLp) := by
  have hSY_re := isSymm_map_re_of_isHermitian hSY
  have hSY_im := transpose_map_im_of_isHermitian hSY
  induction k with
  | zero =>
    have hs0_re := isSymm_map_re_of_isHermitian hS0
    have hs0_im := transpose_map_im_of_isHermitian hS0
    simp only [alg1Seq_zero, alg1Init_def, WithLp.ofLp_toLp, Matrix.vecLinearEquiv_symm_vec]
    exact ⟨hs0_re, hs0_im, hs0_re, hs0_im⟩
  | succ k ih =>
    rcases ih with ⟨hs₁, hs₂, hw₁, hw₂⟩
    set st := alg1Seq G SY S0 lam L k
    let W₁ := (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.w₁.ofLp
    let W₂ := (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.w₂.ofLp
    have hW₁_vec : st.w₁.ofLp = W₁.vec := by
      ext ⟨j, i⟩; simp only [Matrix.vec, W₁, Matrix.vecLinearEquiv_symm_apply]
    have hW₂_vec : st.w₂.ofLp = W₂.vec := by
      ext ⟨j, i⟩; simp only [Matrix.vec, W₂, Matrix.vecLinearEquiv_symm_apply]
    have hgrad_vec (w : EuclideanSpace ℝ (ι₁ × ι₁)) (W : Matrix ι₁ ι₁ ℝ)
        (hw : w.ofLp = W.vec) (B : Matrix ι₂ ι₂ ℝ) :
        w - (2 / L) • WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ w.ofLp - B.vec)) =
          WithLp.toLp 2 (W - (2 / L) • (Gᵀ * (G * W * Gᵀ - B) * G)).vec := by
      rw [hw, Matrix.kronecker_mulVec_vec, ← Matrix.vec_sub, Matrix.transpose_kronecker,
        Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
      ext p; have hp := congrFun hw p
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hp, Matrix.vec_sub,
        Matrix.vec_smul, Pi.sub_apply, Pi.smul_apply]
    have hs₁' : ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm
        (alg1Seq G SY S0 lam L (k + 1)).s₁.ofLp).IsSymm := by
      rw [alg1Seq_succ, alg1Step_def]; dsimp only
      rw [hgrad_vec st.w₁ W₁ hW₁_vec (SY.map Complex.re)]
      exact prop_shrinkage_operator_symm (lam / L) (symm_grad_matrix G hw₁ hSY_re (2 / L))
    have hs₂' : ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm
        (alg1Seq G SY S0 lam L (k + 1)).s₂.ofLp)ᵀ =
        -((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm (alg1Seq G SY S0 lam L (k + 1)).s₂.ofLp) := by
      rw [alg1Seq_succ, alg1Step_def]; dsimp only
      rw [hgrad_vec st.w₂ W₂ hW₂_vec (SY.map Complex.im)]
      exact prop_shrinkage_operator_antisymm (lam / L) (antisymm_grad_matrix G hw₂ hSY_im (2 / L))
    set β := (st.t - 1) / ((1 + Real.sqrt (1 + 4 * st.t ^ 2)) / 2)
    have h_extrap (s' s₀ : EuclideanSpace ℝ (ι₁ × ι₁)) :
        (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm (s' + β • (s' - s₀)).ofLp =
          (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm s'.ofLp +
            β • ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm s'.ofLp -
              (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm s₀.ofLp) := by
      change (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm (s'.ofLp + β • (s'.ofLp - s₀.ofLp)) = _
      rw [map_add, map_smul, map_sub]
    have hw₁_eq : (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm
        (alg1Seq G SY S0 lam L (k + 1)).w₁.ofLp =
        (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm (alg1Seq G SY S0 lam L (k + 1)).s₁.ofLp +
          β • ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm (alg1Seq G SY S0 lam L (k + 1)).s₁.ofLp -
            (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.s₁.ofLp) := h_extrap _ _
    have hw₂_eq : (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm
        (alg1Seq G SY S0 lam L (k + 1)).w₂.ofLp =
        (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm (alg1Seq G SY S0 lam L (k + 1)).s₂.ofLp +
          β • ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm (alg1Seq G SY S0 lam L (k + 1)).s₂.ofLp -
            (Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.s₂.ofLp) := h_extrap _ _
    refine ⟨hs₁', hs₂', ?_, ?_⟩
    · rw [hw₁_eq]; exact hs₁'.add ((hs₁'.sub hs₁).smul β)
    · rw [hw₂_eq, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub, hs₂', hs₂]
      ext i j; simp; ring

/-- Symmetry and antisymmetry invariance of the terminal state returned by `alg1Run`. -/
theorem alg1Run_isSymm_antisymm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) {SY : Matrix ι₂ ι₂ ℂ} {S0 : Matrix ι₁ ι₁ ℂ}
    (hSY : SY.IsHermitian) (hS0 : S0.IsHermitian) (lam L : ℝ) (K : ℕ) (eps : ℝ) :
    let st := alg1Run G SY S0 lam L K eps
    ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.s₁.ofLp).IsSymm ∧
      ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.s₂.ofLp)ᵀ =
        -((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.s₂.ofLp) ∧
      ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.w₁.ofLp).IsSymm ∧
      ((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.w₂.ofLp)ᵀ =
        -((Matrix.vecLinearEquiv ℝ ι₁ ι₁).symm st.w₂.ofLp) := by
  obtain ⟨m, -, hm⟩ := alg1Run_eq_alg1Seq G SY S0 lam L K eps
  dsimp only; rw [hm]; exact alg1Seq_isSymm_antisymm G hSY hS0 lam L m

end Algorithm1

section BeckTeboulleConvergence

private lemma isProper_l1Reg {ι : Type*} [Fintype ι] (lam : ℝ) :
    TauCeti.IsProper (fun s : EuclideanSpace ℝ ι ↦ ((lam * l1Norm s : ℝ) : EReal)) :=
  TauCeti.isProper_coe _

private lemma lowerSemicontinuous_l1Reg {ι : Type*} [Fintype ι] (lam : ℝ) :
    LowerSemicontinuous (fun s : EuclideanSpace ℝ ι ↦ ((lam * l1Norm s : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_const.mul continuous_l1Norm)).lowerSemicontinuous

private lemma convex_epigraph_l1Reg {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | ((lam * l1Norm p.1 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hconv := convexOn_l1Norm.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left hconv hlam,
    mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- Equivalence between `TauCeti.proxGradStep` for `oneStepLassoObj` with stepsize `γ = 1 / L`
and `shrinkageOp (lam / L)` on the gradient step, plus its decoupled real/imaginary block forms.
-/
theorem proxGradStep_oneStepLasso_eq_shrinkage {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂)))
    {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L)
    (w : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) :
    let ψ : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)) → EReal :=
      fun s ↦ ((lam * l1Norm s : ℝ) : EReal)
    let γ : ℝ≥0 := Real.toNNReal (1 / L)
    let p := TauCeti.proxGradStep (oneStepGrad G b) ψ γ w
    p = shrinkageOp (lam / L) (w - (1 / L) • oneStepGrad G b w) ∧
      WithLp.toLp 2 (p.ofLp ∘ Sum.inl) = shrinkageOp (lam / L)
        (WithLp.toLp 2 (w.ofLp ∘ Sum.inl) - (2 / L) • WithLp.toLp 2
          ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ (w.ofLp ∘ Sum.inl) - (b.ofLp ∘ Sum.inl)))) ∧
      WithLp.toLp 2 (p.ofLp ∘ Sum.inr) = shrinkageOp (lam / L)
        (WithLp.toLp 2 (w.ofLp ∘ Sum.inr) - (2 / L) • WithLp.toLp 2
          ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ (w.ofLp ∘ Sum.inr) - (b.ofLp ∘ Sum.inr)))) := by
  intro ψ γ p
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (one_div_pos.mpr hL)
  have hγ_coe : (γ : ℝ) = 1 / L := Real.coe_toNNReal (1 / L) (one_div_nonneg.mpr hL.le)
  let u : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)) := w - (1 / L) • oneStepGrad G b w
  have hprop : TauCeti.IsProper ψ := isProper_l1Reg lam
  have hlsc : LowerSemicontinuous ψ := lowerSemicontinuous_l1Reg lam
  have hconv : Convex ℝ {q : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)) × ℝ | ψ q.1 ≤ q.2} :=
    convex_epigraph_l1Reg hlam
  have hp_eq : p = shrinkageOp (lam / L) u := by
    symm; change shrinkageOp (lam / L) u = TauCeti.proxGradStep (oneStepGrad G b) ψ γ w
    rw [TauCeti.proxGradStep_def, hγ_coe]
    change shrinkageOp (lam / L) u = TauCeti.proximalMap ψ γ u
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hγ,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, dist_eq_norm]
    dsimp only [ψ]; rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hγ_coe]
    have hopt := (EuclideanSpace.proximal_le_forall_iff_eq_softThreshold
      (div_nonneg hlam hL.le) u (shrinkageOp (lam / L) u)).mpr rfl z
    have hmul := mul_le_mul_of_nonneg_left hopt hL.le
    have hlhs : L * ((1 / 2) * ‖u - shrinkageOp (lam / L) u‖ ^ 2 +
        (lam / L) * ∑ j, |(shrinkageOp (lam / L) u) j|) = lam * l1Norm (shrinkageOp (lam / L) u) +
          ‖u - shrinkageOp (lam / L) u‖ ^ 2 / (2 * (1 / L)) := by
      rw [l1Norm_def]; field_simp [hL.ne']; ring
    have hrhs : L * ((1 / 2) * ‖u - z‖ ^ 2 + (lam / L) * ∑ j, |z j|) =
        lam * l1Norm z + ‖u - z‖ ^ 2 / (2 * (1 / L)) := by
      rw [l1Norm_def]; field_simp [hL.ne']; ring
    linarith
  have hgrad_block (q : ι₁ × ι₁) :
      oneStepGrad G b w (Sum.inl q) =
        2 * ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ (w.ofLp ∘ Sum.inl) - (b.ofLp ∘ Sum.inl))) q ∧
      oneStepGrad G b w (Sum.inr q) =
        2 * ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ (w.ofLp ∘ Sum.inr) - (b.ofLp ∘ Sum.inr))) q := by
    have hw := (Sum.elim_comp_inl_inr w.ofLp).symm
    have hb := (Sum.elim_comp_inl_inr b.ofLp).symm
    have hsub_elim (a₁ a₂ c₁ c₂ : ι₂ × ι₂ → ℝ) :
        Sum.elim a₁ a₂ - Sum.elim c₁ c₂ = Sum.elim (a₁ - c₁) (a₂ - c₂) := by ext r; cases r <;> rfl
    have heq : (fwdBlockMatrix G)ᵀ *ᵥ (fwdBlockMatrix G *ᵥ w.ofLp - b.ofLp) =
        Sum.elim ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ (w.ofLp ∘ Sum.inl) - (b.ofLp ∘ Sum.inl)))
          ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ (w.ofLp ∘ Sum.inr) - (b.ofLp ∘ Sum.inr))) := by
      rw [fwdBlockMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hw, hb]
      simp_rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
      rw [hsub_elim]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [oneStepGrad_apply, oneStepGrad_apply, heq]; exact ⟨rfl, rfl⟩
  refine ⟨hp_eq, ?_, ?_⟩
  · ext q; rw [hp_eq]; simp only [Function.comp_apply, shrinkageOp_apply, u, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, (hgrad_block q).1]; congr 2; ring
  · ext q; rw [hp_eq]; simp only [Function.comp_apply, shrinkageOp_apply, u, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, (hgrad_block q).2]; congr 2; ring

/-- Every `TauCeti.fistaX` successor iterate (`t_0 = 1`, `TauCeti.nesterovWeight`) for
`oneStepLassoObj` equals the decoupled blockwise `shrinkageOp (lam / L)` update of
`TauCeti.fistaY`. -/
theorem fistaX_oneStepLasso_block_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂)))
    {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) (k : ℕ) :
    let ψ : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)) → EReal :=
      fun s ↦ ((lam * l1Norm s : ℝ) : EReal)
    let γ : ℝ≥0 := Real.toNNReal (1 / L)
    let x := TauCeti.fistaX (oneStepGrad G b) ψ γ TauCeti.nesterovWeight x₀
    let y := TauCeti.fistaY (oneStepGrad G b) ψ γ TauCeti.nesterovWeight x₀
    WithLp.toLp 2 ((x (k + 1)).ofLp ∘ Sum.inl) = shrinkageOp (lam / L)
        (WithLp.toLp 2 ((y k).ofLp ∘ Sum.inl) - (2 / L) • WithLp.toLp 2
          ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ ((y k).ofLp ∘ Sum.inl) - (b.ofLp ∘ Sum.inl)))) ∧
      WithLp.toLp 2 ((x (k + 1)).ofLp ∘ Sum.inr) = shrinkageOp (lam / L)
        (WithLp.toLp 2 ((y k).ofLp ∘ Sum.inr) - (2 / L) • WithLp.toLp 2
          ((G ⊗ₖ G)ᵀ *ᵥ ((G ⊗ₖ G) *ᵥ ((y k).ofLp ∘ Sum.inr) - (b.ofLp ∘ Sum.inr)))) := by
  intro ψ γ x y
  have hstep := proxGradStep_oneStepLasso_eq_shrinkage G b hlam hL (y k)
  change (WithLp.toLp 2 ((TauCeti.fistaX (oneStepGrad G b) ψ γ
      TauCeti.nesterovWeight x₀ (k + 1)).ofLp ∘ Sum.inl) = _ ∧
    WithLp.toLp 2 ((TauCeti.fistaX (oneStepGrad G b) ψ γ
      TauCeti.nesterovWeight x₀ (k + 1)).ofLp ∘ Sum.inr) = _)
  rw [TauCeti.fistaX_succ]; exact ⟨hstep.2.1, hstep.2.2⟩

/-- **Beck–Teboulle $O(1/k^2)$ convergence of FISTA (`t_0 = 1`, `TauCeti.nesterovWeight`) for
the one-step $\ell_1$-regularized cross-power spectrum estimation problem.** -/
theorem fista_oneStepLasso_convergence {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ ((Fin m × Fin m) ⊕ (Fin m × Fin m)))
    {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) (hLip : oneStepLipschitz G ≤ L)
    (x₀ z : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ (Fin n × Fin n))) {k : ℕ} (hk : 1 ≤ k) :
    let ψ : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → EReal :=
      fun s ↦ ((lam * l1Norm s : ℝ) : EReal)
    let γ : ℝ≥0 := Real.toNNReal (1 / L)
    let x := TauCeti.fistaX (oneStepGrad G b) ψ γ TauCeti.nesterovWeight x₀
    oneStepLassoObj G b lam (x k) - oneStepLassoObj G b lam z ≤
      2 * L * ‖x 0 - z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  intro ψ γ x
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (one_div_pos.mpr hL)
  have hγ_coe : (γ : ℝ) = 1 / L := Real.coe_toNNReal (1 / L) (one_div_nonneg.mpr hL.le)
  have hγL : (γ : ℝ) * L ≤ 1 := by rw [hγ_coe, one_div_mul_cancel hL.ne']
  have hgrad := (hasLipschitzGrad_oneStepSmoothObj G b).mono hLip
  have hsmooth : ∀ w y, oneStepSmoothObj G b w ≤
      oneStepSmoothObj G b y + ⟪oneStepGrad G b y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2 :=
    fun w y ↦ hgrad.apply_le_add_inner_add_div_norm_sq y w
  have hf_conv_on : ConvexOn ℝ Set.univ (oneStepSmoothObj G b) := by
    have hsm := (Optimization.convexOn_leastSquaresObj
      (fwdBlockMatrix G).toEuclideanLin.toContinuousLinearMap b).smul (by norm_num : (0 : ℝ) ≤ 2)
    have hfun : (fun s ↦ (2 : ℝ) • Optimization.leastSquaresObj
        (fwdBlockMatrix G).toEuclideanLin.toContinuousLinearMap b s) = oneStepSmoothObj G b := by
      ext s; exact (oneStepSmoothObj_eq_two_mul_leastSquaresObj G b s).symm
    exact hfun ▸ hsm
  have hf_conv : ∀ y w,
      oneStepSmoothObj G b y + ⟪oneStepGrad G b y, w - y⟫ ≤ oneStepSmoothObj G b w :=
    fun y w ↦ hf_conv_on.add_inner_le_of_hasFDerivAt (hgrad.hasFDerivAt y) w
  have hprop : TauCeti.IsProper ψ := isProper_l1Reg lam
  have hlsc : LowerSemicontinuous ψ := lowerSemicontinuous_l1Reg lam
  have hconv : Convex ℝ {q : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ (Fin n × Fin n)) × ℝ |
      ψ q.1 ≤ q.2} := convex_epigraph_l1Reg hlam
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista (oneStepGrad G b) ψ γ
    TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  have hconv_rate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    hprop hlsc hconv hγ hsmooth hf_conv hγL htraj (EReal.coe_ne_top (lam * l1Norm z)) hk
  have hcomp_eq (s : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ (Fin n × Fin n))) :
      TauCeti.compositeObj (oneStepSmoothObj G b) ψ s = oneStepLassoObj G b lam s := by
    dsimp only [ψ]; rw [TauCeti.compositeObj_coe, oneStepLassoObj_apply]
  rw [hcomp_eq (x k), hcomp_eq z] at hconv_rate
  refine hconv_rate.trans_eq ?_
  dsimp only [x]; rw [hγ_coe]; field_simp [hL.ne']

end BeckTeboulleConvergence

/-! ### 5. Concrete Non-Vacuity Witness on `witnessForwardMatrix` -/

section NonVacuityWitness

/-- On `witnessForwardMatrix`, `oneStepLipschitz` is strictly positive. -/
theorem witness_oneStepLipschitz_pos : 0 < oneStepLipschitz witnessForwardMatrix :=
  oneStepLipschitz_pos_of_ne_zero (by norm_num) witnessForwardMatrix_ne_zero

/-- Concrete joint non-vacuity witness on the $2 \times 3$ forward model from
`CrossPowerSpectrum`, verifying `0 < oneStepLipschitz`, symmetry and antisymmetry invariance
along `alg1Seq`, `fista_oneStepLasso_convergence`, and positive semidefinite Hamming-windowed
Welch estimation. -/
theorem witness_nonvacuity :
    ∃ (SY : Matrix (Fin 2) (Fin 2) ℂ) (S0 : Matrix (Fin 3) (Fin 3) ℂ) (L : ℝ),
      SY.IsHermitian ∧ S0.IsHermitian ∧ 0 < L ∧ L = oneStepLipschitz witnessForwardMatrix ∧
      (∀ k : ℕ,
        let st := alg1Seq witnessForwardMatrix SY S0 1 L k
        ((Matrix.vecLinearEquiv ℝ (Fin 3) (Fin 3)).symm st.s₁.ofLp).IsSymm ∧
          ((Matrix.vecLinearEquiv ℝ (Fin 3) (Fin 3)).symm st.s₂.ofLp)ᵀ =
            -((Matrix.vecLinearEquiv ℝ (Fin 3) (Fin 3)).symm st.s₂.ofLp) ∧
          ((Matrix.vecLinearEquiv ℝ (Fin 3) (Fin 3)).symm st.w₁.ofLp).IsSymm ∧
          ((Matrix.vecLinearEquiv ℝ (Fin 3) (Fin 3)).symm st.w₂.ofLp)ᵀ =
            -((Matrix.vecLinearEquiv ℝ (Fin 3) (Fin 3)).symm st.w₂.ofLp)) ∧
      (∀ (z : EuclideanSpace ℝ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3))) {k : ℕ}, 1 ≤ k →
        let b : EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) :=
          WithLp.toLp 2 (realImagVec SY)
        let x₀ : EuclideanSpace ℝ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) :=
          WithLp.toLp 2 (realImagVec S0)
        let ψ : EuclideanSpace ℝ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) → EReal :=
          fun s ↦ ((1 * l1Norm s : ℝ) : EReal)
        let x := TauCeti.fistaX (oneStepGrad witnessForwardMatrix b) ψ
          (Real.toNNReal (1 / L)) TauCeti.nesterovWeight x₀
        oneStepLassoObj witnessForwardMatrix b 1 (x k) -
            oneStepLassoObj witnessForwardMatrix b 1 z ≤
          2 * L * ‖x 0 - z‖ ^ 2 / ((k : ℝ) + 1) ^ 2) ∧
      (0 < windowPower 2 (hammingWindow 2) ∧
        (twoStepWelchEstimator witnessForwardMatrix 2 1 (hammingWindow 2)
          (fun _ _ ↦ WithLp.toLp 2 ![1, 0]) 1 0).PosSemidef) := by
  let SY := autoPowerSpectrum
    (linearForwardProcess witnessForwardMatrix witnessSignalProcess witnessNoiseProcess)
    witnessMeasure 0
  let S0 := autoPowerSpectrum witnessSignalProcess witnessMeasure 0
  let L := oneStepLipschitz witnessForwardMatrix
  have hSY : SY.IsHermitian := autoPowerSpectrum_isHermitian
    (isStationaryZeroMean_linearForwardProcess isStationaryZeroMean_witnessSignalProcess
      isStationaryZeroMean_witnessNoiseProcess indepFun_witnessSignalProcess_witnessNoiseProcess
      witnessForwardMatrix) 0
  have hS0 : S0.IsHermitian :=
    autoPowerSpectrum_isHermitian isStationaryZeroMean_witnessSignalProcess 0
  have hL : 0 < L := witness_oneStepLipschitz_pos
  have hW : 0 < windowPower 2 (hammingWindow 2) := windowPower_hammingWindow_pos (by norm_num)
  refine ⟨SY, S0, L, hSY, hS0, hL, rfl,
    fun k ↦ alg1Seq_isSymm_antisymm witnessForwardMatrix hSY hS0 1 L k,
    fun z k hk ↦ fista_oneStepLasso_convergence witnessForwardMatrix _ zero_le_one hL le_rfl
      _ z hk,
    hW, twoStepWelchEstimator_posSemidef witnessForwardMatrix 2 1 (by norm_num) (by norm_num) hW
      _ 1 0⟩

end NonVacuityWitness

end Papers.arxiv_2411_19225
