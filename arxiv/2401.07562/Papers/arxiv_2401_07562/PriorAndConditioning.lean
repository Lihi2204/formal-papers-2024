module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.Statistics.Bayesian.OrdinaryKriging

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# E-Algorithm Extrapolation, Numerical Analysis-Informed GP Priors, and Objective Conditioning

This module formalizes the classical E-algorithm determinantal extrapolation estimator, the
numerical analysis-informed Gaussian process prior specification, Sherman–Morrison–Woodbury matrix
inversion, the improper objective-prior ($k_0^2 \to \infty$) conditional mean and covariance limit,
identification with Ordinary Kriging, node interpolation, and Gaussian credible intervals from
Sections 1, 2.1, 2.2, 2.6, and Appendix B.2 of Oates, Karvonen, Teckentrup, Strocchi, and Niederer,
*Probabilistic Richardson Extrapolation* (`arXiv:2401.07562v1`).

## Main declarations

* **Section 1 — Classical E-algorithm determinantal extrapolation**: `eAlgorithmDenMatrix`,
  `eAlgorithmNumMatrix`, `eAlgorithmEstimator`,
  `eAlgorithmEstimator_eq_of_ansatz`.
* **Sections 2.1–2.2, 2.6 & Appendix B.2 — Numerical analysis-informed GP prior, Woodbury
  inversion, flat-prior limit $k_0 \to \infty$, continuum-limit formulas, and credible intervals**:
  `scaledErrorKernel`, `naInformedKernel`, `posSemidef_scaledErrorKernel`,
  `posSemidef_naInformedKernel`, `isStrictlyPosDefKernel_scaledErrorKernel`, `scaledErrorGram`,
  `scaledErrorVec`, `posDef_scaledErrorGram`, `finitePriorGram`, `posDef_finitePriorGram`,
  `finitePriorVec`, `finitePriorGram_inv`, `grePosteriorMean`, `greSigmaSq`, `greUnitPosteriorCov`,
  `grePosteriorCov`, `finitePriorPosteriorMean`, `finitePriorUnitPosteriorCov`,
  `tendsto_finitePriorPosteriorMean_atTop`, `tendsto_finitePriorUnitPosteriorCov_atTop`,
  `grePosteriorMean_zero_eq`, `grePosteriorMean_zero_eq_ordinaryKrigingMean`,
  `greUnitPosteriorCov_zero_eq`, `grePosteriorCov_zero_eq`, `greSigmaSq_eq`,
  `greSigmaSq_eq_ordinaryKrigingVarMLE`, `grePosteriorMean_node`, `greUnitPosteriorCov_node_left`,
  `grePosteriorCov_node_left`, `greCredibleInterval`, `mem_greCredibleInterval_iff_Icc`.

## Source correspondence

* Section 1:
  `eAlgorithmDenMatrix`, `eAlgorithmNumMatrix`, `eAlgorithmEstimator`,
  `eAlgorithmEstimator_eq_of_ansatz`.
* Sections 2.1–2.2, 2.6, & Appendix B.2: `scaledErrorKernel`,
  `naInformedKernel`, `scaledErrorGram`, `finitePriorGram_inv`, `grePosteriorMean`, `greSigmaSq`,
  `greUnitPosteriorCov`, `grePosteriorCov`, `tendsto_finitePriorPosteriorMean_atTop`,
  `tendsto_finitePriorUnitPosteriorCov_atTop`, `grePosteriorMean_zero_eq`,
  `grePosteriorCov_zero_eq`, `greSigmaSq_eq`, `greCredibleInterval`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Function Matrix ProbabilityTheory
open scoped Matrix Real Topology BigOperators

namespace Papers.arxiv_2401_07562

/-! ### 1. Classical E-Algorithm Ansatz and Determinantal Extrapolation -/
section EAlgorithm
variable {α : Type*} {n : ℕ}
/-- The $n \times n$ denominator matrix of the classical E-algorithm, with first row identically $1$
and subsequent rows $(g_j(x_k))_{j, k}$. -/
def eAlgorithmDenMatrix (g : Fin (n - 1) → α → ℝ) (x : Fin n → α) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i k : Fin n) ↦ if h : (i : ℕ) = 0 then 1 else g ⟨(i : ℕ) - 1, by omega⟩ (x k)
/-- Definitional expansion of `eAlgorithmDenMatrix`. -/
lemma eAlgorithmDenMatrix_def (g : Fin (n - 1) → α → ℝ) (x : Fin n → α) : eAlgorithmDenMatrix g x =
      Matrix.of fun (i k : Fin n) ↦
        if h : (i : ℕ) = 0 then 1 else g ⟨(i : ℕ) - 1, by omega⟩ (x k) := rfl
/-- Entrywise evaluation of `eAlgorithmDenMatrix`. -/
@[simp, grind =]
lemma eAlgorithmDenMatrix_apply (g : Fin (n - 1) → α → ℝ) (x : Fin n → α) (i k : Fin n) :
    eAlgorithmDenMatrix g x i k =
      if h : (i : ℕ) = 0 then 1 else g ⟨(i : ℕ) - 1, by omega⟩ (x k) := rfl
/-- The $n \times n$ numerator matrix of the classical E-algorithm, with first row $(f(x_k))_k$ and
subsequent rows $(g_j(x_k))_{j, k}$. -/
def eAlgorithmNumMatrix (f : α → ℝ) (g : Fin (n - 1) → α → ℝ) (x : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i k : Fin n) ↦ if h : (i : ℕ) = 0 then f (x k) else g ⟨(i : ℕ) - 1, by omega⟩ (x k)
/-- Definitional expansion of `eAlgorithmNumMatrix`. -/
lemma eAlgorithmNumMatrix_def (f : α → ℝ) (g : Fin (n - 1) → α → ℝ) (x : Fin n → α) :
    eAlgorithmNumMatrix f g x =
      Matrix.of fun (i k : Fin n) ↦
        if h : (i : ℕ) = 0 then f (x k) else g ⟨(i : ℕ) - 1, by omega⟩ (x k) := rfl
/-- Entrywise evaluation of `eAlgorithmNumMatrix`. -/
@[simp, grind =]
lemma eAlgorithmNumMatrix_apply (f : α → ℝ) (g : Fin (n - 1) → α → ℝ) (x : Fin n → α)
    (i k : Fin n) :
    eAlgorithmNumMatrix f g x i k =
      if h : (i : ℕ) = 0 then f (x k) else g ⟨(i : ℕ) - 1, by omega⟩ (x k) := rfl
/-- The classical E-algorithm determinantal ratio estimator. -/
noncomputable def eAlgorithmEstimator (f : α → ℝ) (g : Fin (n - 1) → α → ℝ) (x : Fin n → α) : ℝ :=
  (eAlgorithmNumMatrix f g x).det / (eAlgorithmDenMatrix g x).det
/-- Definitional expansion of `eAlgorithmEstimator`. -/
lemma eAlgorithmEstimator_def (f : α → ℝ) (g : Fin (n - 1) → α → ℝ) (x : Fin n → α) :
    eAlgorithmEstimator f g x =
      (eAlgorithmNumMatrix f g x).det / (eAlgorithmDenMatrix g x).det := rfl
private def eAlgorithmElimMatrix (S : ℝ) (c : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) = 0 then
      if h : (j : ℕ) = 0 then S else c ⟨(j : ℕ) - 1, by omega⟩
    else if i = j then 1 else 0
private lemma eAlgorithmElimMatrix_blockTriangular (S : ℝ) (c : Fin (n - 1) → ℝ) :
    (eAlgorithmElimMatrix S c).BlockTriangular id := by
  intro i j hij
  change j < i at hij
  have hi0 : (i : ℕ) ≠ 0 := by omega
  simp [eAlgorithmElimMatrix, hi0, ne_of_gt hij]
private lemma det_eAlgorithmElimMatrix [NeZero n] (S : ℝ) (c : Fin (n - 1) → ℝ) :
    (eAlgorithmElimMatrix S c).det = S := by
  rw [Matrix.det_of_isUpperTriangular (eAlgorithmElimMatrix_blockTriangular S c)]
  rw [Finset.prod_eq_single (0 : Fin n)]
  · simp [eAlgorithmElimMatrix]
  · intro i _ hi0; simp [eAlgorithmElimMatrix, hi0]
  · intro h; exact (h (Finset.mem_univ 0)).elim
private lemma sum_fin_succ_pred {m : ℕ} (F : Fin (m + 1) → ℝ) :
    (∑ j : Fin (m + 1), F j) = F 0 + ∑ j : Fin m, F j.succ :=
  Fin.sum_univ_succ F
/-- Exact recovery of the continuum limit $S = f(\mathbf{0})$ by the E-algorithm determinantal
estimator: whenever $f(x_k) = S + \sum_j c_j g_j(x_k)$ at the $n$ nodes and
$\det(\text{eAlgorithmDenMatrix}\ g\ x) \ne 0$, `eAlgorithmEstimator f g x = S`. -/
theorem eAlgorithmEstimator_eq_of_ansatz [NeZero n] (f : α → ℝ) (g : Fin (n - 1) → α → ℝ)
    (x : Fin n → α) (S : ℝ) (c : Fin (n - 1) → ℝ)
    (hansatz : ∀ k : Fin n, f (x k) = S + ∑ j : Fin (n - 1), c j * g j (x k))
    (hdet : (eAlgorithmDenMatrix g x).det ≠ 0) :
    eAlgorithmEstimator f g x = S := by
  have hmul : eAlgorithmElimMatrix S c * eAlgorithmDenMatrix g x = eAlgorithmNumMatrix f g x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    ext i k
    rw [Matrix.mul_apply, eAlgorithmNumMatrix_apply]
    by_cases hi : i = 0
    · subst hi
      rw [sum_fin_succ_pred]
      simp [hansatz k, eAlgorithmElimMatrix]
    · have hi_val : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne hi
      rw [Finset.sum_eq_single i]
      · simp [eAlgorithmElimMatrix, hi, hi_val]
      · intro j _ hji; simp [eAlgorithmElimMatrix, hi, hji.symm]
      · intro h; exact (h (Finset.mem_univ i)).elim
  rw [eAlgorithmEstimator_def, ← hmul, Matrix.det_mul, det_eAlgorithmElimMatrix,
    mul_div_cancel_right₀ S hdet]
end EAlgorithm

/-! ### 2. Numerical Analysis-Informed GP Prior, Woodbury Identity, and Objective Prior Limit -/
section PriorAndConditioning
variable {α ι : Type*}
/-- The error-bound-scaled covariance kernel $k_b(\mathbf{x}, \mathbf{x}') = b(\mathbf{x})
b(\mathbf{x}') k_e(\mathbf{x}, \mathbf{x}')$. -/
def scaledErrorKernel (b : α → ℝ) (ke : α → α → ℝ) (x x' : α) : ℝ :=
  b x * b x' * ke x x'
/-- Definitional expansion of `scaledErrorKernel`. -/
@[grind =]
lemma scaledErrorKernel_def (b : α → ℝ) (ke : α → α → ℝ) (x x' : α) :
    scaledErrorKernel b ke x x' = b x * b x' * ke x x' := rfl
/-- Symmetry of `scaledErrorKernel` when `ke` is symmetric. -/
lemma scaledErrorKernel_symm {b : α → ℝ} {ke : α → α → ℝ} (hke : ∀ x y, ke x y = ke y x)
    (x x' : α) :
    scaledErrorKernel b ke x x' = scaledErrorKernel b ke x' x := by
  rw [scaledErrorKernel_def, scaledErrorKernel_def, hke x x', mul_comm (b x) (b x')]
/-- `scaledErrorKernel` vanishes whenever its first argument is a root of $b$. -/
@[simp, grind =]
lemma scaledErrorKernel_eq_zero_of_left {b : α → ℝ} (ke : α → α → ℝ) {x : α} (hx : b x = 0)
    (x' : α) : scaledErrorKernel b ke x x' = 0 := by simp [scaledErrorKernel_def, hx]
/-- `scaledErrorKernel` vanishes whenever its second argument is a root of $b$. -/
@[simp, grind =]
lemma scaledErrorKernel_eq_zero_of_right {b : α → ℝ} (ke : α → α → ℝ) (x : α) {x' : α}
    (hx' : b x' = 0) : scaledErrorKernel b ke x x' = 0 := by simp [scaledErrorKernel_def, hx']
/-- The numerical analysis-informed Gaussian process prior covariance kernel $k(\mathbf{x},
\mathbf{x}') = \sigma^2 (k_0^2 + b(\mathbf{x}) b(\mathbf{x}') k_e(\mathbf{x}, \mathbf{x}'))$. -/
def naInformedKernel (σ k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x x' : α) : ℝ :=
  σ ^ 2 * (k₀ ^ 2 + scaledErrorKernel b ke x x')
/-- Definitional expansion of `naInformedKernel`. -/
@[grind =]
lemma naInformedKernel_def (σ k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x x' : α) :
    naInformedKernel σ k₀ b ke x x' = σ ^ 2 * (k₀ ^ 2 + scaledErrorKernel b ke x x') := rfl
/-- Symmetry of `naInformedKernel` when `ke` is symmetric. -/
lemma naInformedKernel_symm (σ k₀ : ℝ) {b : α → ℝ} {ke : α → α → ℝ}
    (hke : ∀ x y, ke x y = ke y x) (x x' : α) :
    naInformedKernel σ k₀ b ke x x' = naInformedKernel σ k₀ b ke x' x := by
  rw [naInformedKernel_def, naInformedKernel_def, scaledErrorKernel_symm hke]
/-- Positive semidefiniteness of `scaledErrorKernel b ke` on $\mathcal{X}$ when `ke` is positive
semidefinite. -/
theorem posSemidef_scaledErrorKernel (b : α → ℝ) {ke : α → α → ℝ} (hke : Matrix.PosSemidef ke) :
    Matrix.PosSemidef (scaledErrorKernel b ke) := by
  classical
  refine ⟨Matrix.IsHermitian.ext fun x y ↦ ?_, fun v ↦ ?_⟩
  · have hxy : ke x y = ke y x := congrFun (congrFun hke.1 y) x
    simp only [star_trivial, scaledErrorKernel_def, hxy, mul_comm (b y) (b x)]
  · let w : α →₀ ℝ := Finsupp.onFinset v.support (fun i ↦ b i * v i)
      (fun i hi ↦ Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi))
    have hw_apply : ∀ i, w i = b i * v i := fun _ ↦ rfl
    have hw_sub : w.support ⊆ v.support := fun i hi ↦
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul (Finsupp.mem_support_iff.mp hi))
    have hpos := hke.2 w
    rw [Finsupp.sum_of_support_subset w hw_sub _ (fun i _ ↦ by simp)] at hpos
    refine hpos.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finsupp.sum_of_support_subset w hw_sub _ (fun j _ ↦ by simp)]
    simp only [Finsupp.sum, star_trivial, scaledErrorKernel_def, hw_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Positive semidefiniteness of the numerical analysis-informed covariance kernel `naInformedKernel
σ k₀ b ke` on $\mathcal{X}$. -/
theorem posSemidef_naInformedKernel (σ k₀ : ℝ) (b : α → ℝ) {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) :
    Matrix.PosSemidef (naInformedKernel σ k₀ b ke) := by
  have hkb := posSemidef_scaledErrorKernel b hke
  refine ⟨Matrix.IsHermitian.ext fun x y ↦ ?_, fun v ↦ ?_⟩
  · have hxy : scaledErrorKernel b ke x y = scaledErrorKernel b ke y x :=
      congrFun (congrFun hkb.1 y) x
    simp only [star_trivial, naInformedKernel_def, hxy]
  · have hpos := hkb.2 v
    have hdecomp :
        (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * naInformedKernel σ k₀ b ke i j * vj) =
          σ ^ 2 * (k₀ ^ 2 * (v.sum fun i vi ↦ vi) ^ 2 +
            v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * scaledErrorKernel b ke i j * vj) := by
      simp only [Finsupp.sum, star_trivial, naInformedKernel_def, sq (∑ x ∈ v.support, v x),
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdecomp]
    exact mul_nonneg (sq_nonneg σ) (add_nonneg (mul_nonneg (sq_nonneg k₀) (sq_nonneg _)) hpos)
/-- Strict positive definiteness of `scaledErrorKernel b ke` restricted to the non-vanishing locus
$\{x \in \mathcal{X} \mid b(x) \ne 0\}$ when `ke` is strictly positive definite. -/
theorem isStrictlyPosDefKernel_scaledErrorKernel (b : α → ℝ) {ke : α → α → ℝ}
    (hke : Matrix.IsStrictlyPosDefKernel ke) :
    Matrix.IsStrictlyPosDefKernel
      (fun x y : {z : α // b z ≠ 0} ↦ scaledErrorKernel b ke x.1 y.1) := by
  rw [Matrix.isStrictlyPosDefKernel_iff] at hke ⊢
  refine ⟨fun x y ↦ scaledErrorKernel_symm hke.1 x.1 y.1, fun N x hx c hc ↦ ?_⟩
  let c' : Fin (N + 1) → ℝ := fun j ↦ c j * b (x j).1
  have hc' : c' ≠ 0 := fun h0 ↦ hc <| funext fun j ↦
    (mul_eq_zero.mp (congrFun h0 j)).resolve_right (x j).2
  refine (hke.2 N (fun j ↦ (x j).1) (Subtype.val_injective.comp hx) c' hc').trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [c', scaledErrorKernel]; ring
/-- The $n \times n$ scaled error Gram matrix $\mathbf{K}_b$ with entries $(\mathbf{K}_b)_{i, j} =
k_b(x_i, x_j)$. -/
def scaledErrorGram (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ scaledErrorKernel b ke (x i) (x j)
/-- Definitional expansion of `scaledErrorGram`. -/
lemma scaledErrorGram_def (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) :
    scaledErrorGram b ke x = Matrix.of fun i j ↦ scaledErrorKernel b ke (x i) (x j) := rfl
/-- Entrywise evaluation of `scaledErrorGram`. -/
@[simp, grind =]
lemma scaledErrorGram_apply (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (i j : ι) :
    scaledErrorGram b ke x i j = scaledErrorKernel b ke (x i) (x j) := rfl
/-- Symmetry of `scaledErrorGram` when `ke` is symmetric. -/
lemma isSymm_scaledErrorGram (b : α → ℝ) {ke : α → α → ℝ} (hke : ∀ x y, ke x y = ke y x)
    (x : ι → α) : (scaledErrorGram b ke x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ scaledErrorKernel_symm hke (x j) (x i)
/-- Positive definiteness of `scaledErrorGram b ke x` at distinct nodes $x_i$ with $b(x_i) \ne 0$
when `ke` is strictly positive definite. -/
theorem posDef_scaledErrorGram {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.IsStrictlyPosDefKernel ke) {x : ι → α} (hx : Function.Injective x)
    (hb : ∀ i, b (x i) ≠ 0) : (scaledErrorGram b ke x).PosDef := by
  let xSub : ι → {z : α // b z ≠ 0} := fun i ↦ ⟨x i, hb i⟩
  exact (isStrictlyPosDefKernel_scaledErrorKernel b hke).posDef_of_injective
    (fun i j hij ↦ hx (congrArg Subtype.val hij) : Function.Injective xSub)
/-- The scaled error cross-covariance vector $\mathbf{k}_b(z)$ with entries $(\mathbf{k}_b(z))_i =
k_b(x_i, z)$. -/
def scaledErrorVec (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z : α) : ι → ℝ :=
  fun i ↦ scaledErrorKernel b ke (x i) z
/-- Definitional expansion of `scaledErrorVec`. -/
lemma scaledErrorVec_def (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z : α) :
    scaledErrorVec b ke x z = fun i ↦ scaledErrorKernel b ke (x i) z := rfl
/-- Entrywise evaluation of `scaledErrorVec`. -/
@[simp, grind =]
lemma scaledErrorVec_apply (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z : α) (i : ι) :
    scaledErrorVec b ke x z i = scaledErrorKernel b ke (x i) z := rfl
/-- At any root $z_0$ of the error bound $b(z_0) = 0$, $\mathbf{k}_b(z_0) = 0$. -/
@[simp, grind =]
lemma scaledErrorVec_eq_zero_of_eq_zero (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) {z₀ : α}
    (hz₀ : b z₀ = 0) : scaledErrorVec b ke x z₀ = 0 := by ext i; simp [hz₀]
/-- The unscaled finite-$k_0$ prior Gram matrix $\mathbf{K} = \mathbf{K}_b + k_0^2 \mathbf{1}
\mathbf{1}^\top$. -/
def finitePriorGram (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) : Matrix ι ι ℝ :=
  scaledErrorGram b ke x + Matrix.of fun _ _ ↦ k₀ ^ 2
/-- Definitional expansion of `finitePriorGram`. -/
lemma finitePriorGram_def (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) :
    finitePriorGram k₀ b ke x = scaledErrorGram b ke x + Matrix.of fun _ _ ↦ k₀ ^ 2 := rfl
/-- Entrywise evaluation of `finitePriorGram`. -/
@[simp, grind =]
lemma finitePriorGram_apply (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (i j : ι) :
    finitePriorGram k₀ b ke x i j = scaledErrorKernel b ke (x i) (x j) + k₀ ^ 2 := rfl
/-- Positive definiteness of `finitePriorGram k₀ b ke x` whenever `scaledErrorGram b ke x` is
positive definite. -/
theorem posDef_finitePriorGram (k₀ : ℝ) {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) : (finitePriorGram k₀ b ke x).PosDef := by
  refine hKb.add_posSemidef ⟨Matrix.IsHermitian.ext fun _ _ ↦ rfl, fun v ↦ ?_⟩
  have h : (v.sum fun i vi ↦ v.sum fun j vj ↦
      star vi * (Matrix.of fun _ _ : ι ↦ k₀ ^ 2) i j * vj) =
      k₀ ^ 2 * (v.sum fun i vi ↦ vi) ^ 2 := by
    simp only [Finsupp.sum, Matrix.of_apply, star_trivial, sq (∑ i ∈ v.support, v i),
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]; exact mul_nonneg (sq_nonneg k₀) (sq_nonneg _)
/-- The unscaled finite-$k_0$ prior cross-covariance vector $\mathbf{k}(z) = k_0^2 \mathbf{1} +
\mathbf{k}_b(z)$. -/
def finitePriorVec (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z : α) : ι → ℝ :=
  fun i ↦ k₀ ^ 2 + scaledErrorKernel b ke (x i) z
/-- Definitional expansion of `finitePriorVec`. -/
lemma finitePriorVec_def (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z : α) :
    finitePriorVec k₀ b ke x z = fun i ↦ k₀ ^ 2 + scaledErrorKernel b ke (x i) z := rfl
/-- Entrywise evaluation of `finitePriorVec`. -/
@[simp, grind =]
lemma finitePriorVec_apply (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z : α) (i : ι) :
    finitePriorVec k₀ b ke x z i = k₀ ^ 2 + scaledErrorKernel b ke (x i) z := rfl
section FintypeHelpers
variable [Fintype ι]
private lemma mul_vecMulVec (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]
private lemma vecMulVec_mul (u v : ι → ℝ) (A : Matrix ι ι ℝ) :
    Matrix.vecMulVec u v * A = Matrix.vecMulVec u (Aᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
private lemma vecMulVec_mul_vecMulVec (u₁ v₁ u₂ v₂ : ι → ℝ) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (dotProduct v₁ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
private lemma vecMulVec_mulVec (u v w : ι → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (dotProduct v w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
private lemma dotProduct_finitePriorVec (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α)
    (z : α) (w : ι → ℝ) :
    dotProduct (finitePriorVec k₀ b ke x z) w =
      k₀ ^ 2 * dotProduct (fun _ ↦ 1) w + dotProduct (scaledErrorVec b ke x z) w := by
  have h : finitePriorVec k₀ b ke x z = k₀ ^ 2 • (fun _ ↦ 1) + scaledErrorVec b ke x z := by
    ext i; simp [finitePriorVec_apply, scaledErrorVec_apply]
  rw [h, add_dotProduct, smul_dotProduct, smul_eq_mul]
private lemma mulVec_finitePriorVec (A : Matrix ι ι ℝ) (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ)
    (x : ι → α) (z : α) :
    A *ᵥ finitePriorVec k₀ b ke x z =
      k₀ ^ 2 • (A *ᵥ fun _ ↦ 1) + A *ᵥ scaledErrorVec b ke x z := by
  have h : finitePriorVec k₀ b ke x z = k₀ ^ 2 • (fun _ ↦ 1) + scaledErrorVec b ke x z := by
    ext i; simp [finitePriorVec_apply, scaledErrorVec_apply]
  rw [h, Matrix.mulVec_add, Matrix.mulVec_smul]
end FintypeHelpers
section FintypeConditioning
variable [Fintype ι] [DecidableEq ι]
private lemma ones_dotProduct_inv_ones_pos [Nonempty ι] {K : Matrix ι ι ℝ} (hK : K.PosDef) :
    0 < dotProduct (fun _ ↦ 1) (K⁻¹ *ᵥ (fun _ ↦ 1)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i₀)
  simpa using hK.inv.dotProduct_mulVec_pos hne
/-- **Sherman–Morrison–Woodbury matrix inversion identity**: for any positive definite Gram matrix
$\mathbf{K}_b = \text{scaledErrorGram}\ b\ k_e\ x$ on a nonempty index set and any $k_0 \ne 0$,
$(\mathbf{K}_b + k_0^2 \mathbf{1}\mathbf{1}^\top)^{-1} = \mathbf{K}_b^{-1} - (k_0^{-2} +
\mathbf{1}^\top \mathbf{K}_b^{-1} \mathbf{1})^{-1} (\mathbf{K}_b^{-1} \mathbf{1})(\mathbf{K}_b^{-1}
\mathbf{1})^\top$. -/
theorem finitePriorGram_inv [Nonempty ι] {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {b : α → ℝ} {ke : α → α → ℝ}
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) :
    (finitePriorGram k₀ b ke x)⁻¹ =
      (scaledErrorGram b ke x)⁻¹ -
        (k₀ ^ (-2 : ℤ) +
          dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1))⁻¹ •
          Matrix.vecMulVec ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)
            ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by
  set K := scaledErrorGram b ke x; set ones : ι → ℝ := fun _ ↦ 1; set u : ι → ℝ := K⁻¹ *ᵥ ones
  set s : ℝ := dotProduct ones u; set d : ℝ := k₀ ^ (-2 : ℤ) + s
  have hs_pos : 0 < s := ones_dotProduct_inv_ones_pos hKb
  have hk₀_sq : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  have hk₀_zpow : k₀ ^ (-2 : ℤ) = (k₀ ^ 2)⁻¹ := by rw [_root_.zpow_neg, zpow_two, ← sq]
  have hd_pos : 0 < (k₀ ^ 2)⁻¹ + s := by positivity
  have hKu : K *ᵥ u = ones := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKb.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hKinv_ones : (K⁻¹)ᵀ *ᵥ ones = u := by
    have hKinv_symm : (K⁻¹)ᵀ = K⁻¹ := hKb.isHermitian.inv.eq
    rw [hKinv_symm]
  have hones : (Matrix.of fun _ _ : ι ↦ k₀ ^ 2) = k₀ ^ 2 • Matrix.vecMulVec ones ones := by
    ext i j; simp [ones, Matrix.vecMulVec_apply]
  have hpart1 : K * (K⁻¹ - d⁻¹ • Matrix.vecMulVec u u) = 1 - d⁻¹ • Matrix.vecMulVec ones u := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ hKb.det_pos.ne'.isUnit, Matrix.mul_smul,
      mul_vecMulVec, hKu]
  have hpart2 : (Matrix.of fun _ _ : ι ↦ k₀ ^ 2) * (K⁻¹ - d⁻¹ • Matrix.vecMulVec u u) =
      (k₀ ^ 2 * (1 - d⁻¹ * s)) • Matrix.vecMulVec ones u := by
    rw [hones, Matrix.smul_mul, Matrix.mul_sub, vecMulVec_mul, hKinv_ones, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, smul_sub, smul_smul, smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcoeff : -d⁻¹ + k₀ ^ 2 * (1 - d⁻¹ * s) = 0 := by
    dsimp only [d]; rw [hk₀_zpow]; field_simp [hd_pos.ne', hk₀_sq.ne']; ring
  apply Matrix.inv_eq_right_inv
  rw [finitePriorGram_def, Matrix.add_mul, hpart1, hpart2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linarith [congrArg (· * Matrix.vecMulVec ones u i j) hcoeff]
/-- The Gauss–Richardson posterior mean function $m_n[f](z)$ in the objective prior limit $k_0^2 \to
\infty$. -/
noncomputable def grePosteriorMean (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ)
    (z : α) : ℝ :=
  let μ := ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y
  μ + dotProduct (scaledErrorVec b ke x z)
    ((scaledErrorGram b ke x)⁻¹ *ᵥ (y - μ • fun _ ↦ 1))
/-- Definitional expansion of `grePosteriorMean`. -/
lemma grePosteriorMean_def (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) (z : α) :
    grePosteriorMean b ke x y z =
      ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y +
        dotProduct (scaledErrorVec b ke x z)
          ((scaledErrorGram b ke x)⁻¹ *ᵥ
            (y - ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y •
              fun _ ↦ 1)) := rfl
/-- Identification of `grePosteriorMean` with `ProbabilityTheory.simpleKrigingMean` evaluated at the
ordinary kriging mean estimator `ProbabilityTheory.ordinaryKrigingMean`. -/
theorem grePosteriorMean_eq_simpleKrigingMean {b : α → ℝ} {ke : α → α → ℝ}
    (hke : ∀ u v, ke u v = ke v u) (x : ι → α) (y : ι → ℝ) (z : α) :
    grePosteriorMean b ke x y z =
      ProbabilityTheory.simpleKrigingMean (scaledErrorGram b ke x) (scaledErrorVec b ke x z) y
        (ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y) := by
  have hsymm : ((scaledErrorGram b ke x)⁻¹)ᵀ = (scaledErrorGram b ke x)⁻¹ :=
    (isSymm_scaledErrorGram b hke x).inv.eq
  rw [grePosteriorMean_def, ProbabilityTheory.simpleKrigingMean_def]
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
/-- The Gauss–Richardson profile variance estimator $\sigma_n^2[f]$, defined as
`ProbabilityTheory.ordinaryKrigingVarMLE (scaledErrorGram b ke x) y`. -/
noncomputable def greSigmaSq (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) : ℝ :=
  ProbabilityTheory.ordinaryKrigingVarMLE (scaledErrorGram b ke x) y
/-- Definitional identification of `greSigmaSq` with `ProbabilityTheory.ordinaryKrigingVarMLE`. -/
lemma greSigmaSq_eq_ordinaryKrigingVarMLE (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) :
    greSigmaSq b ke x y = ProbabilityTheory.ordinaryKrigingVarMLE (scaledErrorGram b ke x) y := rfl
/-- Explicit expanded quadratic-form expression for `greSigmaSq`. -/
theorem greSigmaSq_eq [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) :
    greSigmaSq b ke x y =
      (dotProduct y ((scaledErrorGram b ke x)⁻¹ *ᵥ y) -
        (dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ y)) ^ 2 /
          dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)) /
        (Fintype.card ι : ℝ) := by
  set K := scaledErrorGram b ke x; set ones : ι → ℝ := fun _ ↦ 1
  set s : ℝ := dotProduct ones (K⁻¹ *ᵥ ones); set b_num : ℝ := dotProduct ones (K⁻¹ *ᵥ y)
  have hs_ne : s ≠ 0 := (ones_dotProduct_inv_ones_pos hKb).ne'
  have hsymm : (K⁻¹)ᵀ = K⁻¹ := hKb.isHermitian.inv.eq
  have hy1 : dotProduct y (K⁻¹ *ᵥ ones) = b_num := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  rw [greSigmaSq_eq_ordinaryKrigingVarMLE, ProbabilityTheory.ordinaryKrigingVarMLE_def,
    ProbabilityTheory.ordinaryKrigingMean_def]
  congr 1
  change dotProduct (y - (b_num / s) • ones) (K⁻¹ *ᵥ (y - (b_num / s) • ones)) =
    dotProduct y (K⁻¹ *ᵥ y) - b_num ^ 2 / s
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, hy1]
  change dotProduct y (K⁻¹ *ᵥ y) - b_num / s * b_num -
      (b_num / s * b_num - b_num / s * (b_num / s * s)) =
    dotProduct y (K⁻¹ *ᵥ y) - b_num ^ 2 / s
  field_simp [hs_ne]; ring
/-- The unscaled Gauss–Richardson posterior covariance kernel in the objective prior limit $k_0^2
\to \infty$. -/
noncomputable def greUnitPosteriorCov (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z z' : α) : ℝ :=
  scaledErrorKernel b ke z z' -
    dotProduct (scaledErrorVec b ke x z)
      ((scaledErrorGram b ke x)⁻¹ *ᵥ scaledErrorVec b ke x z') +
    (dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) *
      (dotProduct (scaledErrorVec b ke x z') ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) /
      dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)
/-- Definitional expansion of `greUnitPosteriorCov`. -/
lemma greUnitPosteriorCov_def (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z z' : α) :
    greUnitPosteriorCov b ke x z z' =
      scaledErrorKernel b ke z z' -
        dotProduct (scaledErrorVec b ke x z)
          ((scaledErrorGram b ke x)⁻¹ *ᵥ scaledErrorVec b ke x z') +
        (dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) *
          (dotProduct (scaledErrorVec b ke x z') ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) /
          dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := rfl
/-- The scaled Gauss–Richardson posterior covariance function $k_n[f](z, z') = \sigma_n^2[f] \cdot
\text{greUnitPosteriorCov}(z, z')$. -/
noncomputable def grePosteriorCov (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ)
    (z z' : α) : ℝ :=
  greSigmaSq b ke x y * greUnitPosteriorCov b ke x z z'
/-- Definitional expansion of `grePosteriorCov`. -/
lemma grePosteriorCov_def (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) (z z' : α) :
    grePosteriorCov b ke x y z z' = greSigmaSq b ke x y * greUnitPosteriorCov b ke x z z' := rfl
/-- The finite-$k_0$ Gaussian process posterior mean $\mathbf{k}(z)^\top \mathbf{K}^{-1} y$. -/
noncomputable def finitePriorPosteriorMean (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α)
    (y : ι → ℝ) (z : α) : ℝ :=
  dotProduct (finitePriorVec k₀ b ke x z) ((finitePriorGram k₀ b ke x)⁻¹ *ᵥ y)
/-- Definitional expansion of `finitePriorPosteriorMean`. -/
lemma finitePriorPosteriorMean_def (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α)
    (y : ι → ℝ) (z : α) :
    finitePriorPosteriorMean k₀ b ke x y z =
      dotProduct (finitePriorVec k₀ b ke x z) ((finitePriorGram k₀ b ke x)⁻¹ *ᵥ y) := rfl
/-- The finite-$k_0$ unscaled Gaussian process posterior covariance $(k_0^2 + k_b(z, z')) -
\mathbf{k}(z)^\top \mathbf{K}^{-1} \mathbf{k}(z')$. -/
noncomputable def finitePriorUnitPosteriorCov (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α)
    (z z' : α) : ℝ :=
  (k₀ ^ 2 + scaledErrorKernel b ke z z') -
    dotProduct (finitePriorVec k₀ b ke x z)
      ((finitePriorGram k₀ b ke x)⁻¹ *ᵥ finitePriorVec k₀ b ke x z')
/-- Definitional expansion of `finitePriorUnitPosteriorCov`. -/
lemma finitePriorUnitPosteriorCov_def (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (z z' : α) :
    finitePriorUnitPosteriorCov k₀ b ke x z z' =
      (k₀ ^ 2 + scaledErrorKernel b ke z z') -
        dotProduct (finitePriorVec k₀ b ke x z)
          ((finitePriorGram k₀ b ke x)⁻¹ *ᵥ finitePriorVec k₀ b ke x z') := rfl
private lemma finitePriorGram_inv_mulVec [Nonempty ι] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef)
    (v : ι → ℝ) :
    (finitePriorGram k₀ b ke x)⁻¹ *ᵥ v =
      (scaledErrorGram b ke x)⁻¹ *ᵥ v -
        ((k₀ ^ (-2 : ℤ) +
            dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1))⁻¹ *
          dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ v)) •
          ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by
  have hsymm : ((scaledErrorGram b ke x)⁻¹)ᵀ = (scaledErrorGram b ke x)⁻¹ :=
    hKb.isHermitian.inv.eq
  have hdot : dotProduct ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) v =
      dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  rw [finitePriorGram_inv hk₀ hKb, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
    hdot, smul_smul]
/-- Exact closed-form Woodbury expansion of `finitePriorPosteriorMean` for finite $k_0 \ne 0$. -/
theorem finitePriorPosteriorMean_eq_of_ne_zero [Nonempty ι] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef)
    (y : ι → ℝ) (z : α) :
    finitePriorPosteriorMean k₀ b ke x y z =
      dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ y) +
        (1 - dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)) *
          dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ y) /
          (k₀ ^ (-2 : ℤ) + dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)) := by
  have hs_pos : 0 < dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) :=
    ones_dotProduct_inv_ones_pos hKb
  have hk₀_sq : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  have hk₀_zpow : k₀ ^ (-2 : ℤ) = (k₀ ^ 2)⁻¹ := by rw [_root_.zpow_neg, zpow_two, ← sq]
  have hd_pos : 0 < (k₀ ^ 2)⁻¹ +
      dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by positivity
  rw [finitePriorPosteriorMean_def, dotProduct_finitePriorVec, finitePriorGram_inv_mulVec hk₀ hKb y,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hk₀_zpow]
  field_simp [hd_pos.ne', hk₀_sq.ne']
  ring
/-- Exact closed-form Woodbury expansion of `finitePriorUnitPosteriorCov` for finite $k_0 \ne 0$. -/
theorem finitePriorUnitPosteriorCov_eq_of_ne_zero [Nonempty ι] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef)
    (z z' : α) :
    finitePriorUnitPosteriorCov k₀ b ke x z z' =
      scaledErrorKernel b ke z z' -
        dotProduct (scaledErrorVec b ke x z)
          ((scaledErrorGram b ke x)⁻¹ *ᵥ scaledErrorVec b ke x z') +
        (dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) *
          (dotProduct (scaledErrorVec b ke x z') ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) /
          (k₀ ^ (-2 : ℤ) + dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)) := by
  have hs_pos : 0 < dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) :=
    ones_dotProduct_inv_ones_pos hKb
  have hk₀_sq : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  have hk₀_zpow : k₀ ^ (-2 : ℤ) = (k₀ ^ 2)⁻¹ := by rw [_root_.zpow_neg, zpow_two, ← sq]
  have hd_pos : 0 < (k₀ ^ 2)⁻¹ +
      dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by positivity
  have hsymm : ((scaledErrorGram b ke x)⁻¹)ᵀ = (scaledErrorGram b ke x)⁻¹ :=
    hKb.isHermitian.inv.eq
  have h1_dot : dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ scaledErrorVec b ke x z') =
      dotProduct (scaledErrorVec b ke x z') ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  rw [finitePriorUnitPosteriorCov_def, dotProduct_finitePriorVec,
    finitePriorGram_inv_mulVec hk₀ hKb (finitePriorVec k₀ b ke x z'), mulVec_finitePriorVec,
    dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, h1_dot, hk₀_zpow]
  field_simp [hd_pos.ne', hk₀_sq.ne']
  ring
private lemma tendsto_zpow_neg_two_atTop : Tendsto (fun k₀ : ℝ ↦ k₀ ^ (-2 : ℤ)) atTop (𝓝 0) := by
  have h : (fun k₀ : ℝ ↦ k₀ ^ (-2 : ℤ)) = fun k₀ : ℝ ↦ (k₀ * k₀)⁻¹ := by
    ext k₀; rw [_root_.zpow_neg, zpow_two]
  rw [h]
  exact Tendsto.inv_tendsto_atTop (Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id)
/-- **Objective flat-prior limit for the Gauss–Richardson posterior mean**: as $k_0 \to \infty$, the
finite-$k_0$ Gaussian process posterior mean converges pointwise to `grePosteriorMean b ke x y z`.
-/
theorem tendsto_finitePriorPosteriorMean_atTop [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ}
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) (z : α) :
    Tendsto (fun k₀ : ℝ ↦ finitePriorPosteriorMean k₀ b ke x y z) atTop
      (𝓝 (grePosteriorMean b ke x y z)) := by
  have hs_ne : dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 :=
    (ones_dotProduct_inv_ones_pos hKb).ne'
  have hlim_eq : grePosteriorMean b ke x y z =
      dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ y) +
        (1 - dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)) *
          dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ y) /
          (0 + dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)) := by
    rw [grePosteriorMean_def, ProbabilityTheory.ordinaryKrigingMean_def,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      zero_add]
    field_simp [hs_ne]; ring
  rw [hlim_eq]
  refine Tendsto.congr' ?_
    (tendsto_const_nhds.add
      (tendsto_const_nhds.div (tendsto_zpow_neg_two_atTop.add tendsto_const_nhds)
        (by simpa using hs_ne)))
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with k₀ hk₀
  exact (finitePriorPosteriorMean_eq_of_ne_zero (ne_of_gt hk₀) hKb y z).symm
/-- **Objective flat-prior limit for the Gauss–Richardson unscaled posterior covariance**: as $k_0
\to \infty$, the finite-$k_0$ unscaled Gaussian process posterior covariance converges pointwise to
`greUnitPosteriorCov b ke x z z'`. -/
theorem tendsto_finitePriorUnitPosteriorCov_atTop [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ}
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) (z z' : α) :
    Tendsto (fun k₀ : ℝ ↦ finitePriorUnitPosteriorCov k₀ b ke x z z') atTop
      (𝓝 (greUnitPosteriorCov b ke x z z')) := by
  have hs_ne : dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 :=
    (ones_dotProduct_inv_ones_pos hKb).ne'
  have hlim_eq : greUnitPosteriorCov b ke x z z' =
      scaledErrorKernel b ke z z' -
        dotProduct (scaledErrorVec b ke x z)
          ((scaledErrorGram b ke x)⁻¹ *ᵥ scaledErrorVec b ke x z') +
        (dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) *
          (dotProduct (scaledErrorVec b ke x z') ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) /
          (0 + dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)) := by
    rw [greUnitPosteriorCov_def, zero_add]
  rw [hlim_eq]
  refine Tendsto.congr' ?_
    (tendsto_const_nhds.add
      (tendsto_const_nhds.div (tendsto_zpow_neg_two_atTop.add tendsto_const_nhds)
        (by simpa using hs_ne)))
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with k₀ hk₀
  exact (finitePriorUnitPosteriorCov_eq_of_ne_zero (ne_of_gt hk₀) hKb z z').symm
/-- Continuum-limit simplification of the Gauss–Richardson posterior mean at any root $z_0$ of
$b(z_0) = 0$. -/
theorem grePosteriorMean_zero_eq (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) {z₀ : α}
    (hz₀ : b z₀ = 0) :
    grePosteriorMean b ke x y z₀ =
      dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ y) /
        dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by
  simp [grePosteriorMean_def, ProbabilityTheory.ordinaryKrigingMean_def, hz₀]
/-- Identification of the continuum-limit Gauss–Richardson point estimator $m_n[f](z_0)$ at $b(z_0)
= 0$ with `ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y`. -/
@[simp, grind =]
theorem grePosteriorMean_zero_eq_ordinaryKrigingMean (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α)
    (y : ι → ℝ) {z₀ : α} (hz₀ : b z₀ = 0) :
    grePosteriorMean b ke x y z₀ =
      ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y := by
  simp [grePosteriorMean_def, hz₀]
/-- Continuum-limit simplification of the unscaled Gauss–Richardson posterior variance at $b(z_0) =
0$. -/
theorem greUnitPosteriorCov_zero_eq (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) {z₀ : α}
    (hz₀ : b z₀ = 0) :
    greUnitPosteriorCov b ke x z₀ z₀ =
      (dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1))⁻¹ := by
  simp [greUnitPosteriorCov_def, hz₀]
/-- Continuum-limit simplification of the scaled Gauss–Richardson posterior variance at $b(z_0) =
0$. -/
theorem grePosteriorCov_zero_eq (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) {z₀ : α}
    (hz₀ : b z₀ = 0) :
    grePosteriorCov b ke x y z₀ z₀ =
      greSigmaSq b ke x y /
        dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by
  rw [grePosteriorCov_def, greUnitPosteriorCov_zero_eq b ke x hz₀, div_eq_mul_inv]
private lemma inv_mulVec_scaledErrorVec_node {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (i : ι) :
    (scaledErrorGram b ke x)⁻¹ *ᵥ scaledErrorVec b ke x (x i) = Pi.single i 1 := by
  have hcol : scaledErrorVec b ke x (x i) = scaledErrorGram b ke x *ᵥ Pi.single i 1 := by
    ext j; simp [Matrix.mulVec_single, scaledErrorGram_def]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKb.det_pos.ne'.isUnit,
    Matrix.one_mulVec]
/-- Exact nodal interpolation of the Gauss–Richardson posterior mean at training nodes: $m_n[f](x_i)
= y_i$. -/
theorem grePosteriorMean_node {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) (i : ι) :
    grePosteriorMean b ke x y (x i) = y i := by
  have hsymm : ((scaledErrorGram b ke x)⁻¹)ᵀ = (scaledErrorGram b ke x)⁻¹ :=
    hKb.isHermitian.inv.eq
  rw [grePosteriorMean_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
    inv_mulVec_scaledErrorVec_node hKb i]
  simp
/-- Exact vanishing of the unscaled Gauss–Richardson posterior covariance at any training node
$x_i$: $\text{greUnitPosteriorCov}(x_i, z') = 0$. -/
theorem greUnitPosteriorCov_node_left {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (i : ι) (z' : α) :
    greUnitPosteriorCov b ke x (x i) z' = 0 := by
  have hsymm : ((scaledErrorGram b ke x)⁻¹)ᵀ = (scaledErrorGram b ke x)⁻¹ :=
    hKb.isHermitian.inv.eq
  have h1 : dotProduct (scaledErrorVec b ke x (x i))
      ((scaledErrorGram b ke x)⁻¹ *ᵥ scaledErrorVec b ke x z') =
      scaledErrorKernel b ke (x i) z' := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
      inv_mulVec_scaledErrorVec_node hKb i]
    simp [scaledErrorVec_def]
  have h2 : dotProduct (scaledErrorVec b ke x (x i))
      ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
      inv_mulVec_scaledErrorVec_node hKb i]
    simp
  rw [greUnitPosteriorCov_def, h1, h2]; ring
/-- Exact vanishing of the scaled Gauss–Richardson posterior covariance at any training node $x_i$:
$k_n[f](x_i, z') = 0$. -/
theorem grePosteriorCov_node_left {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) (i : ι) (z' : α) :
    grePosteriorCov b ke x y (x i) z' = 0 := by
  rw [grePosteriorCov_def, greUnitPosteriorCov_node_left hKb i z', mul_zero]
/-- The Gauss–Richardson $100(1-\alpha)\%$ credible interval, parameterized by the standard normal
quantile $q = \Phi^{-1}(1 - \alpha / 2)$. -/
def greCredibleInterval (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) (z₀ : α)
    (q : ℝ) : Set ℝ :=
  {v : ℝ | |v - grePosteriorMean b ke x y z₀| / √(grePosteriorCov b ke x y z₀ z₀) ≤ q}
/-- Definitional expansion of `greCredibleInterval`. -/
lemma greCredibleInterval_def (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) (z₀ : α)
    (q : ℝ) :
    greCredibleInterval b ke x y z₀ q =
      {v : ℝ | |v - grePosteriorMean b ke x y z₀| / √(grePosteriorCov b ke x y z₀ z₀) ≤ q} := rfl
/-- When the posterior variance $k_n[f](z_0, z_0)$ is strictly positive, the credible set
`greCredibleInterval` coincides with the closed interval $[m_n[f](z_0) - q \sqrt{k_n[f](z_0,
z_0)},\, m_n[f](z_0) + q \sqrt{k_n[f](z_0, z_0)}]$. -/
theorem mem_greCredibleInterval_iff_Icc {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α} {y : ι → ℝ}
    {z₀ : α} (hvar : 0 < grePosteriorCov b ke x y z₀ z₀) (q v : ℝ) :
    v ∈ greCredibleInterval b ke x y z₀ q ↔
      v ∈ Set.Icc
        (grePosteriorMean b ke x y z₀ - q * √(grePosteriorCov b ke x y z₀ z₀))
        (grePosteriorMean b ke x y z₀ + q * √(grePosteriorCov b ke x y z₀ z₀)) := by
  have hsqrt : 0 < √(grePosteriorCov b ke x y z₀ z₀) := Real.sqrt_pos.mpr hvar
  rw [greCredibleInterval_def, Set.mem_ofPred_eq, div_le_iff₀ hsqrt, abs_sub_le_iff, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
end FintypeConditioning
end PriorAndConditioning

end Papers.arxiv_2401_07562
