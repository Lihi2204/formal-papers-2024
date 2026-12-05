module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2410_08607.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment

/-!
# Riemannian Gradient Descent (RGD–JBSD): Objectives, Tangent Projection, and Retraction

This module formalizes the optimization formulations, Riemannian tangent-space projection, and
Riemannian Gradient Descent algorithm (`Algorithm 1: RGD--JBSD`) from Section III (*Algorithms*)
and the retraction inequality from Section VI (*Proof of Main Result*) of Xiang et al.,
*"Riemannian Gradient Descent Method to Joint Blind Super-Resolution and Demixing in ISAC"*
(`arXiv:2410.08607v1`):

1. **Euclidean vector and product-manifold Frobenius norms**:
   - `vecL2NormSq`, `vecL2Norm`: Euclidean $\ell_2$ norm on $\mathbb{C}^n$.
   - `prodFrobNormSq`, `prodFrobNorm`: product Frobenius norm on
     $\big(\mathbb{C}^{(n_1 \times s) \times n_2}\big)^K$.
2. **Optimization problems `\eqref{tmp}`, lifted constrained problem, and `\eqref{opti}`**:
   - `unliftedObjective`, `liftedConstrainedObjective`, `rgdObjective`: the non-convex rank-$r$
     recovery objective `\eqref{tmp}`, the lifted formulation on $\mathcal{M}_{k,r}$, and the
     penalized product-manifold objective $f(\bm{Z})$ in `\eqref{opti}`, together with their
     equivalence on the vectorized Hankel subspace $\bm{Z}_k = \mathcal{G}\mathcal{D}(\bm{X}_k)$.
   - `rgdGradient`: the Euclidean gradient $\bm{G}_{k,t}$ in `\eqref{gradient}` and the exact
     residual identity
     $(\bm{Z}_{k,t} - \bm{Z}_{k,\natural}) - \bm{G}_{k,t} =
     \mathcal{G}\mathcal{G}^*(\bm{Z}_{k,t} - \bm{Z}_{k,\natural}) -
     \mathcal{G}\mathcal{A}_k^* \mathcal{A}\mathcal{G}^*(\bm{Z}_t - \bm{Z}_\natural)$.
3. **Compact SVD, tangent space $T_{k,t}$, and orthogonal tangent projection**:
   - `IsPosCompactSVD`, `svdTangentSpace`, `svdTangentProj`: compact singular value decomposition
     $\bm{Z} = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$, the rank-$r$ manifold tangent space
     $T_{k,t} = \{\bm{U}\bm{A}^{\mathsf{H}} + \bm{B}\bm{V}^{\mathsf{H}}\}$, and the tangent-space
     projection $\mathcal{P}_{T_{k,t}}(\bm{Y}) = \bm{U}\bm{U}^{\mathsf{H}}\bm{Y} +
     \bm{Y}\bm{V}\bm{V}^{\mathsf{H}} - \bm{U}\bm{U}^{\mathsf{H}}\bm{Y}\bm{V}\bm{V}^{\mathsf{H}}$.
   - `colProj`, `rowProj`, `tangentProj`, `tangentComplProj`: intrinsic Moore–Penrose column, row,
     and tangent-space orthogonal projections via `Matrix.pinv`, proved to coincide with
     $\bm{U}\bm{U}^{\mathsf{H}}$, $\bm{V}\bm{V}^{\mathsf{H}}$, and `svdTangentProj` for every
     positive compact SVD.
4. **Algorithm 1 (`RGD--JBSD`) and truncated-SVD retraction bound**:
   - `rgdTangentStep`, `rgdRetract`, `rgdStep`, `rgdIter`: the tangent-space gradient step
     $\bm{W}_{k,t} = \bm{Z}_{k,t} - \alpha_t \mathcal{P}_{T_{k,t}}(\bm{G}_{k,t})$ and
     rank-$r$ truncated-SVD retraction $\bm{Z}_{k,t+1} = \mathcal{P}_r(\bm{W}_{k,t})$
     (built on `LinearMap.rightSingularBasis`), plus the factor-$2$ retraction error bound
     $\|\bm{Z}_{t+1} - \bm{Z}_\natural\|_{\mathsf{F}} \le
     2 \|\bm{W}_t - \bm{Z}_\natural\|_{\mathsf{F}}$ (`iccFIHT.tex`, lines 607–610).

## Main declarations

- `Papers.arxiv_2410_08607.vecL2Norm`, `Papers.arxiv_2410_08607.prodFrobNorm`
- `Papers.arxiv_2410_08607.unliftedObjective`,
  `Papers.arxiv_2410_08607.liftedConstrainedObjective`,
  `Papers.arxiv_2410_08607.rgdObjective`, `Papers.arxiv_2410_08607.rgdGradient`,
  `Papers.arxiv_2410_08607.hasDerivAt_rgdObjective`
- `Papers.arxiv_2410_08607.IsPosCompactSVD`, `Papers.arxiv_2410_08607.maxSV`,
  `Papers.arxiv_2410_08607.minSV`, `Papers.arxiv_2410_08607.IsPosCompactSVD.l2_opNorm_eq_maxSV`,
  `Papers.arxiv_2410_08607.IsPosCompactSVD.frobenius_norm_sub_ge_minSV_of_rank_lt`,
  `Papers.arxiv_2410_08607.IsPosCompactSVD.rank_eq_of_frobenius_norm_sub_lt`
- `Papers.arxiv_2410_08607.svdTangentSpace`, `Papers.arxiv_2410_08607.svdTangentProj`,
  `Papers.arxiv_2410_08607.colProj`, `Papers.arxiv_2410_08607.rowProj`,
  `Papers.arxiv_2410_08607.tangentProj`, `Papers.arxiv_2410_08607.tangentComplProj`
- `Papers.arxiv_2410_08607.rgdTangentStep`, `Papers.arxiv_2410_08607.rgdRetract`,
  `Papers.arxiv_2410_08607.rgdStep`, `Papers.arxiv_2410_08607.rgdIter`,
  `Papers.arxiv_2410_08607.prodFrobNorm_rgdStep_sub_le`
-/

@[expose] public section

namespace Papers.arxiv_2410_08607

open Complex Matrix
open scoped BigOperators Matrix

/-! ### 1. Euclidean Vector Norm and Product-Manifold Frobenius Norm -/

section Norms

/-- Squared Euclidean $\ell_2$ norm $\|\bm{y}\|_2^2 = \sum_{j=0}^{n-1} |y[j]|^2$ on
$\mathbb{C}^n$. -/
noncomputable def vecL2NormSq {n : ℕ} (y : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ‖y j‖ ^ 2

theorem vecL2NormSq_def {n : ℕ} (y : Fin n → ℂ) :
    vecL2NormSq y = ∑ j : Fin n, ‖y j‖ ^ 2 := rfl

/-- Euclidean $\ell_2$ norm $\|\bm{y}\|_2 = \sqrt{\sum_{j=0}^{n-1} |y[j]|^2}$ on $\mathbb{C}^n$. -/
noncomputable def vecL2Norm {n : ℕ} (y : Fin n → ℂ) : ℝ :=
  Real.sqrt (vecL2NormSq y)

theorem vecL2Norm_def {n : ℕ} (y : Fin n → ℂ) :
    vecL2Norm y = Real.sqrt (vecL2NormSq y) := rfl

theorem vecL2NormSq_nonneg {n : ℕ} (y : Fin n → ℂ) : 0 ≤ vecL2NormSq y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem vecL2Norm_nonneg {n : ℕ} (y : Fin n → ℂ) : 0 ≤ vecL2Norm y :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem vecL2Norm_sq {n : ℕ} (y : Fin n → ℂ) : vecL2Norm y ^ 2 = vecL2NormSq y :=
  Real.sq_sqrt (vecL2NormSq_nonneg y)

@[simp, grind =]
theorem vecL2NormSq_zero {n : ℕ} : vecL2NormSq (0 : Fin n → ℂ) = 0 := by
  simp [vecL2NormSq]

@[simp, grind =]
theorem vecL2Norm_zero {n : ℕ} : vecL2Norm (0 : Fin n → ℂ) = 0 := by
  simp [vecL2Norm]

theorem vecL2Norm_eq_euclideanSpace_norm {n : ℕ} (y : Fin n → ℂ) :
    vecL2Norm y = ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ := by
  refine (sq_eq_sq₀ (vecL2Norm_nonneg y) (norm_nonneg _)).mp ?_
  rw [vecL2Norm_sq, EuclideanSpace.norm_sq_eq]
  rfl

theorem vecL2Norm_add_le {n : ℕ} (x y : Fin n → ℂ) :
    vecL2Norm (x + y) ≤ vecL2Norm x + vecL2Norm y := by
  rw [vecL2Norm_eq_euclideanSpace_norm, vecL2Norm_eq_euclideanSpace_norm,
    vecL2Norm_eq_euclideanSpace_norm]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem vecL2Norm_sub_le {n : ℕ} (x y : Fin n → ℂ) :
    vecL2Norm (x - y) ≤ vecL2Norm x + vecL2Norm y := by
  rw [vecL2Norm_eq_euclideanSpace_norm, vecL2Norm_eq_euclideanSpace_norm,
    vecL2Norm_eq_euclideanSpace_norm]
  exact norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

open scoped Matrix.Norms.Frobenius in
/-- Squared product Frobenius norm $\sum_{k=1}^K \|\bm{Z}_k\|_{\mathsf{F}}^2$ on a $K$-tuple of
complex matrices (`iccFIHT.tex`, lines 509, 606). -/
noncomputable def prodFrobNormSq {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) : ℝ :=
  ∑ k : Fin K, ‖Z k‖ ^ 2

open scoped Matrix.Norms.Frobenius in
theorem prodFrobNormSq_def {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) :
    prodFrobNormSq Z = ∑ k : Fin K, ‖Z k‖ ^ 2 := rfl

open scoped Matrix.Norms.Frobenius in
/-- Product Frobenius norm $\|\bm{Z}\|_{\mathsf{F}} = \sqrt{\sum_{k=1}^K
\|\bm{Z}_k\|_{\mathsf{F}}^2}$ on a $K$-tuple of complex matrices (`iccFIHT.tex`, lines 608, 649). -/
noncomputable def prodFrobNorm {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) : ℝ :=
  Real.sqrt (prodFrobNormSq Z)

theorem prodFrobNorm_def {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) :
    prodFrobNorm Z = Real.sqrt (prodFrobNormSq Z) := rfl

theorem prodFrobNormSq_nonneg {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) : 0 ≤ prodFrobNormSq Z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem prodFrobNorm_nonneg {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) : 0 ≤ prodFrobNorm Z :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem prodFrobNorm_sq {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) : prodFrobNorm Z ^ 2 = prodFrobNormSq Z :=
  Real.sq_sqrt (prodFrobNormSq_nonneg Z)

@[simp, grind =]
theorem prodFrobNormSq_zero {K : ℕ} {m n : Type*} [Fintype m] [Fintype n] :
    prodFrobNormSq (0 : Fin K → Matrix m n ℂ) = 0 := by
  open scoped Matrix.Norms.Frobenius in simp [prodFrobNormSq]

@[simp, grind =]
theorem prodFrobNorm_zero {K : ℕ} {m n : Type*} [Fintype m] [Fintype n] :
    prodFrobNorm (0 : Fin K → Matrix m n ℂ) = 0 := by
  simp [prodFrobNorm]

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_component_le_prodFrobNorm {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) (k : Fin K) :
    ‖Z k‖ ≤ prodFrobNorm Z := by
  refine (sq_le_sq₀ (norm_nonneg _) (prodFrobNorm_nonneg Z)).mp ?_
  rw [prodFrobNorm_sq, prodFrobNormSq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖Z i‖) (Finset.mem_univ k)

open scoped Matrix.Norms.Frobenius in
theorem prodFrobNorm_smul_real {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (Z : Fin K → Matrix m n ℂ) :
    prodFrobNorm (fun k ↦ (c : ℂ) • Z k) = |c| * prodFrobNorm Z := by
  refine (sq_eq_sq₀ (prodFrobNorm_nonneg _)
    (mul_nonneg (abs_nonneg c) (prodFrobNorm_nonneg Z))).mp ?_
  rw [prodFrobNorm_sq, mul_pow, sq_abs, prodFrobNorm_sq, prodFrobNormSq, prodFrobNormSq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

open scoped Matrix.Norms.Frobenius in
theorem prodFrobNorm_neg {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z : Fin K → Matrix m n ℂ) :
    prodFrobNorm (fun k ↦ -Z k) = prodFrobNorm Z := by
  simp [prodFrobNorm, prodFrobNormSq]

open scoped Matrix.Norms.Frobenius in
theorem prodFrobNorm_sub_comm {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z W : Fin K → Matrix m n ℂ) :
    prodFrobNorm (fun k ↦ Z k - W k) = prodFrobNorm (fun k ↦ W k - Z k) := by
  simp only [prodFrobNorm, prodFrobNormSq, norm_sub_rev]

open scoped Matrix.Norms.Frobenius in
/-- Triangle inequality for the product Frobenius norm. -/
theorem prodFrobNorm_add_le {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z W : Fin K → Matrix m n ℂ) :
    prodFrobNorm (fun k ↦ Z k + W k) ≤ prodFrobNorm Z + prodFrobNorm W := by
  let u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (fun k ↦ ‖Z k‖)
  let v : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (fun k ↦ ‖W k‖)
  have hu : ‖u‖ = prodFrobNorm Z := by
    refine (sq_eq_sq₀ (norm_nonneg u) (prodFrobNorm_nonneg Z)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, prodFrobNorm_sq, prodFrobNormSq]
    simp [u]
  have hv : ‖v‖ = prodFrobNorm W := by
    refine (sq_eq_sq₀ (norm_nonneg v) (prodFrobNorm_nonneg W)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, prodFrobNorm_sq, prodFrobNormSq]
    simp [v]
  have hsum : prodFrobNormSq (fun k ↦ Z k + W k) ≤ ‖u + v‖ ^ 2 := by
    rw [prodFrobNormSq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [u, v, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Z k) (W k)) 2
  calc prodFrobNorm (fun k ↦ Z k + W k)
      ≤ ‖u + v‖ := (sq_le_sq₀ (prodFrobNorm_nonneg _) (norm_nonneg _)).mp
        ((prodFrobNorm_sq _).trans_le hsum)
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = prodFrobNorm Z + prodFrobNorm W := by rw [hu, hv]

open scoped Matrix.Norms.Frobenius in
theorem prodFrobNorm_sub_le {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (Z W : Fin K → Matrix m n ℂ) :
    prodFrobNorm (fun k ↦ Z k - W k) ≤ prodFrobNorm Z + prodFrobNorm W := by
  simpa only [sub_eq_add_neg, prodFrobNorm_neg] using prodFrobNorm_add_le Z (fun k ↦ -W k)

end Norms

/-! ### 2. Optimization Formulations `\eqref{tmp}`, Lifted Problem, and `\eqref{opti}` -/

section ObjectivesAndGradient

/-- Unlifted non-convex optimization objective `\eqref{tmp}` (`iccFIHT.tex`, line 412):
$\frac{1}{2} \left\|\bm{D}\bm{y} - \sum_{k=1}^K \mathcal{A}_k\mathcal{D}(\bm{X}_k)\right\|_2^2$. -/
noncomputable def unliftedObjective (n₁ n₂ : ℕ) {K n s : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (y : Fin n → ℂ)
    (X : Fin K → Matrix (Fin s) (Fin n) ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    vecL2Norm (weightDiagMatrix n₁ n₂ n *ᵥ y -
      jointMeasOp B (fun k ↦ weightScaleOp n₁ n₂ (X k))) ^ 2

theorem unliftedObjective_def (n₁ n₂ : ℕ) {K n s : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (y : Fin n → ℂ)
    (X : Fin K → Matrix (Fin s) (Fin n) ℂ) :
    unliftedObjective n₁ n₂ B y X =
      (1 / 2 : ℝ) *
        vecL2Norm (weightDiagMatrix n₁ n₂ n *ᵥ y -
          jointMeasOp B (fun k ↦ weightScaleOp n₁ n₂ (X k))) ^ 2 := rfl

/-- Lifted constrained objective on the product manifold $\mathcal{M}_r$
(`iccFIHT.tex`, lines 421–424):
$\frac{1}{2} \left\|\bm{D}\bm{y} -
\sum_{k=1}^K \mathcal{A}_k\mathcal{G}^*(\bm{Z}_k)\right\|_2^2$. -/
noncomputable def liftedConstrainedObjective {K n s n₁ n₂ : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (y : Fin n → ℂ)
    (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    vecL2Norm (weightDiagMatrix n₁ n₂ n *ᵥ y -
      jointMeasOp B (fun k ↦ normHankelAdjoint n (Z k))) ^ 2

theorem liftedConstrainedObjective_def {K n s n₁ n₂ : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (y : Fin n → ℂ)
    (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    liftedConstrainedObjective B y Z =
      (1 / 2 : ℝ) *
        vecL2Norm (weightDiagMatrix n₁ n₂ n *ᵥ y -
          jointMeasOp B (fun k ↦ normHankelAdjoint n (Z k))) ^ 2 := rfl

open scoped Matrix.Norms.Frobenius in
/-- Penalized product-manifold optimization objective $f(\bm{Z})$ in `\eqref{opti}`
(`iccFIHT.tex`, lines 431–434):
$$f(\bm{Z}) := \frac{1}{2}\left\|\sum_{k=1}^K \mathcal{A}_k\mathcal{G}^*(\bm{Z}_k -
\bm{Z}_{k,\natural})\right\|_2^2 + \frac{1}{2}\sum_{k=1}^K
\|(\mathcal{I} - \mathcal{G}\mathcal{G}^*)(\bm{Z}_k)\|_{\mathsf{F}}^2.$$ -/
noncomputable def rgdObjective {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    vecL2Norm (jointMeasOp B (fun k ↦ normHankelAdjoint n (Z k - Z_nat k))) ^ 2 +
    (1 / 2 : ℝ) * ∑ k : Fin K, ‖normHankelComplProj hn (Z k)‖ ^ 2

open scoped Matrix.Norms.Frobenius in
theorem rgdObjective_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    rgdObjective hn B Z_nat Z =
      (1 / 2 : ℝ) *
        vecL2Norm (jointMeasOp B (fun k ↦ normHankelAdjoint n (Z k - Z_nat k))) ^ 2 +
        (1 / 2 : ℝ) * ∑ k : Fin K, ‖normHankelComplProj hn (Z k)‖ ^ 2 := rfl

theorem rgdObjective_nonneg {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    0 ≤ rgdObjective hn B Z_nat Z := by
  rw [rgdObjective]
  positivity

/-- At the ground truth $\bm{Z} = \bm{Z}_\natural$ with $\bm{Z}_{k,\natural} =
\mathcal{H}(\bm{X}_{k,\natural})$, the objective $f(\bm{Z}_\natural)$ vanishes. -/
theorem rgdObjective_self_of_vecHankelLift {K n s n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (X_nat : Fin K → Matrix (Fin s) (Fin n) ℂ) :
    rgdObjective hn B (fun k ↦ vecHankelLift hn (X_nat k))
      (fun k ↦ vecHankelLift hn (X_nat k)) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : jointMeasOp B (fun k ↦ normHankelAdjoint n
      (vecHankelLift hn (X_nat k) - vecHankelLift hn (X_nat k))) = 0 := by
    ext j; simp
  have h2 : ∑ k : Fin K, ‖normHankelComplProj hn (vecHankelLift hn (X_nat k))‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [normHankelComplProj_vecHankelLift hn₁ hn₂ hn, norm_zero, zero_pow two_ne_zero]
  rw [rgdObjective, h1, h2, vecL2Norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]

/-- Column scaling $\mathcal{D}$ commutes with $\mathcal{A}_k$ via left multiplication by
$\bm{D} = \mathcal{D}(\bm{I}_n)$. -/
theorem measOp_weightScaleOp (n₁ n₂ : ℕ) {n s : ℕ}
    (B : Matrix (Fin n) (Fin s) ℂ) (X : Matrix (Fin s) (Fin n) ℂ) :
    measOp B (weightScaleOp n₁ n₂ X) = weightDiagMatrix n₁ n₂ n *ᵥ measOp B X := by
  rw [weightDiagMatrix_eq_diagonal]
  ext j
  simp only [measOp_apply, weightScaleOp_apply, Matrix.mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

theorem jointMeasOp_weightScaleOp (n₁ n₂ : ℕ) {K n s : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (X : Fin K → Matrix (Fin s) (Fin n) ℂ) :
    jointMeasOp B (fun k ↦ weightScaleOp n₁ n₂ (X k)) =
      weightDiagMatrix n₁ n₂ n *ᵥ jointMeasOp B X := by
  ext j
  rw [jointMeasOp_apply, weightDiagMatrix_eq_diagonal, Matrix.mulVec_diagonal, jointMeasOp_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrFun (measOp_weightScaleOp n₁ n₂ (B k) (X k)) j
  rw [weightDiagMatrix_eq_diagonal, Matrix.mulVec_diagonal] at hk
  exact hk

/-- Equivalence of the unlifted objective `\eqref{tmp}`, the lifted constrained objective, and the
penalized RGD objective `\eqref{opti}` under the substitution
$\bm{Z}_k = \mathcal{G}\mathcal{D}(\bm{X}_k) = \mathcal{H}(\bm{X}_k)$ (`iccFIHT.tex`,
lines 411–434). -/
theorem unliftedObjective_eq_rgdObjective {K n s n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (X_nat X : Fin K → Matrix (Fin s) (Fin n) ℂ) :
    let y := jointMeasOp B X_nat
    let Z_nat := fun k ↦ vecHankelLift hn (X_nat k)
    let Z := fun k ↦ vecHankelLift hn (X k)
    unliftedObjective n₁ n₂ B y X = liftedConstrainedObjective B y Z ∧
      liftedConstrainedObjective B y Z = rgdObjective hn B Z_nat Z := by
  open scoped Matrix.Norms.Frobenius in
  intro y Z_nat Z
  have hZ : ∀ k, normHankelAdjoint n (Z k) = weightScaleOp n₁ n₂ (X k) := fun k ↦ by
    dsimp [Z]
    rw [← normHankelLift_weightScaleOp hn₁ hn₂ hn, normHankelAdjoint_normHankelLift hn₁ hn₂ hn]
  have hZnat : ∀ k, normHankelAdjoint n (Z_nat k) = weightScaleOp n₁ n₂ (X_nat k) := fun k ↦ by
    dsimp [Z_nat]
    rw [← normHankelLift_weightScaleOp hn₁ hn₂ hn, normHankelAdjoint_normHankelLift hn₁ hn₂ hn]
  constructor
  · simp only [unliftedObjective, liftedConstrainedObjective, hZ]
  · have hzero : ∑ k : Fin K, ‖normHankelComplProj hn (Z k)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp [Z]
      rw [normHankelComplProj_vecHankelLift hn₁ hn₂ hn, norm_zero, zero_pow two_ne_zero]
    rw [liftedConstrainedObjective, rgdObjective, hzero, mul_zero, add_zero]
    have hvec : weightDiagMatrix n₁ n₂ n *ᵥ y -
        jointMeasOp B (fun k ↦ normHankelAdjoint n (Z k)) =
        -(jointMeasOp B (fun k ↦ normHankelAdjoint n (Z k - Z_nat k))) := by
      have hy : weightDiagMatrix n₁ n₂ n *ᵥ y =
          jointMeasOp B (fun k ↦ weightScaleOp n₁ n₂ (X_nat k)) :=
        (jointMeasOp_weightScaleOp n₁ n₂ B X_nat).symm
      rw [hy]
      ext j
      simp only [Pi.sub_apply, Pi.neg_apply, jointMeasOp_apply, normHankelAdjoint_sub, hZ, hZnat,
        measOp_sub, Finset.sum_sub_distrib]
      ring
    rw [hvec, vecL2Norm_eq_euclideanSpace_norm, vecL2Norm_eq_euclideanSpace_norm,
      WithLp.toLp_neg, norm_neg]

/-- Euclidean gradient component $\bm{G}_{k,t}$ in `\eqref{gradient}` (`iccFIHT.tex`, line 450):
$$\bm{G}_{k,t} = \sum_{\ell=1}^K \mathcal{G}\mathcal{A}_k^* \mathcal{A}_\ell\mathcal{G}^*
(\bm{Z}_{\ell,t} - \bm{Z}_{\ell,\natural}) + (\mathcal{I} - \mathcal{G}\mathcal{G}^*)
(\bm{Z}_{k,t}).$$ -/
noncomputable def rgdGradient {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (k : Fin K) : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  normHankelLift hn
    (measAdjoint (B k) (jointMeasOp B (fun l ↦ normHankelAdjoint n (Z l - Z_nat l)))) +
    normHankelComplProj hn (Z k)

theorem rgdGradient_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) :
    rgdGradient hn B Z_nat Z k =
      normHankelLift hn
        (measAdjoint (B k) (jointMeasOp B (fun l ↦ normHankelAdjoint n (Z l - Z_nat l)))) +
        normHankelComplProj hn (Z k) := rfl

/-- Fundamental gradient residual identity used in Section VI (`iccFIHT.tex`, lines 618–628):
when $(\mathcal{I} - \mathcal{G}\mathcal{G}^*)(\bm{Z}_{k,\natural}) = \bm{0}$,
$$(\bm{Z}_k - \bm{Z}_{k,\natural}) - \bm{G}_k(\bm{Z}) =
\mathcal{G}\mathcal{G}^*(\bm{Z}_k - \bm{Z}_{k,\natural}) -
\mathcal{G}\mathcal{A}_k^* \mathcal{A}\mathcal{G}^*(\bm{Z} - \bm{Z}_\natural).$$ -/
theorem sub_rgdGradient_eq_of_normHankelComplProj_eq_zero {K n s n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1) (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K)
    (hZnat : normHankelComplProj hn (Z_nat k) = 0) :
    (Z k - Z_nat k) - rgdGradient hn B Z_nat Z k =
      normHankelProj hn (Z k - Z_nat k) -
        normHankelLift hn
          (measAdjoint (B k) (jointMeasOp B (fun l ↦ normHankelAdjoint n (Z l - Z_nat l)))) := by
  have hZnat_proj : normHankelProj hn (Z_nat k) = Z_nat k := (sub_eq_zero.mp hZnat).symm
  have hproj_sub : normHankelProj hn (Z k - Z_nat k) = normHankelProj hn (Z k) - Z_nat k := by
    rw [normHankelProj_def, normHankelAdjoint_sub, normHankelLift_sub,
      ← normHankelProj_def, ← normHankelProj_def, hZnat_proj]
  have hZk : normHankelComplProj hn (Z k) =
      (Z k - Z_nat k) - normHankelProj hn (Z k - Z_nat k) := by
    rw [normHankelComplProj_def, hproj_sub]
    abel
  rw [rgdGradient, hZk]
  abel

private lemma norm_add_ofReal_mul_sq (a b : ℂ) (t : ℝ) :
    ‖a + (t : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (star a * b).re * t + ‖b‖ ^ 2 * t ^ 2 := by
  have hsq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hexp : ((‖a + (t : ℂ) * b‖ ^ 2 : ℝ) : ℂ) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * (star a * b + star b * a) +
        ((t ^ 2 : ℝ) : ℂ) * ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsq, star_add, star_mul', show star (t : ℂ) = (t : ℂ) by simp, ← hsq a, ← hsq b]
    push_cast; ring
  have hre := congrArg Complex.re hexp
  have hsym : (star b * a).re = (star a * b).re := by
    have hconj : star (star a * b) = star b * a := by rw [star_mul, star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, hsym] at hre
  linarith

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_add_ofReal_smul_sq {m n : Type*} [Fintype m] [Fintype n]
    (A C : Matrix m n ℂ) (t : ℝ) :
    ‖A + (t : ℂ) • C‖ ^ 2 = ‖A‖ ^ 2 + 2 * (frobInner A C).re * t + ‖C‖ ^ 2 * t ^ 2 := by
  have h := frobInner_self_re (A + (t : ℂ) • C)
  rw [frobInner_add_left, frobInner_add_right, frobInner_add_right,
    frobInner_smul_left, frobInner_smul_right, frobInner_smul_left, frobInner_smul_right,
    show star (t : ℂ) = (t : ℂ) by simp] at h
  have hCA : (frobInner C A).re = (frobInner A C).re := by
    rw [← star_frobInner, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, Complex.re_ofReal_mul, frobInner_self_re, hCA] at h
  linarith

private lemma hasDerivAt_quadratic_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t) (0 + c₁ * 1) 0 :=
    HasDerivAt.add (hasDerivAt_const (0 : ℝ) c₀) (HasDerivAt.const_mul c₁ (hasDerivAt_id' 0))
  have h2 : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) (c₂ * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    HasDerivAt.const_mul c₂ (hasDerivAt_pow 2 (0 : ℝ))
  simpa [Pi.add_def] using HasDerivAt.add h1 h2

/-- Exact Euclidean gradient identity for the penalized RGD objective $f(\bm{Z})$ in
`\eqref{opti}` (`iccFIHT.tex`, lines 431–450): for every perturbation direction $\bm{\Delta}$,
the directional derivative of $t \mapsto f(\bm{Z} + t \bm{\Delta})$ at $t = 0$ equals
$\sum_{k=1}^K \mathrm{Re}\langle \bm{G}_k(\bm{Z}), \bm{\Delta}_k \rangle_{\mathsf{F}}$. -/
theorem hasDerivAt_rgdObjective {K n s n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z Δ : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    HasDerivAt (fun t : ℝ ↦ rgdObjective hn B Z_nat (fun k ↦ Z k + (t : ℂ) • Δ k))
      (∑ k : Fin K, (frobInner (rgdGradient hn B Z_nat Z k) (Δ k)).re) 0 := by
  open scoped Matrix.Norms.Frobenius in
  let u : Fin n → ℂ := jointMeasOp B (fun k ↦ normHankelAdjoint n (Z k - Z_nat k))
  let v : Fin n → ℂ := jointMeasOp B (fun k ↦ normHankelAdjoint n (Δ k))
  let c₀ : ℝ := (1 / 2 : ℝ) * vecL2NormSq u +
    (1 / 2 : ℝ) * ∑ k : Fin K, ‖normHankelComplProj hn (Z k)‖ ^ 2
  let c₁ : ℝ := ∑ k : Fin K, (frobInner (rgdGradient hn B Z_nat Z k) (Δ k)).re
  let c₂ : ℝ := (1 / 2 : ℝ) * vecL2NormSq v +
    (1 / 2 : ℝ) * ∑ k : Fin K, ‖normHankelComplProj hn (Δ k)‖ ^ 2
  have hlin1 : ∑ j : Fin n, (star (u j) * v j).re =
      ∑ k : Fin K, (frobInner (normHankelLift hn (measAdjoint (B k) u)) (Δ k)).re := by
    have hcomplex : ∑ j : Fin n, star (u j) * v j =
        ∑ k : Fin K, frobInner (normHankelLift hn (measAdjoint (B k) u)) (Δ k) := by
      have hstar := congrArg star
        (sum_frobInner_jointMeasAdjoint_right B (fun k ↦ normHankelAdjoint n (Δ k)) u)
      simp only [star_sum, star_mul', star_star, star_frobInner, jointMeasAdjoint_apply] at hstar
      calc ∑ j : Fin n, star (u j) * v j
          = ∑ j : Fin n, v j * star (u j) := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = ∑ k : Fin K, frobInner (measAdjoint (B k) u) (normHankelAdjoint n (Δ k)) :=
            hstar.symm
        _ = ∑ k : Fin K, frobInner (normHankelLift hn (measAdjoint (B k) u)) (Δ k) :=
            Finset.sum_congr rfl fun k _ ↦ (frobInner_normHankelLift_left hn _ _).symm
    simpa [Complex.re_sum] using congrArg Complex.re hcomplex
  have hc₁ : c₁ = (∑ j : Fin n, (star (u j) * v j).re) +
      ∑ k : Fin K,
        (frobInner (normHankelComplProj hn (Z k)) (normHankelComplProj hn (Δ k))).re := by
    rw [hlin1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlin2 : frobInner (normHankelComplProj hn (Z k)) (normHankelComplProj hn (Δ k)) =
        frobInner (normHankelComplProj hn (Z k)) (Δ k) := by
      rw [normHankelComplProj_def hn (Δ k), frobInner_sub_right]
      have horth : frobInner (normHankelComplProj hn (Z k)) (normHankelProj hn (Δ k)) = 0 := by
        rw [← star_frobInner, frobInner_normHankelProj_normHankelComplProj hn₁ hn₂ hn, star_zero]
      rw [horth, sub_zero]
    rw [hlin2, rgdGradient_def, frobInner_add_left, Complex.add_re]
  have hfun : (fun t : ℝ ↦ rgdObjective hn B Z_nat (fun k ↦ Z k + (t : ℂ) • Δ k)) =
      (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) := by
    ext t
    have hmeas : ∀ j : Fin n,
        jointMeasOp B (fun k ↦ normHankelAdjoint n (Z k + (t : ℂ) • Δ k - Z_nat k)) j =
          u j + (t : ℂ) * v j := fun j ↦ by
      simp only [u, v, jointMeasOp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Z k + (t : ℂ) • Δ k - Z_nat k = (Z k - Z_nat k) + (t : ℂ) • Δ k by abel,
        normHankelAdjoint_add, normHankelAdjoint_smul, measOp_add, measOp_smul]; rfl
    have hcompl : ∀ k : Fin K, normHankelComplProj hn (Z k + (t : ℂ) • Δ k) =
        normHankelComplProj hn (Z k) + (t : ℂ) • normHankelComplProj hn (Δ k) := fun k ↦ by
      simp only [normHankelComplProj_def, normHankelProj_def, normHankelAdjoint_add,
        normHankelAdjoint_smul, normHankelLift_add, normHankelLift_smul, smul_sub]; abel
    rw [rgdObjective_def, vecL2Norm_sq, vecL2NormSq_def]
    simp only [hmeas, hcompl, norm_add_ofReal_mul_sq, frobenius_norm_add_ofReal_smul_sq,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hc₁]
    dsimp only [c₀, c₂, vecL2NormSq]
    ring
  rw [hfun]
  exact hasDerivAt_quadratic_zero c₀ c₁ c₂

end ObjectivesAndGradient

/-! ### 3. Compact SVD, Tangent Space $T_{k,t}$, and Orthogonal Tangent Projection -/

section TangentProjection

open scoped ComplexOrder

/-- Tangent space $T_{k,t} = \{\bm{U}\bm{A}^{\mathsf{H}} + \bm{B}\bm{V}^{\mathsf{H}} :
\bm{A} \in \mathbb{C}^{n \times r}, \bm{B} \in \mathbb{C}^{m \times r}\}$ of the rank-$r$ manifold
at $\bm{Z} = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$ (`iccFIHT.tex`, lines 453–455). -/
def svdTangentSpace {m n : Type*} {r : ℕ} (U : Matrix m (Fin r) ℂ) (V : Matrix n (Fin r) ℂ) :
    Set (Matrix m n ℂ) :=
  {Y | ∃ (A : Matrix n (Fin r) ℂ) (B : Matrix m (Fin r) ℂ), Y = U * Aᴴ + B * Vᴴ}

theorem svdTangentSpace_def {m n : Type*} {r : ℕ}
    (U : Matrix m (Fin r) ℂ) (V : Matrix n (Fin r) ℂ) :
    svdTangentSpace U V =
      {Y | ∃ (A : Matrix n (Fin r) ℂ) (B : Matrix m (Fin r) ℂ), Y = U * Aᴴ + B * Vᴴ} := rfl

@[simp, grind =]
theorem mem_svdTangentSpace_iff {m n : Type*} {r : ℕ}
    (U : Matrix m (Fin r) ℂ) (V : Matrix n (Fin r) ℂ) (Y : Matrix m n ℂ) :
    Y ∈ svdTangentSpace U V ↔
      ∃ (A : Matrix n (Fin r) ℂ) (B : Matrix m (Fin r) ℂ), Y = U * Aᴴ + B * Vᴴ := Iff.rfl

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Positive compact singular value decomposition $\bm{Z} = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$
of a complex matrix $\bm{Z} \in \mathbb{C}^{m \times n}$ of inner dimension $r$
(`iccFIHT.tex`, lines 452, 497). -/
def IsPosCompactSVD {r : ℕ} (U : Matrix m (Fin r) ℂ) (σ : Fin r → ℝ)
    (V : Matrix n (Fin r) ℂ) (Z : Matrix m n ℂ) : Prop :=
  Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i : Fin r, 0 < σ i) ∧
    Z = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ

theorem isPosCompactSVD_def {r : ℕ} (U : Matrix m (Fin r) ℂ) (σ : Fin r → ℝ)
    (V : Matrix n (Fin r) ℂ) (Z : Matrix m n ℂ) :
    IsPosCompactSVD U σ V Z ↔
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i : Fin r, 0 < σ i) ∧
        Z = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ := Iff.rfl

@[simp, grind =]
theorem isPosCompactSVD_iff {r : ℕ} (U : Matrix m (Fin r) ℂ) (σ : Fin r → ℝ)
    (V : Matrix n (Fin r) ℂ) (Z : Matrix m n ℂ) :
    IsPosCompactSVD U σ V Z ↔
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i : Fin r, 0 < σ i) ∧
        Z = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ := Iff.rfl

/-- SVD-based tangent space projection $\mathcal{P}_{T_{k,t}}(\bm{Y}) =
\bm{U}\bm{U}^{\mathsf{H}}\bm{Y} + \bm{Y}\bm{V}\bm{V}^{\mathsf{H}} -
\bm{U}\bm{U}^{\mathsf{H}}\bm{Y}\bm{V}\bm{V}^{\mathsf{H}}$ (`iccFIHT.tex`, lines 456–459). -/
def svdTangentProj {r : ℕ} (U : Matrix m (Fin r) ℂ) (V : Matrix n (Fin r) ℂ)
    (Y : Matrix m n ℂ) : Matrix m n ℂ :=
  (U * Uᴴ) * Y + Y * (V * Vᴴ) - (U * Uᴴ) * Y * (V * Vᴴ)

theorem svdTangentProj_def {r : ℕ} (U : Matrix m (Fin r) ℂ) (V : Matrix n (Fin r) ℂ)
    (Y : Matrix m n ℂ) :
    svdTangentProj U V Y = (U * Uᴴ) * Y + Y * (V * Vᴴ) - (U * Uᴴ) * Y * (V * Vᴴ) := rfl

/-- The image of `svdTangentProj` is contained in `svdTangentSpace U V`, and when
$\bm{U}^{\mathsf{H}}\bm{U} = \bm{I}_r$ and $\bm{V}^{\mathsf{H}}\bm{V} = \bm{I}_r$,
$\bm{Y} \in T_{k,t}$ if and only if $\mathcal{P}_{T_{k,t}}(\bm{Y}) = \bm{Y}$. -/
theorem mem_svdTangentSpace_iff_svdTangentProj_eq_self {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (Y : Matrix m n ℂ) :
    Y ∈ svdTangentSpace U V ↔ svdTangentProj U V Y = Y := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨A, B, rfl⟩
    have hUU : (U * Uᴴ) * (U * Aᴴ) = U * Aᴴ := by
      calc (U * Uᴴ) * (U * Aᴴ) = U * (Uᴴ * U) * Aᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Aᴴ := by rw [hU, Matrix.mul_one]
    have hVV : (B * Vᴴ) * (V * Vᴴ) = B * Vᴴ := by
      calc (B * Vᴴ) * (V * Vᴴ) = B * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = B * Vᴴ := by rw [hV, Matrix.mul_one]
    have hmid : (U * Uᴴ) * (B * Vᴴ) * (V * Vᴴ) = (U * Uᴴ) * (B * Vᴴ) := by
      rw [Matrix.mul_assoc (U * Uᴴ), hVV]
    calc svdTangentProj U V (U * Aᴴ + B * Vᴴ)
        = (U * Uᴴ) * (U * Aᴴ) + (U * Uᴴ) * (B * Vᴴ) +
            ((U * Aᴴ) * (V * Vᴴ) + (B * Vᴴ) * (V * Vᴴ)) -
            ((U * Uᴴ) * (U * Aᴴ) * (V * Vᴴ) + (U * Uᴴ) * (B * Vᴴ) * (V * Vᴴ)) := by
            simp only [svdTangentProj, Matrix.mul_add, Matrix.add_mul]
      _ = U * Aᴴ + (U * Uᴴ) * (B * Vᴴ) +
            ((U * Aᴴ) * (V * Vᴴ) + B * Vᴴ) -
            ((U * Aᴴ) * (V * Vᴴ) + (U * Uᴴ) * (B * Vᴴ)) := by
            rw [hUU, hVV, hmid]
      _ = U * Aᴴ + B * Vᴴ := by abel
  · refine ⟨Yᴴ * U, (Y - (U * Uᴴ) * Y) * V, ?_⟩
    have h1 : U * (Yᴴ * U)ᴴ = (U * Uᴴ) * Y := by
      simp [conjTranspose_mul, Matrix.mul_assoc]
    have h2 : ((Y - (U * Uᴴ) * Y) * V) * Vᴴ = Y * (V * Vᴴ) - (U * Uᴴ) * Y * (V * Vᴴ) := by
      simp [Matrix.sub_mul, Matrix.mul_assoc]
    rw [h1, h2, ← add_sub_assoc, ← svdTangentProj, h]

/-- Canonical Moore–Penrose column-space orthogonal projector $\bm{P}_{\mathrm{col}(\bm{Z})}
= \bm{Z}\bm{Z}^\dagger \in \mathbb{C}^{m \times m}$. -/
noncomputable def colProj (Z : Matrix m n ℂ) : Matrix m m ℂ :=
  Z * Z.pinv

theorem colProj_def (Z : Matrix m n ℂ) : colProj Z = Z * Z.pinv := rfl

/-- Canonical Moore–Penrose row-space orthogonal projector $\bm{P}_{\mathrm{row}(\bm{Z})}
= \bm{Z}^\dagger \bm{Z} \in \mathbb{C}^{n \times n}$. -/
noncomputable def rowProj (Z : Matrix m n ℂ) : Matrix n n ℂ :=
  Z.pinv * Z

theorem rowProj_def (Z : Matrix m n ℂ) : rowProj Z = Z.pinv * Z := rfl

/-- Canonical tangent-space orthogonal projection $\mathcal{P}_{T_{\bm{Z}}}(\bm{Y}) =
\bm{P}_{\mathrm{col}(\bm{Z})}\bm{Y} + \bm{Y}\bm{P}_{\mathrm{row}(\bm{Z})} -
\bm{P}_{\mathrm{col}(\bm{Z})}\bm{Y}\bm{P}_{\mathrm{row}(\bm{Z})}$. -/
noncomputable def tangentProj (Z Y : Matrix m n ℂ) : Matrix m n ℂ :=
  colProj Z * Y + Y * rowProj Z - colProj Z * Y * rowProj Z

theorem tangentProj_def (Z Y : Matrix m n ℂ) :
    tangentProj Z Y = colProj Z * Y + Y * rowProj Z - colProj Z * Y * rowProj Z := rfl

/-- Complementary normal-space projection $(\mathcal{I} - \mathcal{P}_{T_{\bm{Z}}})(\bm{Y}) =
\bm{Y} - \mathcal{P}_{T_{\bm{Z}}}(\bm{Y})$. -/
noncomputable def tangentComplProj (Z Y : Matrix m n ℂ) : Matrix m n ℂ :=
  Y - tangentProj Z Y

theorem tangentComplProj_def (Z Y : Matrix m n ℂ) :
    tangentComplProj Z Y = Y - tangentProj Z Y := rfl

private lemma diagonal_mul_inv_eq_one_complex {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ)) = 1 := by
  ext i j
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    have hne : (σ i : ℂ) ≠ 0 := by exact_mod_cast (hσ i).ne'
    simp [mul_inv_cancel₀ hne]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma inv_mul_diagonal_eq_one_complex {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ)) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) = 1 := by
  ext i j
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    have hne : (σ i : ℂ) ≠ 0 := by exact_mod_cast (hσ i).ne'
    simp [inv_mul_cancel₀ hne]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- For any positive compact SVD $\bm{Z} = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$, the
Moore–Penrose pseudoinverse is $\bm{Z}^\dagger = \bm{V}\bm{\Sigma}^{-1}\bm{U}^{\mathsf{H}}$. -/
theorem IsPosCompactSVD.pinv_eq {r : ℕ} {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ}
    {V : Matrix n (Fin r) ℂ} {Z : Matrix m n ℂ} (h : IsPosCompactSVD U σ V Z) :
    Z.pinv = V * Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ)) * Uᴴ := by
  rcases h with ⟨hU, hV, hσ, rfl⟩
  let D := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  let Dinv := Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ))
  have hDD : D * Dinv = 1 := diagonal_mul_inv_eq_one_complex hσ
  have hDinvD : Dinv * D = 1 := inv_mul_diagonal_eq_one_complex hσ
  have hZG : (U * D * Vᴴ) * (V * Dinv * Uᴴ) = U * Uᴴ := by
    calc (U * D * Vᴴ) * (V * Dinv * Uᴴ)
        = U * (D * (Vᴴ * V) * Dinv) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hV, Matrix.mul_one, hDD, Matrix.mul_one]
  have hGZ : (V * Dinv * Uᴴ) * (U * D * Vᴴ) = V * Vᴴ := by
    calc (V * Dinv * Uᴴ) * (U * D * Vᴴ)
        = V * (Dinv * (Uᴴ * U) * D) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hU, Matrix.mul_one, hDinvD, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · change (U * D * Vᴴ) * (V * Dinv * Uᴴ) * (U * D * Vᴴ) = U * D * Vᴴ
    rw [hZG]
    calc (U * Uᴴ) * (U * D * Vᴴ) = U * (Uᴴ * U) * D * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = U * D * Vᴴ := by rw [hU, Matrix.mul_one]
  · change (V * Dinv * Uᴴ) * (U * D * Vᴴ) * (V * Dinv * Uᴴ) = V * Dinv * Uᴴ
    rw [hGZ]
    calc (V * Vᴴ) * (V * Dinv * Uᴴ) = V * (Vᴴ * V) * Dinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Dinv * Uᴴ := by rw [hV, Matrix.mul_one]
  · change ((U * D * Vᴴ) * (V * Dinv * Uᴴ)).IsHermitian
    rw [hZG, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  · change ((V * Dinv * Uᴴ) * (U * D * Vᴴ)).IsHermitian
    rw [hGZ, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

/-- For any positive compact SVD $\bm{Z} = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$,
$\mathrm{colProj}(\bm{Z}) = \bm{U}\bm{U}^{\mathsf{H}}$. -/
theorem IsPosCompactSVD.colProj_eq {r : ℕ} {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ}
    {V : Matrix n (Fin r) ℂ} {Z : Matrix m n ℂ} (h : IsPosCompactSVD U σ V Z) :
    colProj Z = U * Uᴴ := by
  rw [colProj, h.pinv_eq]
  rcases h with ⟨_, hV, hσ, rfl⟩
  calc (U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ) *
        (V * Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (Vᴴ * V) *
          Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * Uᴴ := by
        rw [hV, Matrix.mul_one, diagonal_mul_inv_eq_one_complex hσ, Matrix.mul_one]

/-- For any positive compact SVD $\bm{Z} = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$,
$\mathrm{rowProj}(\bm{Z}) = \bm{V}\bm{V}^{\mathsf{H}}$. -/
theorem IsPosCompactSVD.rowProj_eq {r : ℕ} {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ}
    {V : Matrix n (Fin r) ℂ} {Z : Matrix m n ℂ} (h : IsPosCompactSVD U σ V Z) :
    rowProj Z = V * Vᴴ := by
  rw [rowProj, h.pinv_eq]
  rcases h with ⟨hU, _, hσ, rfl⟩
  calc (V * Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)
      = V * (Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i ↦ (σ i : ℂ))) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * Vᴴ := by
        rw [hU, Matrix.mul_one, inv_mul_diagonal_eq_one_complex hσ, Matrix.mul_one]

/-- For any positive compact SVD $\bm{Z} = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$, the SVD
formula `svdTangentProj U V Y` in `iccFIHT.tex` (line 458) coincides with `tangentProj Z Y`. -/
theorem IsPosCompactSVD.svdTangentProj_eq_tangentProj {r : ℕ} {U : Matrix m (Fin r) ℂ}
    {σ : Fin r → ℝ} {V : Matrix n (Fin r) ℂ} {Z : Matrix m n ℂ}
    (h : IsPosCompactSVD U σ V Z) (Y : Matrix m n ℂ) :
    svdTangentProj U V Y = tangentProj Z Y := by
  rw [svdTangentProj, tangentProj, h.colProj_eq, h.rowProj_eq]

/-- Any matrix $\bm{Z}$ admitting a positive compact SVD of inner dimension $r$ has
$\mathrm{rank}(\bm{Z}) = r$. -/
theorem IsPosCompactSVD.rank_eq {r : ℕ} {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ}
    {V : Matrix n (Fin r) ℂ} {Z : Matrix m n ℂ} (h : IsPosCompactSVD U σ V Z) :
    Z.rank = r := by
  rcases h with ⟨hU, hV, hσ, hZ⟩
  have hle : Z.rank ≤ r := by
    rw [hZ, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left U _).trans (by simpa using U.rank_le_card_width)
  have hid : Uᴴ * Z * (V * Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ))) = 1 := by
    rw [hZ]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul,
      diagonal_mul_inv_eq_one_complex hσ]
  refine le_antisymm hle ?_
  rw [← show (1 : Matrix (Fin r) (Fin r) ℂ).rank = r by simp, ← hid]
  exact (Matrix.rank_mul_le_left (Uᴴ * Z) _).trans (Matrix.rank_mul_le_right Uᴴ Z)

/-- Largest singular value $\sigma_{\max}(\bm{Z}) = \max_i \sigma_i$ of a positive compact SVD. -/
def maxSV {r : ℕ} [Nonempty (Fin r)] (σ : Fin r → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty σ

theorem maxSV_def {r : ℕ} [Nonempty (Fin r)] (σ : Fin r → ℝ) :
    maxSV σ = Finset.univ.sup' Finset.univ_nonempty σ := rfl

theorem le_maxSV {r : ℕ} [Nonempty (Fin r)] (σ : Fin r → ℝ) (i : Fin r) :
    σ i ≤ maxSV σ :=
  Finset.le_sup' σ (Finset.mem_univ i)

theorem maxSV_pos {r : ℕ} [Nonempty (Fin r)] {σ : Fin r → ℝ} (hσ : ∀ i : Fin r, 0 < σ i) :
    0 < maxSV σ := by
  obtain ⟨i⟩ := ‹Nonempty (Fin r)›
  exact (hσ i).trans_le (le_maxSV σ i)

/-- Smallest singular value $\sigma_{\min}(\bm{Z}) = \min_i \sigma_i$ of a positive compact SVD. -/
def minSV {r : ℕ} [Nonempty (Fin r)] (σ : Fin r → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty σ

theorem minSV_def {r : ℕ} [Nonempty (Fin r)] (σ : Fin r → ℝ) :
    minSV σ = Finset.univ.inf' Finset.univ_nonempty σ := rfl

theorem minSV_le {r : ℕ} [Nonempty (Fin r)] (σ : Fin r → ℝ) (i : Fin r) :
    minSV σ ≤ σ i :=
  Finset.inf'_le σ (Finset.mem_univ i)

theorem minSV_pos {r : ℕ} [Nonempty (Fin r)] {σ : Fin r → ℝ} (hσ : ∀ i : Fin r, 0 < σ i) :
    0 < minSV σ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hσ i

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_mul_le {l k p : Type*} [Fintype l] [Fintype k] [Fintype p]
    [DecidableEq k] [DecidableEq p] (A : Matrix l k ℂ) (B : Matrix k p ℂ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  have hcomp :
      ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := l) (n := p)).trans
          LinearMap.toContinuousLinearMap) (A * B) =
        (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := l) (n := k)).trans
            LinearMap.toContinuousLinearMap) A).comp
          (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := k) (n := p)).trans
            LinearMap.toContinuousLinearMap) B) := by
    ext x i
    change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_eq_one_of_isometry {l : Type*} [Fintype l] {r : ℕ} [Nonempty (Fin r)]
    {U : Matrix l (Fin r) ℂ} (hU : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have hone : ‖(fun _ : Fin r ↦ (1 : ℂ))‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
    obtain ⟨i⟩ := ‹Nonempty (Fin r)›
    have hle := norm_le_pi_norm (fun _ : Fin r ↦ (1 : ℂ)) i
    simpa only [norm_one] using hle
  have hsq : ‖U‖ * ‖U‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU,
      show (1 : Matrix (Fin r) (Fin r) ℂ) = Matrix.diagonal (fun _ : Fin r ↦ (1 : ℂ)) from
        Matrix.diagonal_one.symm,
      Matrix.l2_opNorm_diagonal, hone]
  nlinarith [norm_nonneg U]

open scoped Matrix.Norms.L2Operator in
/-- The spectral ($\ell_2$-operator) norm of a matrix with positive compact SVD
$\bm{Z} = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$ equals its largest singular value `maxSV σ`. -/
theorem IsPosCompactSVD.l2_opNorm_eq_maxSV [DecidableEq n] {r : ℕ} [Nonempty (Fin r)]
    {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ} {V : Matrix n (Fin r) ℂ} {Z : Matrix m n ℂ}
    (h : IsPosCompactSVD U σ V Z) :
    ‖Z‖ = maxSV σ := by
  classical
  rcases h with ⟨hU, hV, hσ, rfl⟩
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  have hUnorm : ‖U‖ = 1 := l2_opNorm_eq_one_of_isometry hU
  have hVnorm : ‖V‖ = 1 := l2_opNorm_eq_one_of_isometry hV
  have hUHnorm : ‖Uᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hUnorm]
  have hVHnorm : ‖Vᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hVnorm]
  have hZD : ‖U * D * Vᴴ‖ ≤ ‖D‖ := by
    calc ‖U * D * Vᴴ‖ ≤ ‖U * D‖ * ‖Vᴴ‖ := l2_opNorm_mul_le (U * D) Vᴴ
      _ ≤ (‖U‖ * ‖D‖) * ‖Vᴴ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul_le U D) (norm_nonneg _)
      _ = ‖D‖ := by rw [hUnorm, hVHnorm, one_mul, mul_one]
  have hDZ : ‖D‖ ≤ ‖U * D * Vᴴ‖ := by
    have hD_eq : D = Uᴴ * (U * D * Vᴴ) * V := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hV, Matrix.mul_one]
    calc ‖D‖ = ‖Uᴴ * (U * D * Vᴴ) * V‖ := congrArg (‖·‖) hD_eq
      _ ≤ ‖Uᴴ * (U * D * Vᴴ)‖ * ‖V‖ := l2_opNorm_mul_le _ V
      _ ≤ (‖Uᴴ‖ * ‖U * D * Vᴴ‖) * ‖V‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le Uᴴ _) (norm_nonneg _)
      _ = ‖U * D * Vᴴ‖ := by rw [hUHnorm, hVnorm, one_mul, mul_one]
  have hDnorm : ‖D‖ = maxSV σ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (maxSV_pos hσ).le]
      intro i
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσ i)]
      exact le_maxSV σ i
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hi : σ i = ‖(σ i : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσ i)]
      rw [hi]
      exact norm_le_pi_norm (fun j : Fin r ↦ (σ j : ℂ)) i
  exact (le_antisymm hZD hDZ).trans hDnorm

private lemma sum_norm_mulVec_sq_eq {l : Type*} [Fintype l] {r : ℕ}
    {U : Matrix l (Fin r) ℂ} (hU : Uᴴ * U = 1) (x : Fin r → ℂ) :
    ∑ i : l, ‖(U *ᵥ x) i‖ ^ 2 = ∑ p : Fin r, ‖x p‖ ^ 2 := by
  have hC : ((∑ i : l, ‖(U *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) = ((∑ p : Fin r, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
    have hlhs : ((∑ i : l, ‖(U *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) =
        dotProduct (star (U *ᵥ x)) (U *ᵥ x) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hrhs : ((∑ p : Fin r, ‖x p‖ ^ 2 : ℝ) : ℂ) = dotProduct (star x) x := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hlhs, hrhs]
    calc dotProduct (star (U *ᵥ x)) (U *ᵥ x)
        = dotProduct (star x ᵥ* Uᴴ) (U *ᵥ x) := by rw [Matrix.star_mulVec]
      _ = dotProduct (star x) (Uᴴ *ᵥ (U *ᵥ x)) := (Matrix.dotProduct_mulVec (star x) Uᴴ _).symm
      _ = dotProduct (star x) ((Uᴴ * U) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (star x) x := by rw [hU, Matrix.one_mulVec]
  exact Complex.ofReal_injective hC

open scoped Matrix.Norms.Frobenius in
/-- Lower bound on the Frobenius distance from any matrix of strictly smaller rank to a matrix
with positive compact SVD: if $\mathrm{rank}(\bm{W}) < r$, then
$\sigma_{\min}(\bm{Z}) \le \|\bm{W} - \bm{Z}\|_{\mathsf{F}}$. -/
theorem IsPosCompactSVD.frobenius_norm_sub_ge_minSV_of_rank_lt {r : ℕ} [Nonempty (Fin r)]
    {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ} {V : Matrix n (Fin r) ℂ} {Z W : Matrix m n ℂ}
    (h : IsPosCompactSVD U σ V Z) (hW : W.rank < r) :
    minSV σ ≤ ‖W - Z‖ := by
  rcases h with ⟨hU, hV, hσ, rfl⟩
  let T : (Fin r → ℂ) →ₗ[ℂ] (m → ℂ) := (W * V).mulVecLin
  have hrange : Module.finrank ℂ (LinearMap.range T) < r :=
    (Matrix.rank_mul_le_left W V).trans_lt hW
  have hnull : 0 < Module.finrank ℂ (LinearMap.ker T) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_fin_fun] at hrn
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hnull
    exact lt_irrefl 0 hnull
  obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx₀_pos : 0 < vecL2Norm x₀ := by
    rw [vecL2Norm_eq_euclideanSpace_norm]
    refine norm_pos_iff.mpr fun hzero ↦ hx₀_ne ?_
    ext p
    exact congrFun (congrArg WithLp.ofLp hzero) p
  let x : Fin r → ℂ := ((vecL2Norm x₀)⁻¹ : ℂ) • x₀
  have hx_norm : ∑ p : Fin r, ‖x p‖ ^ 2 = 1 := by
    have hmul : ∑ p : Fin r, ‖x p‖ ^ 2 = (vecL2Norm x₀)⁻¹ ^ 2 * vecL2NormSq x₀ := by
      rw [vecL2NormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [x, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀_pos, mul_pow]
    rw [hmul, ← vecL2Norm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hx₀_pos.ne')]
  have hW_Vx : W *ᵥ (V *ᵥ x) = 0 := by
    have hTx₀ : (W * V) *ᵥ x₀ = 0 := hx₀_ker
    calc W *ᵥ (V *ᵥ x) = (W * V) *ᵥ x := Matrix.mulVec_mulVec x W V
      _ = ((vecL2Norm x₀)⁻¹ : ℂ) • ((W * V) *ᵥ x₀) := Matrix.mulVec_smul (W * V) _ x₀
      _ = 0 := by rw [hTx₀, smul_zero]
  let y : n → ℂ := V *ᵥ x
  have hy_norm : ∑ j : n, ‖y j‖ ^ 2 = 1 := (sum_norm_mulVec_sq_eq hV x).trans hx_norm
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun p ↦ (σ p : ℂ))
  have hZy : (U * D * Vᴴ) *ᵥ y = U *ᵥ (D *ᵥ x) := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * D), hV, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hlower : minSV σ ^ 2 ≤ ∑ i : m, ‖((W - U * D * Vᴴ) *ᵥ y) i‖ ^ 2 := by
    have heq : ∑ i : m, ‖((W - U * D * Vᴴ) *ᵥ y) i‖ ^ 2 = ∑ p : Fin r, σ p ^ 2 * ‖x p‖ ^ 2 := by
      have hsub : (W - U * D * Vᴴ) *ᵥ y = -(U *ᵥ (D *ᵥ x)) := by
        rw [Matrix.sub_mulVec, hW_Vx, zero_sub, hZy]
      rw [hsub]
      simp only [Pi.neg_apply, norm_neg]
      rw [sum_norm_mulVec_sq_eq hU (D *ᵥ x)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [D, Matrix.mulVec_diagonal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hσ p), mul_pow]
    rw [heq]
    calc minSV σ ^ 2 = minSV σ ^ 2 * ∑ p : Fin r, ‖x p‖ ^ 2 := by rw [hx_norm, mul_one]
      _ = ∑ p : Fin r, minSV σ ^ 2 * ‖x p‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ p : Fin r, σ p ^ 2 * ‖x p‖ ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (minSV_pos hσ).le (minSV_le σ p) 2
  have hupper : ∑ i : m, ‖((W - U * D * Vᴴ) *ᵥ y) i‖ ^ 2 ≤ ‖W - U * D * Vᴴ‖ ^ 2 := by
    have hfrob : ‖W - U * D * Vᴴ‖ ^ 2 = ∑ i : m, ∑ j : n, ‖(W - U * D * Vᴴ) i j‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.rpow_two,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      norm_num
    rw [hfrob]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ‖((W - U * D * Vᴴ) *ᵥ y) i‖ ≤ ∑ j : n, ‖(W - U * D * Vᴴ) i j‖ * ‖y j‖ := by
      rw [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : n ↦ ‖(W - U * D * Vᴴ) i j‖) (fun j : n ↦ ‖y j‖)
    rw [hy_norm, mul_one] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  exact (sq_le_sq₀ (minSV_pos hσ).le (norm_nonneg _)).mp (hlower.trans hupper)

open scoped Matrix.Norms.Frobenius in
/-- Rank preservation under strict Frobenius perturbation below the smallest singular value:
if $\mathrm{rank}(\bm{W}) \le r$ and $\|\bm{W} - \bm{Z}\|_{\mathsf{F}} < \sigma_{\min}(\bm{Z})$,
then $\mathrm{rank}(\bm{W}) = r$. -/
theorem IsPosCompactSVD.rank_eq_of_frobenius_norm_sub_lt {r : ℕ} [Nonempty (Fin r)]
    {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ} {V : Matrix n (Fin r) ℂ} {Z W : Matrix m n ℂ}
    (h : IsPosCompactSVD U σ V Z) (hW : W.rank ≤ r) (hdist : ‖W - Z‖ < minSV σ) :
    W.rank = r := by
  by_contra hne
  have hlt : W.rank < r := lt_of_le_of_ne hW hne
  linarith [h.frobenius_norm_sub_ge_minSV_of_rank_lt hlt]

@[simp, grind =]
theorem colProj_mul_self (Z : Matrix m n ℂ) : colProj Z * colProj Z = colProj Z := by
  rw [colProj, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

theorem colProj_isHermitian (Z : Matrix m n ℂ) : (colProj Z).IsHermitian :=
  Matrix.isHermitian_mul_pinv Z

@[simp, grind =]
theorem colProj_conjTranspose (Z : Matrix m n ℂ) : (colProj Z)ᴴ = colProj Z :=
  (colProj_isHermitian Z).eq

@[simp, grind =]
theorem colProj_mul_matrix (Z : Matrix m n ℂ) : colProj Z * Z = Z :=
  Matrix.mul_pinv_mul_self Z

@[simp, grind =]
theorem rowProj_mul_self (Z : Matrix m n ℂ) : rowProj Z * rowProj Z = rowProj Z := by
  rw [rowProj, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

theorem rowProj_isHermitian (Z : Matrix m n ℂ) : (rowProj Z).IsHermitian :=
  Matrix.isHermitian_pinv_mul Z

@[simp, grind =]
theorem rowProj_conjTranspose (Z : Matrix m n ℂ) : (rowProj Z)ᴴ = rowProj Z :=
  (rowProj_isHermitian Z).eq

@[simp, grind =]
theorem matrix_mul_rowProj (Z : Matrix m n ℂ) : Z * rowProj Z = Z := by
  rw [rowProj, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

theorem one_sub_colProj_mul_matrix [DecidableEq m] (Z : Matrix m n ℂ) :
    (1 - colProj Z) * Z = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, colProj_mul_matrix, sub_self]

theorem matrix_mul_one_sub_rowProj [DecidableEq n] (Z : Matrix m n ℂ) :
    Z * (1 - rowProj Z) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, matrix_mul_rowProj, sub_self]

/-- Factorization of the normal projection:
$(\mathcal{I} - \mathcal{P}_{T_{\bm{Z}}})(\bm{Y}) =
(\bm{I} - \bm{P}_{\mathrm{col}(\bm{Z})})\bm{Y}
(\bm{I} - \bm{P}_{\mathrm{row}(\bm{Z})})$. -/
theorem tangentComplProj_eq_mul [DecidableEq m] [DecidableEq n] (Z Y : Matrix m n ℂ) :
    tangentComplProj Z Y = (1 - colProj Z) * Y * (1 - rowProj Z) := by
  rw [tangentComplProj, tangentProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul]
  abel

@[simp, grind =]
theorem tangentProj_zero (Z : Matrix m n ℂ) : tangentProj Z 0 = 0 := by
  simp [tangentProj]

@[simp, grind =]
theorem tangentComplProj_zero (Z : Matrix m n ℂ) : tangentComplProj Z 0 = 0 := by
  simp [tangentComplProj]

theorem tangentProj_add (Z X Y : Matrix m n ℂ) :
    tangentProj Z (X + Y) = tangentProj Z X + tangentProj Z Y := by
  simp only [tangentProj, Matrix.mul_add, Matrix.add_mul]
  abel

theorem tangentProj_sub (Z X Y : Matrix m n ℂ) :
    tangentProj Z (X - Y) = tangentProj Z X - tangentProj Z Y := by
  simp only [tangentProj, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem tangentProj_smul (Z : Matrix m n ℂ) (c : ℂ) (Y : Matrix m n ℂ) :
    tangentProj Z (c • Y) = c • tangentProj Z Y := by
  simp [tangentProj, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

theorem tangentComplProj_add (Z X Y : Matrix m n ℂ) :
    tangentComplProj Z (X + Y) = tangentComplProj Z X + tangentComplProj Z Y := by
  simp only [tangentComplProj, tangentProj_add]
  abel

theorem tangentComplProj_sub (Z X Y : Matrix m n ℂ) :
    tangentComplProj Z (X - Y) = tangentComplProj Z X - tangentComplProj Z Y := by
  simp only [tangentComplProj, tangentProj_sub]
  abel

/-- Every matrix $\bm{Z}$ lies in its own tangent space: $\mathcal{P}_{T_{\bm{Z}}}(\bm{Z}) = \bm{Z}$
and $(\mathcal{I} - \mathcal{P}_{T_{\bm{Z}}})(\bm{Z}) = \bm{0}$ (`iccFIHT.tex`, line 629). -/
@[simp, grind =]
theorem tangentProj_self (Z : Matrix m n ℂ) : tangentProj Z Z = Z := by
  rw [tangentProj, colProj_mul_matrix, matrix_mul_rowProj, add_sub_cancel_right]

@[simp, grind =]
theorem tangentComplProj_self (Z : Matrix m n ℂ) : tangentComplProj Z Z = 0 := by
  rw [tangentComplProj, tangentProj_self, sub_self]

/-- Consequently, $(\mathcal{I} - \mathcal{P}_{T_{\bm{Z}_t}})(\bm{Z}_t - \bm{Z}_\natural) =
-(\mathcal{I} - \mathcal{P}_{T_{\bm{Z}_t}})(\bm{Z}_\natural)$ (`iccFIHT.tex`, lines 629, 648). -/
theorem tangentComplProj_sub_self_left (Z_t Z_nat : Matrix m n ℂ) :
    tangentComplProj Z_t (Z_t - Z_nat) = -tangentComplProj Z_t Z_nat := by
  rw [tangentComplProj_sub, tangentComplProj_self, zero_sub]

/-- Idempotence of the tangent-space projection $\mathcal{P}_{T_{\bm{Z}}}$. -/
@[simp, grind =]
theorem tangentProj_idem (Z Y : Matrix m n ℂ) :
    tangentProj Z (tangentProj Z Y) = tangentProj Z Y := by
  have h1 : colProj Z * tangentProj Z Y = colProj Z * Y := by
    dsimp [tangentProj]
    simp only [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, colProj_mul_self,
      add_sub_cancel_right]
  have h2 : tangentProj Z Y * rowProj Z = Y * rowProj Z := by
    dsimp [tangentProj]
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc Y, rowProj_mul_self,
      Matrix.mul_assoc (colProj Z * Y), rowProj_mul_self]
    abel
  conv_lhs => rw [tangentProj]
  rw [h1, h2, ← tangentProj]

@[simp, grind =]
theorem tangentComplProj_idem (Z Y : Matrix m n ℂ) :
    tangentComplProj Z (tangentComplProj Z Y) = tangentComplProj Z Y := by
  dsimp [tangentComplProj]
  rw [tangentProj_sub, tangentProj_idem, sub_self, sub_zero]

/-- Self-adjointness of $\mathcal{P}_{T_{\bm{Z}}}$ with respect to the Frobenius inner product. -/
theorem frobInner_tangentProj_selfAdj (Z X Y : Matrix m n ℂ) :
    frobInner (tangentProj Z X) Y = frobInner X (tangentProj Z Y) := by
  have hL : ∀ A B : Matrix m n ℂ, frobInner (colProj Z * A) B = frobInner A (colProj Z * B) :=
    fun A B ↦ by rw [frobInner_def, frobInner_def, conjTranspose_mul, colProj_conjTranspose,
      Matrix.mul_assoc]
  have hR : ∀ A B : Matrix m n ℂ, frobInner (A * rowProj Z) B = frobInner A (B * rowProj Z) :=
    fun A B ↦ by rw [frobInner_def, frobInner_def, conjTranspose_mul, rowProj_conjTranspose,
      Matrix.mul_assoc, Matrix.trace_mul_comm (rowProj Z), ← Matrix.mul_assoc]
  simp only [tangentProj, frobInner_add_left, frobInner_sub_left, frobInner_add_right,
    frobInner_sub_right, hL, hR, Matrix.mul_assoc]

theorem frobInner_tangentProj_tangentComplProj (Z X Y : Matrix m n ℂ) :
    frobInner (tangentProj Z X) (tangentComplProj Z Y) = 0 := by
  rw [tangentComplProj, frobInner_sub_right, ← frobInner_tangentProj_selfAdj,
    tangentProj_idem, sub_self]

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean decomposition of the Frobenius norm across $\mathcal{P}_{T_{\bm{Z}}}$ and
$\mathcal{I} - \mathcal{P}_{T_{\bm{Z}}}$. -/
theorem frobenius_norm_sq_eq_tangentProj_add_compl (Z Y : Matrix m n ℂ) :
    ‖Y‖ ^ 2 = ‖tangentProj Z Y‖ ^ 2 + ‖tangentComplProj Z Y‖ ^ 2 := by
  have hsplit : Y = tangentProj Z Y + tangentComplProj Z Y := by
    simp [tangentComplProj]
  conv_lhs => rw [hsplit]
  exact frobenius_norm_add_sq_of_re_frobInner_eq_zero
    (by simp [frobInner_tangentProj_tangentComplProj])

open scoped Matrix.Norms.Frobenius in
/-- $\mathcal{P}_{T_{\bm{Z}}}$ is non-expansive in the Frobenius norm:
$\|\mathcal{P}_{T_{\bm{Z}}}(\bm{Y})\|_{\mathsf{F}} \le \|\bm{Y}\|_{\mathsf{F}}$. -/
theorem frobenius_norm_tangentProj_le (Z Y : Matrix m n ℂ) :
    ‖tangentProj Z Y‖ ≤ ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_tangentProj_add_compl Z Y]
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- $\mathcal{I} - \mathcal{P}_{T_{\bm{Z}}}$ is non-expansive in the Frobenius norm:
$\|(\mathcal{I} - \mathcal{P}_{T_{\bm{Z}}})(\bm{Y})\|_{\mathsf{F}} \le \|\bm{Y}\|_{\mathsf{F}}$. -/
theorem frobenius_norm_tangentComplProj_le (Z Y : Matrix m n ℂ) :
    ‖tangentComplProj Z Y‖ ≤ ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_tangentProj_add_compl Z Y]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem prodFrobNorm_tangentProj_le {K : ℕ} (Z Y : Fin K → Matrix m n ℂ) :
    prodFrobNorm (fun k ↦ tangentProj (Z k) (Y k)) ≤ prodFrobNorm Y := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_le_sq₀ (prodFrobNorm_nonneg _) (prodFrobNorm_nonneg _)).mp ?_
  rw [prodFrobNorm_sq, prodFrobNorm_sq, prodFrobNormSq, prodFrobNormSq]
  refine Finset.sum_le_sum fun k _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_tangentProj_le (Z k) (Y k)) 2

end TangentProjection

/-! ### 4. Algorithm 1 (`RGD--JBSD`) and Truncated-SVD Retraction Bound -/

section RGDAlgorithm

/-- Update on the tangent space in Algorithm 1 (`iccFIHT.tex`, line 474):
$\bm{W}_{k,t} = \bm{Z}_{k,t} - \alpha_t \mathcal{P}_{T_{k,t}}(\bm{G}_{k,t})$. -/
noncomputable def rgdTangentStep {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (α : ℝ) (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (k : Fin K) : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  Z k - (α : ℂ) • tangentProj (Z k) (rgdGradient hn B Z_nat Z k)

theorem rgdTangentStep_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (α : ℝ) (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) :
    rgdTangentStep hn B Z_nat α Z k =
      Z k - (α : ℂ) • tangentProj (Z k) (rgdGradient hn B Z_nat Z k) := rfl

/-- Rank-$r$ truncated-SVD retraction $\mathcal{P}_r(\bm{W})$, projecting onto the span of the
first $r$ ordered right singular vectors of $\bm{W}$ (`iccFIHT.tex`, lines 445, 476). -/
noncomputable def rgdRetract {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℕ) (W : Matrix m n ℂ) : Matrix m n ℂ :=
  let v := W.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  Matrix.toEuclideanLin.symm (W.toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[ℂ] _))

theorem rgdRetract_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℕ) (W : Matrix m n ℂ) :
    rgdRetract r W =
      let v := W.toEuclideanLin.rightSingularBasis
      let V := v.spanIndices {i | (i : ℕ) < r}
      Matrix.toEuclideanLin.symm (W.toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[ℂ] _)) := rfl

@[simp, grind =]
theorem rgdRetract_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℂ) : rgdRetract 0 W = 0 := by
  refine Matrix.toEuclideanLin.injective ?_
  rw [rgdRetract_def, map_zero, Matrix.toEuclideanLin.apply_symm_apply]
  have hempty : {idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) | (idx : ℕ) < 0} = ∅ := by
    ext idx; simp
  rw [hempty, OrthonormalBasis.spanIndices_eq_span, Set.image_empty, Submodule.span_empty]
  ext x; simp

/-- Every retracted matrix $\mathcal{P}_r(\bm{W})$ has rank at most $r$. -/
theorem rank_rgdRetract_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℕ) (W : Matrix m n ℂ) :
    (rgdRetract r W).rank ≤ r := by
  let v := W.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  let P : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := V.starProjection.toLinearMap
  have htr : Matrix.toEuclideanLin (rgdRetract r W) = W.toEuclideanLin ∘ₗ P :=
    Matrix.toEuclideanLin.apply_symm_apply _
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, htr, LinearMap.range_comp]
  have hV : LinearMap.range P ≤ V := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.starProjection_apply_mem V x
  calc Module.finrank ℂ (Submodule.map W.toEuclideanLin (LinearMap.range P))
      ≤ Module.finrank ℂ (LinearMap.range P) := Submodule.finrank_map_le _ _
    _ ≤ Module.finrank ℂ V := Submodule.finrank_mono hV
    _ = {i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) | (i : ℕ) < r}.ncard :=
        v.finrank_spanIndices_set _
    _ ≤ r := by
        rw [← Finset.coe_filter_univ, Set.ncard_coe_finset, Fin.card_filter_val_lt]
        exact min_le_right _ _

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius tail attainment for the rank-$r$ SVD retraction $\mathcal{P}_r(\bm{W})$. -/
theorem frobenius_norm_sub_rgdRetract_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℕ) (W : Matrix m n ℂ) :
    ‖W - rgdRetract r W‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin W).singularValues j) ^ 2 := by
  let L := W.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  let e := EuclideanSpace.basisFun n ℂ
  let f := EuclideanSpace.basisFun m ℂ
  have hF : ‖W - rgdRetract r W‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
        (EuclideanSpace ℂ n) (EuclideanSpace ℂ m) (Matrix.toEuclideanLin (W - rgdRetract r W)) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e f, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hF, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
  have happly (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) :
      ‖Matrix.toEuclideanLin (W - rgdRetract r W) (v i)‖ ^ 2 =
        if r ≤ (i : ℕ) then L.singularValues i ^ 2 else 0 := by
    rw [map_sub, LinearMap.sub_apply]
    have htr : Matrix.toEuclideanLin (rgdRetract r W) (v i) = L (V.starProjection (v i)) := by
      simp [rgdRetract, L, V, v]
    rw [htr]
    by_cases hi : (i : ℕ) < r
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi), sub_self,
        norm_zero, zero_pow two_ne_zero,
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hi)]
    · have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
      rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero, sub_zero,
        L.norm_apply_rightSingularBasis i, ite_eq_left_iff.mpr fun hle ↦ absurd (not_lt.mp hi) hle]
  simp_rw [happly, ← Finset.sum_filter]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  have hm : Module.finrank ℂ (EuclideanSpace ℂ m) = Fintype.card m := finrank_euclideanSpace
  have hle : min (Fintype.card n) (Fintype.card m) ≤ Module.finrank ℂ (EuclideanSpace ℂ n) :=
    hn ▸ Nat.min_le_left _ _
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle j) ?_ ?_ ?_ ?_
  · intro j hj _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
    exact hj
  · intro _ _ _ _ _ _ h
    exact Fin.castLE_injective hle h
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have him : (i : ℕ) < min (Fintype.card n) (Fintype.card m) := by
      refine lt_min (hn ▸ i.isLt) (lt_of_not_ge fun hge ↦ hne ?_)
      rw [L.singularValues_of_finrank_le_right (hm ▸ hge), zero_pow two_ne_zero]
    exact ⟨⟨i, him⟩, by simp [hi], hne, by ext; rfl⟩
  · intro _ _ _
    rfl

open scoped Matrix.Norms.L2Operator in
/-- Simultaneous Euclidean spectral attainment for the rank-$r$ SVD retraction
$\mathcal{P}_r(\bm{W})$. -/
theorem l2_opNorm_sub_rgdRetract {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℕ) (W : Matrix m n ℂ) :
    ‖W - rgdRetract r W‖ = (Matrix.toEuclideanLin W).singularValues r := by
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
    LinearMap.toContinuousLinearMap W.toEuclideanLin
  have hnn := T.nnnorm_sub_comp_rightSingularBasis_starProjection r
  dsimp only at hnn
  have hdiff : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (W - rgdRetract r W) =
      T - T ∘L ((T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m).rightSingularBasis.spanIndices
        {i | (i : ℕ) < r}).starProjection := by
    ext x
    simp [rgdRetract, T]
  rw [Matrix.l2_opNorm_def, hdiff, ← coe_nnNorm, hnn,
    T.singularValue_eq_linearMap_singularValues r]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Best rank-$r$ Frobenius approximation property of the SVD retraction $\mathcal{P}_r$:
for every matrix $\bm{B}$ with $\mathrm{rank}(\bm{B}) \le r$,
$\|\mathcal{P}_r(\bm{W}) - \bm{W}\|_{\mathsf{F}} \le \|\bm{W} - \bm{B}\|_{\mathsf{F}}$. -/
theorem frobenius_norm_rgdRetract_sub_self_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {r : ℕ} (W : Matrix m n ℂ) {B : Matrix m n ℂ} (hB : B.rank ≤ r) :
    ‖rgdRetract r W - W‖ ≤ ‖W - B‖ := by
  rw [norm_sub_rev]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_rgdRetract_sq]
  calc ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin W).singularValues j) ^ 2
      = ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin W).singularValues j -
          (Matrix.toEuclideanLin B).singularValues j) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hBz : (Matrix.toEuclideanLin B).singularValues j = 0 := by
            rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
              ← Matrix.rank_eq_finrank_range_toEuclideanLin]
            exact hB.trans (Finset.mem_filter.mp hj).2
          rw [hBz, sub_zero]
    _ ≤ ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
          ((Matrix.toEuclideanLin W).singularValues j -
            (Matrix.toEuclideanLin B).singularValues j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ ‖W - B‖ ^ 2 := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq W B

open scoped Matrix.Norms.Frobenius in
/-- Componentwise factor-$2$ retraction error bound (`iccFIHT.tex`, lines 608–609):
for every $\bm{Z}_{k,\natural}$ with $\mathrm{rank}(\bm{Z}_{k,\natural}) \le r$,
$$\|\mathcal{P}_r(\bm{W}_{k,t}) - \bm{Z}_{k,\natural}\|_{\mathsf{F}} \le
\|\mathcal{P}_r(\bm{W}_{k,t}) - \bm{W}_{k,t}\|_{\mathsf{F}} +
\|\bm{W}_{k,t} - \bm{Z}_{k,\natural}\|_{\mathsf{F}} \le
2 \|\bm{W}_{k,t} - \bm{Z}_{k,\natural}\|_{\mathsf{F}}.$$ -/
theorem frobenius_norm_rgdRetract_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {r : ℕ} (W : Matrix m n ℂ) {Z_nat : Matrix m n ℂ} (hZ : Z_nat.rank ≤ r) :
    ‖rgdRetract r W - Z_nat‖ ≤ 2 * ‖W - Z_nat‖ := by
  have h1 : ‖rgdRetract r W - Z_nat‖ ≤ ‖rgdRetract r W - W‖ + ‖W - Z_nat‖ :=
    norm_sub_le_norm_sub_add_norm_sub (rgdRetract r W) W Z_nat
  have h2 : ‖rgdRetract r W - W‖ ≤ ‖W - Z_nat‖ :=
    frobenius_norm_rgdRetract_sub_self_le W hZ
  linarith

/-- One iteration step of Algorithm 1 (`RGD--JBSD`, `iccFIHT.tex`, lines 445, 469–478):
$\bm{Z}_{k,t+1} = \mathcal{P}_r\big(\bm{Z}_{k,t} -
\alpha_t \mathcal{P}_{T_{k,t}}(\bm{G}_{k,t})\big)$. -/
noncomputable def rgdStep {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (r : ℕ) (α : ℝ) (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (k : Fin K) : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  rgdRetract r (rgdTangentStep hn B Z_nat α Z k)

theorem rgdStep_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (r : ℕ) (α : ℝ) (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) :
    rgdStep hn B Z_nat r α Z k = rgdRetract r (rgdTangentStep hn B Z_nat α Z k) := rfl

theorem rank_rgdStep_le {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (r : ℕ) (α : ℝ) (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) :
    (rgdStep hn B Z_nat r α Z k).rank ≤ r :=
  rank_rgdRetract_le r (rgdTangentStep hn B Z_nat α Z k)

/-- Multi-step sequence of RGD iterates $\{\bm{Z}_t\}_{t \ge 0}$ generated by Algorithm 1 with
step-size schedule $\alpha : \mathbb{N} \to \mathbb{R}$ (`iccFIHT.tex`, lines 464–481). -/
noncomputable def rgdIter {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (r : ℕ) (α : ℕ → ℝ) (Z₀ : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    ℕ → Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ
  | 0 => Z₀
  | t + 1 => rgdStep hn B Z_nat r (α t) (rgdIter hn B Z_nat r α Z₀ t)

@[simp, grind =]
theorem rgdIter_zero {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (r : ℕ) (α : ℕ → ℝ) (Z₀ : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    rgdIter hn B Z_nat r α Z₀ 0 = Z₀ := rfl

@[simp, grind =]
theorem rgdIter_succ {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (r : ℕ) (α : ℕ → ℝ) (Z₀ : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (t : ℕ) :
    rgdIter hn B Z_nat r α Z₀ (t + 1) =
      rgdStep hn B Z_nat r (α t) (rgdIter hn B Z_nat r α Z₀ t) := rfl

/-- Product-manifold retraction inequality in Section VI (`iccFIHT.tex`, lines 607–610):
if $\mathrm{rank}(\bm{Z}_{k,\natural}) \le r$ for all $k \in \{1, \dots, K\}$, then
$$\|\bm{Z}_{t+1} - \bm{Z}_\natural\|_{\mathsf{F}} \le
\|\bm{Z}_{t+1} - \bm{W}_t\|_{\mathsf{F}} + \|\bm{W}_t - \bm{Z}_\natural\|_{\mathsf{F}} \le
2 \|\bm{W}_t - \bm{Z}_\natural\|_{\mathsf{F}}.$$ -/
theorem prodFrobNorm_rgdStep_sub_le {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (r : ℕ) (α : ℝ) (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (hZ : ∀ k : Fin K, (Z_nat k).rank ≤ r) :
    prodFrobNorm (fun k ↦ rgdStep hn B Z_nat r α Z k - Z_nat k) ≤
      2 * prodFrobNorm (fun k ↦ rgdTangentStep hn B Z_nat α Z k - Z_nat k) := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_le_sq₀ (prodFrobNorm_nonneg _)
    (mul_nonneg zero_le_two (prodFrobNorm_nonneg _))).mp ?_
  rw [prodFrobNorm_sq, mul_pow, prodFrobNorm_sq, prodFrobNormSq, prodFrobNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk := frobenius_norm_rgdRetract_sub_le (rgdTangentStep hn B Z_nat α Z k) (hZ k)
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hk 2
  simpa [rgdStep, mul_pow] using hpow

end RGDAlgorithm

end Papers.arxiv_2410_08607
