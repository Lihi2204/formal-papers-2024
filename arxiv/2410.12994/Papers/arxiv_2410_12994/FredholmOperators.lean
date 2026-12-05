module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2410_12994.PreshapeCurves
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Curve Fredholm Integral Equations and Hilbert–Schmidt Composite Linear Operators

Formalizes Section 2 (`Curve FIE`, lines 313–386) of Zachary Grey, Nicholas
Fisher, and Andrew Glaws, *Explainable Binary Classification of Separable Shape Ensembles*
(`arXiv:2410.12994v1`).

## Main declarations

* `ThinSVDData.scaled_matrix_mul_transpose`, `weightedRiemannSum_matrix_iff_entrywise`: discrete
  symmetric eigendecomposition and weighted Riemann sum equivalence (Eq. `\label{eq:Riemann_sum}`).
* `translateCurve`, `curveGramMatrix`, `curveCovarianceMatrix`, `cloKernel`, `cloIntegralOp`:
  centering operator $\mathcal{T}$, covariance matrix, CLO kernel, and Fredholm integral operator.
* `cloKernel_symm`, `posSemidef_cloKernel_matrix`: Lemma 1.
* `cloOperatorL2`, `cloOperatorL2_ae_eq_cloIntegralOp`, `isSelfAdjoint_cloOperatorL2`,
  `hilbertSchmidtEnergy_cloOperatorL2_lt_top`, `sq_hilbertSchmidtNorm_cloOperatorL2`,
  `integral_cloIntegralOp_sq_le_of_memLp`: Lemma 2.
* `rigidTransformCurve`, `cloKernel_rigidTransformCurve`, `cloOperatorL2_rigidTransformCurve`,
  `coordPermMatrix`, `cloKernel_coordPerm`, `angle_translateCurve_rigidTransformCurve`: Lemma 3.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2410_12994

open Matrix MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace MatrixOrder ENNReal

/-! ### Discrete Symmetric Counterpart and Weighted Riemann Sum -/

namespace ThinSVDData
variable {n d : ℕ} (S : ThinSVDData n d)

/-- The unscaled left Gram matrix $X_c X_c^{\top}$ factors as $V \Sigma^2 V^{\top}$. -/
theorem matrix_mul_transpose : S.X_c * S.X_cᵀ = S.V * (Matrix.diagonal S.σ) ^ 2 * S.Vᵀ := by
  have hUtU : S.Uᵀ * S.U = 1 := by simpa [star_eq_conjTranspose] using S.U_mem_orthogonal.1
  calc
    S.X_c * S.X_cᵀ = (S.V * Matrix.diagonal S.σ * S.Uᵀ) * (S.U * Matrix.diagonal S.σ * S.Vᵀ) := by
      rw [← S.matrix_eq, ← S.transpose_eq]
    _ = S.V * Matrix.diagonal S.σ * (S.Uᵀ * S.U) * Matrix.diagonal S.σ * S.Vᵀ := by
      simp [Matrix.mul_assoc]
    _ = S.V * (Matrix.diagonal S.σ) ^ 2 * S.Vᵀ := by simp [hUtU, sq, Matrix.mul_assoc]

theorem matrix_mul_transpose_diagonal :
    S.X_c * S.X_cᵀ = S.V * Matrix.diagonal (fun j ↦ (S.σ j) ^ 2) * S.Vᵀ := by
  rw [S.matrix_mul_transpose, sq, diagonal_mul_diagonal]; simp only [← sq]

/-- The scaled symmetric counterpart $\frac{1}{n}(X - B(X))(X - B(X))^{\top} =
V \mathrm{diag}(\sigma_1^2 / n, \dots, \sigma_d^2 / n) V^{\top}$. -/
theorem scaled_matrix_mul_transpose :
    (1 / (n : ℝ)) • (S.X_c * S.X_cᵀ) =
      S.V * Matrix.diagonal (fun j ↦ (1 / (n : ℝ)) * (S.σ j) ^ 2) * S.Vᵀ := by
  rw [S.matrix_mul_transpose_diagonal]
  have hdiag : Matrix.diagonal (fun j ↦ (1 / (n : ℝ)) * (S.σ j) ^ 2) =
      (1 / (n : ℝ)) • Matrix.diagonal (fun j ↦ (S.σ j) ^ 2) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
end ThinSVDData

/-- Entries of $X X^{\top}$ equal inner products of landmark evaluations. -/
theorem landmarkMatrix_mul_transpose_apply {I : Type*} {n d : ℕ}
    (τ : I → EuclideanSpace ℝ (Fin d)) (nodes : Fin n → I) (p i : Fin n) :
    (landmarkMatrix τ nodes * (landmarkMatrix τ nodes)ᵀ) p i = ⟪τ (nodes p), τ (nodes i)⟫_ℝ := by
  rw [Matrix.mul_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_apply, landmarkMatrix_apply, landmarkMatrix_apply]; simp [mul_comm]

/-- Equivalence between $(K \mathrm{diag}(w)) V = V \Sigma_d^2$ and the entrywise weighted Riemann
sum $\sum_{i=1}^n w_i (\boldsymbol{\tau}(s_p) \cdot \boldsymbol{\tau}(s_i)) V_{ij} =
\sigma_j^2 V_{pj}$. -/
theorem weightedRiemannSum_matrix_iff_entrywise {n d : ℕ} (τ : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin n → ℝ) (V : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ) :
    (Matrix.of (fun p i : Fin n ↦ ⟪τ p, τ i⟫_ℝ) * Matrix.diagonal w) * V =
        V * Matrix.diagonal (fun j : Fin d ↦ (σ j) ^ 2) ↔
      ∀ (p : Fin n) (j : Fin d),
        ∑ i : Fin n, w i * ⟪τ p, τ i⟫_ℝ * V i j = (σ j) ^ 2 * V p j := by
  rw [← Matrix.ext_iff]; refine forall_congr' fun p ↦ forall_congr' fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum : (∑ i : Fin n, ⟪τ p, τ i⟫_ℝ * w i * V i j) =
      ∑ i : Fin n, w i * ⟪τ p, τ i⟫_ℝ * V i j := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, mul_comm (V p j)]

/-- Specialization of `weightedRiemannSum_matrix_iff_entrywise` to uniform weights $w_i = 1 / n$. -/
theorem uniformRiemannSum_matrix_iff_entrywise {n d : ℕ} (τ : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin n) (Fin d) ℝ) (σ : Fin d → ℝ) :
    (Matrix.of (fun p i : Fin n ↦ ⟪τ p, τ i⟫_ℝ) * Matrix.diagonal (fun _ : Fin n ↦ 1 / (n : ℝ))) *
        V = V * Matrix.diagonal (fun j : Fin d ↦ (σ j) ^ 2) ↔
      ∀ (p : Fin n) (j : Fin d),
        ∑ i : Fin n, (1 / (n : ℝ)) * ⟪τ p, τ i⟫_ℝ * V i j = (σ j) ^ 2 * V p j :=
  weightedRiemannSum_matrix_iff_entrywise τ (fun _ ↦ 1 / (n : ℝ)) V σ

/-! ### Continuous Curve Centering Operator $\mathcal{T}$ and Composite Linear Operator (CLO) -/

section MeasureSpace
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- Continuous curve centering operator $\mathcal{T}[\boldsymbol{c}](s) \coloneqq
\boldsymbol{c}(s) - \int_{\mathcal{I}} \boldsymbol{c}(u) \, d\mu(u)$. -/
def translateCurve {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (s : α) : EuclideanSpace ℝ (Fin d) :=
  c s - ∫ u, c u ∂μ
theorem translateCurve_def {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    translateCurve μ c s = c s - ∫ u, c u ∂μ := rfl
@[simp, grind =]
theorem translateCurve_apply {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (s : α) (j : Fin d) :
    translateCurve μ c s j = c s j - (∫ u, c u ∂μ) j := rfl

/-- Translation invariance of $\mathcal{T}$ on a probability measure space. -/
@[simp]
theorem translateCurve_add_const [IsProbabilityMeasure μ] {d : ℕ}
    (c : α → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d)) (hc : Integrable c μ)
    (s : α) : translateCurve μ (fun u ↦ c u + b) s = translateCurve μ c s := by
  simp only [translateCurve]
  rw [integral_add hc (integrable_const b), integral_const, probReal_univ, one_smul,
    add_sub_add_right_eq_sub]

/-- Zero mean of the centered curve $\mathcal{T}[\boldsymbol{c}]$ under a probability measure. -/
@[simp]
theorem integral_translateCurve [IsProbabilityMeasure μ] {d : ℕ}
    (c : α → EuclideanSpace ℝ (Fin d)) (hc : Integrable c μ) :
    ∫ s, translateCurve μ c s ∂μ = 0 := by
  simp only [translateCurve]
  rw [integral_sub hc (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Idempotence of the curve centering operator $\mathcal{T}$ on a probability measure space. -/
@[simp]
theorem translateCurve_idem [IsProbabilityMeasure μ] {d : ℕ}
    (c : α → EuclideanSpace ℝ (Fin d)) (hc : Integrable c μ) (s : α) :
    translateCurve μ (translateCurve μ c) s = translateCurve μ c s := by
  rw [translateCurve, integral_translateCurve μ c hc, sub_zero]

/-- Equivariance of $\mathcal{T}$ under any continuous linear operator $L$ on $\mathbb{R}^d$. -/
theorem translateCurve_continuousLinearMap {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : α → EuclideanSpace ℝ (Fin d)) (hc : Integrable c μ) (s : α) :
    translateCurve μ (fun u ↦ L (c u)) s = L (translateCurve μ c s) := by
  simp only [translateCurve, map_sub, L.integral_comp_comm hc]

/-- Composite Linear Operator (CLO) kernel $k_{\mathcal{T}}[\boldsymbol{c}](s, u) \coloneqq
\mathcal{T}[\boldsymbol{c}](s) \cdot \mathcal{T}[\boldsymbol{c}](u)$. -/
def cloKernel {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (s u : α) : ℝ :=
  ⟪translateCurve μ c s, translateCurve μ c u⟫_ℝ
theorem cloKernel_def {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (s u : α) :
    cloKernel μ c s u = ⟪translateCurve μ c s, translateCurve μ c u⟫_ℝ := rfl
theorem cloKernel_eq_sum {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (s u : α) :
    cloKernel μ c s u = ∑ j : Fin d, translateCurve μ c s j * translateCurve μ c u j := by
  rw [cloKernel, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Cosine-angle identity for the CLO kernel. -/
theorem cloKernel_eq_norm_mul_norm_mul_cos_angle {d : ℕ}
    (c : α → EuclideanSpace ℝ (Fin d)) (s u : α) :
    cloKernel μ c s u = ‖translateCurve μ c s‖ * ‖translateCurve μ c u‖ *
      Real.cos (InnerProductGeometry.angle (translateCurve μ c s) (translateCurve μ c u)) := by
  rw [cloKernel, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]; ring

/-- Symmetry of the composite linear operator kernel $k_{\mathcal{T}}[\boldsymbol{c}]$. -/
theorem cloKernel_symm {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (s u : α) :
    cloKernel μ c s u = cloKernel μ c u s := real_inner_comm _ _

/-- Positive semidefiniteness of any finite collocation matrix of the CLO kernel. -/
theorem posSemidef_cloKernel_matrix {n d : ℕ}
    (c : α → EuclideanSpace ℝ (Fin d)) (s : Fin n → α) :
    (Matrix.of fun i j : Fin n ↦ cloKernel μ c (s i) (s j)).PosSemidef := by
  let A : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun k i ↦ translateCurve μ c (s i) k
  have hEq : Matrix.of (fun i j : Fin n ↦ cloKernel μ c (s i) (s j)) = Aᴴ * A := by
    ext i j; simp [A, cloKernel_eq_sum, Matrix.mul_apply]
  rw [hEq]; exact posSemidef_conjTranspose_mul_self A

/-- Fredholm integral operator $(\mathcal{K}_{\mathcal{T}} v)[\boldsymbol{c}](s) =
\int_{\mathcal{I}} k_{\mathcal{T}}[\boldsymbol{c}](s, u) v(u) \, d\mu(u)$. -/
def cloIntegralOp {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ) (s : α) : ℝ :=
  ∫ u, cloKernel μ c s u * v u ∂μ
theorem cloIntegralOp_def {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ) (s : α) :
    cloIntegralOp μ c v s = ∫ u, cloKernel μ c s u * v u ∂μ := rfl
@[simp, grind =]
theorem cloIntegralOp_apply {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ) (s : α) :
    cloIntegralOp μ c v s = ∫ u, cloKernel μ c s u * v u ∂μ := rfl

/-- Outer-product Gram matrix $\langle \boldsymbol{\tau} \otimes \boldsymbol{\tau} \rangle_{ij} =
\int_{\mathcal{I}} \tau_i(u) \tau_j(u) \, d\mu(u)$. -/
def curveGramMatrix {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ u, τ u i * τ u j ∂μ
theorem curveGramMatrix_def {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d)) :
    curveGramMatrix μ τ = Matrix.of fun i j ↦ ∫ u, τ u i * τ u j ∂μ := rfl
@[simp, grind =]
theorem curveGramMatrix_apply {d : ℕ} (τ : α → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    curveGramMatrix μ τ i j = ∫ u, τ u i * τ u j ∂μ := rfl

/-- Second-central-moment covariance matrix $\langle \mathcal{T}[\boldsymbol{c}] \otimes
\mathcal{T}[\boldsymbol{c}] \rangle$. -/
def curveCovarianceMatrix {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  curveGramMatrix μ (translateCurve μ c)
theorem curveCovarianceMatrix_def {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) :
    curveCovarianceMatrix μ c = curveGramMatrix μ (translateCurve μ c) := rfl
@[simp, grind =]
theorem curveCovarianceMatrix_apply {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    curveCovarianceMatrix μ c i j = ∫ u, translateCurve μ c u i * translateCurve μ c u j ∂μ := rfl

/-! ### $L^2(\mu)$ Regularity and Lemma 2 (Hilbert–Schmidt Integral Operator) -/

/-- Centering preserves $L^2(\mu)$ membership on any finite measure space. -/
theorem memLp_translateCurve [IsFiniteMeasure μ] {d : ℕ}
    {c : α → EuclideanSpace ℝ (Fin d)} (hc : MemLp c 2 μ) :
    MemLp (translateCurve μ c) 2 μ := hc.sub (memLp_const (∫ u, c u ∂μ))
end MeasureSpace

/-- Each coordinate of an $L^2(\mu)$ curve in $\mathbb{R}^d$ belongs to $L^2(\mu)$. -/
theorem memLp_coord_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {τ : α → EuclideanSpace ℝ (Fin d)} (hτ : MemLp τ 2 μ) (i : Fin d) :
    MemLp (fun s ↦ τ s i) 2 μ :=
  (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp' hτ

/-- Pairwise products of coordinates of an $L^2(\mu)$ curve are $\mu$-integrable. -/
theorem integrable_coord_mul_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {τ : α → EuclideanSpace ℝ (Fin d)} (hτ : MemLp τ 2 μ) (i j : Fin d) :
    Integrable (fun u ↦ τ u i * τ u j) μ :=
  (memLp_coord_of_memLp hτ i).integrable_mul (memLp_coord_of_memLp hτ j)

section MeasureSpaceIntegrals

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- Pairwise products of centered coordinates are $\mu$-integrable for any $L^2(\mu)$ curve. -/
theorem integrable_translateCurve_coord_mul [IsFiniteMeasure μ] {d : ℕ}
    {c : α → EuclideanSpace ℝ (Fin d)} (hc : MemLp c 2 μ) (i j : Fin d) :
    Integrable (fun u ↦ translateCurve μ c u i * translateCurve μ c u j) μ :=
  integrable_coord_mul_of_memLp (memLp_translateCurve μ hc) i j

theorem norm_translateCurve_le_of_bound {d : ℕ} {c : α → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hM : ∀ s, ‖c s‖ ≤ M) (s : α) : ‖translateCurve μ c s‖ ≤ M + ‖∫ u, c u ∂μ‖ :=
  (norm_sub_le _ _).trans (by linarith [hM s])

theorem abs_cloKernel_le {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (s u : α) :
    |cloKernel μ c s u| ≤ ‖translateCurve μ c s‖ * ‖translateCurve μ c u‖ :=
  abs_real_inner_le_norm _ _

/-- Hilbert–Schmidt square-integrability of $k_{\mathcal{T}}[\boldsymbol{c}]$ on
$(\mathcal{I} \times \mathcal{I}, \mu \times \mu)$ for any $L^2(\mu)$ curve. -/
theorem integrable_cloKernel_sq_prod_of_memLp [IsFiniteMeasure μ] {d : ℕ}
    {c : α → EuclideanSpace ℝ (Fin d)} (hc : MemLp c 2 μ) :
    Integrable (fun p : α × α ↦ (cloKernel μ c p.1 p.2) ^ 2) (μ.prod μ) := by
  have hτ : MemLp (translateCurve μ c) 2 μ := memLp_translateCurve μ hc
  have h_fst : AEStronglyMeasurable (fun p : α × α ↦ translateCurve μ c p.1) (μ.prod μ) :=
    hτ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h_snd : AEStronglyMeasurable (fun p : α × α ↦ translateCurve μ c p.2) (μ.prod μ) :=
    hτ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h_sq_meas : AEStronglyMeasurable (fun p : α × α ↦ (cloKernel μ c p.1 p.2) ^ 2) (μ.prod μ) :=
    (continuous_pow 2).comp_aestronglyMeasurable
      (continuous_inner.comp_aestronglyMeasurable (h_fst.prodMk h_snd))
  have h_norm_sq : Integrable (fun s ↦ ‖translateCurve μ c s‖ ^ 2) μ := by
    simpa using hτ.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  refine (h_norm_sq.mul_prod h_norm_sq).mono' h_sq_meas (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cloKernel_le μ c p.1 p.2) 2

/-- Hilbert–Schmidt square-integrability for bounded strongly measurable curves. -/
theorem integrable_cloKernel_sq_prod [IsFiniteMeasure μ] {d : ℕ}
    {c : α → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hc_meas : AEStronglyMeasurable c μ) (hM : ∀ s, ‖c s‖ ≤ M) :
    Integrable (fun p : α × α ↦ (cloKernel μ c p.1 p.2) ^ 2) (μ.prod μ) :=
  integrable_cloKernel_sq_prod_of_memLp μ
    (MemLp.of_bound hc_meas M (Filter.Eventually.of_forall hM))

/-- Iterated $L^2(\mu \times \mu)$ trace identity
$\int \int |k_{\mathcal{T}}[\boldsymbol{c}](s, u)|^2 \, d\mu(u)\, d\mu(s) =
\mathrm{Tr}(\langle \mathcal{T}[\boldsymbol{c}] \otimes \mathcal{T}[\boldsymbol{c}] \rangle^2)$. -/
theorem integral_cloKernel_sq_eq_trace_sq {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d))
    (h_int : ∀ i j : Fin d,
      Integrable (fun u ↦ translateCurve μ c u i * translateCurve μ c u j) μ) :
    (∫ s, (∫ u, (cloKernel μ c s u) ^ 2 ∂μ) ∂μ) = ((curveCovarianceMatrix μ c) ^ 2).trace := by
  let τ := translateCurve μ c
  have h_inner (s : α) : (∫ u, (cloKernel μ c s u) ^ 2 ∂μ) =
      ∑ i : Fin d, ∑ j : Fin d, (τ s i * τ s j) * curveCovarianceMatrix μ c i j := by
    have h_exp (u : α) : (cloKernel μ c s u) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (τ s i * τ s j) * (τ u i * τ u j) := by
      rw [cloKernel_eq_sum, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [h_exp]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (h_int i j).const_mul (τ s i * τ s j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (h_int i j).const_mul (τ s i * τ s j)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul]; rfl
  simp_rw [h_inner]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (h_int i j).mul_const (curveCovarianceMatrix μ c i j)]
  simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (h_int i j).mul_const (curveCovarianceMatrix μ c i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const]
  have hsymm : curveCovarianceMatrix μ c j i = curveCovarianceMatrix μ c i j :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hsymm]; rfl

/-- Product-measure Hilbert–Schmidt integral trace identity for any $L^2(\mu)$ curve. -/
theorem integral_prod_cloKernel_sq_eq_trace_sq [IsFiniteMeasure μ] {d : ℕ}
    {c : α → EuclideanSpace ℝ (Fin d)} (hc : MemLp c 2 μ) :
    (∫ p : α × α, (cloKernel μ c p.1 p.2) ^ 2 ∂(μ.prod μ)) =
      ((curveCovarianceMatrix μ c) ^ 2).trace := by
  rw [integral_prod _ (integrable_cloKernel_sq_prod_of_memLp μ hc),
    integral_cloKernel_sq_eq_trace_sq μ c (integrable_translateCurve_coord_mul μ hc)]

/-- Expansion of $\mathcal{K}_{\mathcal{T}}[\boldsymbol{c}]$ into $d$ coordinate integrals. -/
theorem cloIntegralOp_eq_sum {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ)
    (hv : ∀ j : Fin d, Integrable (fun u ↦ translateCurve μ c u j * v u) μ) (s : α) :
    cloIntegralOp μ c v s =
      ∑ j : Fin d, translateCurve μ c s j * ∫ u, translateCurve μ c u j * v u ∂μ := by
  rw [cloIntegralOp_def]
  have h_exp (u : α) : cloKernel μ c s u * v u =
      ∑ j : Fin d, translateCurve μ c s j * (translateCurve μ c u j * v u) := by
    rw [cloKernel_eq_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h_exp]; rw [integral_finsetSum _ fun j _ ↦ (hv j).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

/-- Symmetry (self-adjointness) of the CLO Fredholm integral operator. -/
theorem cloIntegralOp_selfAdjoint {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (v w : α → ℝ)
    (hv : ∀ j : Fin d, Integrable (fun u ↦ translateCurve μ c u j * v u) μ)
    (hw : ∀ j : Fin d, Integrable (fun u ↦ translateCurve μ c u j * w u) μ) :
    (∫ s, cloIntegralOp μ c v s * w s ∂μ) = ∫ u, v u * cloIntegralOp μ c w u ∂μ := by
  have hL (s : α) : cloIntegralOp μ c v s * w s =
      ∑ j : Fin d, (∫ u, translateCurve μ c u j * v u ∂μ) * (translateCurve μ c s j * w s) := by
    rw [cloIntegralOp_eq_sum μ c v hv s, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR (u : α) : v u * cloIntegralOp μ c w u =
      ∑ j : Fin d, (∫ s, translateCurve μ c s j * w s ∂μ) * (translateCurve μ c u j * v u) := by
    rw [cloIntegralOp_eq_sum μ c w hw u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun j _ ↦ (hw j).const_mul _,
    integral_finsetSum _ fun j _ ↦ (hv j).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, integral_const_mul, mul_comm]

/-- Unsmuggled $L^2(\mu)$ self-adjointness of $\mathcal{K}_{\mathcal{T}}[\boldsymbol{c}]$ directly
from `MemLp` hypotheses. -/
theorem cloIntegralOp_selfAdjoint_of_memLp [IsFiniteMeasure μ] {d : ℕ}
    {c : α → EuclideanSpace ℝ (Fin d)} {v w : α → ℝ}
    (hc : MemLp c 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (∫ s, cloIntegralOp μ c v s * w s ∂μ) = ∫ u, v u * cloIntegralOp μ c w u ∂μ :=
  cloIntegralOp_selfAdjoint μ c v w
    (fun j ↦ (memLp_coord_of_memLp (memLp_translateCurve μ hc) j).integrable_mul hv)
    (fun j ↦ (memLp_coord_of_memLp (memLp_translateCurve μ hc) j).integrable_mul hw)

private theorem integral_mul_sq_le {f g : α → ℝ} (hf : Integrable (fun u ↦ (f u) ^ 2) μ)
    (hg : Integrable (fun u ↦ (g u) ^ 2) μ) (hfg : Integrable (fun u ↦ f u * g u) μ) :
    (∫ u, f u * g u ∂μ) ^ 2 ≤ (∫ u, (f u) ^ 2 ∂μ) * (∫ u, (g u) ^ 2 ∂μ) := by
  let A := ∫ u, (f u) ^ 2 ∂μ
  let B := ∫ u, f u * g u ∂μ
  let C := ∫ u, (g u) ^ 2 ∂μ
  have hC : 0 ≤ C := integral_nonneg fun u ↦ sq_nonneg (g u)
  have hquad (t₁ t₂ : ℝ) : 0 ≤ t₁ ^ 2 * A - 2 * t₁ * t₂ * B + t₂ ^ 2 * C := by
    have h_nonneg : 0 ≤ ∫ u, (t₁ * f u - t₂ * g u) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h_eq : (fun u ↦ (t₁ * f u - t₂ * g u) ^ 2) =
        ((fun u ↦ t₁ ^ 2 * (f u) ^ 2) - (fun u ↦ 2 * t₁ * t₂ * (f u * g u))) +
          fun u ↦ t₂ ^ 2 * (g u) ^ 2 := by funext u; dsimp; ring
    rw [h_eq, integral_add' ((hf.const_mul _).sub (hfg.const_mul _)) (hg.const_mul _),
      integral_sub' (hf.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at h_nonneg
    exact h_nonneg
  rcases eq_or_lt_of_le hC with hC0 | hC_pos
  · have hB0 : B = 0 := by
      by_contra hB_ne
      have hq := hquad (2 * B) (A + 1); rw [← hC0] at hq
      nlinarith [sq_pos_of_ne_zero hB_ne]
    change B ^ 2 ≤ A * C; rw [hB0, ← hC0]; norm_num
  · nlinarith [hquad C B]

/-- Pointwise Cauchy–Schwarz bound for the CLO Fredholm integral operator. -/
theorem cloIntegralOp_sq_le {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ) (s : α)
    (hk : Integrable (fun u ↦ (cloKernel μ c s u) ^ 2) μ) (hv : Integrable (fun u ↦ (v u) ^ 2) μ)
    (hkv : Integrable (fun u ↦ cloKernel μ c s u * v u) μ) :
    (cloIntegralOp μ c v s) ^ 2 ≤ (∫ u, (cloKernel μ c s u) ^ 2 ∂μ) * (∫ u, (v u) ^ 2 ∂μ) :=
  integral_mul_sq_le μ hk hv hkv

/-- Global $L^2(\mu)$ Hilbert–Schmidt bound for the CLO Fredholm integral operator. -/
theorem integral_cloIntegralOp_sq_le {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) (v : α → ℝ)
    (hk : ∀ s, Integrable (fun u ↦ (cloKernel μ c s u) ^ 2) μ)
    (hv : Integrable (fun u ↦ (v u) ^ 2) μ)
    (hkv : ∀ s, Integrable (fun u ↦ cloKernel μ c s u * v u) μ)
    (hOp_int : Integrable (fun s ↦ (cloIntegralOp μ c v s) ^ 2) μ)
    (hK_int : Integrable (fun s ↦ ∫ u, (cloKernel μ c s u) ^ 2 ∂μ) μ) :
    (∫ s, (cloIntegralOp μ c v s) ^ 2 ∂μ) ≤
      (∫ s, (∫ u, (cloKernel μ c s u) ^ 2 ∂μ) ∂μ) * (∫ u, (v u) ^ 2 ∂μ) := by
  rw [← integral_mul_const]
  exact integral_mono hOp_int (hK_int.mul_const _) fun s ↦
    cloIntegralOp_sq_le μ c v s (hk s) hv (hkv s)

end MeasureSpaceIntegrals

/-! ### Canonical Bounded Hilbert–Schmidt Operator on `Lp ℝ 2 μ` -/

private theorem coeFn_finset_sum_lp {I ι : Type*} [MeasurableSpace I] {μ : Measure I}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : I → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : I → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    dsimp only [Pi.add_apply] at hadd; rw [hadd, hsum, Finset.sum_insert ha]

private theorem trace_sq_curveCovarianceMatrix_eq_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {d : ℕ} (c : α → EuclideanSpace ℝ (Fin d)) :
    ((curveCovarianceMatrix μ c) ^ 2).trace =
      ∑ i : Fin d, ∑ j : Fin d, (curveCovarianceMatrix μ c i j) ^ 2 := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm : curveCovarianceMatrix μ c j i = curveCovarianceMatrix μ c i j :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hsymm]

section LpOperator

variable {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]

/-- The $i$-th centered coordinate function $\mathcal{T}[\boldsymbol{c}]_i$ in `Lp ℝ 2 μ`. -/
def cloCoordLp {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) (i : Fin d) :
    Lp ℝ 2 μ :=
  (memLp_coord_of_memLp (memLp_translateCurve μ hc) i).toLp (fun s ↦ translateCurve μ c s i)

theorem coeFn_cloCoordLp {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ)
    (i : Fin d) : (cloCoordLp μ c hc i : I → ℝ) =ᵐ[μ] fun s ↦ translateCurve μ c s i :=
  MemLp.coeFn_toLp _

theorem inner_cloCoordLp_eq_covariance {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d))
    (hc : MemLp c 2 μ) (i j : Fin d) :
    ⟪cloCoordLp μ c hc i, cloCoordLp μ c hc j⟫_ℝ = curveCovarianceMatrix μ c i j := by
  rw [L2.inner_def, curveCovarianceMatrix_apply]; refine integral_congr_ae ?_
  filter_upwards [coeFn_cloCoordLp μ c hc i, coeFn_cloCoordLp μ c hc j] with u hi hj
  simp [hi, hj, mul_comm]

/-- Canonical bounded linear operator $\mathcal{K}_{\mathcal{T}}[\boldsymbol{c}] :
\mathrm{Lp}\,\mathbb{R}\,2\,\mu \toL[\mathbb{R}] \mathrm{Lp}\,\mathbb{R}\,2\,\mu$. -/
def cloOperatorL2 {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ i : Fin d, (innerSL ℝ (cloCoordLp μ c hc i)).smulRight (cloCoordLp μ c hc i)

theorem cloOperatorL2_def {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) :
    cloOperatorL2 μ c hc =
      ∑ i : Fin d, (innerSL ℝ (cloCoordLp μ c hc i)).smulRight (cloCoordLp μ c hc i) := rfl

@[simp, grind =]
theorem cloOperatorL2_apply {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ)
    (v : Lp ℝ 2 μ) :
    cloOperatorL2 μ c hc v = ∑ i : Fin d, ⟪cloCoordLp μ c hc i, v⟫_ℝ • cloCoordLp μ c hc i := by
  simp [cloOperatorL2_def]

/-- Almost-everywhere agreement of `cloOperatorL2` on `Lp ℝ 2 μ` with `cloIntegralOp`. -/
theorem cloOperatorL2_ae_eq_cloIntegralOp {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d))
    (hc : MemLp c 2 μ) (v : Lp ℝ 2 μ) :
    (cloOperatorL2 μ c hc v : I → ℝ) =ᵐ[μ] cloIntegralOp μ c v := by
  have hint : ∀ i : Fin d, Integrable (fun u ↦ translateCurve μ c u i * v u) μ :=
    fun i ↦ (memLp_coord_of_memLp (memLp_translateCurve μ hc) i).integrable_mul (Lp.memLp v)
  have hinner (i : Fin d) :
      ⟪cloCoordLp μ c hc i, v⟫_ℝ = ∫ u, translateCurve μ c u i * v u ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_cloCoordLp μ c hc i] with u hi; simp [hi, mul_comm]
  have hsum_ae := coeFn_finset_sum_lp (μ := μ) Finset.univ
    (fun i : Fin d ↦ ⟪cloCoordLp μ c hc i, v⟫_ℝ • cloCoordLp μ c hc i)
  have hterm_ae : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ((⟪cloCoordLp μ c hc i, v⟫_ℝ • cloCoordLp μ c hc i : Lp ℝ 2 μ) : I → ℝ) =ᵐ[μ]
        fun s ↦ translateCurve μ c s i * ∫ u, translateCurve μ c u i * v u ∂μ := by
    intro i _
    filter_upwards [Lp.coeFn_smul ⟪cloCoordLp μ c hc i, v⟫_ℝ (cloCoordLp μ c hc i),
      coeFn_cloCoordLp μ c hc i] with s hsmul hi
    dsimp only [Pi.smul_apply, smul_eq_mul] at hsmul; rw [hsmul, hi, hinner i, mul_comm]
  rw [cloOperatorL2_apply]
  filter_upwards [hsum_ae, (Filter.eventually_all_finset Finset.univ).mpr hterm_ae] with s hs ht
  rw [hs, cloIntegralOp_eq_sum μ c v hint s]; exact Finset.sum_congr rfl fun i hi ↦ ht i hi

/-- Adjoint symmetry `(cloOperatorL2 μ c hc)† = cloOperatorL2 μ c hc` on `Lp ℝ 2 μ`. -/
@[simp]
theorem adjoint_cloOperatorL2 {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) :
    ContinuousLinearMap.adjoint (cloOperatorL2 μ c hc) = cloOperatorL2 μ c hc := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, cloOperatorL2_apply, cloOperatorL2_apply,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_right]; simp [real_inner_comm w (cloCoordLp μ c hc i), mul_comm]

/-- Self-adjointness of `cloOperatorL2` in `Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_cloOperatorL2 {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) :
    IsSelfAdjoint (cloOperatorL2 μ c hc) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_cloOperatorL2]

private theorem norm_sq_cloOperatorL2_apply {d : ℕ} (c : I → EuclideanSpace ℝ (Fin d))
    (hc : MemLp c 2 μ) (x : Lp ℝ 2 μ) :
    ‖cloOperatorL2 μ c hc x‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, curveCovarianceMatrix μ c i j *
        (⟪cloCoordLp μ c hc i, x⟫_ℝ * ⟪x, cloCoordLp μ c hc j⟫_ℝ) := by
  rw [← real_inner_self_eq_norm_sq, cloOperatorL2_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_cloCoordLp_eq_covariance]
  simp only [conj_trivial]; rw [real_inner_comm x (cloCoordLp μ c hc j)]; ring

/-- Exact `TauCeti` Hilbert–Schmidt energy of `cloOperatorL2` in any Hilbert basis of `Lp ℝ 2 μ`. -/
theorem hilbertSchmidtEnergy_cloOperatorL2 {ι : Type*} {d : ℕ}
    (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    (cloOperatorL2 μ c hc).hilbertSchmidtEnergy b =
      ENNReal.ofReal (((curveCovarianceMatrix μ c) ^ 2).trace) := by
  have hsum : HasSum (fun a : ι ↦ ‖cloOperatorL2 μ c hc (b a)‖ ^ 2)
      (((curveCovarianceMatrix μ c) ^ 2).trace) := by
    simp_rw [norm_sq_cloOperatorL2_apply μ c hc]; rw [trace_sq_curveCovarianceMatrix_eq_sum]
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    have hparseval := b.hasSum_inner_mul_inner (cloCoordLp μ c hc i) (cloCoordLp μ c hc j)
    rw [inner_cloCoordLp_eq_covariance] at hparseval
    simpa [sq] using hparseval.mul_left (curveCovarianceMatrix μ c i j)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
  exact tsum_congr fun _ ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- Strictly finite `TauCeti` Hilbert–Schmidt energy of `cloOperatorL2` in every Hilbert basis of
`Lp ℝ 2 μ`. -/
theorem hilbertSchmidtEnergy_cloOperatorL2_lt_top {ι : Type*} {d : ℕ}
    (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    (cloOperatorL2 μ c hc).hilbertSchmidtEnergy b < ⊤ := by
  rw [hilbertSchmidtEnergy_cloOperatorL2]; exact ENNReal.ofReal_lt_top

/-- Exact `TauCeti` Hilbert–Schmidt norm-squared trace formula:
$\|\mathcal{K}_{\mathcal{T}}[\boldsymbol{c}]\|_{\mathrm{HS}}^2 =
\mathrm{Tr}(\langle \mathcal{T}[\boldsymbol{c}] \otimes \mathcal{T}[\boldsymbol{c}] \rangle^2)$. -/
theorem sq_hilbertSchmidtNorm_cloOperatorL2 {d : ℕ}
    (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) :
    (ContinuousLinearMap.hilbertSchmidtNorm (cloOperatorL2 μ c hc)) ^ 2 =
      ((curveCovarianceMatrix μ c) ^ 2).trace := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  have hnonneg : 0 ≤ ((curveCovarianceMatrix μ c) ^ 2).trace := by
    rw [trace_sq_curveCovarianceMatrix_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [(cloOperatorL2 μ c hc).sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_cloOperatorL2,
    ENNReal.toReal_ofReal hnonneg]

/-- Compactness of `cloOperatorL2` on `Lp ℝ 2 μ` deduced from finite Hilbert–Schmidt energy. -/
theorem isCompactOperator_cloOperatorL2 {d : ℕ}
    (c : I → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) :
    IsCompactOperator (cloOperatorL2 μ c hc) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (hilbertSchmidtEnergy_cloOperatorL2_lt_top μ c hc b).ne

/-- Unsmuggled global $L^2(\mu)$ Hilbert–Schmidt bound derived directly from `MemLp c 2 μ` and
`MemLp v 2 μ` without intermediate integrability hypotheses. -/
theorem integral_cloIntegralOp_sq_le_of_memLp {d : ℕ}
    {c : I → EuclideanSpace ℝ (Fin d)} {v : I → ℝ} (hc : MemLp c 2 μ) (hv : MemLp v 2 μ) :
    (∫ s, (cloIntegralOp μ c v s) ^ 2 ∂μ) ≤
      (∫ s, (∫ u, (cloKernel μ c s u) ^ 2 ∂μ) ∂μ) * (∫ u, (v u) ^ 2 ∂μ) := by
  have h_op_eq (s : I) : cloIntegralOp μ c (hv.toLp v) s = cloIntegralOp μ c v s := by
    rw [cloIntegralOp_def, cloIntegralOp_def]; refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with u hu; rw [hu]
  have hw_sq : ‖cloOperatorL2 μ c hc (hv.toLp v)‖ ^ 2 = ∫ s, (cloIntegralOp μ c v s) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [cloOperatorL2_ae_eq_cloIntegralOp μ c hc (hv.toLp v)] with s hs
    simp only [RCLike.inner_apply, conj_trivial]; rw [hs, h_op_eq s, sq]
  have hv_sq : ‖hv.toLp v‖ ^ 2 = ∫ u, (v u) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with u hu
    simp only [RCLike.inner_apply, conj_trivial]; rw [hu, sq]
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  have hnorm : ‖cloOperatorL2 μ c hc (hv.toLp v)‖ ≤
      (cloOperatorL2 μ c hc).hilbertSchmidtNorm * ‖hv.toLp v‖ :=
    ((cloOperatorL2 μ c hc).le_opNorm (hv.toLp v)).trans (mul_le_mul_of_nonneg_right
      ((cloOperatorL2 μ c hc).norm_le_hilbertSchmidtNorm b
        (hilbertSchmidtEnergy_cloOperatorL2_lt_top μ c hc b).ne) (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, hw_sq, hv_sq, sq_hilbertSchmidtNorm_cloOperatorL2,
    ← integral_cloKernel_sq_eq_trace_sq μ c (integrable_translateCurve_coord_mul μ hc)] at hsq
  exact hsq

end LpOperator

/-! ### Rigid-Motion and Coordinate-Permutation (PRRTI) Invariance -/

/-- The linear isometry on $\mathbb{R}^d$ induced by an orthogonal matrix $R \in O(d)$. -/
def orthogonalMatrixLinearIsometry {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := (EuclideanSpace.equiv (Fin d) ℝ).symm (R.1 *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [mulVec_add]
  map_smul' r x := by ext i; simp [mulVec_smul]
  norm_map' x := by
    have hRtR : R.1ᵀ * R.1 = 1 := by simpa [star_eq_conjTranspose] using R.2.1
    have hsq : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (R.1 *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change (R.1 *ᵥ x.ofLp) ⬝ᵥ (R.1 *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
      rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hRtR, vecMul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem orthogonalMatrixLinearIsometry_apply {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalMatrixLinearIsometry R x = (EuclideanSpace.equiv (Fin d) ℝ).symm (R.1 *ᵥ x.ofLp) :=
  rfl

/-- Rigid transformation $\boldsymbol{c} \mapsto R\boldsymbol{c} + \boldsymbol{b}$ by $R \in O(d)$
and $\boldsymbol{b} \in \mathbb{R}^d$. -/
def rigidTransformCurve {α : Type*} {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (R.1 *ᵥ (c s).ofLp) + b

theorem rigidTransformCurve_def {α : Type*} {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    rigidTransformCurve R b c s =
      (EuclideanSpace.equiv (Fin d) ℝ).symm (R.1 *ᵥ (c s).ofLp) + b := rfl

theorem rigidTransformCurve_eq_linearIsometry_add {α : Type*} {d : ℕ}
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (c : α → EuclideanSpace ℝ (Fin d)) (s : α) :
    rigidTransformCurve R b c s = orthogonalMatrixLinearIsometry R (c s) + b := rfl

/-- Rigid transformations preserve `MemLp c 2 μ` on any finite measure space. -/
theorem memLp_rigidTransformCurve {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) {c : α → EuclideanSpace ℝ (Fin d)} (hc : MemLp c 2 μ) :
    MemLp (rigidTransformCurve R b c) 2 μ :=
  ((orthogonalMatrixLinearIsometry R).toContinuousLinearMap.comp_memLp' hc).add (memLp_const b)

section RigidInvariance

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

/-- Equivariance of $\mathcal{T}$ under rigid transformations. -/
theorem translateCurve_rigidTransformCurve {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : α → EuclideanSpace ℝ (Fin d))
    (hc : Integrable c μ) (s : α) :
    translateCurve μ (rigidTransformCurve R b c) s =
      orthogonalMatrixLinearIsometry R (translateCurve μ c s) := by
  let L := (orthogonalMatrixLinearIsometry R).toContinuousLinearMap
  change translateCurve μ (fun u ↦ L (c u) + b) s = L (translateCurve μ c s)
  rw [translateCurve_add_const μ (fun u ↦ L (c u)) b (L.integrable_comp hc) s,
    translateCurve_continuousLinearMap μ L c hc s]

/-- Rigid-motion (PRRTI) invariance of the CLO kernel under $R \in O(d)$ and translation
$\boldsymbol{b} \in \mathbb{R}^d$. -/
@[simp]
theorem cloKernel_rigidTransformCurve {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : α → EuclideanSpace ℝ (Fin d))
    (hc : Integrable c μ) (s u : α) :
    cloKernel μ (rigidTransformCurve R b c) s u = cloKernel μ c s u := by
  simp only [cloKernel, translateCurve_rigidTransformCurve μ R b c hc,
    LinearIsometry.inner_map_map]

/-- PRRTI invariance of the CLO Fredholm integral operator $\mathcal{K}_{\mathcal{T}}$. -/
theorem cloIntegralOp_rigidTransformCurve {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : α → EuclideanSpace ℝ (Fin d))
    (hc : Integrable c μ) (v : α → ℝ) (s : α) :
    cloIntegralOp μ (rigidTransformCurve R b c) v s = cloIntegralOp μ c v s := by
  simp only [cloIntegralOp_def, cloKernel_rigidTransformCurve μ R b c hc]

/-- PRRTI invariance of `cloOperatorL2` on `Lp ℝ 2 μ`. -/
@[simp]
theorem cloOperatorL2_rigidTransformCurve {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : α → EuclideanSpace ℝ (Fin d)) (hc : MemLp c 2 μ) :
    cloOperatorL2 μ (rigidTransformCurve R b c) (memLp_rigidTransformCurve μ R b hc) =
      cloOperatorL2 μ c hc := by
  refine ContinuousLinearMap.ext fun v ↦ Lp.ext ?_
  have h1 := cloOperatorL2_ae_eq_cloIntegralOp μ (rigidTransformCurve R b c)
    (memLp_rigidTransformCurve μ R b hc) v
  have h2 := cloOperatorL2_ae_eq_cloIntegralOp μ c hc v
  have h3 : cloIntegralOp μ (rigidTransformCurve R b c) v = cloIntegralOp μ c v :=
    funext fun s ↦ cloIntegralOp_rigidTransformCurve μ R b c (hc.integrable one_le_two) v s
  exact h1.trans (h3 ▸ h2.symm)

/-- Rigid invariance of angles between centered curve evaluations. -/
@[simp]
theorem angle_translateCurve_rigidTransformCurve {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : α → EuclideanSpace ℝ (Fin d))
    (hc : Integrable c μ) (s u : α) :
    InnerProductGeometry.angle
        (translateCurve μ (rigidTransformCurve R b c) s)
        (translateCurve μ (rigidTransformCurve R b c) u) =
      InnerProductGeometry.angle (translateCurve μ c s) (translateCurve μ c u) := by
  rw [translateCurve_rigidTransformCurve μ R b c hc s,
    translateCurve_rigidTransformCurve μ R b c hc u, LinearIsometry.angle_map]

end RigidInvariance

/-- Explicit $d \times d$ coordinate permutation matrix associated with $\pi \in S_d$. -/
def coordPermMatrix {d : ℕ} (π : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if j = π i then 1 else 0

theorem coordPermMatrix_def {d : ℕ} (π : Equiv.Perm (Fin d)) :
    coordPermMatrix π = Matrix.of fun i j ↦ if j = π i then 1 else 0 := rfl

@[simp, grind =]
theorem coordPermMatrix_apply {d : ℕ} (π : Equiv.Perm (Fin d)) (i j : Fin d) :
    coordPermMatrix π i j = if j = π i then 1 else 0 := rfl

@[simp]
theorem coordPermMatrix_mulVec {d : ℕ} (π : Equiv.Perm (Fin d)) (x : Fin d → ℝ) (i : Fin d) :
    (coordPermMatrix π *ᵥ x) i = x (π i) := by simp [mulVec, dotProduct]

/-- Every coordinate permutation matrix belongs to $O(d)$. -/
theorem coordPermMatrix_mem_orthogonalGroup {d : ℕ} (π : Equiv.Perm (Fin d)) :
    coordPermMatrix π ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff]; ext i l
  simp only [Matrix.mul_apply, transpose_apply, coordPermMatrix_apply, Matrix.one_apply]
  by_cases hil : i = l
  · subst hil; simp
  · have hπ : π i ≠ π l := π.injective.ne hil
    have h0 : ∀ j : Fin d,
        ((if j = π i then (1 : ℝ) else 0) * if j = π l then (1 : ℝ) else 0) = 0 := fun j ↦ by
      by_cases hji : j = π i
      · subst hji; simp [hπ]
      · simp [hji]
    simp [hil, h0]

/-- Explicit coordinate-reordering invariance of the CLO kernel (`sn-article.tex` line 378). -/
theorem cloKernel_coordPerm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {d : ℕ} (π : Equiv.Perm (Fin d))
    (c : α → EuclideanSpace ℝ (Fin d)) (hc : Integrable c μ) (s u : α) :
    cloKernel μ (fun t ↦ WithLp.toLp 2 fun i ↦ c t (π i)) s u = cloKernel μ c s u := by
  let R : Matrix.orthogonalGroup (Fin d) ℝ :=
    ⟨coordPermMatrix π, coordPermMatrix_mem_orthogonalGroup π⟩
  have hcurve : (fun t ↦ WithLp.toLp 2 fun i ↦ c t (π i)) = rigidTransformCurve R 0 c := by
    funext t; ext i; simp [R, rigidTransformCurve_def]
  rw [hcurve, cloKernel_rigidTransformCurve μ R 0 c hc s u]

end Papers.arxiv_2410_12994
