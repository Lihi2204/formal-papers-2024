module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Rădulescu, Alexandra Băicoianu, Adela
   Mihai, "Conformal Transformation of Kernels: A Geometric Perspective on Text Classification",
   arXiv:2406.00499 (v1), https://arxiv.org/abs/2406.00499v1, DOI:
   https://doi.org/10.22190/FUMI250126019R. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2406_00499.MercerKernels
public import Papers.arxiv_2406_00499.MultinomialAndText
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kernel-Induced Riemannian Metrics, Conformal Metric Transformation, and Gaussian Cosine Calculus

This module formalizes in Lean with standard axioms the Riemannian metric induced by a kernel
function, the magnification factor, the conformal transformation formula for the induced metric,
the induced metrics of the Linear and Gaussian kernels, the Diffusion kernel on the probability
simplex and its diagonal $\arccos$ singularity, and the exact coordinate derivatives and induced
Riemannian metric of the Gaussian Cosine (GC) kernel from Sections 2.2, 3.3, and 3.4 of
Rădulescu, Băicoianu, and Mihai, *Conformal Transformation of Kernels: A Geometric Perspective on
Text Classification* (`arXiv:2406.00499v1`).

## Main declarations

* `Papers.arxiv_2406_00499.kernelPartialLeft`, `Papers.arxiv_2406_00499.kernelPartialRight`,
  `Papers.arxiv_2406_00499.kernelDiagPartial`, `Papers.arxiv_2406_00499.kernelMixedPartial`:
  first partial derivatives $\partial_{x_i} k(x, y)$ and $\partial_{y_j} k(x, y)$, diagonal first
  partial derivative $k_i(x, x) = \left.\partial_{x_i} k(x, y)\right|_{y = x}$, and second mixed
  partial derivative $\partial_{x_i}\partial_{y_j} k(x, y)$ of a kernel on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2406_00499.inducedMetricMatrix`, `Papers.arxiv_2406_00499.magnificationFactor`:
  the kernel-induced Riemannian metric matrix
  $g_{ij}(x) = \left.\partial_{x_i}\partial_{y_j} k(x, y)\right|_{y = x}$ and its volume
  magnification factor $\sqrt{|\det G(x)|}$.
* `Papers.arxiv_2406_00499.hasDerivAt_conformalKernel_left`,
  `Papers.arxiv_2406_00499.kernelPartialLeft_conformalKernel`,
  `Papers.arxiv_2406_00499.kernelMixedPartial_conformalKernel`,
  `Papers.arxiv_2406_00499.inducedMetricMatrix_conformalKernel_apply`,
  `Papers.arxiv_2406_00499.inducedMetricMatrix_conformalKernel_of_diag_eq_one_zero`:
  first and second derivatives of $\tilde{k}(x, y) = D(x) D(y) k(x, y)$, the conformal metric
  transformation formula $\tilde{g}_{ij}(x) = D(x)^2 g_{ij}(x) + D_i(x) D_j(x) k(x, x) +
  D(x)(D_i(x) k_j(x, x) + D_j(x) k_i(x, x))$, and its specialization
  $\tilde{g}_{ij}(x) = D(x)^2 g_{ij}(x) + D_i(x) D_j(x)$ when $k(x, x) = 1$ and
  $k_i(x, x) = k_j(x, x) = 0$.
* `Papers.arxiv_2406_00499.inducedMetricMatrix_linearKernel`,
  `Papers.arxiv_2406_00499.inducedMetricMatrix_gaussianKernel`:
  induced Riemannian metric matrices of the Linear kernel ($g_{ij}(x) = \delta_{ij}$) and
  `RadialBasis.gaussianKernel` ($g_{ij}(x) = 2\gamma \delta_{ij}$).
* `Papers.arxiv_2406_00499.diffusionKernel`,
  `Papers.arxiv_2406_00499.diffusionKernel_self_of_mem_probSimplex`,
  `Papers.arxiv_2406_00499.arccos_deriv_denom_eq_zero_of_mem_probSimplex`,
  `Papers.arxiv_2406_00499.one_lt_sqrtInner_coord_add_of_mem_probSimplex`:
  the multinomial Diffusion kernel
  $K_t(x, y) = (4\pi t)^{-n/2} \exp(-(1/t) \arccos^2(\sum_i \sqrt{x_i y_i}))$ and its diagonal
  $\arccos$ singularity on the open probability simplex $\mathcal{P}_{d-1}$.
* `Papers.arxiv_2406_00499.hasDerivAt_inner_coord_line_left`,
  `Papers.arxiv_2406_00499.hasDerivAt_norm_sq_coord_line`,
  `Papers.arxiv_2406_00499.hasDerivAt_norm_coord_line`,
  `Papers.arxiv_2406_00499.hasDerivAt_cosineSimilarity_coord_line_left`,
  `Papers.arxiv_2406_00499.kernelPartialLeft_cosineSimilarity`,
  `Papers.arxiv_2406_00499.hasDerivAt_gaussianCosineKernel_coord_line_left`,
  `Papers.arxiv_2406_00499.kernelPartialLeft_gaussianCosineKernel`,
  `Papers.arxiv_2406_00499.kernelDiagPartial_gaussianCosineKernel`:
  coordinate derivatives of the inner product, squared norm, Euclidean norm, cosine similarity, and
  Gaussian Cosine kernel, and vanishing of the diagonal first derivative $k_i(x, x) = 0$.
* `Papers.arxiv_2406_00499.coordPartial_coord_div_norm_mul_norm`,
  `Papers.arxiv_2406_00499.coordPartial_mul_inner_div_norm_cube_mul_norm`,
  `Papers.arxiv_2406_00499.coordPartial_gcFirstDerivFactor`,
  `Papers.arxiv_2406_00499.kernelMixedPartial_gaussianCosineKernel`,
  `Papers.arxiv_2406_00499.inducedMetricMatrix_gaussianCosineKernel_apply`:
  preliminary $y_j$-derivatives, second mixed partial derivative, and induced Riemannian metric
  $g_{ij}(x) = \frac{\gamma}{\|x\|^2}(\delta_{ij} - \frac{x_i x_j}{\|x\|^2})$ of the Gaussian
  Cosine kernel, with symmetry, quadratic form, positive semidefiniteness, and strict positivity on
  sphere tangent vectors.
* `Papers.arxiv_2406_00499.paperPrintedGCMetric`,
  `inducedMetricMatrix_gaussianCosineKernel_eq_paperPrintedGCMetric_of_norm_eq_one`,
  `inducedMetricMatrix_gaussianCosineKernel_eq_inv_norm_smul_paperPrintedGCMetric`,
  `Papers.arxiv_2406_00499.simplex_counterexample_paperPrintedGCMetric`:
  comparison with the printed formula having prefactor $\gamma / \|x\|$, agreement on $\|x\| = 1$,
  and an explicit counterexample on $\mathcal{P}_1 \subset \mathbb{R}^2$.

## Source correspondence

* Section 2.2 (`\label{eq:RiemMetricInducedByK}`, Eqs. (8)–(9), (11)–(12),
  lines 173–204):
  - Eq. (8) ↔ `kernelPartialLeft`, `kernelPartialRight`,
    `kernelMixedPartial`, `inducedMetricMatrix`
  - Eq. (9) ↔ `magnificationFactor`, `magnificationFactor_nonneg`
  - Eq. (11) ↔ `hasDerivAt_conformalKernel_left`,
    `kernelPartialLeft_conformalKernel`, `kernelMixedPartial_conformalKernel`,
    `inducedMetricMatrix_conformalKernel_apply`
  - Eq. (12) ↔ `kernelDiagPartial`,
    `kernelPartialRight_self_eq_kernelDiagPartial`
  - Induced metrics of Eqs. (13)–(14) ↔
    `inducedMetricMatrix_linearKernel`, `inducedMetricMatrix_gaussianKernel`
* Section 3.3 (`\label{DiffusionKernel}`, Eqs. (36)–(39), lines 435–481):
  - Eq. (36) and lines 444–445 ↔ `diffusionKernel`,
    `diffusionKernel_self_of_mem_probSimplex`, `arccos_deriv_denom_eq_zero_of_mem_probSimplex`,
    `one_lt_sqrtInner_coord_add_of_mem_probSimplex`
  - Eq. (37) and lines 456–471 ↔
    `hasDerivAt_gaussianCosineKernel_coord_line_left`, `kernelPartialLeft_gaussianCosineKernel`,
    `coordPartial_coord_div_norm_mul_norm`, `coordPartial_mul_inner_div_norm_cube_mul_norm`,
    `coordPartial_gcFirstDerivFactor`, `kernelMixedPartial_gaussianCosineKernel`
  - Eq. (39) ↔ `inducedMetricMatrix_gaussianCosineKernel_apply`,
    `isSymm_inducedMetricMatrix_gaussianCosineKernel`,
    `dotProduct_mulVec_inducedMetricMatrix_gaussianCosineKernel`,
    `posSemidef_inducedMetricMatrix_gaussianCosineKernel`,
    `dotProduct_mulVec_inducedMetricMatrix_gaussianCosineKernel_pos_of_inner_eq_zero`
* Section 3.4 (`\label{first_der_k_0}`, Eqs. (40)–(41), lines 482–490):
  - Eqs. (40)–(41) (`\label{first_der_k_0}`, line 489) ↔ `kernelDiagPartial_gaussianCosineKernel`,
    `inducedMetricMatrix_conformalKernel_of_diag_eq_one_zero`

## Formalization Notes

* In Section 3.3, Eq. (37) (`\label{First_der_GaussCosKernel}`, line 451), the intermediate display
  line contains a typographical numerator $x_i \|x\|^2 \|y\| - x_i \|y\| \langle x, y \rangle$
  (writing $x_i$ instead of $y_i$ in the first term); the final expression on line 452 correctly
  restores $y_i \|x\|^2 - x_i \langle x, y \rangle$, which is proved in
  `kernelPartialLeft_gaussianCosineKernel`.
* In Section 3.3 (lines 460–461, 471, and Eq. (39) `\label{InducedRiemMetric}` on line 480, as well
  as the macro `\metric` on line 38 used in Section 3.4), a factor of $\|y\|$ in the denominator is
  dropped when passing from line 460 ($\ldots / \sum_i y_i^2 = \ldots / \|y\|^2$) to line 461
  ($\ldots / \|y\|$). Consequently, the partial derivative $\partial_{y_j}(y_i / (\|x\| \|y\|))$ has
  prefactor $1 / (\|x\| \|y\|)$ rather than $1 / \|x\|$, and evaluating at $y = x \ne 0$ gives the
  induced Riemannian metric
  $g_{ij}(x) = \frac{\gamma}{\|x\|^2}(\delta_{ij} - \frac{x_i x_j}{\|x\|^2})$
  (`inducedMetricMatrix_gaussianCosineKernel_apply`) rather than the printed
  $\frac{\gamma}{\|x\|}(\delta_{ij} - \frac{x_i x_j}{\|x\|^2})$ (`paperPrintedGCMetric`). The two
  expressions coincide when $\|x\| = 1$
  (`inducedMetricMatrix_gaussianCosineKernel_eq_paperPrintedGCMetric_of_norm_eq_one`), but differ
  whenever $\|x\| \ne 1$, in particular on the open probability simplex $\mathcal{P}_1$ used for
  $L^1$-normalized text embeddings (`simplex_counterexample_paperPrintedGCMetric`).
-/

@[expose] public section

namespace Papers.arxiv_2406_00499

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

/-! ### Section 2.2: Kernel Partial Derivatives, Induced Riemannian Metric, and Conformal Metric -/

section KernelInducedMetric

/-- First coordinate partial derivative of a kernel $k$ with respect to its first argument $x_i$. -/
noncomputable def kernelPartialLeft {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := coordPartial (fun x' ↦ k x' y) i x
theorem kernelPartialLeft_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kernelPartialLeft k i x y = coordPartial (fun x' ↦ k x' y) i x := rfl

/-- First coordinate partial derivative of a kernel $k$ with respect to its second argument $y_j$.
-/
noncomputable def kernelPartialRight {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := coordPartial (fun y' ↦ k x y') j y
theorem kernelPartialRight_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kernelPartialRight k j x y = coordPartial (fun y' ↦ k x y') j y := rfl

/-- Diagonal first partial derivative of a kernel $k$:
$k_i(x, x) = \left.\frac{\partial k(x, y)}{\partial x_i}\right|_{y = x}$. -/
noncomputable def kernelDiagPartial {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := kernelPartialLeft k i x x
theorem kernelDiagPartial_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelDiagPartial k i x = kernelPartialLeft k i x x := rfl

/-- For a symmetric kernel $k(u, v) = k(v, u)$, the partial derivative with respect to the second
argument at $(x, y)$ equals the partial derivative with respect to the first argument at $(y, x)$.
-/
theorem kernelPartialRight_eq_kernelPartialLeft_of_symm {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsymm : ∀ u v, k u v = k v u) (j : Fin d) (x y : EuclideanSpace ℝ (Fin d)) :
    kernelPartialRight k j x y = kernelPartialLeft k j y x := by
  simp only [kernelPartialRight, kernelPartialLeft]
  have hfun : (fun y' ↦ k x y') = fun y' ↦ k y' x := funext fun y' ↦ hsymm x y'
  rw [hfun]

/-- For a symmetric kernel $k(u, v) = k(v, u)$, evaluating $\frac{\partial k(x, y)}{\partial y_j}$
on the diagonal $y = x$ yields $k_j(x, x) = \mathrm{kernelDiagPartial}\ k\ j\ x$. -/
theorem kernelPartialRight_self_eq_kernelDiagPartial {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsymm : ∀ u v, k u v = k v u) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    kernelPartialRight k j x x = kernelDiagPartial k j x := by
  rw [kernelPartialRight_eq_kernelPartialLeft_of_symm hsymm, kernelDiagPartial]

/-- Second mixed coordinate partial derivative $\frac{\partial^2 k(x, y)}{\partial x_i \partial
y_j}$ of a kernel $k$. -/
noncomputable def kernelMixedPartial {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := coordPartial (fun y' ↦ kernelPartialLeft k i x y') j y
theorem kernelMixedPartial_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kernelMixedPartial k i j x y = coordPartial (fun y' ↦ kernelPartialLeft k i x y') j y := rfl

/-- The Riemannian metric matrix $G(x) = (g_{ij}(x))$ induced by a kernel $k$ on
`EuclideanSpace ℝ (Fin d)`, defined by
$g_{ij}(x) = \left.\frac{\partial^2 k(x, y)}{\partial x_i \partial y_j}\right|_{y = x}$. -/
noncomputable def inducedMetricMatrix {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ kernelMixedPartial k i j x x
theorem inducedMetricMatrix_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inducedMetricMatrix k x = Matrix.of fun i j ↦ kernelMixedPartial k i j x x := rfl
@[simp, grind =] theorem inducedMetricMatrix_apply {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    inducedMetricMatrix k x i j = kernelMixedPartial k i j x x := rfl

/-- The volume magnification factor $\sqrt{|\det(g_{ij}(x))|}$ of the Riemannian metric induced by a
kernel $k$ at a point $x$. -/
noncomputable def magnificationFactor {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sqrt |(inducedMetricMatrix k x).det|
theorem magnificationFactor_def {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    magnificationFactor k x = Real.sqrt |(inducedMetricMatrix k x).det| := rfl
/-- The magnification factor $\sqrt{|\det(g_{ij}(x))|}$ is always nonnegative. -/
theorem magnificationFactor_nonneg {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ magnificationFactor k x := Real.sqrt_nonneg _

/-- Derivative of a conformally transformed kernel $\tilde{k}(x, y) = D(x) D(y) k(x, y)$ along the
$i$-th coordinate line in its first argument at $s = 0$. -/
theorem hasDerivAt_conformalKernel_left {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (x y : EuclideanSpace ℝ (Fin d)) {d_i k_i : ℝ}
    (hD : HasDerivAt (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) d_i 0)
    (hk : HasDerivAt (fun s : ℝ ↦ k (x + s • EuclideanSpace.single i 1) y) k_i 0) :
    HasDerivAt (fun s : ℝ ↦ conformalKernel D k (x + s • EuclideanSpace.single i 1) y)
      ((d_i * k x y + D x * k_i) * D y) 0 := by
  have hfun : (fun s : ℝ ↦ conformalKernel D k (x + s • EuclideanSpace.single i 1) y) =
      fun s : ℝ ↦ (D (x + s • EuclideanSpace.single i 1) *
        k (x + s • EuclideanSpace.single i 1) y) * D y := by
    ext s; simp [conformalKernel, mul_right_comm]
  rw [hfun]; simpa using (hD.mul hk).mul_const (D y)

/-- First partial derivative of a conformally transformed kernel
$\tilde{k}(x, y) = D(x) D(y) k(x, y)$ with respect to $x_i$. -/
theorem kernelPartialLeft_conformalKernel {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (x y : EuclideanSpace ℝ (Fin d))
    (hD : DifferentiableAt ℝ (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) 0)
    (hk : DifferentiableAt ℝ (fun s : ℝ ↦ k (x + s • EuclideanSpace.single i 1) y) 0) :
    kernelPartialLeft (conformalKernel D k) i x y =
      (coordPartial D i x * k x y + D x * kernelPartialLeft k i x y) * D y :=
  HasDerivAt.coordPartial_eq
    (hasDerivAt_conformalKernel_left D k i x y hD.hasDerivAt hk.hasDerivAt)

/-- Second mixed partial derivative $\frac{\partial^2 \tilde{k}(x, y)}{\partial x_i \partial y_j}$
of a conformally transformed kernel $\tilde{k}(x, y) = D(x) D(y) k(x, y)$. -/
theorem kernelMixedPartial_conformalKernel {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) (x y : EuclideanSpace ℝ (Fin d))
    (hDi : DifferentiableAt ℝ (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) 0)
    (hDj : DifferentiableAt ℝ (fun t : ℝ ↦ D (y + t • EuclideanSpace.single j 1)) 0)
    (hki : ∀ t : ℝ, DifferentiableAt ℝ
      (fun s : ℝ ↦ k (x + s • EuclideanSpace.single i 1) (y + t • EuclideanSpace.single j 1)) 0)
    (hkj : DifferentiableAt ℝ (fun t : ℝ ↦ k x (y + t • EuclideanSpace.single j 1)) 0)
    (hkij : DifferentiableAt ℝ
      (fun t : ℝ ↦ kernelPartialLeft k i x (y + t • EuclideanSpace.single j 1)) 0) :
    kernelMixedPartial (conformalKernel D k) i j x y =
      (coordPartial D i x * kernelPartialRight k j x y +
        D x * kernelMixedPartial k i j x y) * D y +
      (coordPartial D i x * k x y + D x * kernelPartialLeft k i x y) * coordPartial D j y := by
  have hline : (fun t : ℝ ↦ kernelPartialLeft (conformalKernel D k) i x
        (y + t • EuclideanSpace.single j 1)) =
      fun t : ℝ ↦ (coordPartial D i x * k x (y + t • EuclideanSpace.single j 1) +
        D x * kernelPartialLeft k i x (y + t • EuclideanSpace.single j 1)) *
        D (y + t • EuclideanSpace.single j 1) :=
    funext fun t ↦ kernelPartialLeft_conformalKernel D k i x
      (y + t • EuclideanSpace.single j 1) hDi (hki t)
  have hDj' : HasDerivAt (fun t : ℝ ↦ D (y + t • EuclideanSpace.single j 1))
      (coordPartial D j y) 0 := hDj.hasDerivAt
  have hkj' : HasDerivAt (fun t : ℝ ↦ k x (y + t • EuclideanSpace.single j 1))
      (kernelPartialRight k j x y) 0 := hkj.hasDerivAt
  have hkij' : HasDerivAt
      (fun t : ℝ ↦ kernelPartialLeft k i x (y + t • EuclideanSpace.single j 1))
      (kernelMixedPartial k i j x y) 0 := hkij.hasDerivAt
  have hsum : HasDerivAt
      (fun t : ℝ ↦ coordPartial D i x * k x (y + t • EuclideanSpace.single j 1) +
        D x * kernelPartialLeft k i x (y + t • EuclideanSpace.single j 1))
      (coordPartial D i x * kernelPartialRight k j x y +
        D x * kernelMixedPartial k i j x y) 0 :=
    (hkj'.const_mul (coordPartial D i x)).add (hkij'.const_mul (D x))
  have hprod : HasDerivAt
      (fun t : ℝ ↦ (coordPartial D i x * k x (y + t • EuclideanSpace.single j 1) +
        D x * kernelPartialLeft k i x (y + t • EuclideanSpace.single j 1)) *
        D (y + t • EuclideanSpace.single j 1))
      ((coordPartial D i x * kernelPartialRight k j x y +
        D x * kernelMixedPartial k i j x y) * D (y + (0 : ℝ) • EuclideanSpace.single j 1) +
        (coordPartial D i x * k x (y + (0 : ℝ) • EuclideanSpace.single j 1) +
          D x * kernelPartialLeft k i x (y + (0 : ℝ) • EuclideanSpace.single j 1)) *
          coordPartial D j y) 0 := hsum.mul hDj'
  simp only [zero_smul, add_zero] at hprod
  rw [← hline] at hprod; exact HasDerivAt.coordPartial_eq hprod

/-- Conformal transformation formula for the kernel-induced Riemannian metric: for a symmetric
kernel $k$ and conformal factor $D$,
$\tilde{g}_{ij}(x) = D(x)^2 g_{ij}(x) + D_i(x) D_j(x) k(x, x) +
D(x)\left(D_i(x) k_j(x, x) + D_j(x) k_i(x, x)\right)$. -/
theorem inducedMetricMatrix_conformalKernel_apply {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (hsymm : ∀ u v, k u v = k v u)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (hDi : DifferentiableAt ℝ (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) 0)
    (hDj : DifferentiableAt ℝ (fun t : ℝ ↦ D (x + t • EuclideanSpace.single j 1)) 0)
    (hki : ∀ t : ℝ, DifferentiableAt ℝ
      (fun s : ℝ ↦ k (x + s • EuclideanSpace.single i 1) (x + t • EuclideanSpace.single j 1)) 0)
    (hkj : DifferentiableAt ℝ (fun t : ℝ ↦ k x (x + t • EuclideanSpace.single j 1)) 0)
    (hkij : DifferentiableAt ℝ
      (fun t : ℝ ↦ kernelPartialLeft k i x (x + t • EuclideanSpace.single j 1)) 0) :
    inducedMetricMatrix (conformalKernel D k) x i j =
      D x ^ 2 * inducedMetricMatrix k x i j + coordPartial D i x * coordPartial D j x * k x x +
        D x * (coordPartial D i x * kernelDiagPartial k j x +
          coordPartial D j x * kernelDiagPartial k i x) := by
  rw [inducedMetricMatrix_apply,
    kernelMixedPartial_conformalKernel D k i j x x hDi hDj hki hkj hkij,
    kernelPartialRight_self_eq_kernelDiagPartial hsymm j x,
    ← kernelDiagPartial_def k i x, ← inducedMetricMatrix_apply k x i j]; ring

/-- Simplified conformal metric transformation formula when the base kernel satisfies the diagonal
normalizations $k(x, x) = 1$ and $k_i(x, x) = k_j(x, x) = 0$:
$\tilde{g}_{ij}(x) = D(x)^2 g_{ij}(x) + D_i(x) D_j(x)$. -/
theorem inducedMetricMatrix_conformalKernel_of_diag_eq_one_zero {d : ℕ}
    (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (hsymm : ∀ u v, k u v = k v u)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (hDi : DifferentiableAt ℝ (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) 0)
    (hDj : DifferentiableAt ℝ (fun t : ℝ ↦ D (x + t • EuclideanSpace.single j 1)) 0)
    (hki : ∀ t : ℝ, DifferentiableAt ℝ
      (fun s : ℝ ↦ k (x + s • EuclideanSpace.single i 1) (x + t • EuclideanSpace.single j 1)) 0)
    (hkj : DifferentiableAt ℝ (fun t : ℝ ↦ k x (x + t • EuclideanSpace.single j 1)) 0)
    (hkij : DifferentiableAt ℝ
      (fun t : ℝ ↦ kernelPartialLeft k i x (x + t • EuclideanSpace.single j 1)) 0)
    (hk_self : k x x = 1) (hki0 : kernelDiagPartial k i x = 0)
    (hkj0 : kernelDiagPartial k j x = 0) :
    inducedMetricMatrix (conformalKernel D k) x i j =
      D x ^ 2 * inducedMetricMatrix k x i j + coordPartial D i x * coordPartial D j x := by
  rw [inducedMetricMatrix_conformalKernel_apply D k hsymm i j x hDi hDj hki hkj hkij,
    hk_self, hki0, hkj0]; ring

end KernelInducedMetric

/-! ### Coordinate Calculus on Euclidean Space and Induced Metrics of Linear and Gaussian Kernels -/

section EuclideanCoordCalculus

private theorem inner_single_left {d : ℕ} (i : Fin d) (a : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single i a, y⟫_ℝ = a * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single, mul_comm]
  · intro k _ hki; simp [EuclideanSpace.single, hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem inner_single_right {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (a : ℝ) :
    ⟪x, EuclideanSpace.single i a⟫_ℝ = a * x i := by rw [real_inner_comm, inner_single_left]

private theorem norm_single_one_sq {d : ℕ} (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_single_left]; simp [EuclideanSpace.single]

/-- Derivative of the inner product $\langle x + s e_i, y \rangle$ along the $i$-th coordinate line
in the first argument. -/
theorem hasDerivAt_inner_coord_line_left {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪x + s • EuclideanSpace.single i (1 : ℝ), y⟫_ℝ) (y i) t := by
  have hfun : (fun s : ℝ ↦ ⟪x + s • EuclideanSpace.single i (1 : ℝ), y⟫_ℝ) =
      fun s : ℝ ↦ ⟪x, y⟫_ℝ + s * y i := by
    ext s; rw [inner_add_left, real_inner_smul_left, inner_single_left, one_mul]
  rw [hfun]; simpa using ((hasDerivAt_id t).mul_const (y i)).const_add ⟪x, y⟫_ℝ

/-- Derivative of the inner product $\langle x, y + s e_i \rangle$ along the $i$-th coordinate line
in the second argument. -/
theorem hasDerivAt_inner_coord_line_right {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪x, y + s • EuclideanSpace.single i (1 : ℝ)⟫_ℝ) (x i) t := by
  have hfun : (fun s : ℝ ↦ ⟪x, y + s • EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
      fun s : ℝ ↦ ⟪y + s • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ :=
    funext fun s ↦ real_inner_comm _ _
  rw [hfun]; exact hasDerivAt_inner_coord_line_left y x i t

/-- Coordinate partial derivative of $x' \mapsto \langle x', y \rangle$ with respect to $x_i$. -/
@[simp] theorem coordPartial_inner_left {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun x' : EuclideanSpace ℝ (Fin d) ↦ ⟪x', y⟫_ℝ) i x = y i :=
  HasDerivAt.coordPartial_eq (hasDerivAt_inner_coord_line_left x y i 0)

/-- Coordinate partial derivative of $y' \mapsto \langle x, y' \rangle$ with respect to $y_i$. -/
@[simp] theorem coordPartial_inner_right {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y' : EuclideanSpace ℝ (Fin d) ↦ ⟪x, y'⟫_ℝ) i y = x i :=
  HasDerivAt.coordPartial_eq (hasDerivAt_inner_coord_line_right x y i 0)

/-- Derivative of the squared Euclidean norm $\|x + s e_i\|^2$ at $s = 0$ is $2 x_i$. -/
theorem hasDerivAt_norm_sq_coord_line {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ ‖x + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) (2 * x i) 0 := by
  have hfun : (fun s : ℝ ↦ ‖x + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) =
      fun s : ℝ ↦ ‖x‖ ^ 2 + s * (2 * x i) + s ^ 2 := by
    ext s
    rw [norm_add_sq_real, real_inner_smul_right, inner_single_right, one_mul,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_single_one_sq, mul_one]; ring
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + s * (2 * x i)) (2 * x i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * x i)).const_add (‖x‖ ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have h3 : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + s * (2 * x i) + s ^ 2) (2 * x i + 0) 0 :=
    h1.add h2
  simpa only [add_zero] using h3

/-- Coordinate partial derivative of the squared Euclidean norm $x' \mapsto \|x'\|^2$. -/
@[simp] theorem coordPartial_norm_sq {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun x' : EuclideanSpace ℝ (Fin d) ↦ ‖x'‖ ^ 2) i x = 2 * x i :=
  HasDerivAt.coordPartial_eq (hasDerivAt_norm_sq_coord_line x i)

/-- Derivative of the Euclidean norm $\|x + s e_i\|$ at $s = 0$ is $x_i / \|x\|$ for $x \ne 0$. -/
theorem hasDerivAt_norm_coord_line {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ ‖x + s • EuclideanSpace.single i (1 : ℝ)‖) (x i / ‖x‖) 0 := by
  have hfun : (fun s : ℝ ↦ ‖x + s • EuclideanSpace.single i (1 : ℝ)‖) =
      fun s : ℝ ↦ Real.sqrt (‖x + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) := by
    ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hfun]
  have hne : ‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsqrt := (hasDerivAt_norm_sq_coord_line x i).sqrt hne
  have hval : (2 * x i) / (2 * Real.sqrt (‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2)) =
      x i / ‖x‖ := by
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg x)]
    rw [mul_div_mul_left (x i) ‖x‖ two_ne_zero]
  rwa [hval] at hsqrt

/-- Coordinate partial derivative of the Euclidean norm $x' \mapsto \|x'\|$ at $x \ne 0$. -/
theorem coordPartial_norm {d : ℕ} (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    coordPartial (fun x' : EuclideanSpace ℝ (Fin d) ↦ ‖x'‖) i x = x i / ‖x‖ :=
  HasDerivAt.coordPartial_eq (hasDerivAt_norm_coord_line hx i)

/-- First partial derivative of the Linear kernel $k_L(x, y) = \langle x, y \rangle$ with respect to
$x_i$ is $y_i$. -/
@[simp] theorem kernelPartialLeft_linearKernel {d : ℕ} (i : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kernelPartialLeft linearKernel i x y = y i := coordPartial_inner_left y i x

/-- Second mixed partial derivative of the Linear kernel $k_L(x, y) = \langle x, y \rangle$ is the
Kronecker delta $\delta_{ij}$. -/
@[simp] theorem kernelMixedPartial_linearKernel {d : ℕ} (i j : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kernelMixedPartial linearKernel i j x y = if i = j then 1 else 0 := by
  simp [kernelMixedPartial, kernelPartialLeft_linearKernel, coordPartial_coord]

/-- The Riemannian metric matrix induced by the Linear kernel $k_L(x, y) = \langle x, y \rangle$ is
the identity matrix $g_{ij}(x) = \delta_{ij}$. -/
theorem inducedMetricMatrix_linearKernel {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    inducedMetricMatrix linearKernel x = 1 := by ext i j; simp [Matrix.one_apply]

/-- Derivative of the Gaussian kernel $k_G(x, y) = \exp(-\gamma \|x - y\|^2)$ along the $i$-th
coordinate line in its first argument at $s = 0$. -/
theorem hasDerivAt_gaussianKernel_coord_line_left {d : ℕ} (γ : ℝ) (i : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s : ℝ ↦ RadialBasis.gaussianKernel γ (x + s • EuclideanSpace.single i (1 : ℝ)) y)
      (-2 * γ * (x i - y i) * RadialBasis.gaussianKernel γ x y) 0 := by
  have hshift : (fun s : ℝ ↦ ‖(x + s • EuclideanSpace.single i (1 : ℝ)) - y‖ ^ 2) =
      fun s : ℝ ↦ ‖(x - y) + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 := by
    ext s; rw [sub_add_eq_add_sub]
  have hnorm : HasDerivAt (fun s : ℝ ↦ ‖(x + s • EuclideanSpace.single i (1 : ℝ)) - y‖ ^ 2)
      (2 * (x i - y i)) 0 := by
    rw [hshift]; simpa using hasDerivAt_norm_sq_coord_line (x - y) i
  have hexp : HasDerivAt
      (fun s : ℝ ↦ RadialBasis.gaussianKernel γ (x + s • EuclideanSpace.single i (1 : ℝ)) y)
      (Real.exp (-γ * ‖(x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) - y‖ ^ 2) *
        (-γ * (2 * (x i - y i)))) 0 := (hnorm.const_mul (-γ)).exp
  have hrew : Real.exp (-γ * ‖(x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) - y‖ ^ 2) *
      (-γ * (2 * (x i - y i))) =
      -2 * γ * (x i - y i) * RadialBasis.gaussianKernel γ x y := by
    simp only [zero_smul, add_zero, RadialBasis.gaussianKernel_def]; ring
  rwa [hrew] at hexp

/-- First partial derivative of the Gaussian kernel $k_G(x, y) = \exp(-\gamma \|x - y\|^2)$ with
respect to $x_i$. -/
theorem kernelPartialLeft_gaussianKernel {d : ℕ} (γ : ℝ) (i : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kernelPartialLeft (RadialBasis.gaussianKernel γ) i x y =
      -2 * γ * (x i - y i) * RadialBasis.gaussianKernel γ x y :=
  HasDerivAt.coordPartial_eq (hasDerivAt_gaussianKernel_coord_line_left γ i x y)

/-- The diagonal first partial derivative of the Gaussian kernel vanishes everywhere. -/
@[simp] theorem kernelDiagPartial_gaussianKernel {d : ℕ} (γ : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelDiagPartial (RadialBasis.gaussianKernel γ) i x = 0 := by
  simp [kernelDiagPartial, kernelPartialLeft_gaussianKernel]

/-- Second mixed partial derivative of the Gaussian kernel
$k_G(x, y) = \exp(-\gamma \|x - y\|^2)$. -/
theorem kernelMixedPartial_gaussianKernel {d : ℕ} (γ : ℝ) (i j : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    kernelMixedPartial (RadialBasis.gaussianKernel γ) i j x y =
      (2 * γ * (if i = j then 1 else 0) - 4 * γ ^ 2 * (x i - y i) * (x j - y j)) *
        RadialBasis.gaussianKernel γ x y := by
  have hfun : (fun y' : EuclideanSpace ℝ (Fin d) ↦
        kernelPartialLeft (RadialBasis.gaussianKernel γ) i x y') =
      fun y' ↦ (-2 * γ * (x i - y' i)) * RadialBasis.gaussianKernel γ y' x := by
    ext y'; rw [kernelPartialLeft_gaussianKernel, RadialBasis.gaussianKernel_symm γ x y']
  have hlin : HasDerivAt
      (fun t : ℝ ↦ -2 * γ * (x i - (y + t • EuclideanSpace.single j (1 : ℝ)) i))
      (2 * γ * (if i = j then 1 else 0)) 0 := by
    have hcoord := ((hasDerivAt_coord_line y j i 0).const_sub (x i)).const_mul (-2 * γ)
    have hval : -2 * γ * -(if i = j then (1 : ℝ) else 0) =
        2 * γ * (if i = j then 1 else 0) := by ring
    rwa [hval] at hcoord
  have hgauss := hasDerivAt_gaussianKernel_coord_line_left γ j y x
  rw [kernelMixedPartial_def, hfun,
    coordPartial_mul hlin.differentiableAt hgauss.differentiableAt,
    HasDerivAt.coordPartial_eq hlin, HasDerivAt.coordPartial_eq hgauss,
    RadialBasis.gaussianKernel_symm γ y x]
  ring

/-- The Riemannian metric matrix induced by the Gaussian kernel
$k_G(x, y) = \exp(-\gamma \|x - y\|^2)$ is $g_{ij}(x) = 2\gamma \delta_{ij}$. -/
theorem inducedMetricMatrix_gaussianKernel {d : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inducedMetricMatrix (RadialBasis.gaussianKernel γ) x =
      (2 * γ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j; simp [kernelMixedPartial_gaussianKernel, Matrix.one_apply]

end EuclideanCoordCalculus

/-! ### Section 3.3: Multinomial Diffusion Kernel and Diagonal Arccos Singularity -/

section DiffusionKernel

/-- The multinomial Diffusion kernel
$K_t(x, y) = (4 \pi t)^{-n/2} \exp\left(-\frac{1}{t}
\arccos^2\left(\sum_{i=1}^d \sqrt{x_i y_i}\right)\right)$. -/
noncomputable def diffusionKernel {d : ℕ} (n : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
    Real.exp (-(1 / t) * (Real.arccos (sqrtInner x y)) ^ 2)
theorem diffusionKernel_def {d : ℕ} (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diffusionKernel n t x y = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      Real.exp (-(1 / t) * (Real.arccos (sqrtInner x y)) ^ 2) := rfl
@[simp, grind =]
theorem diffusionKernel_apply {d : ℕ} (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diffusionKernel n t x y = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      Real.exp (-(1 / t) * (Real.arccos (sqrtInner x y)) ^ 2) := rfl

/-- The multinomial Diffusion kernel is symmetric: $K_t(x, y) = K_t(y, x)$. -/
theorem diffusionKernel_symm {d : ℕ} (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diffusionKernel n t x y = diffusionKernel n t y x := by
  simp only [diffusionKernel_apply, sqrtInner_comm x y]

/-- On the diagonal $y = x$ for $x$ in the open probability simplex `Convex.probSimplexInt (Fin d)`,
the Diffusion kernel evaluates to $(4 \pi t)^{-n/2}$. -/
theorem diffusionKernel_self_of_mem_probSimplex {d : ℕ} (n : ℕ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Convex.probSimplexInt (Fin d)) :
    diffusionKernel n t x x = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by
  simp [diffusionKernel_apply, sqrtInner_self_of_mem_probSimplex hx]

/-- On the diagonal $y = x$ for $x \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$, the
denominator $\sqrt{1 - \langle \sqrt{x}, \sqrt{x} \rangle^2}$ of the derivative of $\arccos$
vanishes. -/
theorem arccos_deriv_denom_eq_zero_of_mem_probSimplex {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Convex.probSimplexInt (Fin d)) :
    Real.sqrt (1 - (sqrtInner x x) ^ 2) = 0 := by
  rw [sqrtInner_self_of_mem_probSimplex hx, one_pow, sub_self, Real.sqrt_zero]

/-- Adding any positive increment $s > 0$ along the $i$-th coordinate direction to a point
$x \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$ makes the Bhattacharyya inner product
$\langle \sqrt{x + s e_i}, \sqrt{x} \rangle$ strictly exceed $1$, leaving the $[-1, 1]$ domain of
$\arccos$. -/
theorem one_lt_sqrtInner_coord_add_of_mem_probSimplex {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Convex.probSimplexInt (Fin d)) (i : Fin d) {s : ℝ}
    (hs : 0 < s) :
    1 < sqrtInner (x + s • EuclideanSpace.single i (1 : ℝ)) x := by
  have hcoord_self : (x + s • EuclideanSpace.single i (1 : ℝ)) i = x i + s := by
    simp [EuclideanSpace.single]
  calc
    1 = sqrtInner x x := (sqrtInner_self_of_mem_probSimplex hx).symm
    _ = ∑ k : Fin d, Real.sqrt (x k * x k) := rfl
    _ < ∑ k : Fin d, Real.sqrt ((x + s • EuclideanSpace.single i (1 : ℝ)) k * x k) := by
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hki : k = i
        · subst hki
          have hpos : 0 < x k := probSimplexInt_coord_pos hx k
          rw [hcoord_self]; exact Real.sqrt_le_sqrt (by nlinarith)
        · simp [EuclideanSpace.single, hki]
      · have hpos : 0 < x i := probSimplexInt_coord_pos hx i
        rw [hcoord_self]; exact Real.sqrt_lt_sqrt (mul_self_nonneg (x i)) (by nlinarith)
    _ = sqrtInner (x + s • EuclideanSpace.single i (1 : ℝ)) x := rfl

end DiffusionKernel

/-! ### Sections 3.3 & 3.4: Exact Derivatives and Induced Metric of the Gaussian Cosine Kernel -/

section GaussianCosineCalculus

/-- Derivative of `cosineSimilarity` along the $i$-th coordinate line in its first argument at
$s = 0$ for $x \ne 0$. -/
theorem hasDerivAt_cosineSimilarity_coord_line_left {d : ℕ} (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ cosineSimilarity (x + s • EuclideanSpace.single i (1 : ℝ)) y)
      ((y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / (‖x‖ ^ 3 * ‖y‖)) 0 := by
  have hfun : (fun s : ℝ ↦ cosineSimilarity (x + s • EuclideanSpace.single i (1 : ℝ)) y) =
      fun s : ℝ ↦ (⟪x + s • EuclideanSpace.single i (1 : ℝ), y⟫_ℝ /
        ‖x + s • EuclideanSpace.single i (1 : ℝ)‖) / ‖y‖ := by
    ext s; simp [cosineSimilarity_apply, div_div]
  rw [hfun]
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hquot := ((hasDerivAt_inner_coord_line_left x y i 0).div
    (hasDerivAt_norm_coord_line hx i) (by simpa using hnorm_ne)).div_const ‖y‖
  simp only [zero_smul, add_zero] at hquot
  have hval : ((y i * ‖x‖ - ⟪x, y⟫_ℝ * (x i / ‖x‖)) / ‖x‖ ^ 2) / ‖y‖ =
      (y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / (‖x‖ ^ 3 * ‖y‖) := by
    rw [div_div]
    have hnum : y i * ‖x‖ - ⟪x, y⟫_ℝ * (x i / ‖x‖) =
        (y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / ‖x‖ := by field_simp [hnorm_ne]
    rw [hnum, div_div]; congr 1; ring
  rwa [hval] at hquot

/-- First partial derivative of `cosineSimilarity` with respect to $x_i$ for $x \ne 0$:
$\frac{\partial k_{\mathrm{sim}}(x, y)}{\partial x_i} =
\frac{y_i \|x\|^2 - x_i \langle x, y \rangle}{\|x\|^3 \|y\|}$. -/
theorem kernelPartialLeft_cosineSimilarity {d : ℕ} (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    kernelPartialLeft cosineSimilarity i x y =
      (y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / (‖x‖ ^ 3 * ‖y‖) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_cosineSimilarity_coord_line_left i hx y)

/-- Derivative of the Gaussian Cosine kernel $k_{\mathrm{GC}}(\gamma, x, y)$ along the $i$-th
coordinate line in its first argument at $s = 0$ for $x \ne 0$. -/
theorem hasDerivAt_gaussianCosineKernel_coord_line_left {d : ℕ} (γ : ℝ) (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ gaussianCosineKernel γ (x + s • EuclideanSpace.single i (1 : ℝ)) y)
      (γ * gaussianCosineKernel γ x y *
        ((y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / (‖x‖ ^ 3 * ‖y‖))) 0 := by
  have hfun : (fun s : ℝ ↦ gaussianCosineKernel γ (x + s • EuclideanSpace.single i (1 : ℝ)) y) =
      fun s : ℝ ↦ Real.exp (-γ * (1 -
        cosineSimilarity (x + s • EuclideanSpace.single i (1 : ℝ)) y)) := by ext s; rfl
  rw [hfun]
  have hlin := (((hasDerivAt_cosineSimilarity_coord_line_left i hx y).const_sub 1).const_mul
    (-γ)).exp
  simp only [zero_smul, add_zero] at hlin
  have hval : Real.exp (-γ * (1 - cosineSimilarity x y)) *
        (-γ * -((y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / (‖x‖ ^ 3 * ‖y‖))) =
      γ * gaussianCosineKernel γ x y *
        ((y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / (‖x‖ ^ 3 * ‖y‖)) := by
    simp only [gaussianCosineKernel_apply, cosineSimilarity_apply]; ring
  rwa [hval] at hlin

/-- First partial derivative of the Gaussian Cosine kernel $k_{\mathrm{GC}}(\gamma, x, y)$ with
respect to $x_i$ for $x \ne 0$. -/
theorem kernelPartialLeft_gaussianCosineKernel {d : ℕ} (γ : ℝ) (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    kernelPartialLeft (gaussianCosineKernel γ) i x y =
      γ * gaussianCosineKernel γ x y *
        ((y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / (‖x‖ ^ 3 * ‖y‖)) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_gaussianCosineKernel_coord_line_left γ i hx y)

/-- Derivative of the Gaussian Cosine kernel $k_{\mathrm{GC}}(\gamma, x, y)$ along the $j$-th
coordinate line in its second argument at $t = 0$ for $y \ne 0$. -/
theorem hasDerivAt_gaussianCosineKernel_coord_line_right {d : ℕ} (γ : ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ gaussianCosineKernel γ x (y + t • EuclideanSpace.single j (1 : ℝ)))
      (γ * gaussianCosineKernel γ x y *
        ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / (‖y‖ ^ 3 * ‖x‖))) 0 := by
  have hfun : (fun t : ℝ ↦ gaussianCosineKernel γ x (y + t • EuclideanSpace.single j (1 : ℝ))) =
      fun t : ℝ ↦ gaussianCosineKernel γ (y + t • EuclideanSpace.single j (1 : ℝ)) x :=
    funext fun t ↦ gaussianCosineKernel_symm γ _ _
  rw [hfun, gaussianCosineKernel_symm γ x y, real_inner_comm y x]
  exact hasDerivAt_gaussianCosineKernel_coord_line_left γ j hy x

/-- First partial derivative of the Gaussian Cosine kernel $k_{\mathrm{GC}}(\gamma, x, y)$ with
respect to $y_j$ for $y \ne 0$. -/
theorem kernelPartialRight_gaussianCosineKernel {d : ℕ} (γ : ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    kernelPartialRight (gaussianCosineKernel γ) j x y =
      γ * gaussianCosineKernel γ x y *
        ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / (‖y‖ ^ 3 * ‖x‖)) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_gaussianCosineKernel_coord_line_right γ j x hy)

/-- The diagonal first partial derivative of the Gaussian Cosine kernel vanishes everywhere:
$k_i(x, x) = 0$. -/
@[simp] theorem kernelDiagPartial_gaussianCosineKernel {d : ℕ} (γ : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelDiagPartial (gaussianCosineKernel γ) i x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [kernelDiagPartial, kernelPartialLeft, coordPartial_def]
  · rw [kernelDiagPartial, kernelPartialLeft_gaussianCosineKernel γ i hx x,
      real_inner_self_eq_norm_sq, sub_self, zero_div, mul_zero]

/-- Derivative of $y' \mapsto \frac{y'_i}{\|x\| \|y'\|}$ along the $j$-th coordinate line at
$t = 0$ for $y \ne 0$. -/
theorem hasDerivAt_coord_div_norm_mul_norm {d : ℕ} (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (y + t • EuclideanSpace.single j (1 : ℝ)) i /
        (‖x‖ * ‖y + t • EuclideanSpace.single j (1 : ℝ)‖))
      ((1 / (‖x‖ * ‖y‖)) * ((if i = j then 1 else 0) - y i * y j / ‖y‖ ^ 2)) 0 := by
  have hfun : (fun t : ℝ ↦ (y + t • EuclideanSpace.single j (1 : ℝ)) i /
        (‖x‖ * ‖y + t • EuclideanSpace.single j (1 : ℝ)‖)) =
      fun t : ℝ ↦ ((y + t • EuclideanSpace.single j (1 : ℝ)) i /
        ‖y + t • EuclideanSpace.single j (1 : ℝ)‖) / ‖x‖ := by
    ext t; rw [div_div, mul_comm ‖x‖]
  rw [hfun]
  have hnorm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hquot := ((hasDerivAt_coord_line y j i 0).div
    (hasDerivAt_norm_coord_line hy j) (by simpa using hnorm_ne)).div_const ‖x‖
  simp only [zero_smul, add_zero] at hquot
  have hval : (((if i = j then (1 : ℝ) else 0) * ‖y‖ - y i * (y j / ‖y‖)) / ‖y‖ ^ 2) / ‖x‖ =
      (1 / (‖x‖ * ‖y‖)) * ((if i = j then 1 else 0) - y i * y j / ‖y‖ ^ 2) := by
    field_simp [hnorm_ne]
  rwa [hval] at hquot

/-- Preliminary $y_j$-derivative of $\frac{y_i}{\|x\| \|y\|}$ for $y \ne 0$. -/
theorem coordPartial_coord_div_norm_mul_norm {d : ℕ} (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    coordPartial (fun y' : EuclideanSpace ℝ (Fin d) ↦ y' i / (‖x‖ * ‖y'‖)) j y =
      (1 / (‖x‖ * ‖y‖)) * ((if i = j then 1 else 0) - y i * y j / ‖y‖ ^ 2) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_coord_div_norm_mul_norm i j x hy)

/-- Derivative of $y' \mapsto \frac{x_i \langle x, y' \rangle}{\|x\|^3 \|y'\|}$ along the $j$-th
coordinate line at $t = 0$ for $y \ne 0$. -/
theorem hasDerivAt_mul_inner_div_norm_cube_mul_norm {d : ℕ} (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (x i * ⟪x, y + t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) /
        (‖x‖ ^ 3 * ‖y + t • EuclideanSpace.single j (1 : ℝ)‖))
      ((x i / ‖x‖ ^ 3) * ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / ‖y‖ ^ 3)) 0 := by
  have hfun : (fun t : ℝ ↦ (x i * ⟪x, y + t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) /
        (‖x‖ ^ 3 * ‖y + t • EuclideanSpace.single j (1 : ℝ)‖)) =
      fun t : ℝ ↦ (x i / ‖x‖ ^ 3) *
        (⟪x, y + t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ /
          ‖y + t • EuclideanSpace.single j (1 : ℝ)‖) := by ext t; ring
  rw [hfun]
  have hnorm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hquot := ((hasDerivAt_inner_coord_line_right x y j 0).div
    (hasDerivAt_norm_coord_line hy j) (by simpa using hnorm_ne)).const_mul (x i / ‖x‖ ^ 3)
  simp only [zero_smul, add_zero] at hquot
  have hval : (x i / ‖x‖ ^ 3) * ((x j * ‖y‖ - ⟪x, y⟫_ℝ * (y j / ‖y‖)) / ‖y‖ ^ 2) =
      (x i / ‖x‖ ^ 3) * ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / ‖y‖ ^ 3) := by
    congr 1; field_simp [hnorm_ne]
  rwa [hval] at hquot

/-- Preliminary $y_j$-derivative of $\frac{x_i \langle x, y \rangle}{\|x\|^3 \|y\|}$ for $y \ne 0$.
-/
theorem coordPartial_mul_inner_div_norm_cube_mul_norm {d : ℕ} (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    coordPartial
        (fun y' : EuclideanSpace ℝ (Fin d) ↦ (x i * ⟪x, y'⟫_ℝ) / (‖x‖ ^ 3 * ‖y'‖)) j y =
      (x i / ‖x‖ ^ 3) * ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / ‖y‖ ^ 3) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_mul_inner_div_norm_cube_mul_norm i j x hy)

/-- Derivative of $y' \mapsto \frac{y'_i \|x\|^2 - x_i \langle x, y' \rangle}{\|x\|^3 \|y'\|}$ along
the $j$-th coordinate line at $t = 0$ for $y \ne 0$. -/
theorem hasDerivAt_gcFirstDerivFactor {d : ℕ} (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦
        ((y + t • EuclideanSpace.single j (1 : ℝ)) i * ‖x‖ ^ 2 -
          x i * ⟪x, y + t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) /
        (‖x‖ ^ 3 * ‖y + t • EuclideanSpace.single j (1 : ℝ)‖))
      ((1 / (‖x‖ * ‖y‖)) * ((if i = j then 1 else 0) - y i * y j / ‖y‖ ^ 2) -
        (x i / ‖x‖ ^ 3) * ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / ‖y‖ ^ 3)) 0 := by
  have hsplit : ∀ y' : EuclideanSpace ℝ (Fin d),
      (y' i * ‖x‖ ^ 2 - x i * ⟪x, y'⟫_ℝ) / (‖x‖ ^ 3 * ‖y'‖) =
        y' i / (‖x‖ * ‖y'‖) - (x i * ⟪x, y'⟫_ℝ) / (‖x‖ ^ 3 * ‖y'‖) := by
    intro y'
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · rw [sub_div]; congr 1
      have hcube : ‖x‖ ^ 3 * ‖y'‖ = ‖x‖ ^ 2 * (‖x‖ * ‖y'‖) := by ring
      rw [hcube, mul_comm (y' i) (‖x‖ ^ 2),
        mul_div_mul_left (y' i) (‖x‖ * ‖y'‖) (pow_ne_zero 2 hx)]
  have hfun : (fun t : ℝ ↦
        ((y + t • EuclideanSpace.single j (1 : ℝ)) i * ‖x‖ ^ 2 -
          x i * ⟪x, y + t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) /
        (‖x‖ ^ 3 * ‖y + t • EuclideanSpace.single j (1 : ℝ)‖)) =
      fun t : ℝ ↦ (y + t • EuclideanSpace.single j (1 : ℝ)) i /
          (‖x‖ * ‖y + t • EuclideanSpace.single j (1 : ℝ)‖) -
        (x i * ⟪x, y + t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) /
          (‖x‖ ^ 3 * ‖y + t • EuclideanSpace.single j (1 : ℝ)‖) :=
    funext fun t ↦ hsplit (y + t • EuclideanSpace.single j (1 : ℝ))
  rw [hfun]
  exact (hasDerivAt_coord_div_norm_mul_norm i j x hy).sub
    (hasDerivAt_mul_inner_div_norm_cube_mul_norm i j x hy)

/-- Preliminary $y_j$-derivative of the first-derivative factor
$\frac{y_i \|x\|^2 - x_i \langle x, y \rangle}{\|x\|^3 \|y\|}$ for $y \ne 0$. -/
theorem coordPartial_gcFirstDerivFactor {d : ℕ} (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    coordPartial
        (fun y' : EuclideanSpace ℝ (Fin d) ↦
          (y' i * ‖x‖ ^ 2 - x i * ⟪x, y'⟫_ℝ) / (‖x‖ ^ 3 * ‖y'‖)) j y =
      (1 / (‖x‖ * ‖y‖)) * ((if i = j then 1 else 0) - y i * y j / ‖y‖ ^ 2) -
        (x i / ‖x‖ ^ 3) * ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / ‖y‖ ^ 3) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_gcFirstDerivFactor i j x hy)

/-- Second mixed partial derivative $\frac{\partial^2 k_{\mathrm{GC}}(\gamma, x, y)}{\partial x_i
\partial y_j}$ of the Gaussian Cosine kernel for $x \ne 0$ and $y \ne 0$. -/
theorem kernelMixedPartial_gaussianCosineKernel {d : ℕ} (γ : ℝ) (i j : Fin d)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hy : y ≠ 0) :
    kernelMixedPartial (gaussianCosineKernel γ) i j x y =
      γ * (γ * gaussianCosineKernel γ x y *
          ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / (‖y‖ ^ 3 * ‖x‖)) *
          ((y i * ‖x‖ ^ 2 - x i * ⟪x, y⟫_ℝ) / (‖x‖ ^ 3 * ‖y‖)) +
        gaussianCosineKernel γ x y *
          ((1 / (‖x‖ * ‖y‖)) * ((if i = j then 1 else 0) - y i * y j / ‖y‖ ^ 2) -
            (x i / ‖x‖ ^ 3) * ((x j * ‖y‖ ^ 2 - y j * ⟪x, y⟫_ℝ) / ‖y‖ ^ 3))) := by
  have hfun : (fun y' : EuclideanSpace ℝ (Fin d) ↦
        kernelPartialLeft (gaussianCosineKernel γ) i x y') =
      fun y' ↦ γ * (gaussianCosineKernel γ x y' *
        ((y' i * ‖x‖ ^ 2 - x i * ⟪x, y'⟫_ℝ) / (‖x‖ ^ 3 * ‖y'‖))) := by
    ext y'; rw [kernelPartialLeft_gaussianCosineKernel γ i hx, mul_assoc]
  rw [kernelMixedPartial_def, hfun, coordPartial_const_mul,
    coordPartial_mul (hasDerivAt_gaussianCosineKernel_coord_line_right γ j x hy).differentiableAt
      (hasDerivAt_gcFirstDerivFactor i j x hy).differentiableAt,
    ← kernelPartialRight_def, kernelPartialRight_gaussianCosineKernel γ j x hy,
    coordPartial_gcFirstDerivFactor i j x hy]

/-- Entries of the Riemannian metric matrix $G(x) = (g_{ij}(x))$ induced by the Gaussian Cosine
kernel at $x \ne 0$:
$g_{ij}(x) = \frac{\gamma}{\|x\|^2}\left(\delta_{ij} - \frac{x_i x_j}{\|x\|^2}\right)$. -/
theorem inducedMetricMatrix_gaussianCosineKernel_apply {d : ℕ} (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (i j : Fin d) :
    inducedMetricMatrix (gaussianCosineKernel γ) x i j =
      (γ / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) := by
  rw [inducedMetricMatrix_apply, kernelMixedPartial_gaussianCosineKernel γ i j hx hx,
    gaussianCosineKernel_self γ hx, real_inner_self_eq_norm_sq, sub_self, zero_div]
  have hsq : ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := by ring
  rw [hsq]; ring

/-- The Riemannian metric matrix induced by the Gaussian Cosine kernel at $x \ne 0$ is symmetric:
$g_{ij}(x) = g_{ji}(x)$. -/
theorem isSymm_inducedMetricMatrix_gaussianCosineKernel {d : ℕ} (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (inducedMetricMatrix (gaussianCosineKernel γ) x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, inducedMetricMatrix_gaussianCosineKernel_apply γ hx]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, mul_comm (x j) (x i)]

/-- Quadratic form of the Riemannian metric matrix induced by the Gaussian Cosine kernel at
$x \ne 0$: for any vector $v \in \mathbb{R}^d$,
$v^T G(x) v = \frac{\gamma}{\|x\|^2}\left(\|v\|^2 - \frac{\langle x, v \rangle^2}{\|x\|^2}\right)$.
-/
theorem dotProduct_mulVec_inducedMetricMatrix_gaussianCosineKernel {d : ℕ} (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    star (⇑v) ⬝ᵥ (inducedMetricMatrix (gaussianCosineKernel γ) x *ᵥ ⇑v) =
      (γ / ‖x‖ ^ 2) * (‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 / ‖x‖ ^ 2) := by
  simp only [dotProduct, Matrix.mulVec,
    inducedMetricMatrix_gaussianCosineKernel_apply γ hx, star_trivial]
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hinner_xv : ⟪x, v⟫_ℝ = ∑ i : Fin d, x i * v i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hinner_sum : ∀ i : Fin d,
      (∑ j : Fin d,
        (γ / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) * v j) =
      (γ / ‖x‖ ^ 2) * (v i - (x i / ‖x‖ ^ 2) * ⟪x, v⟫_ℝ) := by
    intro i
    have hterm : ∀ j : Fin d,
        (γ / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) * v j =
          (γ / ‖x‖ ^ 2) * ((if i = j then (1 : ℝ) else 0) * v j) -
            (γ / ‖x‖ ^ 2) * (x i / ‖x‖ ^ 2) * (x j * v j) := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdelta : (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * v j) = v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hdelta, ← hinner_xv]; ring
  simp_rw [hinner_sum]
  have houter_term : ∀ i : Fin d,
      v i * ((γ / ‖x‖ ^ 2) * (v i - (x i / ‖x‖ ^ 2) * ⟪x, v⟫_ℝ)) =
        (γ / ‖x‖ ^ 2) * v i ^ 2 -
          (γ / ‖x‖ ^ 2) * (⟪x, v⟫_ℝ / ‖x‖ ^ 2) * (x i * v i) := fun i ↦ by ring
  simp_rw [houter_term, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hnorm_v, ← hinner_xv]; ring

/-- For $\gamma \ge 0$ and $x \ne 0$, the Riemannian metric matrix induced by the Gaussian Cosine
kernel is positive semidefinite. -/
theorem posSemidef_inducedMetricMatrix_gaussianCosineKernel {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (inducedMetricMatrix (gaussianCosineKernel γ) x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_inducedMetricMatrix_gaussianCosineKernel γ hx), fun w ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm w
  have hv : (⇑v : Fin d → ℝ) = w := rfl
  rw [← hv, dotProduct_mulVec_inducedMetricMatrix_gaussianCosineKernel γ hx v]
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  refine mul_nonneg (div_nonneg hγ hx_pos.le) ?_
  rw [sub_nonneg, div_le_iff₀ hx_pos]
  have hcs : |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hsq : ⟪x, v⟫_ℝ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs ⟪x, v⟫_ℝ]
    exact sq_le_sq.mpr
      (by rwa [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg v))])
  linarith [show (‖x‖ * ‖v‖) ^ 2 = ‖v‖ ^ 2 * ‖x‖ ^ 2 by ring]

/-- For $\gamma > 0$, $x \ne 0$, and any nonzero tangent vector $v \ne 0$ orthogonal to $x$
($\langle x, v \rangle = 0$), the quadratic form of the Gaussian Cosine induced metric matrix is
strictly positive: $v^T G(x) v = \frac{\gamma \|v\|^2}{\|x\|^2} > 0$. -/
theorem dotProduct_mulVec_inducedMetricMatrix_gaussianCosineKernel_pos_of_inner_eq_zero
    {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hv : v ≠ 0) (horth : ⟪x, v⟫_ℝ = 0) :
    0 < star (⇑v) ⬝ᵥ (inducedMetricMatrix (gaussianCosineKernel γ) x *ᵥ ⇑v) := by
  rw [dotProduct_mulVec_inducedMetricMatrix_gaussianCosineKernel γ hx v, horth]
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
  exact mul_pos (div_pos hγ hx_pos) hv_pos

end GaussianCosineCalculus

/-! ### Printed Formula Comparison and Simplex Counterexample -/

section PaperPrintedGCMetric

/-- The matrix expression $\frac{\gamma}{\|x\|}\left(\delta_{ij} - \frac{x_i x_j}{\|x\|^2}\right)$
as literally printed in the source paper for the Riemannian metric induced by the Gaussian Cosine
kernel (with prefactor $\gamma / \|x\|$ rather than $\gamma / \|x\|^2$). -/
noncomputable def paperPrintedGCMetric {d : ℕ} (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (γ / ‖x‖) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2)
theorem paperPrintedGCMetric_def {d : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    paperPrintedGCMetric γ x =
      Matrix.of fun i j ↦ (γ / ‖x‖) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) := rfl
@[simp, grind =]
theorem paperPrintedGCMetric_apply {d : ℕ} (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    paperPrintedGCMetric γ x i j =
      (γ / ‖x‖) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) := rfl

/-- On the unit sphere $\|x\| = 1$, the true induced Riemannian metric of the Gaussian Cosine kernel
coincides with the printed formula `paperPrintedGCMetric`. -/
theorem inducedMetricMatrix_gaussianCosineKernel_eq_paperPrintedGCMetric_of_norm_eq_one
    {d : ℕ} (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hnorm : ‖x‖ = 1) :
    inducedMetricMatrix (gaussianCosineKernel γ) x = paperPrintedGCMetric γ x := by
  have hx : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  ext i j
  rw [inducedMetricMatrix_gaussianCosineKernel_apply γ hx, paperPrintedGCMetric_apply,
    hnorm, one_pow]

/-- For every nonzero vector $x \ne 0$, the true induced Riemannian metric of the Gaussian Cosine
kernel equals $\|x\|^{-1}$ times the printed formula `paperPrintedGCMetric`. -/
theorem inducedMetricMatrix_gaussianCosineKernel_eq_inv_norm_smul_paperPrintedGCMetric
    {d : ℕ} (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    inducedMetricMatrix (gaussianCosineKernel γ) x = (‖x‖⁻¹) • paperPrintedGCMetric γ x := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul,
    inducedMetricMatrix_gaussianCosineKernel_apply γ hx, paperPrintedGCMetric_apply, sq]; ring

/-- Concrete counterexample on the open probability simplex $\mathcal{P}_1 \subset \mathbb{R}^2$
(`Convex.probSimplexInt (Fin 2)`): at $x = (1/2, 1/2)$ and $\gamma = 1$,
$x \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ 2)$ has Euclidean norm
$\|x\| = \sqrt{2}/2 \ne 1$, so the true induced metric entry $g_{00}(x) = 1$ differs from the
printed formula entry $\sqrt{2}/2$. -/
theorem simplex_counterexample_paperPrintedGCMetric :
    let x : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
    x ∈ Convex.probSimplexInt (Fin 2) ∧
      inducedMetricMatrix (gaussianCosineKernel 1) x 0 0 = 1 ∧
      paperPrintedGCMetric 1 x 0 0 = Real.sqrt 2 / 2 ∧
      inducedMetricMatrix (gaussianCosineKernel 1) x 0 0 ≠
        paperPrintedGCMetric 1 x 0 0 := by
  intro x
  have hx_apply : ∀ i : Fin 2, x i = 1 / 2 := fun _ ↦ rfl
  have hx_mem : x ∈ Convex.probSimplexInt (Fin 2) := by
    rw [mem_probSimplexInt_fin_iff]
    refine ⟨?_, fun i ↦ by rw [hx_apply i]; norm_num⟩
    rw [Fin.sum_univ_two, hx_apply 0, hx_apply 1]; norm_num
  have hx_ne : x ≠ 0 := probSimplexInt_ne_zero hx_mem
  have hnorm_sq : ‖x‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx_apply 0, hx_apply 1]; norm_num
  have hnorm : ‖x‖ = 1 / Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg x), hnorm_sq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have htrue : inducedMetricMatrix (gaussianCosineKernel 1) x 0 0 = 1 := by
    rw [inducedMetricMatrix_gaussianCosineKernel_apply 1 hx_ne 0 0, hnorm_sq, hx_apply 0]; norm_num
  have hprinted : paperPrintedGCMetric 1 x 0 0 = Real.sqrt 2 / 2 := by
    rw [paperPrintedGCMetric_apply, hnorm_sq, hnorm, hx_apply 0]; simp only [↓reduceIte]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
    field_simp [hsqrt2]; ring
  have hne : inducedMetricMatrix (gaussianCosineKernel 1) x 0 0 ≠
      paperPrintedGCMetric 1 x 0 0 := by
    rw [htrue, hprinted]; intro hEq
    have h1 : Real.sqrt 2 = 2 := by linarith
    have h2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) ^ 2 := by rw [h1]
    rw [Real.sq_sqrt zero_le_two] at h2; norm_num at h2
  exact ⟨hx_mem, htrue, hprinted, hne⟩

end PaperPrintedGCMetric

end Papers.arxiv_2406_00499
