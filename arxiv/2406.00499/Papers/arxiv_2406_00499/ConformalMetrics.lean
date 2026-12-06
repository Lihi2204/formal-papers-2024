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

public import Papers.arxiv_2406_00499.ConformalTransformations

/-!
# Induced Riemannian Metrics of Conformally Transformed Gaussian Cosine Kernels

This module formalizes in Lean with standard axioms the induced Riemannian metrics of
conformally transformed Gaussian Cosine kernels ($D_{\mathrm{cos}}$-GC and $D_{\mathrm{arc}}$-GC)
from Section 3.4 and an end-to-end text-classification conformal kernel witness combining
Sections 3.1, 3.2, 3.4, 3.5, and 4.1 of Rădulescu, Băicoianu, and Mihai,
*Conformal Transformation of Kernels: A Geometric Perspective on Text Classification*
(`arXiv:2406.00499v1`).

## Main declarations

* `Papers.arxiv_2406_00499.inducedMetricMatrix_conformal_gc_apply`:
  entries of the Riemannian metric induced by any smooth conformal transformation
  $\tilde{k}(x, y) = D(x) D(y) k_{\mathrm{GC}}(\gamma, x, y)$ at $x \ne 0$:
  $\tilde{g}_{ij}(x) = D(x)^2 \frac{\gamma}{\|x\|^2}
  \left(\delta_{ij} - \frac{x_i x_j}{\|x\|^2}\right)
  + \frac{\partial D(x)}{\partial x_i}\frac{\partial D(x)}{\partial x_j}$.
* `Papers.arxiv_2406_00499.isSymm_inducedMetricMatrix_conformal_gc`,
  `Papers.arxiv_2406_00499.posSemidef_inducedMetricMatrix_conformal_gc`,
  `Papers.arxiv_2406_00499.dotProduct_mulVec_conformal_gc_pos_of_inner_eq_zero`:
  symmetry, positive semidefiniteness for $\gamma \ge 0$, and strict positivity on tangent vectors
  orthogonal to $x$ for $\gamma > 0$.
* `Papers.arxiv_2406_00499.inducedMetricMatrix_conformal_gc_cosine_apply`:
  closed-form induced Riemannian metric of the $D_{\mathrm{cos}}$-GC kernel at $x \ne 0$.
* `Papers.arxiv_2406_00499.inducedMetricMatrix_conformal_gc_arccos_apply_of_mem_probSimplex`:
  closed-form induced Riemannian metric of the $D_{\mathrm{arc}}$-GC kernel on the open
  probability simplex `Convex.probSimplexInt (Fin d)`.
* `Papers.arxiv_2406_00499.textClassification_conformal_pipeline_witness`:
  joint intended-domain witness with five distinct $L^1$ TF-IDF simplex support vectors,
  $M = 3$ nearest-support-vector assignments `IsNearestSVSubset` for both `cosineDistance` and
  `sphereGeodesicDist`, strictly positive bandwidths $\tau_s$ and conformal factors
  $D_{\mathrm{cos}}$ and $D_{\mathrm{arc}}$, Mercer properties on `Convex.probSimplexInt (Fin 3)`,
  and positive semidefiniteness plus strict orthogonal-tangent positivity of the induced conformal
  GC metrics ($D_{\mathrm{cos}}$-GC and $D_{\mathrm{arc}}$-GC).

## Source correspondence

* Section 3.4 (Eqs. (40)–(42), `main.tex`, lines 482–518):
  - Simplified conformal metric formula specialized to $k_{\mathrm{GC}}$ ↔
    `inducedMetricMatrix_conformal_gc_apply`,
    `isSymm_inducedMetricMatrix_conformal_gc`,
    `posSemidef_inducedMetricMatrix_conformal_gc`,
    `dotProduct_mulVec_conformal_gc_pos_of_inner_eq_zero`
  - Induced metric of $D_{\mathrm{cos}}$-GC ↔
    `inducedMetricMatrix_conformal_gc_cosine_apply`
  - Induced metric of $D_{\mathrm{arc}}$-GC ↔
    `inducedMetricMatrix_conformal_gc_arccos_apply`,
    `inducedMetricMatrix_conformal_gc_arccos_apply_of_mem_probSimplex`
* Sections 3.1, 3.2, 3.4, 3.5 & 4.1:
  - End-to-end text-classification conformal pipeline ↔
    `textClassification_conformal_pipeline_witness`

## Formalization Notes

* In Section 3.4 (`main.tex`, lines 498–501 and 511–515), the displayed formulas for the induced
  conformal metrics $\tilde{g}_{ij}(\bm{x})$ expand the base Gaussian Cosine metric via the macro
  `\metric` (line 38), inheriting the prefactor $\gamma / \|\bm{x}\|$ from Eq. (39) rather than the
  exact second-derivative prefactor $\gamma / \|\bm{x}\|^2$ proved in
  `inducedMetricMatrix_gaussianCosineKernel_apply` in
  `Papers/arxiv_2406_00499/RiemannianMetric.lean`. Accordingly,
  `inducedMetricMatrix_conformal_gc_apply`, `inducedMetricMatrix_conformal_gc_cosine_apply`, and
  `inducedMetricMatrix_conformal_gc_arccos_apply_of_mem_probSimplex` carry the exact factor
  $\gamma / \|x\|^2$.
-/

namespace Papers.arxiv_2406_00499

public section

open scoped Matrix RealInnerProductSpace

/-! ### Section 3.4: Induced Riemannian Metrics of Conformally Modified GC Kernels -/

section ConformalGCMetrics

variable {ι : Type*} {d : ℕ}

/-- Entries of the Riemannian metric matrix induced by a conformally transformed Gaussian Cosine
kernel $\tilde{k}(x, y) = D(x) D(y) k_{\mathrm{GC}}(\gamma, x, y)$ at $x \ne 0$:
$$\tilde{g}_{ij}(x) = D(x)^2 \frac{\gamma}{\|x\|^2}
\left(\delta_{ij} - \frac{x_i x_j}{\|x\|^2}\right)
+ \frac{\partial D(x)}{\partial x_i}\frac{\partial D(x)}{\partial x_j}.$$ -/
theorem inducedMetricMatrix_conformal_gc_apply
    (D : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (i j : Fin d)
    (hDi : DifferentiableAt ℝ (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) 0)
    (hDj : DifferentiableAt ℝ (fun t : ℝ ↦ D (x + t • EuclideanSpace.single j 1)) 0) :
    inducedMetricMatrix (conformalKernel D (gaussianCosineKernel γ)) x i j =
      D x ^ 2 * ((γ / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2)) +
        coordPartial D i x * coordPartial D j x := by
  have hkij : DifferentiableAt ℝ
      (fun t : ℝ ↦ kernelPartialLeft (gaussianCosineKernel γ) i x
        (x + t • EuclideanSpace.single j (1 : ℝ))) 0 := by
    have hfun : (fun t : ℝ ↦ kernelPartialLeft (gaussianCosineKernel γ) i x
          (x + t • EuclideanSpace.single j (1 : ℝ))) =
        fun t : ℝ ↦ (γ * gaussianCosineKernel γ x (x + t • EuclideanSpace.single j (1 : ℝ))) *
          (((x + t • EuclideanSpace.single j (1 : ℝ)) i * ‖x‖ ^ 2 -
            x i * ⟪x, x + t • EuclideanSpace.single j (1 : ℝ)⟫) /
            (‖x‖ ^ 3 * ‖x + t • EuclideanSpace.single j (1 : ℝ)‖)) := by
      ext t; rw [kernelPartialLeft_gaussianCosineKernel γ i hx, mul_assoc]
    rw [hfun]
    exact ((hasDerivAt_gaussianCosineKernel_coord_line_right γ j x hx).differentiableAt.const_mul
      γ).mul (hasDerivAt_gcFirstDerivFactor i j x hx).differentiableAt
  rw [inducedMetricMatrix_conformalKernel_of_diag_eq_one_zero D (gaussianCosineKernel γ)
      (gaussianCosineKernel_symm γ) i j x hDi hDj
      (fun t ↦ (hasDerivAt_gaussianCosineKernel_coord_line_left γ i hx
        (x + t • EuclideanSpace.single j 1)).differentiableAt)
      (hasDerivAt_gaussianCosineKernel_coord_line_right γ j x hx).differentiableAt
      hkij (gaussianCosineKernel_self γ hx) (kernelDiagPartial_gaussianCosineKernel γ i hx)
      (kernelDiagPartial_gaussianCosineKernel γ j hx),
    inducedMetricMatrix_gaussianCosineKernel_apply γ hx i j]

/-- Symmetry of the Riemannian metric matrix induced by a conformally transformed Gaussian Cosine
kernel at $x \ne 0$. -/
theorem isSymm_inducedMetricMatrix_conformal_gc
    (D : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hD : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) 0) :
    (inducedMetricMatrix (conformalKernel D (gaussianCosineKernel γ)) x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,
    inducedMetricMatrix_conformal_gc_apply D γ hx _ _ (hD _) (hD _)]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, mul_comm (x j) (x i), mul_comm (coordPartial D j x) (coordPartial D i x)]

private theorem posSemidef_rankOneGrad (c : Fin d → ℝ) :
    (Matrix.of fun i j : Fin d ↦ c i * c j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun w ↦ ?_⟩
  · ext i j; simp [Matrix.transpose_apply, mul_comm]
  · have hquad : star w ⬝ᵥ ((Matrix.of fun i j : Fin d ↦ c i * c j) *ᵥ w) =
        (∑ i : Fin d, c i * w i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]; exact sq_nonneg _

/-- Positive semidefiniteness of the Riemannian metric matrix induced by a conformally transformed
Gaussian Cosine kernel for $\gamma \ge 0$ and $x \ne 0$. -/
theorem posSemidef_inducedMetricMatrix_conformal_gc
    (D : EuclideanSpace ℝ (Fin d) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hD : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) 0) :
    (inducedMetricMatrix (conformalKernel D (gaussianCosineKernel γ)) x).PosSemidef := by
  have hdecomp : inducedMetricMatrix (conformalKernel D (gaussianCosineKernel γ)) x =
      (D x ^ 2) • inducedMetricMatrix (gaussianCosineKernel γ) x +
        Matrix.of fun i j : Fin d ↦ coordPartial D i x * coordPartial D j x := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      inducedMetricMatrix_conformal_gc_apply D γ hx i j (hD i) (hD j),
      inducedMetricMatrix_gaussianCosineKernel_apply γ hx i j]
  rw [hdecomp]
  exact ((posSemidef_inducedMetricMatrix_gaussianCosineKernel hγ hx).smul (sq_nonneg (D x))).add
    (posSemidef_rankOneGrad fun i ↦ coordPartial D i x)

/-- For $\gamma > 0$, $x \ne 0$, $D(x) \ne 0$, and any nonzero tangent vector $v \ne 0$ orthogonal
to $x$ ($\langle x, v \rangle = 0$), the quadratic form of the conformally transformed Gaussian
Cosine induced metric is strictly positive. -/
theorem dotProduct_mulVec_conformal_gc_pos_of_inner_eq_zero
    (D : EuclideanSpace ℝ (Fin d) → ℝ) {γ : ℝ} (hγ : 0 < γ)
    {x v : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hDx : D x ≠ 0) (hv : v ≠ 0)
    (horth : ⟪x, v⟫ = 0)
    (hD : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ D (x + s • EuclideanSpace.single i 1)) 0) :
    0 < star (⇑v) ⬝ᵥ
      (inducedMetricMatrix (conformalKernel D (gaussianCosineKernel γ)) x *ᵥ ⇑v) := by
  have hdecomp : inducedMetricMatrix (conformalKernel D (gaussianCosineKernel γ)) x =
      (D x ^ 2) • inducedMetricMatrix (gaussianCosineKernel γ) x +
        Matrix.of fun i j : Fin d ↦ coordPartial D i x * coordPartial D j x := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      inducedMetricMatrix_conformal_gc_apply D γ hx i j (hD i) (hD j),
      inducedMetricMatrix_gaussianCosineKernel_apply γ hx i j]
  rw [hdecomp, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have h1 : 0 < D x ^ 2 *
      (star (⇑v) ⬝ᵥ (inducedMetricMatrix (gaussianCosineKernel γ) x *ᵥ ⇑v)) :=
    mul_pos (sq_pos_of_ne_zero hDx)
      (dotProduct_mulVec_inducedMetricMatrix_gaussianCosineKernel_pos_of_inner_eq_zero
        hγ hx hv horth)
  have h2 : 0 ≤ star (⇑v) ⬝ᵥ
      ((Matrix.of fun i j : Fin d ↦ coordPartial D i x * coordPartial D j x) *ᵥ ⇑v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_rankOneGrad fun i ↦ coordPartial D i x)).2 (⇑v)
  linarith

/-- Explicit Riemannian metric induced by the $D_{\mathrm{cos}}$-conformally modified Gaussian
Cosine kernel $\tilde{k}_{\mathrm{cos}}(x, y) = D_{\mathrm{cos}}(x) D_{\mathrm{cos}}(y)
k_{\mathrm{GC}}(\gamma, x, y)$ at any nonzero vector $x \ne 0$ with $\tau_s \ne 0$ and
$x_s \ne 0$. -/
theorem inducedMetricMatrix_conformal_gc_cosine_apply
    (sv : Finset ι) (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ)
    (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hτ : ∀ s ∈ sv, τ s ≠ 0) (hx_sv : ∀ s ∈ sv, x_sv s ≠ 0) (i j : Fin d) :
    inducedMetricMatrix
        (conformalKernel (cosineConformalFactor sv x_sv τ) (gaussianCosineKernel γ)) x i j =
      cosineConformalFactor sv x_sv τ x ^ 2 *
          ((γ / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2)) +
        (∑ s ∈ sv, (1 / τ s) *
            Real.exp (-(1 / τ s) * (1 - ⟪x, x_sv s⟫ / (‖x‖ * ‖x_sv s‖))) *
            (((x_sv s) i * ‖x‖ ^ 2 - x i * ⟪x, x_sv s⟫) / (‖x‖ ^ 3 * ‖x_sv s‖))) *
          (∑ s ∈ sv, (1 / τ s) *
            Real.exp (-(1 / τ s) * (1 - ⟪x, x_sv s⟫ / (‖x‖ * ‖x_sv s‖))) *
            (((x_sv s) j * ‖x‖ ^ 2 - x j * ⟪x, x_sv s⟫) / (‖x‖ ^ 3 * ‖x_sv s‖))) := by
  have hdiff : ∀ k : Fin d, DifferentiableAt ℝ
      (fun s : ℝ ↦ cosineConformalFactor sv x_sv τ (x + s • EuclideanSpace.single k 1)) 0 :=
    fun k ↦ (HasDerivAt.fun_sum fun s hs ↦
      hasDerivAt_cosineConformalTerm_coord_line (hτ s hs) hx (hx_sv s hs) k).differentiableAt
  rw [inducedMetricMatrix_conformal_gc_apply
      (cosineConformalFactor sv x_sv τ) γ hx i j (hdiff i) (hdiff j),
    coordPartial_cosineConformalFactor sv x_sv τ i hx hτ hx_sv,
    coordPartial_cosineConformalFactor sv x_sv τ j hx hτ hx_sv]

/-- Explicit Riemannian metric induced by the $D_{\mathrm{arc}}$-conformally modified Gaussian
Cosine kernel $\tilde{k}_{\mathrm{arc}}(x, y) = D_{\mathrm{arc}}(x) D_{\mathrm{arc}}(y)
k_{\mathrm{GC}}(\gamma, x, y)$ at any $x \ne 0$ satisfying $x_i > 0$, $x_j > 0$, and
$\tau_s \ne 0$, $(x_s)_i, (x_s)_j \ge 0$, $|\langle \sqrt{x}, \sqrt{x_s} \rangle| < 1$ for all
$s \in SV$. -/
theorem inducedMetricMatrix_conformal_gc_arccos_apply
    (sv : Finset ι) (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ)
    (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (i j : Fin d)
    (hxi : 0 < x i) (hxj : 0 < x j) (hτ : ∀ s ∈ sv, τ s ≠ 0)
    (hxs : ∀ s ∈ sv, 0 ≤ (x_sv s) i ∧ 0 ≤ (x_sv s) j ∧ |sqrtInner x (x_sv s)| < 1) :
    inducedMetricMatrix
        (conformalKernel (arccosConformalFactor sv x_sv τ) (gaussianCosineKernel γ)) x i j =
      arccosConformalFactor sv x_sv τ x ^ 2 *
          ((γ / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2)) +
        (∑ s ∈ sv, (1 / τ s) *
            Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s) *
            (1 / Real.sqrt (1 - sqrtInner x (x_sv s) ^ 2)) *
            (Real.sqrt ((x_sv s) i) / Real.sqrt (x i))) *
          (∑ s ∈ sv, (1 / τ s) *
            Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s) *
            (1 / Real.sqrt (1 - sqrtInner x (x_sv s) ^ 2)) *
            (Real.sqrt ((x_sv s) j) / Real.sqrt (x j))) := by
  have hdi : DifferentiableAt ℝ
      (fun s : ℝ ↦ arccosConformalFactor sv x_sv τ (x + s • EuclideanSpace.single i 1)) 0 :=
    (HasDerivAt.fun_sum fun s hs ↦
      hasDerivAt_arccosConformalTerm_coord_line (hτ s hs) x (x_sv s) i hxi
        (hxs s hs).1 (hxs s hs).2.2).differentiableAt
  have hdj : DifferentiableAt ℝ
      (fun t : ℝ ↦ arccosConformalFactor sv x_sv τ (x + t • EuclideanSpace.single j 1)) 0 :=
    (HasDerivAt.fun_sum fun s hs ↦
      hasDerivAt_arccosConformalTerm_coord_line (hτ s hs) x (x_sv s) j hxj
        (hxs s hs).2.1 (hxs s hs).2.2).differentiableAt
  rw [inducedMetricMatrix_conformal_gc_apply
      (arccosConformalFactor sv x_sv τ) γ hx i j hdi hdj,
    coordPartial_arccosConformalFactor sv x_sv τ i hxi hτ
      (fun s hs ↦ ⟨(hxs s hs).1, (hxs s hs).2.2⟩),
    coordPartial_arccosConformalFactor sv x_sv τ j hxj hτ
      (fun s hs ↦ ⟨(hxs s hs).2.1, (hxs s hs).2.2⟩)]

/-- Specialization of `inducedMetricMatrix_conformal_gc_arccos_apply` to the open
probability simplex `Convex.probSimplexInt (Fin d)`: if
$x \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$ is distinct from every support vector
$x_s \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$ and $\tau_s \ne 0$ ($s \in SV$),
then the induced Riemannian metric matrix of the $D_{\mathrm{arc}}$-GC kernel is given in closed
form by the simplex geodesic conformal derivative formula. -/
theorem inducedMetricMatrix_conformal_gc_arccos_apply_of_mem_probSimplex
    (sv : Finset ι) (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ)
    (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Convex.probSimplexInt (Fin d))
    (hτ : ∀ s ∈ sv, τ s ≠ 0)
    (hx_sv : ∀ s ∈ sv, x_sv s ∈ Convex.probSimplexInt (Fin d) ∧ x ≠ x_sv s) (i j : Fin d) :
    inducedMetricMatrix
        (conformalKernel (arccosConformalFactor sv x_sv τ) (gaussianCosineKernel γ)) x i j =
      arccosConformalFactor sv x_sv τ x ^ 2 *
          ((γ / ‖x‖ ^ 2) * ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2)) +
        (∑ s ∈ sv, (1 / τ s) *
            Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s) *
            (1 / Real.sqrt (1 - sqrtInner x (x_sv s) ^ 2)) *
            (Real.sqrt ((x_sv s) i) / Real.sqrt (x i))) *
          (∑ s ∈ sv, (1 / τ s) *
            Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s) *
            (1 / Real.sqrt (1 - sqrtInner x (x_sv s) ^ 2)) *
            (Real.sqrt ((x_sv s) j) / Real.sqrt (x j))) :=
  inducedMetricMatrix_conformal_gc_arccos_apply sv x_sv τ γ
    (probSimplexInt_ne_zero hx) i j (probSimplexInt_coord_pos hx i)
    (probSimplexInt_coord_pos hx j) hτ fun s hs ↦
      ⟨probSimplexInt_coord_nonneg (hx_sv s hs).1 i,
        probSimplexInt_coord_nonneg (hx_sv s hs).1 j,
        abs_sqrtInner_lt_one_of_mem_probSimplex_of_ne hx (hx_sv s hs).1 (hx_sv s hs).2⟩

end ConformalGCMetrics

/-! ### Sections 3.1, 3.2, 3.4, 3.5 & 4.1: Joint Text-Classification Conformal Pipeline Witness -/

section TextClassificationPipelineWitness

private theorem norm_unitNormMap_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖unitNormMap x - unitNormMap y‖ ^ 2 = 2 * (1 - cosineSimilarity x y) := by
  rw [norm_sub_sq_real, norm_unitNormMap hx, norm_unitNormMap hy,
    ← cosineSimilarity_eq_inner_unitNormMap]; ring

private theorem cosineSimilarity_lt_one_of_unitNormMap_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : unitNormMap x ≠ unitNormMap y) : cosineSimilarity x y < 1 := by
  have hpos : 0 < ‖unitNormMap x - unitNormMap y‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  rw [norm_unitNormMap_sub_sq hx hy] at hpos; linarith

private theorem smoothedIdf_le_div {N d : ℝ} (hd0 : 0 ≤ d) (hdN : d ≤ N) :
    smoothedIdf N d ≤ (N + 1) / (d + 1) := by
  rw [smoothedIdf_def]
  have hpos : 0 < (N + 1) / (d + 1) := div_pos (by linarith) (by linarith)
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem tfidfSimplexEmbedding_ne_and_unit_ne (N : ℝ) {df x y : EuclideanSpace ℝ (Fin 3)}
    (hdf0 : ∀ i : Fin 3, 0 ≤ df i) (hdfN : ∀ i : Fin 3, df i ≤ N)
    (hx : ∀ i : Fin 3, 0 < x i) (hy : ∀ i : Fin 3, 0 < y i)
    (hcross : x 0 * y 1 ≠ x 1 * y 0) :
    tfidfSimplexEmbedding N df x ≠ tfidfSimplexEmbedding N df y ∧
      unitNormMap (tfidfSimplexEmbedding N df x) ≠
        unitNormMap (tfidfSimplexEmbedding N df y) := by
  have hw0 : 0 < smoothedIdf N (df 0) := smoothedIdf_pos (hdf0 0) (hdfN 0)
  have hw1 : 0 < smoothedIdf N (df 1) := smoothedIdf_pos (hdf0 1) (hdfN 1)
  have hSx : 0 < ∑ k : Fin 3, x k * smoothedIdf N (df k) :=
    Finset.sum_pos (fun k _ ↦ tfidfWeight_pos (hdf0 k) (hdfN k) (hx k)) Finset.univ_nonempty
  have hSy : 0 < ∑ k : Fin 3, y k * smoothedIdf N (df k) :=
    Finset.sum_pos (fun k _ ↦ tfidfWeight_pos (hdf0 k) (hdfN k) (hy k)) Finset.univ_nonempty
  have hθx := tfidfSimplexEmbedding_mem_probSimplex hdf0 hdfN hx
  have hθy := tfidfSimplexEmbedding_mem_probSimplex hdf0 hdfN hy
  have hθcross :
      tfidfSimplexEmbedding N df x 0 * tfidfSimplexEmbedding N df y 1 ≠
        tfidfSimplexEmbedding N df x 1 * tfidfSimplexEmbedding N df y 0 := by
    simp only [tfidfSimplexEmbedding_apply]
    have hq_pos : 0 < smoothedIdf N (df 0) * smoothedIdf N (df 1) /
        ((∑ k : Fin 3, x k * smoothedIdf N (df k)) *
          (∑ k : Fin 3, y k * smoothedIdf N (df k))) :=
      div_pos (mul_pos hw0 hw1) (mul_pos hSx hSy)
    intro hEq
    have hmul : (x 0 * y 1 - x 1 * y 0) * (smoothedIdf N (df 0) * smoothedIdf N (df 1) /
        ((∑ k : Fin 3, x k * smoothedIdf N (df k)) *
          (∑ k : Fin 3, y k * smoothedIdf N (df k)))) = 0 := by
      have hsub : (x 0 * smoothedIdf N (df 0) / ∑ k : Fin 3, x k * smoothedIdf N (df k)) *
            (y 1 * smoothedIdf N (df 1) / ∑ k : Fin 3, y k * smoothedIdf N (df k)) -
          (x 1 * smoothedIdf N (df 1) / ∑ k : Fin 3, x k * smoothedIdf N (df k)) *
            (y 0 * smoothedIdf N (df 0) / ∑ k : Fin 3, y k * smoothedIdf N (df k)) = 0 :=
        sub_eq_zero.mpr hEq
      nlinarith [show (x 0 * y 1 - x 1 * y 0) *
          (smoothedIdf N (df 0) * smoothedIdf N (df 1) /
            ((∑ k : Fin 3, x k * smoothedIdf N (df k)) *
              (∑ k : Fin 3, y k * smoothedIdf N (df k)))) =
          (x 0 * smoothedIdf N (df 0) / ∑ k : Fin 3, x k * smoothedIdf N (df k)) *
            (y 1 * smoothedIdf N (df 1) / ∑ k : Fin 3, y k * smoothedIdf N (df k)) -
          (x 1 * smoothedIdf N (df 1) / ∑ k : Fin 3, x k * smoothedIdf N (df k)) *
            (y 0 * smoothedIdf N (df 0) / ∑ k : Fin 3, y k * smoothedIdf N (df k)) by ring]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact hcross (sub_eq_zero.mp h0)
    · exact hq_pos.ne' h0
  refine ⟨fun h ↦ hθcross (by rw [h, mul_comm]), fun h ↦ ?_⟩
  have h0 : unitNormMap (tfidfSimplexEmbedding N df x) 0 =
      unitNormMap (tfidfSimplexEmbedding N df y) 0 :=
    congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h) 0
  have h1 : unitNormMap (tfidfSimplexEmbedding N df x) 1 =
      unitNormMap (tfidfSimplexEmbedding N df y) 1 :=
    congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h) 1
  simp only [unitNormMap_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have hn1 : ‖tfidfSimplexEmbedding N df x‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (probSimplexInt_ne_zero hθx))
  have hn2 : ‖tfidfSimplexEmbedding N df y‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (probSimplexInt_ne_zero hθy))
  exact hθcross (mul_left_cancel₀ (mul_ne_zero hn1 hn2) (by
    calc ‖tfidfSimplexEmbedding N df x‖⁻¹ * ‖tfidfSimplexEmbedding N df y‖⁻¹ *
        (tfidfSimplexEmbedding N df x 0 * tfidfSimplexEmbedding N df y 1)
      _ = (‖tfidfSimplexEmbedding N df x‖⁻¹ * tfidfSimplexEmbedding N df x 0) *
          (‖tfidfSimplexEmbedding N df y‖⁻¹ * tfidfSimplexEmbedding N df y 1) := by ring
      _ = (‖tfidfSimplexEmbedding N df y‖⁻¹ * tfidfSimplexEmbedding N df y 0) *
          (‖tfidfSimplexEmbedding N df x‖⁻¹ * tfidfSimplexEmbedding N df x 1) := by rw [h0, h1]
      _ = ‖tfidfSimplexEmbedding N df x‖⁻¹ * ‖tfidfSimplexEmbedding N df y‖⁻¹ *
          (tfidfSimplexEmbedding N df x 1 * tfidfSimplexEmbedding N df y 0) := by ring))

private theorem cosineDistance_tfidfSimplex_le_of_bounds
    {N : ℝ} {df : EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ k : Fin 3, 1 ≤ smoothedIdf N (df k) ∧ smoothedIdf N (df k) ≤ 2)
    {a b c d : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hd : ∀ k, 0 < d k)
    (hpoly : (∑ k : Fin 3, a k * b k) ^ 2 * ((∑ k : Fin 3, c k ^ 2) * ∑ k : Fin 3, d k ^ 2) ≥
      256 * (∑ k : Fin 3, c k * d k) ^ 2 * ((∑ k : Fin 3, a k ^ 2) * ∑ k : Fin 3, b k ^ 2)) :
    cosineDistance (tfidfSimplexEmbedding N df a) (tfidfSimplexEmbedding N df b) ≤
      cosineDistance (tfidfSimplexEmbedding N df c) (tfidfSimplexEmbedding N df d) := by
  have hw_pos : ∀ k : Fin 3, 0 < smoothedIdf N (df k) := fun k ↦ by linarith [(hw k).1]
  have hcos_eq : ∀ u v : EuclideanSpace ℝ (Fin 3), (∀ k, 0 < u k) → (∀ k, 0 < v k) →
      cosineSimilarity (tfidfSimplexEmbedding N df u) (tfidfSimplexEmbedding N df v) =
        cosineSimilarity (tfidfVec N df u) (tfidfVec N df v) := by
    intro u v hu hv
    have hSu : 0 < ∑ k : Fin 3, u k * smoothedIdf N (df k) :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hu k) (hw_pos k)) Finset.univ_nonempty
    have hSv : 0 < ∑ k : Fin 3, v k * smoothedIdf N (df k) :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hv k) (hw_pos k)) Finset.univ_nonempty
    have heq : ∀ z : EuclideanSpace ℝ (Fin 3), tfidfSimplexEmbedding N df z =
        (∑ k : Fin 3, z k * smoothedIdf N (df k))⁻¹ • tfidfVec N df z := fun z ↦ by
      ext k; simp [tfidfSimplexEmbedding_apply, tfidfVec_apply, div_eq_inv_mul, mul_comm]
    rw [heq u, heq v, cosineSimilarity_smul_left (inv_pos.mpr hSu),
      cosineSimilarity_smul_right (inv_pos.mpr hSv)]
  rw [cosineDistance_eq_one_sub_cosineSimilarity, cosineDistance_eq_one_sub_cosineSimilarity,
    hcos_eq a b ha hb, hcos_eq c d hc hd]
  suffices hsim :
      cosineSimilarity (tfidfVec N df c) (tfidfVec N df d) ≤
        cosineSimilarity (tfidfVec N df a) (tfidfVec N df b) by linarith
  have hinner_ge : ∀ u v : EuclideanSpace ℝ (Fin 3), (∀ k, 0 < u k) → (∀ k, 0 < v k) →
      ∑ k : Fin 3, u k * v k ≤ ⟪tfidfVec N df u, tfidfVec N df v⟫ := fun u v hu hv ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [star_trivial, tfidfVec_apply]
    have hk1 : 1 ≤ smoothedIdf N (df k) ^ 2 := by nlinarith [(hw k).1]
    nlinarith [mul_pos (hu k) (hv k)]
  have hinner_le : ∀ u v : EuclideanSpace ℝ (Fin 3), (∀ k, 0 < u k) → (∀ k, 0 < v k) →
      ⟪tfidfVec N df u, tfidfVec N df v⟫ ≤ 4 * ∑ k : Fin 3, u k * v k := fun u v hu hv ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [star_trivial, tfidfVec_apply]
    have hk4 : smoothedIdf N (df k) ^ 2 ≤ 4 := by nlinarith [(hw k).1, (hw k).2]
    nlinarith [mul_pos (hu k) (hv k)]
  have hnorm_sq_ge : ∀ u : EuclideanSpace ℝ (Fin 3), (∀ k, 0 < u k) →
      ∑ k : Fin 3, u k ^ 2 ≤ ‖tfidfVec N df u‖ ^ 2 := fun u hu ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, tfidfVec_apply]
    have hk1 : 1 ≤ smoothedIdf N (df k) ^ 2 := by nlinarith [(hw k).1]
    nlinarith [sq_pos_of_pos (hu k)]
  have hnorm_sq_le : ∀ u : EuclideanSpace ℝ (Fin 3), (∀ k, 0 < u k) →
      ‖tfidfVec N df u‖ ^ 2 ≤ 4 * ∑ k : Fin 3, u k ^ 2 := fun u hu ↦ by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, tfidfVec_apply]
    have hk4 : smoothedIdf N (df k) ^ 2 ≤ 4 := by nlinarith [(hw k).1, (hw k).2]
    nlinarith [sq_pos_of_pos (hu k)]
  have hna : 0 < ‖tfidfVec N df a‖ := norm_pos_iff.mpr fun h ↦ by
    have h0 : tfidfVec N df a 0 = 0 := congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h) 0
    rw [tfidfVec_apply] at h0
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact (ha 0).ne' h'
    · exact (hw_pos 0).ne' h'
  have hnb : 0 < ‖tfidfVec N df b‖ := norm_pos_iff.mpr fun h ↦ by
    have h0 : tfidfVec N df b 0 = 0 := congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h) 0
    rw [tfidfVec_apply] at h0
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact (hb 0).ne' h'
    · exact (hw_pos 0).ne' h'
  have hnc : 0 < ‖tfidfVec N df c‖ := norm_pos_iff.mpr fun h ↦ by
    have h0 : tfidfVec N df c 0 = 0 := congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h) 0
    rw [tfidfVec_apply] at h0
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact (hc 0).ne' h'
    · exact (hw_pos 0).ne' h'
  have hnd : 0 < ‖tfidfVec N df d‖ := norm_pos_iff.mpr fun h ↦ by
    have h0 : tfidfVec N df d 0 = 0 := congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h) 0
    rw [tfidfVec_apply] at h0
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact (hd 0).ne' h'
    · exact (hw_pos 0).ne' h'
  have hsum_cd_pos : 0 < ∑ k : Fin 3, c k * d k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hc k) (hd k)) Finset.univ_nonempty
  have hsum_ab_pos : 0 < ∑ k : Fin 3, a k * b k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (ha k) (hb k)) Finset.univ_nonempty
  have hsum_sq_a : 0 < ∑ k : Fin 3, a k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (ha k)) Finset.univ_nonempty
  have hsum_sq_b : 0 < ∑ k : Fin 3, b k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hb k)) Finset.univ_nonempty
  have hsum_sq_c : 0 < ∑ k : Fin 3, c k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hc k)) Finset.univ_nonempty
  have hsum_sq_d : 0 < ∑ k : Fin 3, d k ^ 2 :=
    Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hd k)) Finset.univ_nonempty
  have hc_nonneg : 0 ≤ cosineSimilarity (tfidfVec N df c) (tfidfVec N df d) :=
    div_nonneg (le_trans (hsum_cd_pos.le) (hinner_ge c d hc hd)) (mul_pos hnc hnd).le
  have ha_nonneg : 0 ≤ cosineSimilarity (tfidfVec N df a) (tfidfVec N df b) :=
    div_nonneg (le_trans (hsum_ab_pos.le) (hinner_ge a b ha hb)) (mul_pos hna hnb).le
  rw [← sq_le_sq₀ hc_nonneg ha_nonneg, cosineSimilarity_apply, cosineSimilarity_apply,
    div_pow, div_pow, mul_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ⟪tfidfVec N df c, tfidfVec N df d⟫ ^ 2 ≤ (4 * ∑ k : Fin 3, c k * d k) ^ 2 :=
    pow_le_pow_left₀ (le_trans hsum_cd_pos.le (hinner_ge c d hc hd)) (hinner_le c d hc hd) 2
  have h2 : ‖tfidfVec N df a‖ ^ 2 * ‖tfidfVec N df b‖ ^ 2 ≤
      (4 * ∑ k : Fin 3, a k ^ 2) * (4 * ∑ k : Fin 3, b k ^ 2) :=
    mul_le_mul (hnorm_sq_le a ha) (hnorm_sq_le b hb) (by positivity) (by positivity)
  have h3 : (∑ k : Fin 3, a k * b k) ^ 2 ≤ ⟪tfidfVec N df a, tfidfVec N df b⟫ ^ 2 :=
    pow_le_pow_left₀ hsum_ab_pos.le (hinner_ge a b ha hb) 2
  have h4 : (∑ k : Fin 3, c k ^ 2) * (∑ k : Fin 3, d k ^ 2) ≤
      ‖tfidfVec N df c‖ ^ 2 * ‖tfidfVec N df d‖ ^ 2 :=
    mul_le_mul (hnorm_sq_ge c hc) (hnorm_sq_ge d hd) (by positivity) (by positivity)
  calc ⟪tfidfVec N df c, tfidfVec N df d⟫ ^ 2 * (‖tfidfVec N df a‖ ^ 2 * ‖tfidfVec N df b‖ ^ 2)
    _ ≤ (4 * ∑ k : Fin 3, c k * d k) ^ 2 *
        ((4 * ∑ k : Fin 3, a k ^ 2) * (4 * ∑ k : Fin 3, b k ^ 2)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 256 * (∑ k : Fin 3, c k * d k) ^ 2 *
        ((∑ k : Fin 3, a k ^ 2) * (∑ k : Fin 3, b k ^ 2)) := by ring
    _ ≤ (∑ k : Fin 3, a k * b k) ^ 2 * ((∑ k : Fin 3, c k ^ 2) * ∑ k : Fin 3, d k ^ 2) := hpoly
    _ ≤ ⟪tfidfVec N df a, tfidfVec N df b⟫ ^ 2 *
        (‖tfidfVec N df c‖ ^ 2 * ‖tfidfVec N df d‖ ^ 2) :=
      mul_le_mul h3 h4 (by positivity) (by positivity)

private theorem sphereGeodesicDist_tfidfSimplex_le_of_bounds
    {N : ℝ} {df : EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ k : Fin 3, 1 ≤ smoothedIdf N (df k) ∧ smoothedIdf N (df k) ≤ 2)
    {a b c d : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hd : ∀ k, 0 < d k)
    (hpoly : (∑ k : Fin 3, Real.sqrt (a k * b k)) ^ 2 *
        ((∑ k : Fin 3, c k) * ∑ k : Fin 3, d k) ≥
      16 * (∑ k : Fin 3, Real.sqrt (c k * d k)) ^ 2 *
        ((∑ k : Fin 3, a k) * ∑ k : Fin 3, b k)) :
    sphereGeodesicDist (tfidfSimplexEmbedding N df a) (tfidfSimplexEmbedding N df b) ≤
      sphereGeodesicDist (tfidfSimplexEmbedding N df c) (tfidfSimplexEmbedding N df d) := by
  have hw_pos : ∀ k : Fin 3, 0 < smoothedIdf N (df k) := fun k ↦ by linarith [(hw k).1]
  rw [sphereGeodesicDist_def, sphereGeodesicDist_def]
  suffices hsqrt : sqrtInner (tfidfSimplexEmbedding N df c) (tfidfSimplexEmbedding N df d) ≤
      sqrtInner (tfidfSimplexEmbedding N df a) (tfidfSimplexEmbedding N df b) by
    exact mul_le_mul_of_nonneg_left (Real.arccos_le_arccos hsqrt) (by norm_num)
  have hsi_eq : ∀ u v : EuclideanSpace ℝ (Fin 3), (∀ k, 0 < u k) → (∀ k, 0 < v k) →
      sqrtInner (tfidfSimplexEmbedding N df u) (tfidfSimplexEmbedding N df v) =
        (∑ k : Fin 3, Real.sqrt (u k * v k) * smoothedIdf N (df k)) /
          Real.sqrt ((∑ k : Fin 3, u k * smoothedIdf N (df k)) *
            (∑ k : Fin 3, v k * smoothedIdf N (df k))) := by
    intro u v hu hv
    have hSu : 0 < ∑ k : Fin 3, u k * smoothedIdf N (df k) :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hu k) (hw_pos k)) Finset.univ_nonempty
    have hSv : 0 < ∑ k : Fin 3, v k * smoothedIdf N (df k) :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hv k) (hw_pos k)) Finset.univ_nonempty
    rw [sqrtInner_def]
    simp_rw [tfidfSimplexEmbedding_apply]
    have hterm : ∀ k : Fin 3,
        Real.sqrt ((u k * smoothedIdf N (df k) / ∑ j : Fin 3, u j * smoothedIdf N (df j)) *
          (v k * smoothedIdf N (df k) / ∑ j : Fin 3, v j * smoothedIdf N (df j))) =
        Real.sqrt (u k * v k) * smoothedIdf N (df k) /
          Real.sqrt ((∑ j : Fin 3, u j * smoothedIdf N (df j)) *
            (∑ j : Fin 3, v j * smoothedIdf N (df j))) := fun k ↦ by
      rw [show (u k * smoothedIdf N (df k) / ∑ j : Fin 3, u j * smoothedIdf N (df j)) *
            (v k * smoothedIdf N (df k) / ∑ j : Fin 3, v j * smoothedIdf N (df j)) =
          ((u k * v k) * smoothedIdf N (df k) ^ 2) /
            ((∑ j : Fin 3, u j * smoothedIdf N (df j)) *
              (∑ j : Fin 3, v j * smoothedIdf N (df j))) by ring,
        Real.sqrt_div (mul_nonneg (mul_nonneg (hu k).le (hv k).le) (sq_nonneg _)),
        Real.sqrt_mul (mul_nonneg (hu k).le (hv k).le),
        Real.sqrt_sq (hw_pos k).le]
    simp_rw [hterm, ← Finset.sum_div]
  rw [hsi_eq c d hc hd, hsi_eq a b ha hb]
  have hS : ∀ u : EuclideanSpace ℝ (Fin 3), (∀ k, 0 < u k) →
      ∑ k : Fin 3, u k ≤ ∑ k : Fin 3, u k * smoothedIdf N (df k) ∧
        ∑ k : Fin 3, u k * smoothedIdf N (df k) ≤ 2 * ∑ k : Fin 3, u k := fun u hu ↦ by
    refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, ?_⟩
    · nlinarith [hu k, (hw k).1]
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_; nlinarith [hu k, (hw k).2]
  have hN : ∀ u v : EuclideanSpace ℝ (Fin 3), (∀ k, 0 < u k) → (∀ k, 0 < v k) →
      ∑ k : Fin 3, Real.sqrt (u k * v k) ≤
        ∑ k : Fin 3, Real.sqrt (u k * v k) * smoothedIdf N (df k) ∧
      ∑ k : Fin 3, Real.sqrt (u k * v k) * smoothedIdf N (df k) ≤
        2 * ∑ k : Fin 3, Real.sqrt (u k * v k) := fun u v hu hv ↦ by
    refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, ?_⟩
    · nlinarith [Real.sqrt_nonneg (u k * v k), (hw k).1]
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      nlinarith [Real.sqrt_nonneg (u k * v k), (hw k).2]
  have hSa : 0 < ∑ k : Fin 3, a k := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  have hSb : 0 < ∑ k : Fin 3, b k := Finset.sum_pos (fun k _ ↦ hb k) Finset.univ_nonempty
  have hSc : 0 < ∑ k : Fin 3, c k := Finset.sum_pos (fun k _ ↦ hc k) Finset.univ_nonempty
  have hSd : 0 < ∑ k : Fin 3, d k := Finset.sum_pos (fun k _ ↦ hd k) Finset.univ_nonempty
  have hSaw : 0 < ∑ k : Fin 3, a k * smoothedIdf N (df k) := lt_of_lt_of_le hSa (hS a ha).1
  have hSbw : 0 < ∑ k : Fin 3, b k * smoothedIdf N (df k) := lt_of_lt_of_le hSb (hS b hb).1
  have hScw : 0 < ∑ k : Fin 3, c k * smoothedIdf N (df k) := lt_of_lt_of_le hSc (hS c hc).1
  have hSdw : 0 < ∑ k : Fin 3, d k * smoothedIdf N (df k) := lt_of_lt_of_le hSd (hS d hd).1
  have hcd_nonneg : 0 ≤ (∑ k : Fin 3, Real.sqrt (c k * d k) * smoothedIdf N (df k)) /
      Real.sqrt ((∑ k : Fin 3, c k * smoothedIdf N (df k)) *
        (∑ k : Fin 3, d k * smoothedIdf N (df k))) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hw_pos k).le)
      (Real.sqrt_nonneg _)
  have hab_nonneg : 0 ≤ (∑ k : Fin 3, Real.sqrt (a k * b k) * smoothedIdf N (df k)) /
      Real.sqrt ((∑ k : Fin 3, a k * smoothedIdf N (df k)) *
        (∑ k : Fin 3, b k * smoothedIdf N (df k))) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hw_pos k).le)
      (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ hcd_nonneg hab_nonneg, div_pow, div_pow,
    Real.sq_sqrt (mul_pos hScw hSdw).le, Real.sq_sqrt (mul_pos hSaw hSbw).le,
    div_le_div_iff₀ (mul_pos hScw hSdw) (mul_pos hSaw hSbw)]
  have hNcd_le : (∑ k : Fin 3, Real.sqrt (c k * d k) * smoothedIdf N (df k)) ^ 2 ≤
      (2 * ∑ k : Fin 3, Real.sqrt (c k * d k)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hw_pos k).le)
      (hN c d hc hd).2 2
  have hNab_ge : (∑ k : Fin 3, Real.sqrt (a k * b k)) ^ 2 ≤
      (∑ k : Fin 3, Real.sqrt (a k * b k) * smoothedIdf N (df k)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _) (hN a b ha hb).1 2
  have hSab_le : (∑ k : Fin 3, a k * smoothedIdf N (df k)) *
        (∑ k : Fin 3, b k * smoothedIdf N (df k)) ≤
      (2 * ∑ k : Fin 3, a k) * (2 * ∑ k : Fin 3, b k) :=
    mul_le_mul (hS a ha).2 (hS b hb).2 hSbw.le (by positivity)
  have hScd_ge : (∑ k : Fin 3, c k) * (∑ k : Fin 3, d k) ≤
      (∑ k : Fin 3, c k * smoothedIdf N (df k)) * (∑ k : Fin 3, d k * smoothedIdf N (df k)) :=
    mul_le_mul (hS c hc).1 (hS d hd).1 hSd.le hScw.le
  calc (∑ k : Fin 3, Real.sqrt (c k * d k) * smoothedIdf N (df k)) ^ 2 *
        ((∑ k : Fin 3, a k * smoothedIdf N (df k)) * (∑ k : Fin 3, b k * smoothedIdf N (df k)))
    _ ≤ (2 * ∑ k : Fin 3, Real.sqrt (c k * d k)) ^ 2 *
        ((2 * ∑ k : Fin 3, a k) * (2 * ∑ k : Fin 3, b k)) :=
      mul_le_mul hNcd_le hSab_le (by positivity) (by positivity)
    _ = 16 * (∑ k : Fin 3, Real.sqrt (c k * d k)) ^ 2 * ((∑ k : Fin 3, a k) * ∑ k : Fin 3, b k) :=
      by ring
    _ ≤ (∑ k : Fin 3, Real.sqrt (a k * b k)) ^ 2 * ((∑ k : Fin 3, c k) * ∑ k : Fin 3, d k) := hpoly
    _ ≤ (∑ k : Fin 3, Real.sqrt (a k * b k) * smoothedIdf N (df k)) ^ 2 *
        ((∑ k : Fin 3, c k * smoothedIdf N (df k)) * (∑ k : Fin 3, d k * smoothedIdf N (df k))) :=
      mul_le_mul hNab_ge hScd_ge (by positivity) (by positivity)

/-- End-to-end witness on a 3-word vocabulary ($d = 3$, $\mathcal{P}_2 \subset \mathbb{R}^3$) with
corpus size $N = 10$, document frequencies $\mathrm{df} = (5, 7, 9)$, five distinct positive
support-vector documents ($|SV| = 5$, $M = 3$), and an additional distinct simplex test document
$\theta_{\mathrm{test}} \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ 3)$, certifying
simultaneously that:
1. all five support-vector $L^1$ TF-IDF embeddings $x_s$ ($s \in \mathrm{Fin}\ 5$) and the test
   document $\theta_{\mathrm{test}}$ lie in `Convex.probSimplexInt (Fin 3)`, are pairwise distinct,
   and satisfy $|\langle \sqrt{\theta_{\mathrm{test}}}, \sqrt{x_s} \rangle| < 1$ for every
   $s \in SV$;
2. the per-support-vector $M$-nearest neighborhood assignment `nearestSV : Fin 5 → Finset (Fin 5)`
   satisfies `IsNearestSVSubset` (each neighborhood has cardinality $M = 3$ in $SV \setminus \{s\}$
   with every selected neighbor strictly closer than the excluded support vector) for **both**
   `cosineDistance` and `sphereGeodesicDist`, yielding strictly positive bandwidths
   $\tau_{\mathrm{cos}}(s) > 0$ and $\tau_{\mathrm{arc}}(s) > 0$ and strictly positive conformal
   factors $D_{\mathrm{cos}}(\theta_{\mathrm{test}}) > 0$ and
   $D_{\mathrm{arc}}(\theta_{\mathrm{test}}) > 0$;
3. for $\gamma = 1 / 10 > 0$, the Gaussian Cosine kernel, $D_{\mathrm{cos}}$-GC, and
   $D_{\mathrm{arc}}$-GC are valid Mercer kernels on `Convex.probSimplexInt (Fin 3)`, the
   closed-form induced Riemannian metric formula
   `inducedMetricMatrix_conformal_gc_arccos_apply_of_mem_probSimplex` holds at
   $\theta_{\mathrm{test}}$, the induced conformal metrics of both $D_{\mathrm{cos}}$-GC and
   $D_{\mathrm{arc}}$-GC at $\theta_{\mathrm{test}}$ are positive semidefinite, and both metrics are
   strictly positive on the nonzero tangent vector $v \perp \theta_{\mathrm{test}}$. -/
theorem textClassification_conformal_pipeline_witness : let N : ℝ := 10
    let df : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![5, 7, 9]
    let doc₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 10000]
    let doc₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![36, 1, 1600]
    let doc₂ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![36, 4, 1600]
    let doc₃ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![36, 9, 1600]
    let doc₄ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![10000, 1, 1]
    let docTest : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![4, 9, 100]
    let docs : Fin 5 → EuclideanSpace ℝ (Fin 3) := ![doc₀, doc₁, doc₂, doc₃, doc₄]
    let sv : Finset (Fin 5) := Finset.univ
    let x_sv : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun s ↦ tfidfSimplexEmbedding N df (docs s)
    let θ_test : EuclideanSpace ℝ (Fin 3) := tfidfSimplexEmbedding N df docTest
    let M : ℕ := 3
    let nearestSV : Fin 5 → Finset (Fin 5) := fun s ↦ match s with
      | 0 => {1, 2, 3}
      | 1 => {0, 2, 3}
      | 2 => {0, 1, 3}
      | 3 => {0, 1, 2}
      | 4 => {1, 2, 3}
    let τ_cos : Fin 5 → ℝ := cosineConformalTau M nearestSV x_sv
    let τ_arc : Fin 5 → ℝ := arccosConformalTau M nearestSV x_sv
    let γ : ℝ := 1 / 10
    let v : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![θ_test 1, -θ_test 0, 0]
    (∀ s : Fin 5, x_sv s ∈ Convex.probSimplexInt (Fin 3)) ∧
    θ_test ∈ Convex.probSimplexInt (Fin 3) ∧
    Function.Injective x_sv ∧
    (∀ s : Fin 5, θ_test ≠ x_sv s ∧ |sqrtInner θ_test (x_sv s)| < 1) ∧
    IsNearestSVSubset cosineDistance sv M x_sv nearestSV ∧
    IsNearestSVSubset sphereGeodesicDist sv M x_sv nearestSV ∧
    (∀ s : Fin 5, 0 < τ_cos s) ∧ (∀ s : Fin 5, 0 < τ_arc s) ∧
    0 < cosineConformalFactor sv x_sv τ_cos θ_test ∧
    0 < arccosConformalFactor sv x_sv τ_arc θ_test ∧
    IsMercerKernelOn (Convex.probSimplexInt (Fin 3)) (gaussianCosineKernel γ) ∧
    IsMercerKernelOn (Convex.probSimplexInt (Fin 3))
      (conformalKernel (cosineConformalFactor sv x_sv τ_cos) (gaussianCosineKernel γ)) ∧
    IsMercerKernelOn (Convex.probSimplexInt (Fin 3))
      (conformalKernel (arccosConformalFactor sv x_sv τ_arc) (gaussianCosineKernel γ)) ∧
    (∀ i j : Fin 3, inducedMetricMatrix
        (conformalKernel (arccosConformalFactor sv x_sv τ_arc) (gaussianCosineKernel γ))
        θ_test i j =
      arccosConformalFactor sv x_sv τ_arc θ_test ^ 2 *
          ((γ / ‖θ_test‖ ^ 2) *
            ((if i = j then 1 else 0) - θ_test i * θ_test j / ‖θ_test‖ ^ 2)) +
        (∑ s ∈ sv, (1 / τ_arc s) *
            Real.exp (-(2 * Real.arccos (sqrtInner θ_test (x_sv s))) / τ_arc s) *
            (1 / Real.sqrt (1 - sqrtInner θ_test (x_sv s) ^ 2)) *
            (Real.sqrt ((x_sv s) i) / Real.sqrt (θ_test i))) *
          (∑ s ∈ sv, (1 / τ_arc s) *
            Real.exp (-(2 * Real.arccos (sqrtInner θ_test (x_sv s))) / τ_arc s) *
            (1 / Real.sqrt (1 - sqrtInner θ_test (x_sv s) ^ 2)) *
            (Real.sqrt ((x_sv s) j) / Real.sqrt (θ_test j)))) ∧
    (inducedMetricMatrix
      (conformalKernel (cosineConformalFactor sv x_sv τ_cos) (gaussianCosineKernel γ))
      θ_test).PosSemidef ∧
    (inducedMetricMatrix
      (conformalKernel (arccosConformalFactor sv x_sv τ_arc) (gaussianCosineKernel γ))
      θ_test).PosSemidef ∧
    v ≠ 0 ∧ ⟪θ_test, v⟫ = 0 ∧
    0 < star (⇑v) ⬝ᵥ (inducedMetricMatrix
      (conformalKernel (cosineConformalFactor sv x_sv τ_cos) (gaussianCosineKernel γ))
      θ_test *ᵥ ⇑v) ∧
    0 < star (⇑v) ⬝ᵥ (inducedMetricMatrix
      (conformalKernel (arccosConformalFactor sv x_sv τ_arc) (gaussianCosineKernel γ))
      θ_test *ᵥ ⇑v) := by
  intro N df doc₀ doc₁ doc₂ doc₃ doc₄ docTest docs sv x_sv θ_test M nearestSV τ_cos τ_arc γ v
  have hdf_nonneg : ∀ i : Fin 3, 0 ≤ df i := fun i ↦ by fin_cases i <;> simp [df]
  have hdf_le : ∀ i : Fin 3, df i ≤ N := fun i ↦ by fin_cases i <;> simp [df, N] <;> norm_num
  have hdocs_pos : ∀ s : Fin 5, ∀ i : Fin 3, 0 < (docs s) i := fun s i ↦ by
    fin_cases s <;> fin_cases i <;> simp [docs, doc₀, doc₁, doc₂, doc₃, doc₄]
  have hdocTest_pos : ∀ i : Fin 3, 0 < docTest i := fun i ↦ by
    fin_cases i <;> simp [docTest]
  have hx_sv_mem : ∀ s : Fin 5, x_sv s ∈ Convex.probSimplexInt (Fin 3) := fun s ↦
    tfidfSimplexEmbedding_mem_probSimplex hdf_nonneg hdf_le (hdocs_pos s)
  have hθ_test : θ_test ∈ Convex.probSimplexInt (Fin 3) :=
    tfidfSimplexEmbedding_mem_probSimplex hdf_nonneg hdf_le hdocTest_pos
  have hw_bounds : ∀ k : Fin 3, 1 ≤ smoothedIdf N (df k) ∧ smoothedIdf N (df k) ≤ 2 := fun k ↦ by
    refine ⟨one_le_smoothedIdf (hdf_nonneg k) (hdf_le k), ?_⟩
    have hle := smoothedIdf_le_div (hdf_nonneg k) (hdf_le k)
    fin_cases k <;> simp only [df, N, WithLp.equiv_symm_apply] at hle ⊢ <;> norm_num at hle ⊢ <;>
      linarith
  have hinj_and_unit : ∀ s₁ s₂ : Fin 5, s₁ ≠ s₂ →
      x_sv s₁ ≠ x_sv s₂ ∧ unitNormMap (x_sv s₁) ≠ unitNormMap (x_sv s₂) :=
    fun s₁ s₂ hne ↦ by
      refine tfidfSimplexEmbedding_ne_and_unit_ne N hdf_nonneg hdf_le
        (hdocs_pos s₁) (hdocs_pos s₂) ?_
      fin_cases s₁ <;> fin_cases s₂ <;> simp [docs, doc₀, doc₁, doc₂, doc₃, doc₄] at hne ⊢ <;>
        norm_num
  have hinj : Function.Injective x_sv := fun s₁ s₂ hEq ↦ by
    by_contra hne
    exact (hinj_and_unit s₁ s₂ hne).1 hEq
  have htest_ne : ∀ s : Fin 5, θ_test ≠ x_sv s ∧ |sqrtInner θ_test (x_sv s)| < 1 := fun s ↦ by
    have hne : θ_test ≠ x_sv s :=
      (tfidfSimplexEmbedding_ne_and_unit_ne N hdf_nonneg hdf_le hdocTest_pos (hdocs_pos s) (by
        fin_cases s <;> simp [docs, doc₀, doc₁, doc₂, doc₃, doc₄, docTest] <;> norm_num)).1
    exact ⟨hne, abs_sqrtInner_lt_one_of_mem_probSimplex_of_ne hθ_test (hx_sv_mem s) hne⟩
  have hsim_lt : ∀ j ∈ sv, ∀ k ∈ sv, j ≠ k → cosineSimilarity (x_sv j) (x_sv k) < 1 :=
    fun j _ k _ hjk ↦ cosineSimilarity_lt_one_of_unitNormMap_ne
      (probSimplexInt_ne_zero (hx_sv_mem j)) (probSimplexInt_ne_zero (hx_sv_mem k))
      (hinj_and_unit j k hjk).2
  have hcos_near : IsNearestSVSubset cosineDistance sv M x_sv nearestSV := by
    intro s _
    fin_cases s
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk4 : k = 4 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk4
      fin_cases j
      · simp [nearestSV] at hj
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 0) (hdocs_pos 1)
          (hdocs_pos 0) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 0) (hdocs_pos 2)
          (hdocs_pos 0) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 0) (hdocs_pos 3)
          (hdocs_pos 0) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · simp [nearestSV] at hj
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk4 : k = 4 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk4
      fin_cases j
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 1) (hdocs_pos 0)
          (hdocs_pos 1) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · simp [nearestSV] at hj
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 1) (hdocs_pos 2)
          (hdocs_pos 1) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 1) (hdocs_pos 3)
          (hdocs_pos 1) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · simp [nearestSV] at hj
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk4 : k = 4 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk4
      fin_cases j
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 2) (hdocs_pos 0)
          (hdocs_pos 2) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 2) (hdocs_pos 1)
          (hdocs_pos 2) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · simp [nearestSV] at hj
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 2) (hdocs_pos 3)
          (hdocs_pos 2) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · simp [nearestSV] at hj
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk4 : k = 4 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk4
      fin_cases j
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 3) (hdocs_pos 0)
          (hdocs_pos 3) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 3) (hdocs_pos 1)
          (hdocs_pos 3) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 3) (hdocs_pos 2)
          (hdocs_pos 3) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · simp [nearestSV] at hj
      · simp [nearestSV] at hj
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk0 : k = 0 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk0
      fin_cases j
      · simp [nearestSV] at hj
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 4) (hdocs_pos 1)
          (hdocs_pos 4) (hdocs_pos 0) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 4) (hdocs_pos 2)
          (hdocs_pos 4) (hdocs_pos 0) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · exact cosineDistance_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 4) (hdocs_pos 3)
          (hdocs_pos 4) (hdocs_pos 0) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄]; norm_num)
      · simp [nearestSV] at hj
  have hsq :
      Real.sqrt (4 : ℝ) = 2 ∧ Real.sqrt (9 : ℝ) = 3 ∧ Real.sqrt (36 : ℝ) = 6 ∧
        Real.sqrt (1600 : ℝ) = 40 ∧ Real.sqrt (10000 : ℝ) = 100 := by
    refine ⟨(Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  have harc_near : IsNearestSVSubset sphereGeodesicDist sv M x_sv nearestSV := by
    intro s _
    fin_cases s
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk4 : k = 4 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk4
      fin_cases j
      · simp [nearestSV] at hj
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 0) (hdocs_pos 1)
          (hdocs_pos 0) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 0) (hdocs_pos 2)
          (hdocs_pos 0) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 0) (hdocs_pos 3)
          (hdocs_pos 0) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · simp [nearestSV] at hj
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk4 : k = 4 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk4
      fin_cases j
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 1) (hdocs_pos 0)
          (hdocs_pos 1) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · simp [nearestSV] at hj
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 1) (hdocs_pos 2)
          (hdocs_pos 1) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 1) (hdocs_pos 3)
          (hdocs_pos 1) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · simp [nearestSV] at hj
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk4 : k = 4 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk4
      fin_cases j
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 2) (hdocs_pos 0)
          (hdocs_pos 2) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 2) (hdocs_pos 1)
          (hdocs_pos 2) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · simp [nearestSV] at hj
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 2) (hdocs_pos 3)
          (hdocs_pos 2) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · simp [nearestSV] at hj
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk4 : k = 4 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk4
      fin_cases j
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 3) (hdocs_pos 0)
          (hdocs_pos 3) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 3) (hdocs_pos 1)
          (hdocs_pos 3) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 3) (hdocs_pos 2)
          (hdocs_pos 3) (hdocs_pos 4) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · simp [nearestSV] at hj
      · simp [nearestSV] at hj
    · refine ⟨by decide, by decide, by decide, fun j hj k hk hks hkn ↦ ?_⟩
      have hk0 : k = 0 := by
        fin_cases k <;> simp [nearestSV] at hk hks hkn ⊢
      subst hk0
      fin_cases j
      · simp [nearestSV] at hj
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 4) (hdocs_pos 1)
          (hdocs_pos 4) (hdocs_pos 0) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 4) (hdocs_pos 2)
          (hdocs_pos 4) (hdocs_pos 0) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · exact sphereGeodesicDist_tfidfSimplex_le_of_bounds hw_bounds (hdocs_pos 4) (hdocs_pos 3)
          (hdocs_pos 4) (hdocs_pos 0) (by
            simp [Fin.sum_univ_three, docs, doc₀, doc₁, doc₂, doc₃, doc₄, hsq]; norm_num)
      · simp [nearestSV] at hj
  have hτ_cos : ∀ s : Fin 5, 0 < τ_cos s := fun s ↦
    hcos_near.cosineConformalTau_pos (by decide : 0 < M)
      (fun j _ ↦ probSimplexInt_ne_zero (hx_sv_mem j)) hsim_lt (Finset.mem_univ s)
  have hτ_arc : ∀ s : Fin 5, 0 < τ_arc s := fun s ↦
    harc_near.arccosConformalTau_pos (by decide : 0 < M) (fun j _ ↦ hx_sv_mem j)
      (fun a _ b _ hEq ↦ hinj hEq) (Finset.mem_univ s)
  have hγ : 0 < γ := by norm_num [γ]
  have hDcos_pos : 0 < cosineConformalFactor sv x_sv τ_cos θ_test :=
    cosineConformalFactor_pos Finset.univ_nonempty x_sv τ_cos θ_test
  have hDarc_pos : 0 < arccosConformalFactor sv x_sv τ_arc θ_test :=
    arccosConformalFactor_pos Finset.univ_nonempty x_sv τ_arc θ_test
  have hdiff_cos : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun s : ℝ ↦ cosineConformalFactor sv x_sv τ_cos
        (θ_test + s • EuclideanSpace.single k 1)) 0 :=
    fun k ↦ (HasDerivAt.fun_sum fun s _ ↦
      hasDerivAt_cosineConformalTerm_coord_line (hτ_cos s).ne'
        (probSimplexInt_ne_zero hθ_test) (probSimplexInt_ne_zero (hx_sv_mem s)) k).differentiableAt
  have hdiff_arc : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun s : ℝ ↦ arccosConformalFactor sv x_sv τ_arc
        (θ_test + s • EuclideanSpace.single k 1)) 0 :=
    fun k ↦ (HasDerivAt.fun_sum fun s _ ↦
      hasDerivAt_arccosConformalTerm_coord_line (hτ_arc s).ne' θ_test (x_sv s) k
        (probSimplexInt_coord_pos hθ_test k)
        (probSimplexInt_coord_nonneg (hx_sv_mem s) k)
        (htest_ne s).2).differentiableAt
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hv0_coord : v 0 = 0 := congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) hv0) 0
    simp only [v, WithLp.equiv_symm_apply, Matrix.cons_val_zero] at hv0_coord
    exact (probSimplexInt_coord_pos hθ_test 1).ne' hv0_coord
  have hv_orth : ⟪θ_test, v⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, v, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  refine ⟨hx_sv_mem, hθ_test, hinj, htest_ne, hcos_near, harc_near, hτ_cos, hτ_arc,
    hDcos_pos, hDarc_pos,
    isMercerKernelOn_gaussianCosineKernel hγ (Convex.probSimplexInt (Fin 3)),
    isMercerKernelOn_conformal_gaussianCosineKernel_cosine hγ
      (Convex.probSimplexInt (Fin 3)) sv x_sv τ_cos,
    isMercerKernelOn_conformal_gaussianCosineKernel_arccos hγ
      (Convex.probSimplexInt (Fin 3)) sv x_sv τ_arc,
    fun i j ↦ inducedMetricMatrix_conformal_gc_arccos_apply_of_mem_probSimplex sv x_sv τ_arc γ
      hθ_test (fun s _ ↦ (hτ_arc s).ne') (fun s _ ↦ ⟨hx_sv_mem s, (htest_ne s).1⟩) i j,
    posSemidef_inducedMetricMatrix_conformal_gc
      (cosineConformalFactor sv x_sv τ_cos) hγ.le (probSimplexInt_ne_zero hθ_test) hdiff_cos,
    posSemidef_inducedMetricMatrix_conformal_gc
      (arccosConformalFactor sv x_sv τ_arc) hγ.le (probSimplexInt_ne_zero hθ_test) hdiff_arc,
    hv_ne, hv_orth,
    dotProduct_mulVec_conformal_gc_pos_of_inner_eq_zero
      (cosineConformalFactor sv x_sv τ_cos) hγ (probSimplexInt_ne_zero hθ_test)
      hDcos_pos.ne' hv_ne hv_orth hdiff_cos,
    dotProduct_mulVec_conformal_gc_pos_of_inner_eq_zero
      (arccosConformalFactor sv x_sv τ_arc) hγ (probSimplexInt_ne_zero hθ_test)
      hDarc_pos.ne' hv_ne hv_orth hdiff_arc⟩

end TextClassificationPipelineWitness

end

end Papers.arxiv_2406_00499
