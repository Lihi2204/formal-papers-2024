module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02551.LagrangeLebesgue
public import Papers.arxiv_2412_02551.SizingAndRajan
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Roughness Functional, Mesh Equivalence, and Upper Bounds

This module formalizes under standard Lean axioms the edge/roughness functionals, gradient and
vector-field $L^2$ norms, mesh equivalence theorem, and sizing/Rajan upper bounds of
`arXiv:2412.02551v1`:

1. **Functionals and $L^2$ norms**: `edgeFunctional` ($\Psi_{\mathcal{T}}(\boldsymbol{f})$),
   `roughnessFunctional` ($\Psi_{\mathcal{T}}(\nabla v)$), `vecL2Norm`
   ($\|\boldsymbol{f}\|_{L_2(\Omega)}$), and `meshGradNorm` ($\|\nabla v\|_{L_2(\Omega)}$),
   together with nonnegativity, squared representations, and `meshGradNorm_eq_vecL2Norm_gradOn`.
2. **Simplex cofactor/altitude geometry and roughness-norm equivalence**: the pointwise lower bound
   `min_coord_sum_edge_sq_mul_inner_le_sum_abs_inner_sq`, the simplex cofactor-adjugate altitude
   lower bound `simplex_altitude_sq_le_sum_edge_coord_sq`, the pointwise Cauchy–Schwarz upper
   bound `sum_abs_inner_sq_le_inner_mul_sum_edge_sq`, and the two-sided norm equivalence
   `edgeFunctional_equivalence` and `roughnessFunctional_equivalence` with constants $C_1, C_2$.
3. **Sizing and Rajan upper bounds**: upper bounds of `edgeFunctional` and `roughnessFunctional` in
   terms of $C_3 \sqrt{\Theta} \|\cdot\|_{L_\infty(\Omega)}$
   (`edgeFunctional_le_sizingConst_mul_sqrt_rajan`,
   `roughnessFunctional_le_sizingConst_mul_sqrt_rajan`)
   and the resulting $L^2$ norm upper bounds divided by $C_1$
   (`vecL2Norm_le_sizingConst_mul_sqrt_rajan_div_sliverConst`,
   `meshGradNorm_le_sizingConst_mul_sqrt_rajan_div_sliverConst`).

## Main declarations

* `Papers.«arxiv-2412.02551».edgeFunctional`, `Papers.«arxiv-2412.02551».roughnessFunctional`,
  `Papers.«arxiv-2412.02551».vecL2Norm`, `Papers.«arxiv-2412.02551».meshGradNorm`,
  `Papers.«arxiv-2412.02551».meshGradNorm_eq_vecL2Norm_gradOn`.
* `Papers.«arxiv-2412.02551».min_coord_sum_edge_sq_mul_inner_le_sum_abs_inner_sq`,
  `Papers.«arxiv-2412.02551».simplex_altitude_sq_le_sum_edge_coord_sq`,
  `Papers.«arxiv-2412.02551».sum_abs_inner_sq_le_inner_mul_sum_edge_sq`,
  `Papers.«arxiv-2412.02551».edgeFunctional_equivalence`,
  `Papers.«arxiv-2412.02551».roughnessFunctional_equivalence`.
* `Papers.«arxiv-2412.02551».edgeFunctional_le_sizingConst_mul_sqrt_rajan`,
  `Papers.«arxiv-2412.02551».roughnessFunctional_le_sizingConst_mul_sqrt_rajan`,
  `Papers.«arxiv-2412.02551».vecL2Norm_le_sizingConst_mul_sqrt_rajan_div_sliverConst`,
  `Papers.«arxiv-2412.02551».meshGradNorm_le_sizingConst_mul_sqrt_rajan_div_sliverConst`.

## Source correspondence

* `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`):
  * Subsection `\label{isotropic_theory_section}`: Definition `\label{isotropic_functional}`
    (`roughnessFunctional`), Definition `\label{isotropic_gradient_norm}` (`meshGradNorm`),
    Theorem `\label{functional_equivalence_lemma}` (`roughnessFunctional_equivalence`),
    Lemma `\label{iso_upper_bound_lemma}` (`roughnessFunctional_le_sizingConst_mul_sqrt_rajan`),
    and Corollary `\label{lemma_upper_bound_isotropic_gradient_norm}`
    (`meshGradNorm_le_sizingConst_mul_sqrt_rajan_div_sliverConst`).
  * Section `\label{vector_section}`: Definition `\label{edge_functional}`
    (`edgeFunctional`) and vector-field counterparts (`edgeFunctional_equivalence`,
    `edgeFunctional_le_sizingConst_mul_sqrt_rajan`,
    `vecL2Norm_le_sizingConst_mul_sqrt_rajan_div_sliverConst`).
  * Appendix `\label{functional_equivalence_lemma_proof}` and `\label{iso_upper_bound_lemma_proof}`:
    cofactor/altitude derivation and sizing-function diameter bound.
-/

@[expose] public section

namespace Papers.arxiv_2412_02551

open Filter Function MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Edge Functional, Roughness Functional, and $L^2$ Norms -/

/-- Edge functional $\Psi_{\mathcal{T}}(\boldsymbol{f})$ of a vector field $\boldsymbol{f}$ over
a simplicial mesh $\mathcal{T}$ with element length scales $h_K$. -/
noncomputable def edgeFunctional {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ K ∈ T, (1 / (h K) ^ 2) *
    ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
      ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2)

/-- Definitional unfolding of `edgeFunctional`. -/
theorem edgeFunctional_def {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    edgeFunctional T h f =
      Real.sqrt (∑ K ∈ T, (1 / (h K) ^ 2) *
        ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2) := rfl

/-- `edgeFunctional` is always nonnegative. -/
theorem edgeFunctional_nonneg {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ edgeFunctional T h f := Real.sqrt_nonneg _

/-- Squared formula for `edgeFunctional`. -/
theorem edgeFunctional_sq {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (edgeFunctional T h f) ^ 2 =
      ∑ K ∈ T, (1 / (h K) ^ 2) *
        ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2 := by
  rw [edgeFunctional_def, Real.sq_sqrt]
  refine Finset.sum_nonneg fun K _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ ?_)
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Roughness functional $\Psi_{\mathcal{T}}(\nabla v)$ of a scalar function $v$ over $\Omega$. -/
noncomputable def roughnessFunctional {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  edgeFunctional T h (gradOn Ω v)

/-- Definitional unfolding of `roughnessFunctional`. -/
theorem roughnessFunctional_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    roughnessFunctional Ω T h v = edgeFunctional T h (gradOn Ω v) := rfl

/-- Identification of `roughnessFunctional` with `edgeFunctional` applied to `gradOn Ω v`. -/
theorem roughnessFunctional_eq_edgeFunctional {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    roughnessFunctional Ω T h v = edgeFunctional T h (gradOn Ω v) := rfl

/-- `roughnessFunctional` is always nonnegative. -/
theorem roughnessFunctional_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ roughnessFunctional Ω T h v := edgeFunctional_nonneg T h (gradOn Ω v)

/-- Squared formula for `roughnessFunctional`. -/
theorem roughnessFunctional_sq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (h : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    (roughnessFunctional Ω T h v) ^ 2 = (edgeFunctional T h (gradOn Ω v)) ^ 2 := rfl

/-- Euclidean $L^2$ norm $\|\boldsymbol{f}\|_{L_2(\Omega)} = (\int_\Omega \boldsymbol{f}\cdot
\boldsymbol{f}\,dV)^{1/2}$ of a vector field $\boldsymbol{f}$ over $\Omega$. -/
noncomputable def vecL2Norm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∫ x in Ω, ⟪f x, f x⟫)

/-- Definitional unfolding of `vecL2Norm`. -/
theorem vecL2Norm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vecL2Norm Ω f = Real.sqrt (∫ x in Ω, ⟪f x, f x⟫) := rfl

/-- `vecL2Norm` is always nonnegative. -/
theorem vecL2Norm_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ vecL2Norm Ω f := Real.sqrt_nonneg _

/-- Squared formula for `vecL2Norm`. -/
theorem vecL2Norm_sq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (vecL2Norm Ω f) ^ 2 = ∫ x in Ω, ⟪f x, f x⟫ := by
  rw [vecL2Norm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ real_inner_self_nonneg)]

/-- Mesh-summed gradient $L^2$ norm $\|\nabla v\|_{L_2(\Omega)} = (\sum_{K \in \mathcal{T}} \int_K
\nabla v \cdot \nabla v\,dV)^{1/2}$. -/
noncomputable def meshGradNorm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∑ K ∈ T, ∫ x in K.closedInterior, ⟪gradOn Ω v x, gradOn Ω v x⟫)

/-- Definitional unfolding of `meshGradNorm`. -/
theorem meshGradNorm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    meshGradNorm Ω T v =
      Real.sqrt (∑ K ∈ T, ∫ x in K.closedInterior, ⟪gradOn Ω v x, gradOn Ω v x⟫) := rfl

/-- `meshGradNorm` is always nonnegative. -/
theorem meshGradNorm_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ meshGradNorm Ω T v := Real.sqrt_nonneg _

/-- Squared formula for `meshGradNorm`. -/
theorem meshGradNorm_sq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    (meshGradNorm Ω T v) ^ 2 =
      ∑ K ∈ T, ∫ x in K.closedInterior, ⟪gradOn Ω v x, gradOn Ω v x⟫ := by
  rw [meshGradNorm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ real_inner_self_nonneg

/-- On a pseudo-manifold mesh ($d \ge 1$), `meshGradNorm Ω T v` equals `vecL2Norm Ω (gradOn Ω v)`
whenever `x ↦ ⟪gradOn Ω v x, gradOn Ω v x⟫` is integrable on `Ω`. -/
theorem meshGradNorm_eq_vecL2Norm_gradOn {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IntegrableOn (fun x ↦ ⟪gradOn Ω v x, gradOn Ω v x⟫) Ω volume) :
    meshGradNorm Ω T v = vecL2Norm Ω (gradOn Ω v) := by
  rw [meshGradNorm_def, vecL2Norm_def, hMesh.setIntegral_domain_eq_sum hv]

/-! ### 2. Simplex Cofactor/Altitude Geometry and Roughness-Norm Equivalence -/

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at ha
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs, add_sq]
    have hprod : 0 ≤ 2 * a x * ∑ i ∈ s, a i :=
      mul_nonneg (mul_nonneg (by positivity) ha.1) (Finset.sum_nonneg ha.2)
    linarith [ih ha.2]

/-- **Pointwise coordinate-minimum lower bound**:
$\bigl(\min_m \sum_{j < i} (p_{K,ij}^m)^2\bigr) (u \cdot u) \le
\sum_{j < i} (\mathrm{abs}(u) \cdot \mathrm{abs}(p_{K,ij}))^2$. -/
theorem min_coord_sum_edge_sq_mul_inner_le_sum_abs_inner_sq {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d)) :
    (Finset.univ.inf' Finset.univ_nonempty
        (fun m : Fin d ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          (simplexEdge K i j m) ^ 2)) * ⟪u, u⟫ ≤
      ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs u, vecAbs (simplexEdge K i j)⟫ ^ 2 := by
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun m : Fin d ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
      (simplexEdge K i j m) ^ 2)
  have h1 : ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
      ∑ m : Fin d, (u m) ^ 2 * (simplexEdge K i j m) ^ 2 ≤
      ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs u, vecAbs (simplexEdge K i j)⟫ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hsq := sum_sq_le_sq_sum_of_nonneg (Finset.univ : Finset (Fin d))
      (fun m _ ↦ mul_nonneg (abs_nonneg (u m)) (abs_nonneg (simplexEdge K i j m)))
    have hinner : ⟪vecAbs u, vecAbs (simplexEdge K i j)⟫ =
        ∑ m : Fin d, |u m| * |simplexEdge K i j m| := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner]
    refine le_trans (Finset.sum_le_sum fun m _ ↦ ?_) hsq
    rw [mul_pow, sq_abs, sq_abs]
  have hswap : ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
      ∑ m : Fin d, (u m) ^ 2 * (simplexEdge K i j m) ^ 2 =
      ∑ m : Fin d, (u m) ^ 2 *
        (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), (simplexEdge K i j m) ^ 2) := by
    calc ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ∑ m : Fin d, (u m) ^ 2 * (simplexEdge K i j m) ^ 2
        = ∑ i : Fin (d + 1), ∑ m : Fin d, ∑ j ∈ Finset.univ.filter (· < i),
            (u m) ^ 2 * (simplexEdge K i j m) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ m : Fin d, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
            (u m) ^ 2 * (simplexEdge K i j m) ^ 2 := Finset.sum_comm
      _ = ∑ m : Fin d, (u m) ^ 2 *
            (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), (simplexEdge K i j m) ^ 2) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp_rw [← Finset.mul_sum]
  have hu_inner : ∑ m : Fin d, (u m) ^ 2 = ⟪u, u⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [sq]
  calc cMin * ⟪u, u⟫
      = ∑ m : Fin d, (u m) ^ 2 * cMin := by
          rw [← hu_inner, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ m : Fin d, (u m) ^ 2 *
          (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), (simplexEdge K i j m) ^ 2) :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ m)) (sq_nonneg _)
    _ = ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ∑ m : Fin d, (u m) ^ 2 * (simplexEdge K i j m) ^ 2 := hswap.symm
    _ ≤ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ⟪vecAbs u, vecAbs (simplexEdge K i j)⟫ ^ 2 := h1

private def edgeMatrixFromVertex {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (ℓ : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i a ↦ simplexEdge K ℓ (ℓ.succAbove a) i

private lemma linearIndependent_edgeMatrixFromVertex_cols {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (ℓ : Fin (d + 1)) :
    LinearIndependent ℝ (edgeMatrixFromVertex K ℓ).col := by
  have hli_sub := (affineIndependent_iff_linearIndependent_vsub ℝ K.points ℓ).mp K.independent
  let emb : Fin d ↪ {x : Fin (d + 1) // x ≠ ℓ} :=
    ⟨fun a ↦ ⟨ℓ.succAbove a, Fin.succAbove_ne ℓ a⟩,
      fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.mk.inj h)⟩
  have hli_edge : LinearIndependent ℝ (fun a : Fin d ↦ simplexEdge K ℓ (ℓ.succAbove a)) := by
    have hcomp : (fun x : {x : Fin (d + 1) // x ≠ ℓ} ↦ K.points ↑x -ᵥ K.points ℓ) ∘ emb =
        fun a : Fin d ↦ simplexEdge K ℓ (ℓ.succAbove a) := by
      ext a
      simp [emb, vsub_eq_sub, simplexEdge_def]
      rfl
    rw [← hcomp]
    exact hli_sub.comp emb emb.injective
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  refine Fintype.linearIndependent_iff.mp hli_edge g ?_
  ext i
  have hgi := congr_fun hg i
  simpa [edgeMatrixFromVertex, Matrix.col_apply] using hgi

private lemma det_edgeMatrixFromVertex_ne_zero {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (ℓ : Fin (d + 1)) :
    (edgeMatrixFromVertex K ℓ).det ≠ 0 :=
  Matrix.nonsingular_iff_det_ne_zero.mp
    (.of_linearIndependent_col (linearIndependent_edgeMatrixFromVertex_cols K ℓ))

private noncomputable def cofactorDualVec {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (ℓ : Fin (d + 1)) (a : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦
    (edgeMatrixFromVertex K ℓ).det⁻¹ * (edgeMatrixFromVertex K ℓ).adjugate a i)

private lemma inner_cofactorDualVec_simplexEdge {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (ℓ : Fin (d + 1)) (a b : Fin d) :
    ⟪cofactorDualVec K ℓ a, simplexEdge K ℓ (ℓ.succAbove b)⟫ = if a = b then 1 else 0 := by
  let A := edgeMatrixFromVertex K ℓ
  have hdet : A.det ≠ 0 := det_edgeMatrixFromVertex_ne_zero K ℓ
  rw [PiLp.inner_apply]
  have hsum : ∑ i : Fin d,
      inner ℝ (cofactorDualVec K ℓ a i) (simplexEdge K ℓ (ℓ.succAbove b) i) =
      A.det⁻¹ * (A.adjugate * A) a b := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cofactorDualVec, RCLike.inner_apply, conj_trivial]
    change simplexEdge K ℓ (ℓ.succAbove b) i * (A.det⁻¹ * A.adjugate a i) =
      A.det⁻¹ * (A.adjugate a i * A i b)
    simp only [A, edgeMatrixFromVertex, Matrix.of_apply]
    ring
  rw [hsum, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  split_ifs with hab
  · simp [hdet]
  · simp

private lemma norm_cofactorDualVec_le_inv_vertexFacetDist {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (ℓ : Fin (d + 1)) (a : Fin d) :
    ‖cofactorDualVec K ℓ a‖ ≤ (vertexFacetDist K (ℓ.succAbove a))⁻¹ := by
  let w := cofactorDualVec K ℓ a
  let r := ℓ.succAbove a
  have hr_ne_ℓ : r ≠ ℓ := Fin.succAbove_ne ℓ a
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h1 := inner_cofactorDualVec_simplexEdge K ℓ a a
    simp only [w, hw0, inner_zero_left, ↓reduceIte, zero_ne_one] at h1
  let y₀ : EuclideanSpace ℝ (Fin d) := K.points r - (‖w‖ ^ 2)⁻¹ • w
  have hy₀_orth : ⟪w, y₀ - K.points ℓ⟫ = 0 := by
    have hdiff : y₀ - K.points ℓ = simplexEdge K ℓ r - (‖w‖ ^ 2)⁻¹ • w := by
      simp only [y₀, simplexEdge_def]
      exact sub_right_comm _ _ _
    rw [hdiff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_cofactorDualVec_simplexEdge, ite_eq_left rfl,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)), sub_self]
  have hli := linearIndependent_edgeMatrixFromVertex_cols K ℓ
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hmem_span : (y₀ - K.points ℓ).ofLp ∈
      Submodule.span ℝ (Set.range (edgeMatrixFromVertex K ℓ).col) := by
    have hspan : Submodule.span ℝ (Set.range (edgeMatrixFromVertex K ℓ).col) = ⊤ := by
      simpa [B] using B.span_eq
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_span
  have hy₀_eq : y₀ - K.points ℓ =
      ∑ b : Fin d, c b • simplexEdge K ℓ (ℓ.succAbove b) := by
    ext i
    have hci := congr_fun hc i
    simpa [Finsupp.sum_fintype, edgeMatrixFromVertex, Matrix.col_apply, Pi.smul_apply] using
      hci.symm
  have hca_zero : c a = 0 := by
    have h0 := hy₀_orth
    rw [hy₀_eq, inner_sum] at h0
    have hproj : ∀ b : Fin d,
        ⟪w, simplexEdge K ℓ (ℓ.succAbove b)⟫ = if a = b then 1 else 0 :=
      inner_cofactorDualVec_simplexEdge K ℓ a
    simp_rw [real_inner_smul_right, hproj] at h0
    simpa using h0
  let μ : Fin (d + 1) → ℝ := fun s ↦
    (if s = ℓ then 1 - ∑ b : Fin d, c b else 0) +
      ∑ b : Fin d, if ℓ.succAbove b = s then c b else 0
  have hμ_sum : ∑ s : Fin (d + 1), μ s = 1 := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hy₀_aff : Finset.univ.affineCombination ℝ K.points μ = y₀ := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      _ _ _ hμ_sum (K.points ℓ), Finset.weightedVSubOfPoint_apply, vadd_eq_add]
    have hwsum : ∑ s : Fin (d + 1), μ s • (K.points s -ᵥ K.points ℓ) = y₀ - K.points ℓ := by
      simp only [μ, add_smul, Finset.sum_add_distrib]
      have hfirst : ∑ s : Fin (d + 1),
          (if s = ℓ then 1 - ∑ b : Fin d, c b else 0) • (K.points s -ᵥ K.points ℓ) = 0 := by
        rw [Finset.sum_eq_single ℓ]
        · simp
        · intro s _ hs; simp [hs]
        · intro h; exact absurd (Finset.mem_univ ℓ) h
      have hsecond : ∑ s : Fin (d + 1),
          (∑ b : Fin d, if ℓ.succAbove b = s then c b else 0) • (K.points s -ᵥ K.points ℓ) =
          y₀ - K.points ℓ := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        rw [hy₀_eq]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single (ℓ.succAbove b)]
        · simp [simplexEdge_def, vsub_eq_sub]
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hfirst, hsecond, zero_add]
    rw [hwsum, sub_add_cancel]
  have hy₀_mem : y₀ ∈ (oppositeFacetAffineSpan K r : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [oppositeFacetAffineSpan_def, ← hy₀_aff]
    refine affineCombination_mem_affineSpan_image hμ_sum (fun s _ hs ↦ ?_) K.points
    have hsr : s = r := by by_contra hne; exact hs hne
    subst hsr
    simp [μ, hr_ne_ℓ, r, hca_zero]
  have hdist_le : vertexFacetDist K r ≤ dist (K.points r) y₀ := by
    rw [vertexFacetDist_def]
    exact Metric.infDist_le_dist_of_mem hy₀_mem
  have hdist_eq : dist (K.points r) y₀ = ‖w‖⁻¹ := by
    rw [dist_eq_norm, show K.points r - y₀ = (‖w‖ ^ 2)⁻¹ • w by simp [y₀], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    field_simp [hw_pos.ne']
  rw [hdist_eq] at hdist_le
  have halt_pos : 0 < vertexFacetDist K r := vertexFacetDist_pos K r
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  exact (le_inv_comm₀ halt_pos hw_pos).mp hdist_le

private lemma minVertexFacetDist_le_sum_abs_edge_from_vertex {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (ℓ : Fin (d + 1)) (m : Fin d) :
    minVertexFacetDist K ≤ ∑ a : Fin d, |simplexEdge K ℓ (ℓ.succAbove a) m| := by
  let A := edgeMatrixFromVertex K ℓ
  have hdet : A.det ≠ 0 := det_edgeMatrixFromVertex_ne_zero K ℓ
  have hrow := Matrix.det_eq_sum_mul_adjugate_row A m
  have h1 : (1 : ℝ) = ∑ a : Fin d,
      simplexEdge K ℓ (ℓ.succAbove a) m * cofactorDualVec K ℓ a m := by
    calc (1 : ℝ) = A.det⁻¹ * A.det := (inv_mul_cancel₀ hdet).symm
      _ = A.det⁻¹ * ∑ a : Fin d, A m a * A.adjugate a m := by rw [hrow]
      _ = ∑ a : Fin d, simplexEdge K ℓ (ℓ.succAbove a) m * cofactorDualVec K ℓ a m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [cofactorDualVec, A, edgeMatrixFromVertex, Matrix.of_apply]
          ring
  have hmin_pos : 0 < minVertexFacetDist K := minVertexFacetDist_pos K
  have h1_le : (1 : ℝ) ≤
      (minVertexFacetDist K)⁻¹ * ∑ a : Fin d, |simplexEdge K ℓ (ℓ.succAbove a) m| := by
    calc (1 : ℝ) = |1| := by norm_num
      _ = |∑ a : Fin d, simplexEdge K ℓ (ℓ.succAbove a) m * cofactorDualVec K ℓ a m| := by rw [← h1]
      _ ≤ ∑ a : Fin d, |simplexEdge K ℓ (ℓ.succAbove a) m * cofactorDualVec K ℓ a m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, |simplexEdge K ℓ (ℓ.succAbove a) m| * (minVertexFacetDist K)⁻¹ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hcoord : |cofactorDualVec K ℓ a m| ≤ ‖cofactorDualVec K ℓ a‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ m
          have hmin_le : minVertexFacetDist K ≤ vertexFacetDist K (ℓ.succAbove a) :=
            Finset.inf'_le _ (Finset.mem_univ _)
          exact hcoord.trans ((norm_cofactorDualVec_le_inv_vertexFacetDist K ℓ a).trans
            (inv_anti₀ hmin_pos hmin_le))
      _ = (minVertexFacetDist K)⁻¹ * ∑ a : Fin d, |simplexEdge K ℓ (ℓ.succAbove a) m| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hmul_le : minVertexFacetDist K * 1 ≤ ∑ a : Fin d, |simplexEdge K ℓ (ℓ.succAbove a) m| :=
    (le_inv_mul_iff₀ hmin_pos).mp h1_le
  simpa using hmul_le

private lemma sum_ite_lt_eq_sum_filter_prod {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
  calc (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f i j)
      = ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 := by simp_rw [Finset.sum_filter]
    _ = ∑ p : Fin n × Fin n, if p.2 < p.1 then f p.1 p.2 else 0 :=
        (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ if p.2 < p.1 then f p.1 p.2 else 0)).symm
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
        rw [Finset.sum_filter]

private lemma sum_abs_edge_all_eq_two_mul_sum_lt {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (m : Fin d) :
    ∑ ℓ : Fin (d + 1), ∑ r ∈ Finset.univ.erase ℓ, |simplexEdge K ℓ r m| =
      2 * ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), |simplexEdge K i j m| := by
  let L := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.2 < p.1)
  let U := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.1 < p.2)
  let N := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.2 ≠ p.1)
  have hLHS : ∑ ℓ : Fin (d + 1), ∑ r ∈ Finset.univ.erase ℓ, |simplexEdge K ℓ r m| =
      ∑ p ∈ N, |simplexEdge K p.1 p.2 m| := by
    calc ∑ ℓ : Fin (d + 1), ∑ r ∈ Finset.univ.erase ℓ, |simplexEdge K ℓ r m|
        = ∑ ℓ : Fin (d + 1), ∑ r : Fin (d + 1),
            if r ≠ ℓ then |simplexEdge K ℓ r m| else 0 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext r; simp [Finset.mem_erase, Finset.mem_filter]
      _ = ∑ p : Fin (d + 1) × Fin (d + 1),
            if p.2 ≠ p.1 then |simplexEdge K p.1 p.2 m| else 0 :=
          (Fintype.sum_prod_type
            (fun p : Fin (d + 1) × Fin (d + 1) ↦
              if p.2 ≠ p.1 then |simplexEdge K p.1 p.2 m| else 0)).symm
      _ = ∑ p ∈ N, |simplexEdge K p.1 p.2 m| := by rw [Finset.sum_filter]
  have hRHS : ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), |simplexEdge K i j m| =
      ∑ p ∈ L, |simplexEdge K p.1 p.2 m| :=
    sum_ite_lt_eq_sum_filter_prod (fun i j ↦ |simplexEdge K i j m|)
  have hpart : N = L ∪ U := by
    ext ⟨a, b⟩
    simp only [N, L, U, Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint L U := Finset.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hU_eq : ∑ p ∈ U, |simplexEdge K p.1 p.2 m| = ∑ p ∈ L, |simplexEdge K p.1 p.2 m| := by
    refine Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [L, U] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [L, U] using hp, Prod.swap_swap p⟩)
      (fun p _ ↦ ?_)
    have hneg : simplexEdge K p.1 p.2 = -simplexEdge K p.swap.1 p.swap.2 := by
      simp [simplexEdge_def]
    rw [hneg, PiLp.neg_apply, abs_neg]
  rw [hLHS, hRHS, hpart, Finset.sum_union hdisj, hU_eq, two_mul]

/-- **Simplex altitude-to-edge-coordinate lower bound**: for $d \ge 1$, every $d$-simplex $K$ and
coordinate $m \in \mathrm{Fin}\,d$ satisfy
$\frac{d+1}{2d} (\min_s \mathrm{dist}(p_{K,s}, \mathrm{aff}(\mathcal{F}_{K,s})))^2 \le
\sum_{i=1}^{d+1} \sum_{j=1}^{i-1} (p_{K,ij}^m)^2$. -/
theorem simplex_altitude_sq_le_sum_edge_coord_sq {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (m : Fin d) :
    (((d : ℝ) + 1) / (2 * (d : ℝ))) * (minVertexFacetDist K) ^ 2 ≤
      ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), (simplexEdge K i j m) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hmin_nn : 0 ≤ minVertexFacetDist K := (minVertexFacetDist_pos K).le
  have h_all : ((d : ℝ) + 1) * minVertexFacetDist K ≤
      ∑ ℓ : Fin (d + 1), ∑ r ∈ Finset.univ.erase ℓ, |simplexEdge K ℓ r m| := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (d + 1))))
      (fun ℓ _ ↦ minVertexFacetDist_le_sum_abs_edge_from_vertex K ℓ m)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
      nsmul_eq_mul] at hsum
    refine hsum.trans_eq (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    refine Finset.sum_bij (fun a _ ↦ ℓ.succAbove a)
      (fun a _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne ℓ a, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun r hr ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hr).1
    exact ⟨a, Finset.mem_univ a, ha⟩
  rw [sum_abs_edge_all_eq_two_mul_sum_lt] at h_all
  let L := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.2 < p.1)
  have hsum_L : ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), |simplexEdge K i j m| =
      ∑ p ∈ L, |simplexEdge K p.1 p.2 m| :=
    sum_ite_lt_eq_sum_filter_prod (fun i j ↦ |simplexEdge K i j m|)
  have hsum_L_sq : ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i), (simplexEdge K i j m) ^ 2 =
      ∑ p ∈ L, (simplexEdge K p.1 p.2 m) ^ 2 :=
    sum_ite_lt_eq_sum_filter_prod (fun i j ↦ (simplexEdge K i j m) ^ 2)
  have hhalf : (((d : ℝ) + 1) / 2) * minVertexFacetDist K ≤ ∑ p ∈ L, |simplexEdge K p.1 p.2 m| := by
    rw [hsum_L] at h_all; linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := L) (f := fun p ↦ |simplexEdge K p.1 p.2 m|)
  have hcard : (L.card : ℝ) = ((d : ℝ) * ((d : ℝ) + 1)) / 2 := by
    have hnat := card_edgeIndexPairs d
    have hdiv : 2 ∣ d * (d + 1) := Nat.even_mul_succ_self d |>.two_dvd
    have h2 : L.card * 2 = d * (d + 1) := by rw [hnat, Nat.div_mul_cancel hdiv]
    have hcast : (L.card : ℝ) * 2 = (d : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast h2
    linarith
  have hsq : ((((d : ℝ) + 1) / 2) * minVertexFacetDist K) ^ 2 ≤
      (((d : ℝ) * ((d : ℝ) + 1)) / 2) * ∑ p ∈ L, (simplexEdge K p.1 p.2 m) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hhalf 2
    refine h1.trans (hcs.trans_eq ?_)
    rw [hcard]
    simp_rw [sq_abs]
  rw [hsum_L_sq]
  have hpos_factor : (0 : ℝ) < ((d : ℝ) * ((d : ℝ) + 1)) / 2 :=
    div_pos (mul_pos hd_pos (by linarith)) (by norm_num)
  rw [← mul_le_mul_iff_of_pos_left hpos_factor]
  calc (((d : ℝ) * ((d : ℝ) + 1)) / 2) *
        ((((d : ℝ) + 1) / (2 * (d : ℝ))) * (minVertexFacetDist K) ^ 2)
      = ((((d : ℝ) + 1) / 2) * minVertexFacetDist K) ^ 2 := by field_simp [hd_pos.ne']
    _ ≤ (((d : ℝ) * ((d : ℝ) + 1)) / 2) * ∑ p ∈ L, (simplexEdge K p.1 p.2 m) ^ 2 := hsq

/-- **Pointwise Cauchy–Schwarz upper bound**:
$\sum_{j < i} (\mathrm{abs}(u) \cdot \mathrm{abs}(p_{K,ij}))^2 \le
(u \cdot u) \sum_{j < i} (p_{K,ij} \cdot p_{K,ij})$. -/
theorem sum_abs_inner_sq_le_inner_mul_sum_edge_sq {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
      ⟪vecAbs u, vecAbs (simplexEdge K i j)⟫ ^ 2 ≤
      ⟪u, u⟫ * ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪simplexEdge K i j, simplexEdge K i j⟫ := by
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc ⟪vecAbs u, vecAbs (simplexEdge K i j)⟫ ^ 2
      ≤ ‖vecAbs u‖ ^ 2 * ‖vecAbs (simplexEdge K i j)‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs ⟪vecAbs u, vecAbs (simplexEdge K i j)⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖u‖ ^ 2 * ‖simplexEdge K i j‖ ^ 2 := by rw [norm_vecAbs, norm_vecAbs]
    _ = ⟪u, u⟫ * ⟪simplexEdge K i j, simplexEdge K i j⟫ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma continuous_finset_sum' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hg
    simp_rw [Finset.sum_insert has]
    exact hg.1.add (ih hg.2)

/-- Automatic cell integrability of the squared edge-projection integrand from integrability of
`x ↦ ⟪f x, f x⟫` and a.e. strong measurability of `f` on `K.closedInterior`. -/
theorem integrableOn_edgeInnerSq_of_integrableOn_inner {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_meas : AEStronglyMeasurable f (volume.restrict K.closedInterior))
    (hf_int : IntegrableOn (fun x ↦ ⟪f x, f x⟫) K.closedInterior volume) :
    IntegrableOn
      (fun x ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2)
      K.closedInterior volume := by
  let C : ℝ := ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
    ⟪simplexEdge K i j, simplexEdge K i j⟫
  have hvecAbs : Continuous (vecAbs : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun m ↦ continuous_abs.comp ((PiLp.continuous_apply 2 _ m)))
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs u, vecAbs (simplexEdge K i j)⟫ ^ 2 :=
    continuous_finset_sum' Finset.univ fun i _ ↦
      continuous_finset_sum' _ fun j _ ↦ (hvecAbs.inner continuous_const).pow 2
  refine (hf_int.mul_const C).mono' (hcont.comp_aestronglyMeasurable hf_meas)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  dsimp only [C]
  exact sum_abs_inner_sq_le_inner_mul_sum_edge_sq K (f x)

/-- **Vector-field roughness-norm equivalence**: on a conforming pseudo-manifold mesh $T$ of
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), the edge functional
$\Psi_{\mathcal{T}}(\boldsymbol{f})$ with $h_K = \Delta(K)$ is equivalent to
$\|\boldsymbol{f}\|_{L_2(\Omega)}$:
$C_1 \|\boldsymbol{f}\|_{L_2(\Omega)} \le \Psi_{\mathcal{T}}(\boldsymbol{f}) \le
C_2 \|\boldsymbol{f}\|_{L_2(\Omega)}$. -/
theorem edgeFunctional_equivalence {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_int : IntegrableOn (fun x ↦ ⟪f x, f x⟫) Ω volume)
    (hf_edge_int : ∀ K ∈ T, IntegrableOn
      (fun x ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2)
      K.closedInterior volume) :
    sliverConst T * vecL2Norm Ω f ≤ edgeFunctional T simplexDiam f ∧
      edgeFunctional T simplexDiam f ≤ coarseConst T * vecL2Norm Ω f := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hC1_nn : 0 ≤ sliverConst T := (sliverConst_pos hMesh.nonempty).le
  have hC2_nn : 0 ≤ coarseConst T := by
    rw [coarseConst_def, dite_eq_left hMesh.nonempty]
    obtain ⟨K₀, hK₀⟩ := hMesh.nonempty
    exact le_trans
      (mul_nonneg (one_div_nonneg.mpr (simplexDiam_pos K₀).le) (Real.sqrt_nonneg _))
      (Finset.le_sup' (fun K ↦ (1 / simplexDiam K) *
        Real.sqrt (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ⟪simplexEdge K i j, simplexEdge K i j⟫)) hK₀)
  refine ⟨?_, ?_⟩
  · have hsq : (sliverConst T * vecL2Norm Ω f) ^ 2 ≤ (edgeFunctional T simplexDiam f) ^ 2 := by
      rw [mul_pow, vecL2Norm_sq, edgeFunctional_sq, hMesh.setIntegral_domain_eq_sum hf_int,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun K hK ↦ ?_
      have hK_meas : MeasurableSet K.closedInterior :=
        (FiniteElement.isClosed_closedInterior K).measurableSet
      have hfK : IntegrableOn (fun x ↦ ⟪f x, f x⟫) K.closedInterior volume :=
        hf_int.mono_set (hMesh.closedInterior_subset_domain hK)
      let cK : ℝ := (((d : ℝ) + 1) / (2 * (d : ℝ))) * (minVertexFacetDist K) ^ 2
      have hpt : ∀ x ∈ K.closedInterior, cK * ⟪f x, f x⟫ ≤
          ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
            ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2 := fun x _ ↦ by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ real_inner_self_nonneg)
          (min_coord_sum_edge_sq_mul_inner_le_sum_abs_inner_sq K (f x))
        exact (Finset.le_inf'_iff _ _).mpr fun m _ ↦
          simplex_altitude_sq_le_sum_edge_coord_sq K m
      have hint_K : cK * ∫ x in K.closedInterior, ⟪f x, f x⟫ ≤
          ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
            ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2 := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hfK.const_mul cK) (hf_edge_int K hK) hK_meas hpt
      have hC1_le_K : (sliverConst T) ^ 2 ≤ (1 / (simplexDiam K) ^ 2) * cK := by
        rw [sliverConst_def, dite_eq_left hMesh.nonempty, mul_pow,
          Real.sq_sqrt (by positivity)]
        have hinf : T.inf' hMesh.nonempty (fun K' ↦ minVertexFacetDist K' / simplexDiam K') ≤
            minVertexFacetDist K / simplexDiam K := Finset.inf'_le _ hK
        have hinf_nn :
            0 ≤ T.inf' hMesh.nonempty (fun K' ↦ minVertexFacetDist K' / simplexDiam K') :=
          (Finset.le_inf'_iff _ _).mpr fun K' _ ↦
            div_nonneg (minVertexFacetDist_pos K').le (simplexDiam_pos K').le
        calc (((d : ℝ) + 1) / (2 * (d : ℝ))) *
              (T.inf' hMesh.nonempty (fun K' ↦ minVertexFacetDist K' / simplexDiam K')) ^ 2
            ≤ (((d : ℝ) + 1) / (2 * (d : ℝ))) * (minVertexFacetDist K / simplexDiam K) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinf_nn hinf 2) (by positivity)
          _ = (1 / (simplexDiam K) ^ 2) * cK := by
              simp only [cK, div_pow]; ring
      calc (sliverConst T) ^ 2 * ∫ x in K.closedInterior, ⟪f x, f x⟫
          ≤ ((1 / (simplexDiam K) ^ 2) * cK) * ∫ x in K.closedInterior, ⟪f x, f x⟫ :=
            mul_le_mul_of_nonneg_right hC1_le_K
              (integral_nonneg fun _ ↦ real_inner_self_nonneg)
        _ = (1 / (simplexDiam K) ^ 2) * (cK * ∫ x in K.closedInterior, ⟪f x, f x⟫) := by ring
        _ ≤ (1 / (simplexDiam K) ^ 2) *
              ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
                ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2 :=
            mul_le_mul_of_nonneg_left hint_K (by positivity)
    nlinarith [mul_nonneg hC1_nn (vecL2Norm_nonneg Ω f), edgeFunctional_nonneg T simplexDiam f]
  · have hsq : (edgeFunctional T simplexDiam f) ^ 2 ≤ (coarseConst T * vecL2Norm Ω f) ^ 2 := by
      rw [mul_pow, vecL2Norm_sq, edgeFunctional_sq, hMesh.setIntegral_domain_eq_sum hf_int,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun K hK ↦ ?_
      have hK_meas : MeasurableSet K.closedInterior :=
        (FiniteElement.isClosed_closedInterior K).measurableSet
      have hfK : IntegrableOn (fun x ↦ ⟪f x, f x⟫) K.closedInterior volume :=
        hf_int.mono_set (hMesh.closedInterior_subset_domain hK)
      let eK : ℝ := ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪simplexEdge K i j, simplexEdge K i j⟫
      have heK_nn : 0 ≤ eK :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
      have hint_K : ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2 ≤
          eK * ∫ x in K.closedInterior, ⟪f x, f x⟫ := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hf_edge_int K hK) (hfK.const_mul eK) hK_meas
          (fun x _ ↦ by rw [mul_comm]; exact sum_abs_inner_sq_le_inner_mul_sum_edge_sq K (f x))
      have hK_le_C2 : (1 / (simplexDiam K) ^ 2) * eK ≤ (coarseConst T) ^ 2 := by
        rw [coarseConst_def, dite_eq_left hMesh.nonempty]
        have hsup : (1 / simplexDiam K) * Real.sqrt eK ≤
            T.sup' hMesh.nonempty (fun K' ↦ (1 / simplexDiam K') *
              Real.sqrt (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
                ⟪simplexEdge K' i j, simplexEdge K' i j⟫)) :=
          Finset.le_sup' (fun K' ↦ (1 / simplexDiam K') *
            Real.sqrt (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
              ⟪simplexEdge K' i j, simplexEdge K' i j⟫)) hK
        calc (1 / (simplexDiam K) ^ 2) * eK
            = ((1 / simplexDiam K) * Real.sqrt eK) ^ 2 := by
              rw [mul_pow, div_pow, one_pow, Real.sq_sqrt heK_nn]
          _ ≤ (T.sup' hMesh.nonempty (fun K' ↦ (1 / simplexDiam K') *
                Real.sqrt (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
                  ⟪simplexEdge K' i j, simplexEdge K' i j⟫))) ^ 2 :=
              pow_le_pow_left₀
                (mul_nonneg (one_div_nonneg.mpr (simplexDiam_pos K).le) (Real.sqrt_nonneg _))
                hsup 2
      calc (1 / (simplexDiam K) ^ 2) *
            ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
              ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2
          ≤ (1 / (simplexDiam K) ^ 2) * (eK * ∫ x in K.closedInterior, ⟪f x, f x⟫) :=
            mul_le_mul_of_nonneg_left hint_K (by positivity)
        _ = ((1 / (simplexDiam K) ^ 2) * eK) * ∫ x in K.closedInterior, ⟪f x, f x⟫ := by ring
        _ ≤ (coarseConst T) ^ 2 * ∫ x in K.closedInterior, ⟪f x, f x⟫ :=
            mul_le_mul_of_nonneg_right hK_le_C2
              (integral_nonneg fun _ ↦ real_inner_self_nonneg)
    nlinarith [mul_nonneg hC2_nn (vecL2Norm_nonneg Ω f), edgeFunctional_nonneg T simplexDiam f]

private lemma integrableOn_inner_of_memLp_two {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (volume.restrict A)) :
    IntegrableOn (fun x ↦ ⟪f x, f x⟫) A volume := by
  have hsq : Integrable (fun x ↦ ‖f x‖ ^ (2 : ℝ)) (volume.restrict A) :=
    hf.integrable_norm_rpow (by norm_num) (by norm_num)
  refine hsq.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.rpow_two, ← real_inner_self_eq_norm_sq]

/-- **Vector-field roughness-norm equivalence (`MemLp 2` form)**: for any
$\boldsymbol{f} \in [L_2(\Omega)]^d$ on a conforming pseudo-manifold mesh $T$ ($d \ge 1$),
$C_1 \|\boldsymbol{f}\|_{L_2(\Omega)} \le \Psi_{\mathcal{T}}(\boldsymbol{f}) \le
C_2 \|\boldsymbol{f}\|_{L_2(\Omega)}$. -/
theorem edgeFunctional_equivalence_of_memLp {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    sliverConst T * vecL2Norm Ω f ≤ edgeFunctional T simplexDiam f ∧
      edgeFunctional T simplexDiam f ≤ coarseConst T * vecL2Norm Ω f := by
  have hf_int : IntegrableOn (fun x ↦ ⟪f x, f x⟫) Ω volume :=
    integrableOn_inner_of_memLp_two hf
  have hf_edge_int : ∀ K ∈ T, IntegrableOn
      (fun x ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2)
      K.closedInterior volume := fun K hK ↦
    integrableOn_edgeInnerSq_of_integrableOn_inner K
      (hf.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (hMesh.closedInterior_subset_domain hK) le_rfl))
      (hf_int.mono_set (hMesh.closedInterior_subset_domain hK))
  exact edgeFunctional_equivalence hMesh hf_int hf_edge_int

/-- **Gradient roughness-norm equivalence (`meshGradNorm` form)**: on a conforming pseudo-manifold
mesh $T$ of $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), the roughness functional
$\Psi_{\mathcal{T}}(\nabla v)$ with $h_K = \Delta(K)$ is equivalent to
$\|\nabla v\|_{L_2(\Omega)}$:
$C_1 \|\nabla v\|_{L_2(\Omega)} \le \Psi_{\mathcal{T}}(\nabla v) \le
C_2 \|\nabla v\|_{L_2(\Omega)}$. -/
theorem roughnessFunctional_equivalence {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_int : IntegrableOn (fun x ↦ ⟪gradOn Ω v x, gradOn Ω v x⟫) Ω volume)
    (hv_edge_int : ∀ K ∈ T, IntegrableOn
      (fun x ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs (gradOn Ω v x), vecAbs (simplexEdge K i j)⟫ ^ 2)
      K.closedInterior volume) :
    sliverConst T * meshGradNorm Ω T v ≤ roughnessFunctional Ω T simplexDiam v ∧
      roughnessFunctional Ω T simplexDiam v ≤ coarseConst T * meshGradNorm Ω T v := by
  rw [meshGradNorm_eq_vecL2Norm_gradOn hMesh hv_int, roughnessFunctional_eq_edgeFunctional]
  exact edgeFunctional_equivalence hMesh hv_int hv_edge_int

/-- **Gradient roughness-norm equivalence (`MemLp 2` form)**: for $\nabla v \in [L_2(\Omega)]^d$,
$C_1 \|\nabla v\|_{L_2(\Omega)} \le \Psi_{\mathcal{T}}(\nabla v) \le
C_2 \|\nabla v\|_{L_2(\Omega)}$. -/
theorem roughnessFunctional_equivalence_of_memLp {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : MemLp (gradOn Ω v) 2 (volume.restrict Ω)) :
    sliverConst T * meshGradNorm Ω T v ≤ roughnessFunctional Ω T simplexDiam v ∧
      roughnessFunctional Ω T simplexDiam v ≤ coarseConst T * meshGradNorm Ω T v := by
  have hv_int : IntegrableOn (fun x ↦ ⟪gradOn Ω v x, gradOn Ω v x⟫) Ω volume :=
    integrableOn_inner_of_memLp_two hv
  rw [meshGradNorm_eq_vecL2Norm_gradOn hMesh hv_int, roughnessFunctional_eq_edgeFunctional]
  exact edgeFunctional_equivalence_of_memLp hMesh hv

/-- **Gradient roughness-norm equivalence (`vecL2Norm` form)**: equivalence of
`roughnessFunctional Ω T simplexDiam v` with `vecL2Norm Ω (gradOn Ω v)`. -/
theorem roughnessFunctional_equivalence_vecL2Norm {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    (hMesh : IsPseudoManifoldMesh S Ω T) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_int : IntegrableOn (fun x ↦ ⟪gradOn Ω v x, gradOn Ω v x⟫) Ω volume)
    (hv_edge_int : ∀ K ∈ T, IntegrableOn
      (fun x ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs (gradOn Ω v x), vecAbs (simplexEdge K i j)⟫ ^ 2)
      K.closedInterior volume) :
    sliverConst T * vecL2Norm Ω (gradOn Ω v) ≤ roughnessFunctional Ω T simplexDiam v ∧
      roughnessFunctional Ω T simplexDiam v ≤ coarseConst T * vecL2Norm Ω (gradOn Ω v) :=
  edgeFunctional_equivalence hMesh hv_int hv_edge_int

/-! ### 3. Roughness and $L^2$ Upper Bounds via $C_3 \sqrt{\Theta}$ -/

private lemma integrableOn_inner_of_memLp_top {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA_cpt : IsCompact A)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f ⊤ (volume.restrict A)) :
    IntegrableOn (fun x ↦ ⟪f x, f x⟫) A volume := by
  have hA_fin : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA_cpt.measure_lt_top⟩
  exact integrableOn_inner_of_memLp_two (hf.mono_exponent le_top)

private lemma ae_inner_self_le_vecLInfNorm_sq {d : ℕ}
    {Ω A : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hA_sub : A ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f ⊤ (volume.restrict Ω)) :
    ∀ᵐ x ∂volume, x ∈ A → ⟪f x, f x⟫ ≤ (vecLInfNorm f Ω) ^ 2 := by
  have hae_Ω : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ₑ ≤ eLpNorm f ⊤ (volume.restrict Ω) := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hae_imp : ∀ᵐ x ∂volume, x ∈ Ω → ‖f x‖ₑ ≤ eLpNorm f ⊤ (volume.restrict Ω) :=
    (ae_restrict_iff' hΩ).1 hae_Ω
  have hfin : eLpNorm f ⊤ (volume.restrict Ω) ≠ ⊤ := ne_of_lt hf.eLpNorm_lt_top
  filter_upwards [hae_imp] with x hx hxA
  have hx_enorm := hx (hA_sub hxA)
  have hx_real : ‖f x‖ ≤ vecLInfNorm f Ω := by
    have h1 := ENNReal.toReal_mono hfin hx_enorm
    rwa [toReal_eNorm, ← vecLInfNorm_def] at h1
  rw [real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hx_real 2

/-- **Vector-field roughness upper bound**: under an $(\varepsilon, \overline{\eta})$-net $S$,
pseudo-manifold mesh $T$, sizing function $\mathcal{D}$, and local sizing constraints $\zeta_K$,
$\Psi_{\mathcal{T}}(\boldsymbol{f}) \le C_3 \sqrt{\Theta} \|\boldsymbol{f}\|_{L_\infty(\Omega)}$. -/
theorem edgeFunctional_le_sizingConst_mul_sqrt_rajan {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f ⊤ (volume.restrict Ω)) :
    edgeFunctional T simplexDiam f ≤
      sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) * vecLInfNorm f Ω := by
  have hC3_nn : 0 ≤ sizingConst Ω T D ζ η := sizingConst_nonneg Ω T D ζ η
  have hΘ_nn : 0 ≤ rajanFunctional T := rajanFunctional_nonneg T
  have hLinf_nn : 0 ≤ vecLInfNorm f Ω := vecLInfNorm_nonneg f Ω
  have hsq : (edgeFunctional T simplexDiam f) ^ 2 ≤
      (sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) * vecLInfNorm f Ω) ^ 2 := by
    rw [edgeFunctional_sq, mul_pow, mul_pow, Real.sq_sqrt hΘ_nn, rajanFunctional_def,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun K hK ↦ ?_
    have hK_sub : K.closedInterior ⊆ Ω := hMesh.closedInterior_subset_domain hK
    have hK_cpt : IsCompact K.closedInterior := FiniteElement.isCompact_closedInterior K
    have hK_meas : MeasurableSet K.closedInterior := hK_cpt.isClosed.measurableSet
    have hf_K_top : MemLp f ⊤ (volume.restrict K.closedInterior) :=
      hf.mono_measure (Measure.restrict_mono hK_sub le_rfl)
    have hf_K_inner : IntegrableOn (fun x ↦ ⟪f x, f x⟫) K.closedInterior volume :=
      integrableOn_inner_of_memLp_top hK_cpt hf_K_top
    have hf_K_edge : IntegrableOn
        (fun x ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
          ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2)
        K.closedInterior volume :=
      integrableOn_edgeInnerSq_of_integrableOn_inner K hf_K_top.aestronglyMeasurable hf_K_inner
    let eK : ℝ := ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
      ⟪simplexEdge K i j, simplexEdge K i j⟫
    have heK_nn : 0 ≤ eK :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
    have hint_edge : ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2 ≤
        eK * ∫ x in K.closedInterior, ⟪f x, f x⟫ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hf_K_edge (hf_K_inner.const_mul eK) hK_meas
        (fun x _ ↦ by rw [mul_comm]; exact sum_abs_inner_sq_le_inner_mul_sum_edge_sq K (f x))
    have hint_linf : ∫ x in K.closedInterior, ⟪f x, f x⟫ ≤
        simplexVol K * (vecLInfNorm f Ω) ^ 2 := by
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (vecLInfNorm f Ω) ^ 2)
          K.closedInterior volume := integrableOn_const hK_cpt.measure_lt_top.ne
      have hmono := setIntegral_mono_on_ae hf_K_inner hconst_int hK_meas
        (ae_inner_self_le_vecLInfNorm_sq hMesh.measurableSet_domain hK_sub hf)
      simpa [setIntegral_const, simplexVol_def, smul_eq_mul] using hmono
    have hdiam_le := inv_simplexDiam_sq_le_sizingConst_sq hNet hMesh hD hSz hK
    calc (1 / (simplexDiam K) ^ 2) *
          ∫ x in K.closedInterior, ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
            ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2
        ≤ (1 / (simplexDiam K) ^ 2) *
            ((∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
              ⟪simplexEdge K i j, simplexEdge K i j⟫) * (simplexVol K * (vecLInfNorm f Ω) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hint_edge.trans (mul_le_mul_of_nonneg_left hint_linf heK_nn)) (by positivity)
      _ = (1 / (simplexDiam K) ^ 2) *
            ((∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
              ⟪simplexEdge K i j, simplexEdge K i j⟫) * simplexVol K * (vecLInfNorm f Ω) ^ 2) := by
          ring
      _ ≤ (sizingConst Ω T D ζ η) ^ 2 *
            ((∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
              ⟪simplexEdge K i j, simplexEdge K i j⟫) * simplexVol K * (vecLInfNorm f Ω) ^ 2) :=
          mul_le_mul_of_nonneg_right hdiam_le
            (mul_nonneg (mul_nonneg heK_nn (simplexVol_nonneg K)) (sq_nonneg _))
      _ = ((sizingConst Ω T D ζ η) ^ 2 *
            ((∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
              ⟪simplexEdge K i j, simplexEdge K i j⟫) * simplexVol K)) * (vecLInfNorm f Ω) ^ 2 := by
          ring
  nlinarith [edgeFunctional_nonneg T simplexDiam f,
    mul_nonneg (mul_nonneg hC3_nn (Real.sqrt_nonneg (rajanFunctional T))) hLinf_nn]

/-- **Gradient roughness upper bound**:
$\Psi_{\mathcal{T}}(\nabla v) \le C_3 \sqrt{\Theta} \|\nabla v\|_{L_\infty(\Omega)}$. -/
theorem roughnessFunctional_le_sizingConst_mul_sqrt_rajan {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp (gradOn Ω v) ⊤ (volume.restrict Ω)) :
    roughnessFunctional Ω T simplexDiam v ≤
      sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v) Ω :=
  edgeFunctional_le_sizingConst_mul_sqrt_rajan hNet hMesh hD hSz hv

/-- **Vector-field $L^2$ upper bound**: combining roughness-norm equivalence and the roughness
upper bound yields
$\|\boldsymbol{f}\|_{L_2(\Omega)} \le \frac{C_3 \sqrt{\Theta}}{C_1}
\|\boldsymbol{f}\|_{L_\infty(\Omega)}$. -/
theorem vecL2Norm_le_sizingConst_mul_sqrt_rajan_div_sliverConst {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f ⊤ (volume.restrict Ω)) :
    vecL2Norm Ω f ≤
      sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) * vecLInfNorm f Ω / sliverConst T := by
  have hf_int : IntegrableOn (fun x ↦ ⟪f x, f x⟫) Ω volume :=
    integrableOn_inner_of_memLp_top hMesh.isCompact_domain hf
  have hf_edge_int : ∀ K ∈ T, IntegrableOn
      (fun x ↦ ∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪vecAbs (f x), vecAbs (simplexEdge K i j)⟫ ^ 2)
      K.closedInterior volume := fun K hK ↦ by
    have hf_K :=
      hf.mono_measure (Measure.restrict_mono (hMesh.closedInterior_subset_domain hK) le_rfl)
    exact integrableOn_edgeInnerSq_of_integrableOn_inner K hf_K.aestronglyMeasurable
      (integrableOn_inner_of_memLp_top (FiniteElement.isCompact_closedInterior K) hf_K)
  have h1 := (edgeFunctional_equivalence hMesh hf_int hf_edge_int).1
  have h2 := edgeFunctional_le_sizingConst_mul_sqrt_rajan hNet hMesh hD hSz hf
  rw [le_div_iff₀ (sliverConst_pos hMesh.nonempty), mul_comm]
  exact h1.trans h2

/-- **Gradient $L^2$ upper bound**:
$\|\nabla v\|_{L_2(\Omega)} \le \frac{C_3 \sqrt{\Theta}}{C_1} \|\nabla v\|_{L_\infty(\Omega)}$. -/
theorem meshGradNorm_le_sizingConst_mul_sqrt_rajan_div_sliverConst {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp (gradOn Ω v) ⊤ (volume.restrict Ω)) :
    meshGradNorm Ω T v ≤
      sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
        vecLInfNorm (gradOn Ω v) Ω / sliverConst T := by
  have hv_int : IntegrableOn (fun x ↦ ⟪gradOn Ω v x, gradOn Ω v x⟫) Ω volume :=
    integrableOn_inner_of_memLp_top hMesh.isCompact_domain hv
  rw [meshGradNorm_eq_vecL2Norm_gradOn hMesh hv_int]
  exact vecL2Norm_le_sizingConst_mul_sqrt_rajan_div_sliverConst hNet hMesh hD hSz hv

end Papers.arxiv_2412_02551
