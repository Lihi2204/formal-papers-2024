module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningchen Ying, Kwunlun Chu, Shingyu Leung,
   "A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators
   on Point Clouds", arXiv:2407.06467, https://arxiv.org/abs/2407.06467. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2407_06467.Consistency

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CLS-GSP Ghost Geometries, Test-Function Superconvergence, Poisson Collocation, and Surface LB

Mathematical constructions and structural theorems underlying the Section 2 ghost-point sampling
geometries and the Section 4 PDE and manifold eigenvalue discretizations in Ying, Chu, and Leung
(`arXiv:2407.06467`, Sections 2, 4.2, 4.4, and 4.5):

1. **Ghost-point geometries**: mean sample
   radius $\bar{r}$, half-maximum sample radius $r = \frac{1}{2} \max_i \|\mathbf{x}_i\|$, and
   uniformly spaced 2D circular ghost configurations.
2. **Section 4.2 test functions & superconvergence**:
   exact origin Laplacians $\Delta(\exp(-x^2 - y^2))(0) = -4$ and
   $\Delta(3\cos x - 4\sin y)(0) = -3$, together with order-$k$ superconvergence for
   $u_1(x, y) = \exp(-x^2 - y^2)$ at even polynomial degrees $k$.
3. **Section 4.4 2D Poisson collocation**: interior matrix $L$, exterior
   boundary matrix $L_1$, modified right-hand side $\mathbf{f} - L_1 \mathbf{g}$, stencil
   collocation equivalence, and exact polynomial PDE reproduction.
4. **Section 4.5 Lagrangian tangent-plane Laplace–Beltrami & Geršgorin stability**: tangent
hyperplane orthogonal projection,
   tangent-plane `CLS-GSP` Laplace–Beltrami operator and exact tangent-polynomial reproduction,
   right-half-plane Geršgorin eigenvalue stability ($\mathrm{Re}(\mu) \ge 0$), and normalized
   spherical harmonic eigenvalue error bounds ($E_{2, m} \le E_{\infty, m}$ for $m \ge 1$).

## Main declarations

* `meanSampleRadius`, `meanSampleRadius_pos`, `halfMaxSampleRadius`,
  `norm_div_two_le_halfMaxSampleRadius`, `circleGhostPoints2D`, `norm_circleGhostPoints2D`:
  ghost-point radius and circular allocation formulas.
* `laplacian_exp_neg_norm_sq_zero`, `isConsistentOfOrder_u1_exp_neg_norm_sq`,
  `laplacian_cos_sub_sin_zero`: Section 4.2 test-function Laplacians and even-degree
  superconvergence.
* `clsPoissonStencilWeight`, `clsPoissonInteriorMatrix`, `clsPoissonBoundaryMatrix`,
  `clsPoissonRHS`, `clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_iff`,
  `clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_of_mem_euclideanPolySubspace`: Section 4.4
  Poisson collocation system and exact polynomial reproduction.
* `tangentPlaneProject`, `tangentCoordProj`, `clsTangentLaplacianApprox`,
  `clsTangentLaplacianApprox_eq_of_mem_euclideanPolySubspace`,
  `re_eigenvalue_nonneg_of_isRowDiagDominant`, `re_eigenvalue_nonneg_of_diag_dominant`,
  `sphericalHarmonicExactEig`, `sphericalHarmonicRelL2Error`, `sphericalHarmonicRelLInfError`,
  `sphericalHarmonicRelL2Error_le_relLInfError`: Section 4.5 tangent-plane Laplace–Beltrami
  discretization, Geršgorin stability, and spherical harmonic error metrics.

## Source correspondence

`yinchuleu24_NoFormat.tex`:
*  (lines 269, 278, 586, 1014, 1093): `meanSampleRadius`,
  `halfMaxSampleRadius`, `circleGhostPoints2D`, `norm_circleGhostPoints2D`.
*  (lines 1012–1017): `laplacian_exp_neg_norm_sq_zero`,
  `isConsistentOfOrder_u1_exp_neg_norm_sq`, `laplacian_cos_sub_sin_zero`.
*  (lines 1126–1142, 1174): `clsPoissonStencilWeight`,
  `clsPoissonInteriorMatrix`, `clsPoissonBoundaryMatrix`, `clsPoissonRHS`,
  `clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_iff`,
  `clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_of_mem_euclideanPolySubspace`.
* , ,
   (lines 1217–1259, 1313–1318):
  `tangentPlaneProject`, `tangentCoordProj`, `clsTangentLaplacianApprox`,
  `clsTangentLaplacianApprox_eq_of_mem_euclideanPolySubspace`,
  `re_eigenvalue_nonneg_of_isRowDiagDominant`, `re_eigenvalue_nonneg_of_diag_dominant`,
  `sphericalHarmonicExactEig`, `sphericalHarmonicRelL2Error`, `sphericalHarmonicRelLInfError`,
  `sphericalHarmonicRelL2Error_le_relLInfError`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3.2 asymptotic scaling.
-/

public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2407_06467

/-! ### 1. Ghost-Point Sampling Geometries -/

section GhostGeometries

/-- Mean Euclidean distance $\bar{r} = \frac{1}{n} \sum_{i=1}^n \|\mathbf{x}_i\|$. -/
noncomputable def meanSampleRadius {D : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) : ℝ := (∑ i, ‖x i‖) / (Fintype.card ι : ℝ)

/-- Definitional formula for `meanSampleRadius`. -/
theorem meanSampleRadius_def {D : ℕ} {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin D)) :
    meanSampleRadius x = (∑ i, ‖x i‖) / (Fintype.card ι : ℝ) := by rfl

/-- Nonnegativity of `meanSampleRadius`. -/
theorem meanSampleRadius_nonneg {D : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) : 0 ≤ meanSampleRadius x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)

/-- Strict positivity of `meanSampleRadius` when `ι` is nonempty and at least one sample point is
nonzero. -/
theorem meanSampleRadius_pos {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → EuclideanSpace ℝ (Fin D)} (hne : ∃ i, x i ≠ 0) :
    0 < meanSampleRadius x := by
  obtain ⟨i₀, hi₀⟩ := hne
  rw [meanSampleRadius_def]
  refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
  exact Finset.sum_pos' (fun _ _ ↦ norm_nonneg _) ⟨i₀, Finset.mem_univ i₀, norm_pos_iff.mpr hi₀⟩

/-- Half the maximum Euclidean distance $r = \frac{1}{2} \max_i \|\mathbf{x}_i\|$. -/
noncomputable def halfMaxSampleRadius {D : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (1 / 2 : ℝ) * Finset.univ.fold max 0 (fun i ↦ ‖x i‖)

/-- Definitional formula for `halfMaxSampleRadius`. -/
theorem halfMaxSampleRadius_def {D : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) :
    halfMaxSampleRadius x = (1 / 2 : ℝ) * Finset.univ.fold max 0 (fun i ↦ ‖x i‖) := by rfl

/-- Nonnegativity of `halfMaxSampleRadius`. -/
theorem halfMaxSampleRadius_nonneg {D : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) : 0 ≤ halfMaxSampleRadius x := by
  classical
  rw [halfMaxSampleRadius_def]
  refine mul_nonneg (by norm_num) ?_
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => rw [Finset.fold_insert ha]; exact le_max_of_le_left (norm_nonneg _)

/-- Every sample point radius `‖x i‖ / 2` is bounded above by `halfMaxSampleRadius x`. -/
theorem norm_div_two_le_halfMaxSampleRadius {D : ℕ} {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) (i : ι) :
    ‖x i‖ / 2 ≤ halfMaxSampleRadius x := by
  classical
  have hfold : ∀ s : Finset ι, ∀ j ∈ s, ‖x j‖ ≤ s.fold max 0 (fun a ↦ ‖x a‖) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ hj; simp at hj
    | insert a s ha ih =>
      intro j hj
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih j hjs)
  rw [halfMaxSampleRadius_def]
  linarith [hfold Finset.univ i (Finset.mem_univ i)]

/-- Uniformly spaced 2D circular ghost sample points
$\hat{\mathbf{x}}_m = (r \cos(2\pi m / d), r \sin(2\pi m / d))$. -/
noncomputable def circleGhostPoints2D (d : ℕ) (r : ℝ) : Fin d → EuclideanSpace ℝ (Fin 2) :=
  fun m ↦ !₂[r * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) / (d : ℝ)),
    r * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) / (d : ℝ))]

/-- Definitional formula for `circleGhostPoints2D`. -/
theorem circleGhostPoints2D_def (d : ℕ) (r : ℝ) (m : Fin d) :
    circleGhostPoints2D d r m = !₂[r * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) / (d : ℝ)),
      r * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) / (d : ℝ))] := by rfl

/-- Every circular ghost point `circleGhostPoints2D d r m` has Euclidean norm `|r|`. -/
theorem norm_circleGhostPoints2D (d : ℕ) (r : ℝ) (m : Fin d) :
    ‖circleGhostPoints2D d r m‖ = |r| := by
  rw [circleGhostPoints2D_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  set θ : ℝ := 2 * Real.pi * ((m : ℕ) : ℝ) / (d : ℝ)
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
      r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]

/-- For `0 ≤ r`, `circleGhostPoints2D d r m` has Euclidean norm `r`. -/
theorem norm_circleGhostPoints2D_of_nonneg (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (m : Fin d) :
    ‖circleGhostPoints2D d r m‖ = r := (norm_circleGhostPoints2D d r m).trans (abs_of_nonneg hr)

end GhostGeometries

/-! ### 2. Section 4.2 Test Functions and Superconvergence -/

section LaplacianTestFunctions

/-- Exact Laplacian at the origin of the Section 4.2 Gaussian test function
$u_1(x, y) = \exp(-x^2 - y^2)$: $\Delta u_1(0, 0) = -4$. -/
theorem laplacian_exp_neg_norm_sq_zero :
    Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(z 0) ^ 2 - (z 1) ^ 2)) 0 = -4 := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.exp (-(z 0) ^ 2 - (z 1) ^ 2)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hu_cd : ContDiff ℝ 2 u :=
    (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2)).pow 2).neg).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := 2)).pow 2)).exp
  have hf1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ u z = u z • ((-2 * z 0) • π₀ + (-2 * z 1) • π₁) := fun z ↦ by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0) ^ 2)
        ((-2 * z 0) • π₀) z := by
      have h := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).pow 2).neg
      exact h.congr_fderiv (by ext v; simp [π₀])
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
        ((2 * z 1) • π₁) z := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)).pow 2
      exact h.congr_fderiv (by ext v; simp [π₁])
    exact (h0.sub h1).exp.fderiv.trans (by ext v; simp [u, π₀, π₁]; ring)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e
    ((hu_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  rw [Fin.sum_univ_two]
  have h0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (e 0)) 0 (e 0) = -2 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (e 0)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * y 0 * u y := funext fun y ↦ by
      rw [hf1 y]; simp [e, π₀, π₁, EuclideanSpace.basisFun_apply]; ring
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * y 0 * u y)
        ((-2 * (0 : EuclideanSpace ℝ (Fin 2)) 0) • fderiv ℝ u 0 +
          u 0 • ((-2 : ℝ) • π₀)) 0 := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * y 0)
          ((-2 : ℝ) • π₀) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0)).const_mul (-2)
      exact (hlin.mul (hu_cd.differentiable (by norm_num) 0).hasFDerivAt).congr_fderiv
        (by ext v; simp [π₀])
    rw [hfun, hd.fderiv]
    simp [u, e, π₀, EuclideanSpace.basisFun_apply]
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (e 1)) 0 (e 1) = -2 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (e 1)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * y 1 * u y := funext fun y ↦ by
      rw [hf1 y]; simp [e, π₀, π₁, EuclideanSpace.basisFun_apply]; ring
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * y 1 * u y)
        ((-2 * (0 : EuclideanSpace ℝ (Fin 2)) 1) • fderiv ℝ u 0 +
          u 0 • ((-2 : ℝ) • π₁)) 0 := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * y 1)
          ((-2 : ℝ) • π₁) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := 0)).const_mul (-2)
      exact (hlin.mul (hu_cd.differentiable (by norm_num) 0).hasFDerivAt).congr_fderiv
        (by ext v; simp [π₁])
    rw [hfun, hd.fderiv]
    simp [u, e, π₁, EuclideanSpace.basisFun_apply]
  rw [h0, h1]
  norm_num

/-- **Section 4.2 superconvergence for $u_1(x, y) = \exp(-x^2 - y^2)$**
(, line 1016): for every even polynomial degree `1 ≤ k`
(such as `k = 2` or `k = 4`), because $u_1$ is smooth and even
($u_1(-\mathbf{z}) = u_1(\mathbf{z})$), its $(k+1)$-th derivatives at `0` vanish and `CLS-GSP`
approximates $\Delta u_1(\mathbf{0}) = -4$ with consistency order `k` (one order higher than
`k - 1`). -/
theorem isConsistentOfOrder_u1_exp_neg_norm_sq {k : ℕ} (hk : 1 ≤ k) (hkeven : Even k)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (xHat : κ → EuclideanSpace ℝ (Fin 2))
    (hB : Function.Injective
      (Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix 2 k x)).mulVec) :
    IsConsistentOfOrder
      (fun h ↦ clsLaplacianApprox f (c₀ / h ^ 2) k (fun i ↦ h • x i) (fun m ↦ h • xHat m)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(z 0) ^ 2 - (z 1) ^ 2)))
      (-4) k := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.exp (-(z 0) ^ 2 - (z 1) ^ 2)
  have hu_cd : ContDiffAt ℝ (k + 2) u 0 :=
    ((((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := k + 2)).pow 2).neg).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := k + 2)).pow 2)).exp).contDiffAt
  have heven : ∀ z : EuclideanSpace ℝ (Fin 2), u (-z) = u z := fun z ↦ by
    simp [u]
  rw [← laplacian_exp_neg_norm_sq_zero]
  exact isConsistentOfOrder_succ_of_even hk hkeven hf hc₀ x xHat hB hu_cd heven

/-- Exact Laplacian at the origin of the Section 4.2 trigonometric test function
$u_2(x, y) = 3\cos x - 4\sin y$: $\Delta u_2(0, 0) = -3$. -/
theorem laplacian_cos_sub_sin_zero :
    Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ 3 * Real.cos (z 0) - 4 * Real.sin (z 1)) 0 = -3 := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 3 * Real.cos (z 0) - 4 * Real.sin (z 1)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hu_cd : ContDiff ℝ 2 u :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.cos).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sin)
  have hf1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ u z = (-3 * Real.sin (z 0)) • π₀ + (-4 * Real.cos (z 1)) • π₁ := fun z ↦ by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * Real.cos (y 0))
        ((-3 * Real.sin (z 0)) • π₀) z := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).cos.const_mul 3
      exact h.congr_fderiv (by ext v; simp [π₀]; ring)
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 4 * Real.sin (y 1))
        ((4 * Real.cos (z 1)) • π₁) z := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)).sin.const_mul 4
      exact h.congr_fderiv (by ext v; simp [π₁]; ring)
    exact (h0.sub h1).fderiv.trans (by ext v; simp [π₀, π₁]; ring)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e
    ((hu_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  rw [Fin.sum_univ_two]
  have h0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (e 0)) 0 (e 0) = -3 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (e 0)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ -3 * Real.sin (y 0) := funext fun y ↦ by
      rw [hf1 y]; simp [e, π₀, π₁, EuclideanSpace.basisFun_apply]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -3 * Real.sin (y 0))
        ((-3 * Real.cos 0) • π₀) 0 := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0)).sin.const_mul (-3)
      exact h.congr_fderiv (by ext v; simp [π₀])
    rw [hfun, hd.fderiv]
    simp [e, π₀, EuclideanSpace.basisFun_apply]
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (e 1)) 0 (e 1) = 0 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (e 1)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * Real.cos (y 1) := funext fun y ↦ by
      rw [hf1 y]; simp [e, π₀, π₁, EuclideanSpace.basisFun_apply]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * Real.cos (y 1))
        ((4 * Real.sin 0) • π₁) 0 := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := 0)).cos.const_mul (-4)
      exact h.congr_fderiv (by ext v; simp [π₁])
    rw [hfun, hd.fderiv]
    simp [e, π₁, EuclideanSpace.basisFun_apply]
  rw [h0, h1]
  norm_num

end LaplacianTestFunctions

/-! ### 3. Section 4.4 Two-Dimensional Poisson Collocation -/

section PoissonCollocation

/-- Local CLS-GSP Poisson stencil weight at interior point `i` for node `q : ι ⊕ ιB`. -/
noncomputable def clsPoissonStencilWeight (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι ιB κ : Type*}
    [DecidableEq ι] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB))
    (i : ι) (q : ι ⊕ ιB) : ℝ :=
  if hq : q ∈ stencil i then
    clsLaplacianWeightsAt f c k (x i) (fun p : stencil i ↦ Sum.elim x xB p.1)
      (xHat i) (Sum.inl ⟨q, hq⟩)
  else 0

/-- Definitional formula for `clsPoissonStencilWeight`. -/
theorem clsPoissonStencilWeight_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι ιB κ : Type*}
    [DecidableEq ι] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB))
    (i : ι) (q : ι ⊕ ιB) :
    clsPoissonStencilWeight f c k x xB xHat stencil i q =
      if hq : q ∈ stencil i then
        clsLaplacianWeightsAt f c k (x i) (fun p : stencil i ↦ Sum.elim x xB p.1)
          (xHat i) (Sum.inl ⟨q, hq⟩)
      else 0 := by rfl

/-- Evaluation of `clsPoissonStencilWeight` on a stencil member `hq : q ∈ stencil i`. -/
@[simp] theorem clsPoissonStencilWeight_of_mem (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ}
    {ι ιB κ : Type*} [DecidableEq ι] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB))
    (i : ι) {q : ι ⊕ ιB} (hq : q ∈ stencil i) :
    clsPoissonStencilWeight f c k x xB xHat stencil i q =
      clsLaplacianWeightsAt f c k (x i) (fun p : stencil i ↦ Sum.elim x xB p.1)
        (xHat i) (Sum.inl ⟨q, hq⟩) := dite_eq_left hq

/-- Vanishing of `clsPoissonStencilWeight` outside `stencil i`. -/
@[simp] theorem clsPoissonStencilWeight_of_notMem (f : ℝ → ℝ) (c : ℝ) (k : ℕ)
    {D : ℕ} {ι ιB κ : Type*} [DecidableEq ι] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB))
    (i : ι) {q : ι ⊕ ιB} (hq : q ∉ stencil i) :
    clsPoissonStencilWeight f c k x xB xHat stencil i q = 0 := dite_eq_right hq

/-- The $N \times N$ interior differentiation matrix $L$ for the CLS-GSP Poisson collocation
system $L \mathbf{u} + L_1 \mathbf{g} = \mathbf{f}$. -/
noncomputable def clsPoissonInteriorMatrix (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι ιB κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if j = i then clsPoissonStencilWeight f c k x xB xHat stencil i (Sum.inl i) -
    ∑ q, clsPoissonStencilWeight f c k x xB xHat stencil i q
    else clsPoissonStencilWeight f c k x xB xHat stencil i (Sum.inl j)

/-- Definitional formula for `clsPoissonInteriorMatrix`. -/
theorem clsPoissonInteriorMatrix_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι ιB κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB)) :
    clsPoissonInteriorMatrix f c k x xB xHat stencil = Matrix.of fun i j ↦
      if j = i then clsPoissonStencilWeight f c k x xB xHat stencil i (Sum.inl i) -
        ∑ q, clsPoissonStencilWeight f c k x xB xHat stencil i q
      else clsPoissonStencilWeight f c k x xB xHat stencil i (Sum.inl j) := by rfl

/-- The $N \times N_b$ exterior boundary-node differentiation matrix $L_1$ for the CLS-GSP
Poisson collocation system $L \mathbf{u} = \mathbf{f} - L_1 \mathbf{g}$. -/
noncomputable def clsPoissonBoundaryMatrix (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι ιB κ : Type*}
    [DecidableEq ι] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB)) : Matrix ι ιB ℝ :=
  Matrix.of fun i b ↦ clsPoissonStencilWeight f c k x xB xHat stencil i (Sum.inr b)

/-- Definitional formula for `clsPoissonBoundaryMatrix`. -/
theorem clsPoissonBoundaryMatrix_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι ιB κ : Type*}
    [DecidableEq ι] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB)) :
    clsPoissonBoundaryMatrix f c k x xB xHat stencil =
      Matrix.of fun i b ↦ clsPoissonStencilWeight f c k x xB xHat stencil i (Sum.inr b) := by rfl

/-- The modified right-hand side vector $\mathbf{f} - L_1 \mathbf{g}$ for the reduced
interior CLS-GSP Poisson system $L \mathbf{u} = \mathbf{f} - L_1 \mathbf{g}$. -/
noncomputable def clsPoissonRHS (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι ιB κ : Type*}
    [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB))
    (rhs g : EuclideanSpace ℝ (Fin D) → ℝ) : ι → ℝ :=
  (fun i ↦ rhs (x i)) - clsPoissonBoundaryMatrix f c k x xB xHat stencil *ᵥ fun b ↦ g (xB b)

/-- Definitional formula for `clsPoissonRHS`. -/
theorem clsPoissonRHS_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι ιB κ : Type*}
    [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D)) (xB : ιB → EuclideanSpace ℝ (Fin D))
    (xHat : ι → κ → EuclideanSpace ℝ (Fin D)) (stencil : ι → Finset (ι ⊕ ιB))
    (rhs g : EuclideanSpace ℝ (Fin D) → ℝ) :
    clsPoissonRHS f c k x xB xHat stencil rhs g = (fun i ↦ rhs (x i)) -
      clsPoissonBoundaryMatrix f c k x xB xHat stencil *ᵥ fun b ↦ g (xB b) := by rfl

/-- Collocation equivalence: `(L *ᵥ u_vec) = clsPoissonRHS ... rhs g` holds if and only if
the local CLS-GSP stencil sum at each `x i` equals `rhs (x i)`. -/
theorem clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_iff (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ}
    {ι ιB κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D))
    (xB : ιB → EuclideanSpace ℝ (Fin D)) (xHat : ι → κ → EuclideanSpace ℝ (Fin D))
    (stencil : ι → Finset (ι ⊕ ιB)) (u rhs g : EuclideanSpace ℝ (Fin D) → ℝ) :
    clsPoissonInteriorMatrix f c k x xB xHat stencil *ᵥ (fun i ↦ u (x i)) =
        clsPoissonRHS f c k x xB xHat stencil rhs g ↔
      ∀ i, (∑ q : stencil i,
        clsLaplacianWeightsAt f c k (x i) (fun p : stencil i ↦ Sum.elim x xB p.1)
          (xHat i) (Sum.inl q) *
          (Sum.elim (fun j ↦ u (x j)) (fun b ↦ g (xB b)) q.1 - u (x i))) = rhs (x i) := by
  let w := clsPoissonStencilWeight f c k x xB xHat stencil
  have hrow : ∀ i : ι,
      (clsPoissonInteriorMatrix f c k x xB xHat stencil *ᵥ (fun j ↦ u (x j))) i +
        (clsPoissonBoundaryMatrix f c k x xB xHat stencil *ᵥ (fun b ↦ g (xB b))) i =
      ∑ q : stencil i, clsLaplacianWeightsAt f c k (x i)
        (fun p : stencil i ↦ Sum.elim x xB p.1) (xHat i) (Sum.inl q) *
        (Sum.elim (fun j ↦ u (x j)) (fun b ↦ g (xB b)) q.1 - u (x i)) := by
    intro i
    let gq : ι ⊕ ιB → ℝ :=
      fun q ↦ w i q * (Sum.elim (fun j ↦ u (x j)) (fun b ↦ g (xB b)) q - u (x i))
    have hL : (clsPoissonInteriorMatrix f c k x xB xHat stencil *ᵥ (fun j ↦ u (x j))) i =
        (∑ j : ι, w i (Sum.inl j) * u (x j)) - (∑ q : ι ⊕ ιB, w i q) * u (x i) := by
      simp only [Matrix.mulVec, dotProduct, clsPoissonInteriorMatrix_def, Matrix.of_apply]
      change (∑ j : ι, (if j = i then w i (Sum.inl i) - ∑ q, w i q else w i (Sum.inl j)) *
        u (x j)) = _
      have hite : ∀ j : ι,
          (if j = i then w i (Sum.inl i) - ∑ q, w i q else w i (Sum.inl j)) * u (x j) =
            w i (Sum.inl j) * u (x j) - (if j = i then (∑ q, w i q) * u (x i) else 0) :=
        fun j ↦ by split_ifs with hij <;> [subst hij; skip] <;> ring
      simp_rw [hite]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
    have hB : (clsPoissonBoundaryMatrix f c k x xB xHat stencil *ᵥ (fun b ↦ g (xB b))) i =
        ∑ b : ιB, w i (Sum.inr b) * g (xB b) := by
      simp [Matrix.mulVec, dotProduct, clsPoissonBoundaryMatrix_def, w]
    have hsum_q : (∑ q : ι ⊕ ιB, gq q) = (∑ j : ι, w i (Sum.inl j) * u (x j)) -
        (∑ q : ι ⊕ ιB, w i q) * u (x i) + ∑ b : ιB, w i (Sum.inr b) * g (xB b) := by
      simp_rw [gq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr]; ring
    have hfilter : (∑ q : ι ⊕ ιB, gq q) = ∑ q ∈ stencil i, gq q := by
      have hset : Finset.univ.filter (· ∈ stencil i) = stencil i := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hset, Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q ∈ stencil i <;> simp [gq, w, hq]
    have hsub : (∑ q : stencil i, clsLaplacianWeightsAt f c k (x i)
        (fun p : stencil i ↦ Sum.elim x xB p.1) (xHat i) (Sum.inl q) *
        (Sum.elim (fun j ↦ u (x j)) (fun b ↦ g (xB b)) q.1 - u (x i))) =
        ∑ q : ι ⊕ ιB, gq q := by
      rw [hfilter, ← Finset.sum_attach (stencil i) gq]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [gq, w, q.2]
    rw [hL, hB, ← hsum_q, hsub]
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [clsPoissonRHS_def, Pi.sub_apply, eq_sub_iff_add_eq]
  exact ⟨fun h ↦ (hrow i).symm.trans h, fun h ↦ (hrow i).trans h⟩

/-- **Exact CLS-GSP Poisson collocation for polynomial solutions**: if
`u ∈ euclideanPolySubspace D k` solves $\Delta u = \mathrm{rhs}$ at the interior nodes `x i`,
`g` agrees with `u` on exterior boundary nodes `xB b`, and each local stencil matrix is full
column rank, then `u` is an exact solution of $L \mathbf{u} = \mathbf{f} - L_1 \mathbf{g}$. -/
theorem clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_of_mem_euclideanPolySubspace
    {D : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    {ι ιB κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB] [DecidableEq ιB] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin D))
    (xB : ιB → EuclideanSpace ℝ (Fin D)) (xHat : ι → κ → EuclideanSpace ℝ (Fin D))
    (stencil : ι → Finset (ι ⊕ ιB))
    (hM : ∀ i, Function.Injective (clsSaddleMatrixAt f c k (x i)
      (fun p : stencil i ↦ Sum.elim x xB p.1) (xHat i)).mulVec)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} (hu : u ∈ RadialBasis.euclideanPolySubspace D k)
    (rhs g : EuclideanSpace ℝ (Fin D) → ℝ)
    (hpde : ∀ i, Δ u (x i) = rhs (x i))
    (hbc : ∀ b, g (xB b) = u (xB b)) :
    clsPoissonInteriorMatrix f c k x xB xHat stencil *ᵥ (fun i ↦ u (x i)) =
      clsPoissonRHS f c k x xB xHat stencil rhs g := by
  rw [clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_iff]
  intro i
  have heq : (∑ q : stencil i,
      clsLaplacianWeightsAt f c k (x i) (fun p : stencil i ↦ Sum.elim x xB p.1)
        (xHat i) (Sum.inl q) *
        (Sum.elim (fun j ↦ u (x j)) (fun b ↦ g (xB b)) q.1 - u (x i))) =
      clsLaplacianApproxAt f c k (x i) (fun p : stencil i ↦ Sum.elim x xB p.1) (xHat i) u := by
    rw [clsLaplacianApproxAt_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases q with ⟨j | b, hq⟩ <;> simp [hbc]
  rw [heq, clsLaplacianApproxAt_eq_of_mem_euclideanPolySubspace hf hc k (x i) (hM i) hu, hpde i]

end PoissonCollocation

/-! ### 4. Section 4.5 Surface Laplace–Beltrami, Geršgorin Stability, and Eigenvalue Errors -/

section SurfaceLaplaceBeltrami

/-- Orthogonal projection $P_{\mathbf{n}}(\mathbf{z}) = \mathbf{z} - \langle \mathbf{z},
\mathbf{n} \rangle \mathbf{n}$ onto the tangent hyperplane orthogonal to a unit normal
$\mathbf{n}$ (Lagrangian surface Laplace-Beltrami approach, Section 4.5). -/
noncomputable def tangentPlaneProject {D : ℕ} (nVec z : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  z - (⟪z, nVec⟫_ℝ) • nVec

/-- Definitional formula for `tangentPlaneProject`. -/
theorem tangentPlaneProject_def {D : ℕ} (nVec z : EuclideanSpace ℝ (Fin D)) :
    tangentPlaneProject nVec z = z - (⟪z, nVec⟫_ℝ) • nVec := by rfl

/-- When `‖nVec‖ = 1`, `tangentPlaneProject nVec z` is orthogonal to `nVec`. -/
theorem inner_tangentPlaneProject_self {D : ℕ} {nVec : EuclideanSpace ℝ (Fin D)}
    (hn : ‖nVec‖ = 1) (z : EuclideanSpace ℝ (Fin D)) :
    ⟪tangentPlaneProject nVec z, nVec⟫_ℝ = 0 := by
  rw [tangentPlaneProject_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn]
  simp

/-- When `‖nVec‖ = 1`, `tangentPlaneProject nVec` is idempotent. -/
theorem tangentPlaneProject_idem {D : ℕ} {nVec : EuclideanSpace ℝ (Fin D)}
    (hn : ‖nVec‖ = 1) (z : EuclideanSpace ℝ (Fin D)) :
    tangentPlaneProject nVec (tangentPlaneProject nVec z) = tangentPlaneProject nVec z := by
  rw [tangentPlaneProject_def, inner_tangentPlaneProject_self hn, zero_smul, sub_zero]

/-- Pythagoras decomposition for `tangentPlaneProject` when `‖nVec‖ = 1`. -/
theorem norm_tangentPlaneProject_sq {D : ℕ} {nVec : EuclideanSpace ℝ (Fin D)}
    (hn : ‖nVec‖ = 1) (z : EuclideanSpace ℝ (Fin D)) :
    ‖tangentPlaneProject nVec z‖ ^ 2 + ⟪z, nVec⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
  rw [tangentPlaneProject_def, norm_sub_sq_real, inner_smul_right, real_inner_comm nVec z,
    norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
  ring

/-- Local tangent-frame coordinate projection from $\mathbb{R}^{D+1}$ onto $\mathbb{R}^D$
associated with tangent frame $e : \mathrm{Fin}\ D \to \mathbb{R}^{D+1}$. -/
noncomputable def tangentCoordProj {D : ℕ} (e : Fin D → EuclideanSpace ℝ (Fin (D + 1)))
    (z : EuclideanSpace ℝ (Fin (D + 1))) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun p ↦ ⟪z, e p⟫_ℝ)

/-- Definitional formula for `tangentCoordProj`. -/
theorem tangentCoordProj_def {D : ℕ} (e : Fin D → EuclideanSpace ℝ (Fin (D + 1)))
    (z : EuclideanSpace ℝ (Fin (D + 1))) :
    tangentCoordProj e z = (EuclideanSpace.equiv (Fin D) ℝ).symm (fun p ↦ ⟪z, e p⟫_ℝ) := by rfl

/-- Coordinate evaluation of `tangentCoordProj`. -/
@[simp, grind =] theorem tangentCoordProj_apply {D : ℕ}
    (e : Fin D → EuclideanSpace ℝ (Fin (D + 1)))
    (z : EuclideanSpace ℝ (Fin (D + 1))) (p : Fin D) :
    tangentCoordProj e z p = ⟪z, e p⟫_ℝ := by rfl

/-- Lagrangian tangent-plane CLS-GSP Laplace-Beltrami approximation at $\mathbf{x}_0$ on a
hypersurface in $\mathbb{R}^{D+1}$ with orthonormal tangent frame $e : \mathrm{Fin}\ D \to
\mathbb{R}^{D+1}$ (Section 4.5): projects neighbor displacements $\mathbf{x}_i - \mathbf{x}_0$
onto $\mathbb{R}^D$ via `tangentCoordProj e` and applies the $D$-dimensional Euclidean
`CLS-GSP` Laplacian weights. -/
noncomputable def clsTangentLaplacianApprox (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (e : Fin D → EuclideanSpace ℝ (Fin (D + 1)))
    (x₀ : EuclideanSpace ℝ (Fin (D + 1))) (x : ι → EuclideanSpace ℝ (Fin (D + 1)))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin (D + 1)) → ℝ) : ℝ :=
  ∑ i, clsLaplacianWeightsA f c k (fun j ↦ tangentCoordProj e (x j - x₀)) xHat i *
    (u (x i) - u x₀)

/-- Definitional formula for `clsTangentLaplacianApprox`. -/
theorem clsTangentLaplacianApprox_def (f : ℝ → ℝ) (c : ℝ) (k : ℕ) {D : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (e : Fin D → EuclideanSpace ℝ (Fin (D + 1)))
    (x₀ : EuclideanSpace ℝ (Fin (D + 1))) (x : ι → EuclideanSpace ℝ (Fin (D + 1)))
    (xHat : κ → EuclideanSpace ℝ (Fin D)) (u : EuclideanSpace ℝ (Fin (D + 1)) → ℝ) :
    clsTangentLaplacianApprox f c k e x₀ x xHat u =
      ∑ i, clsLaplacianWeightsA f c k (fun j ↦ tangentCoordProj e (x j - x₀)) xHat i *
        (u (x i) - u x₀) := by rfl

/-- Exact polynomial Laplace-Beltrami reproduction in local tangent coordinates (Section 4.5):
if $u(\mathbf{z}) = p(\mathrm{tangentCoordProj}\ e\ (\mathbf{z} - \mathbf{x}_0))$ for a
$D$-variate polynomial $p \in \Pi_k(\mathbb{R}^D)$ and the projected tangent saddle matrix has
full column rank, then `clsTangentLaplacianApprox` equals $\Delta p(\mathbf{0})$ exactly. -/
theorem clsTangentLaplacianApprox_eq_of_mem_euclideanPolySubspace {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (e : Fin D → EuclideanSpace ℝ (Fin (D + 1)))
    (x₀ : EuclideanSpace ℝ (Fin (D + 1))) (x : ι → EuclideanSpace ℝ (Fin (D + 1)))
    (xHat : κ → EuclideanSpace ℝ (Fin D))
    (hM : Function.Injective
      (clsSaddleMatrix f c k (fun j ↦ tangentCoordProj e (x j - x₀)) xHat).mulVec)
    {p : EuclideanSpace ℝ (Fin D) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace D k) :
    clsTangentLaplacianApprox f c k e x₀ x xHat
      (fun z ↦ p (tangentCoordProj e (z - x₀))) = Δ p 0 := by
  have hproj0 : tangentCoordProj e (x₀ - x₀) = 0 := by
    ext q; simp
  have heq : clsTangentLaplacianApprox f c k e x₀ x xHat
      (fun z ↦ p (tangentCoordProj e (z - x₀))) =
      clsLaplacianApprox f c k (fun j ↦ tangentCoordProj e (x j - x₀)) xHat p := by
    rw [clsTangentLaplacianApprox_def, clsLaplacianApprox_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hproj0]
  rw [heq, clsLaplacianApprox_eq_of_mem_euclideanPolySubspace hf hc k hM hp]

/-- **Geršgorin right-half-plane stability** (, Section 4.5.1):
if a real square matrix $L$ is row diagonally dominant (`L.IsRowDiagDominant`) with nonnegative
diagonal entries (`∀ i, 0 ≤ L i i`), then every complex eigenvalue $\mu$ of $L$ satisfies
$0 \le \mathrm{Re}(\mu)$. -/
theorem re_eigenvalue_nonneg_of_isRowDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (hdom : L.IsRowDiagDominant) (hdiag : ∀ i, 0 ≤ L i i)
    {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : L.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) : 0 ≤ μ.re := by
  let Lℂ : Matrix ι ι ℂ := L.map (algebraMap ℝ ℂ)
  obtain ⟨i, hmem⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul heig hv
  rw [Matrix.mem_gershgorinRowDisk_iff] at hmem
  have hoff : Lℂ.offDiagRowSum i = L.offDiagRowSum i := by
    simp [Matrix.offDiagRowSum_def, Lℂ]
  have hrad : Lℂ.offDiagRowSum i ≤ L i i := by
    rw [hoff]
    exact (hdom i).trans_eq (by simp [Real.norm_eq_abs, abs_of_nonneg (hdiag i)])
  have hre : (L i i : ℝ) - μ.re ≤ ‖μ - Lℂ i i‖ := by
    have h := Complex.abs_re_le_norm (Lℂ i i - μ)
    rw [norm_sub_rev] at h
    simpa [Lℂ, Complex.sub_re, Complex.ofReal_re] using (le_abs_self _).trans h
  linarith

/-- **Geršgorin right-half-plane stability (explicit sum form)** (Section 4.5.1): if a real
square matrix $L$ satisfies $\sum_{j \ne i} |L_{ij}| \le L_{ii}$ for all $i$, then every
complex eigenvalue $\mu$ of $L$ satisfies $0 \le \mathrm{Re}(\mu)$. -/
theorem re_eigenvalue_nonneg_of_diag_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |L i j| ≤ L i i)
    {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : L.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) : 0 ≤ μ.re := by
  have hdiag : ∀ i, 0 ≤ L i i := fun i ↦
    le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hdom i)
  have hrow : L.IsRowDiagDominant := fun i ↦ by
    rw [Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_nonneg (hdiag i)]
    simpa [Real.norm_eq_abs] using hdom i
  exact re_eigenvalue_nonneg_of_isRowDiagDominant L hrow hdiag hv heig

/-- Exact $m$-th eigenvalue $\lambda_m = m(m + 1)$ of $-\Delta_{S^2}$ on $S^2$. -/
def sphericalHarmonicExactEig (m : ℕ) : ℝ := (m : ℝ) * ((m : ℝ) + 1)

/-- Definitional formula for `sphericalHarmonicExactEig`. -/
@[simp, grind =] theorem sphericalHarmonicExactEig_def (m : ℕ) :
    sphericalHarmonicExactEig m = (m : ℝ) * ((m : ℝ) + 1) := by rfl

/-- For every positive spherical harmonic mode `1 ≤ m`, $\lambda_m = m(m + 1) > 0$. -/
theorem sphericalHarmonicExactEig_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < sphericalHarmonicExactEig m := by
  rw [sphericalHarmonicExactEig_def]
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Normalized $L_2$ relative eigenvalue error $E_{2, m}$ for mode $m \ge 1$. -/
noncomputable def sphericalHarmonicRelL2Error (m : ℕ) (_hm : 1 ≤ m)
    (eigNum : Fin (2 * m + 1) → ℝ) : ℝ :=
  Real.sqrt ((1 / ((2 * m + 1 : ℕ) : ℝ)) * ∑ i : Fin (2 * m + 1),
    ((eigNum i - sphericalHarmonicExactEig m) / sphericalHarmonicExactEig m) ^ 2)

/-- Definitional formula for `sphericalHarmonicRelL2Error`. -/
theorem sphericalHarmonicRelL2Error_def (m : ℕ) (hm : 1 ≤ m)
    (eigNum : Fin (2 * m + 1) → ℝ) :
    sphericalHarmonicRelL2Error m hm eigNum =
      Real.sqrt ((1 / ((2 * m + 1 : ℕ) : ℝ)) * ∑ i : Fin (2 * m + 1),
        ((eigNum i - sphericalHarmonicExactEig m) / sphericalHarmonicExactEig m) ^ 2) := by rfl

/-- Normalized $L_\infty$ relative eigenvalue error $E_{\infty, m}$ for mode $m \ge 1$. -/
noncomputable def sphericalHarmonicRelLInfError (m : ℕ) (_hm : 1 ≤ m)
    (eigNum : Fin (2 * m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ fun i : Fin (2 * m + 1) ↦
    |(eigNum i - sphericalHarmonicExactEig m) / sphericalHarmonicExactEig m|

/-- Definitional formula for `sphericalHarmonicRelLInfError`. -/
theorem sphericalHarmonicRelLInfError_def (m : ℕ) (hm : 1 ≤ m)
    (eigNum : Fin (2 * m + 1) → ℝ) :
    sphericalHarmonicRelLInfError m hm eigNum =
      Finset.univ.sup' ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ fun i : Fin (2 * m + 1) ↦
        |(eigNum i - sphericalHarmonicExactEig m) / sphericalHarmonicExactEig m| := by rfl

/-- The normalized $L_\infty$ spherical harmonic eigenvalue error is nonnegative. -/
theorem sphericalHarmonicRelLInfError_nonneg (m : ℕ) (hm : 1 ≤ m)
    (eigNum : Fin (2 * m + 1) → ℝ) :
    0 ≤ sphericalHarmonicRelLInfError m hm eigNum := by
  rw [sphericalHarmonicRelLInfError_def]
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin (2 * m + 1) ↦
    |(eigNum i - sphericalHarmonicExactEig m) / sphericalHarmonicExactEig m|)
    (Finset.mem_univ ⟨0, Nat.succ_pos _⟩))

/-- The normalized $L_2$ spherical harmonic eigenvalue error is bounded above by $E_{\infty, m}$. -/
theorem sphericalHarmonicRelL2Error_le_relLInfError (m : ℕ) (hm : 1 ≤ m)
    (eigNum : Fin (2 * m + 1) → ℝ) :
    sphericalHarmonicRelL2Error m hm eigNum ≤ sphericalHarmonicRelLInfError m hm eigNum := by
  rw [sphericalHarmonicRelL2Error_def]
  set E := sphericalHarmonicRelLInfError m hm eigNum
  have hE : 0 ≤ E := sphericalHarmonicRelLInfError_nonneg m hm eigNum
  have hsum : (∑ i : Fin (2 * m + 1),
      ((eigNum i - sphericalHarmonicExactEig m) / sphericalHarmonicExactEig m) ^ 2) ≤
      ((2 * m + 1 : ℕ) : ℝ) * E ^ 2 := by
    have hconst : (∑ _ : Fin (2 * m + 1), E ^ 2) = ((2 * m + 1 : ℕ) : ℝ) * E ^ 2 := by simp
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hconst
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.le_sup' (fun j : Fin (2 * m + 1) ↦
      |(eigNum j - sphericalHarmonicExactEig m) / sphericalHarmonicExactEig m|)
      (Finset.mem_univ i)) 2
  have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have havg : (1 / ((2 * m + 1 : ℕ) : ℝ)) * (∑ i : Fin (2 * m + 1),
      ((eigNum i - sphericalHarmonicExactEig m) / sphericalHarmonicExactEig m) ^ 2) ≤ E ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hpos.ne'])
  exact (Real.sqrt_le_sqrt havg).trans_eq (Real.sqrt_sq hE)

end SurfaceLaplaceBeltrami

end Papers.arxiv_2407_06467
