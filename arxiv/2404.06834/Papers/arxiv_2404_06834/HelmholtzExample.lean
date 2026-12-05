module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanhang Lei, Zhen Lei, Lei Shi, Chenyu
   Zeng, "An Efficient Deep Learning Approach for Approximating Parameter-to-Solution Maps of
   PDEs", arXiv:2404.06834, https://arxiv.org/abs/2404.06834. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06834.RbfFdPod
public import Papers.arxiv_2404_06834.NeuralNetOps
public import PaperLib.NumericalAnalysis.Approximation.Multiquadric

import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Parametric 2D Helmholtz Benchmark, Inverse Multiquadric SPD, and Affine ReLU Realizability

This module formalizes the two-dimensional parametric Helmholtz boundary value problem on an
irregular polar star-shaped domain, unconditional strict positive definiteness of the inverse
multiquadric (IMQ) radial basis kernel, and affine-in-parameter RBF-FD decomposition together with
exact depth-1 ReLU neural network realizability under standard Lean axioms:

1. **Irregular Polar Star-Shaped Domain**:
   * Smooth $2\pi$-periodic polar radius $r(\theta) = \frac{4}{5} + \frac{1}{10}(\sin 6\theta +
     \sin 3\theta)$ (`helmholtzPolarRadius`), periodicity (`helmholtzPolarRadius_periodic`),
     $C^\infty$ smoothness (`contDiff_helmholtzPolarRadius`), and sharp two-sided bounds
     $\frac{3}{5} \le r(\theta) \le 1$ (`helmholtzPolarRadius_bounds`, `helmholtzPolarRadius_pos`).
   * Polar angle `polarAngle`, closed polar boundary curve `helmholtzBoundaryCurve`, and open
     polar interior `helmholtzDomain`, together with ball inclusions
     (`ball_subset_helmholtzDomain`, `helmholtzDomain_subset_ball`), boundedness
     (`isBounded_helmholtzDomain`), star-convexity about the origin
     (`starConvex_zero_helmholtzDomain`), boundary norm and angle-periodicity invariance
     (`norm_helmholtzBoundaryCurve`, `helmholtzPolarRadius_polarAngle_boundaryCurve`), and ray
     membership characterization (`helmholtzBoundaryCurve_not_mem`,
     `smul_helmholtzBoundaryCurve_mem_iff`).
2. **Inverse Multiquadric (IMQ) Strict Positive Definiteness**:
   * IMQ radial profile $\varphi(r) = (1 + r^2)^{-1/2}$ (`imqProfile`), global $C^\infty$
     regularity of translated/scaled IMQ basis functions `rbfAt imqProfile ε y` on
     `EuclideanSpace ℝ (Fin d)` including at the center $x = y$ (`contDiff_rbfAt_imqProfile`),
     and unconditional strict positive definiteness of `rbfKernel imqProfile ε` for every dimension
     $d$ and shape parameter $\varepsilon > 0$ (`isStrictlyCPD_bot_imqKernel`) via the
     Laplace--Gamma integral representation and Gaussian strict positive definiteness.
   * Positive definiteness (`posDef_localRbfMatrix_imq`), invertibility
     (`isUnit_localRbfMatrix_imq`), and polynomial-free RBF-FD stencil weight equations
     (`imq_rbfFdWeights_system`) for arbitrary distinct stencil nodes.
3. **2D Parametric Helmholtz Differential Operator**:
   * Compact convex parameter box $\mathcal{D} = [\frac{1}{10}, 4] \times [0, 2]$
     (`helmholtzParamDomain`), smooth forcing `helmholtzForcing`, and homogeneous Dirichlet
     boundary data `helmholtzBoundaryData`.
   * Pointwise second-order differential expression `helmholtzDiffExpr`, the $C^\infty$ function
     submodule `smoothFuncSubmodule`, linear coordinate second derivatives `partialXXSmooth` and
     `partialYYSmooth` extended via `LinearMap.exists_extend` to `partialXXLin` and `partialYYLin`,
     and the global $\mathbb{R}$-linear operator `helmholtzLinearOp` agreeing with
     `helmholtzDiffExpr` on all smooth functions (`helmholtzLinearOp_apply_of_contDiff`), with
     explicit closed-form evaluation on IMQ basis functions (`partialXXLin_rbfAt_imqProfile`,
     `partialYYLin_rbfAt_imqProfile`, `helmholtzLinearOp_rbfAt_imqProfile`) and affine parameter
     splitting (`helmholtzLinearOp_affine_decomp`).
4. **Affine-in-$\mu$ RBF-FD Stiffness & Exact Depth-1 ReLU Realizability**:
   * Affine parameter decomposition of local stencil weights (`rbfFdWeights_affine_decomp`), global
     stencil matrices (`globalStencilMatrix_affine_decomp`), full Dirichlet system matrices via the
     homogeneous top-block lift `rbfFdHomogMatrix` (`rbfFdSystemMatrix_affine_decomp`), and POD
     reduced system matrices (`reducedMatrix_rbfFd_affine_decomp`), specialized to the 2D
     Helmholtz operator (`helmholtzReducedMatrix_affine_decomp`).
   * Explicit depth-1 ReLU neural networks `affineMatrixNet` and `affineVecNet` realizing arbitrary
     affine matrix-valued and vector-valued parameter maps with zero approximation error
     (`matrVec_realizeRelu_affineMatrixNet`, `realizeRelu_affineVecNet`), $\ell_0$ sparsity bounds
     (`nnzCount_affineMatrixNet_le`, `nnzCount_affineVecNet_le`), and exact transpose sparsity
     invariance (`nnzCount_affineMatrixNet_transpose`).

## Main declarations

* `Papers.arxiv_2404_06834.helmholtzPolarRadius`, `Papers.arxiv_2404_06834.polarAngle`,
  `Papers.arxiv_2404_06834.helmholtzBoundaryCurve`, `Papers.arxiv_2404_06834.helmholtzDomain`,
  `Papers.arxiv_2404_06834.starConvex_zero_helmholtzDomain`,
  `Papers.arxiv_2404_06834.helmholtzBoundaryCurve_not_mem`
* `Papers.arxiv_2404_06834.imqProfile`, `Papers.arxiv_2404_06834.contDiff_rbfAt_imqProfile`,
  `Papers.arxiv_2404_06834.isStrictlyCPD_bot_imqKernel`,
  `Papers.arxiv_2404_06834.posDef_localRbfMatrix_imq`,
  `Papers.arxiv_2404_06834.isUnit_localRbfMatrix_imq`,
  `Papers.arxiv_2404_06834.imq_rbfFdWeights_system`
* `Papers.arxiv_2404_06834.helmholtzParamDomain`, `Papers.arxiv_2404_06834.helmholtzForcing`,
  `Papers.arxiv_2404_06834.helmholtzBoundaryData`,
  `Papers.arxiv_2404_06834.helmholtzDiffExpr`, `Papers.arxiv_2404_06834.smoothFuncSubmodule`,
  `Papers.arxiv_2404_06834.partialXXLin`, `Papers.arxiv_2404_06834.partialYYLin`,
  `Papers.arxiv_2404_06834.helmholtzLinearOp`,
  `Papers.arxiv_2404_06834.helmholtzLinearOp_apply_of_contDiff`,
  `Papers.arxiv_2404_06834.helmholtzLinearOp_rbfAt_imqProfile`
* `Papers.arxiv_2404_06834.rbfFdHomogMatrix`,
  `Papers.arxiv_2404_06834.rbfFdSystemMatrix_affine_decomp`,
  `Papers.arxiv_2404_06834.reducedMatrix_rbfFd_affine_decomp`,
  `Papers.arxiv_2404_06834.helmholtzReducedMatrix_affine_decomp`,
  `Papers.arxiv_2404_06834.affineMatrixNet`, `Papers.arxiv_2404_06834.affineVecNet`,
  `Papers.arxiv_2404_06834.matrVec_realizeRelu_affineMatrixNet`,
  `Papers.arxiv_2404_06834.nnzVec_vecMat`,
  `Papers.arxiv_2404_06834.nnzCount_affineMatrixNet_eq`,
  `Papers.arxiv_2404_06834.nnzCount_affineMatrixNet_transpose`,
  `Papers.arxiv_2404_06834.realizeRelu_affineVecNet`

## Source correspondence

* Section 4.2 (remark following Assumptions 1--3 on affine parameter dependency of $\mu \mapsto
  B_\mu$ and $\mu \mapsto (\mathbf{f}(\mu), \mathbf{g}(\mu))^T$): `rbfFdWeights_affine_decomp`,
  `globalStencilMatrix_affine_decomp`, `rbfFdHomogMatrix`, `rbfFdSystemMatrix_affine_decomp`,
  `reducedMatrix_rbfFd_affine_decomp`, `affineMatrixNet`, `matrVec_realizeRelu_affineMatrixNet`,
  `nnzVec_vecMat`, `nnzCount_affineMatrixNet_eq`, `nnzCount_affineMatrixNet_transpose`,
  `affineVecNet`, `realizeRelu_affineVecNet`.
* Section 5 (Eq. (5.1), Figure 1, and Section 5.1 IMQ RBF-FD discretization without polynomial
  augmentation): `helmholtzPolarRadius`, `helmholtzBoundaryCurve`, `helmholtzDomain`,
  `starConvex_zero_helmholtzDomain`, `imqProfile`, `contDiff_rbfAt_imqProfile`,
  `isStrictlyCPD_bot_imqKernel`, `posDef_localRbfMatrix_imq`, `imq_rbfFdWeights_system`,
  `helmholtzParamDomain`, `helmholtzForcing`, `helmholtzBoundaryData`, `helmholtzDiffExpr`,
  `helmholtzLinearOp`, `helmholtzLinearOp_apply_of_contDiff`,
  `helmholtzLinearOp_rbfAt_imqProfile`, `helmholtzReducedMatrix_affine_decomp`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_06834

/-! ### 1. Irregular Polar Star-Shaped Domain -/

/-- Polar radius profile $r(\theta) = \frac{4}{5} + \frac{1}{10}(\sin(6\theta) + \sin(3\theta))$
parametrizing the boundary of the irregular star-shaped domain in $\mathbb{R}^2$. -/
noncomputable def helmholtzPolarRadius (θ : ℝ) : ℝ :=
  4 / 5 + (1 / 10) * (Real.sin (6 * θ) + Real.sin (3 * θ))

/-- Definitional formula for `helmholtzPolarRadius`. -/
theorem helmholtzPolarRadius_def (θ : ℝ) :
    helmholtzPolarRadius θ = 4 / 5 + (1 / 10) * (Real.sin (6 * θ) + Real.sin (3 * θ)) := rfl

/-- The polar radius profile `helmholtzPolarRadius` is $2\pi$-periodic. -/
theorem helmholtzPolarRadius_periodic : Function.Periodic helmholtzPolarRadius (2 * Real.pi) := by
  intro θ
  have h6 : 6 * (θ + 2 * Real.pi) = 6 * θ + (6 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 3 * (θ + 2 * Real.pi) = 3 * θ + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [helmholtzPolarRadius_def, helmholtzPolarRadius_def, h6, h3,
    Real.sin_periodic.nat_mul 6 (6 * θ), Real.sin_periodic.nat_mul 3 (3 * θ)]

/-- Global $C^\infty$ smoothness of `helmholtzPolarRadius`. -/
theorem contDiff_helmholtzPolarRadius : ContDiff ℝ (⊤ : ℕ∞) helmholtzPolarRadius := by
  unfold helmholtzPolarRadius
  fun_prop

/-- Sharp two-sided radial bounds $\frac{3}{5} \le r(\theta) \le 1$ for `helmholtzPolarRadius`. -/
theorem helmholtzPolarRadius_bounds (θ : ℝ) :
    3 / 5 ≤ helmholtzPolarRadius θ ∧ helmholtzPolarRadius θ ≤ 1 := by
  have h1 := Real.neg_one_le_sin (6 * θ)
  have h2 := Real.sin_le_one (6 * θ)
  have h3 := Real.neg_one_le_sin (3 * θ)
  have h4 := Real.sin_le_one (3 * θ)
  unfold helmholtzPolarRadius
  constructor <;> linarith

/-- Strict positivity of `helmholtzPolarRadius` at every angle $\theta \in \mathbb{R}$. -/
theorem helmholtzPolarRadius_pos (θ : ℝ) : 0 < helmholtzPolarRadius θ := by
  linarith [(helmholtzPolarRadius_bounds θ).1]

/-- Principal polar angle $\mathrm{arg}(x_0 + i x_1) \in (-\pi, \pi]$ of a point
$x \in \mathbb{R}^2$. -/
noncomputable def polarAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (⟨x 0, x 1⟩ : ℂ)

/-- Definitional formula for `polarAngle`. -/
theorem polarAngle_def (x : EuclideanSpace ℝ (Fin 2)) :
    polarAngle x = Complex.arg (⟨x 0, x 1⟩ : ℂ) := rfl

/-- Evaluation of `polarAngle` at the origin. -/
@[simp, grind =]
theorem polarAngle_zero : polarAngle 0 = 0 := by
  rw [polarAngle_def]
  have h0 : (⟨(0 : EuclideanSpace ℝ (Fin 2)) 0, (0 : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp
  rw [h0, Complex.arg_zero]

/-- Positive radial scaling leaves `polarAngle` invariant. -/
theorem polarAngle_smul (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    polarAngle (t • x) = polarAngle x := by
  have hmul : (⟨(t • x) 0, (t • x) 1⟩ : ℂ) = (t : ℂ) * (⟨x 0, x 1⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [polarAngle_def, hmul, Complex.arg_real_mul _ ht, polarAngle_def]

/-- Parametrized polar boundary curve $\theta \mapsto (r(\theta)\cos\theta, r(\theta)\sin\theta)$
in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def helmholtzBoundaryCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[helmholtzPolarRadius θ * Real.cos θ, helmholtzPolarRadius θ * Real.sin θ]

/-- Definitional formula for `helmholtzBoundaryCurve`. -/
theorem helmholtzBoundaryCurve_def (θ : ℝ) :
    helmholtzBoundaryCurve θ =
      !₂[helmholtzPolarRadius θ * Real.cos θ, helmholtzPolarRadius θ * Real.sin θ] := rfl

/-- The polar boundary curve `helmholtzBoundaryCurve` is $2\pi$-periodic. -/
theorem helmholtzBoundaryCurve_periodic :
    Function.Periodic helmholtzBoundaryCurve (2 * Real.pi) := by
  intro θ
  simp only [helmholtzBoundaryCurve_def, helmholtzPolarRadius_periodic θ,
    Real.cos_periodic θ, Real.sin_periodic θ]

/-- Global $C^\infty$ smoothness of the polar boundary parametrization `helmholtzBoundaryCurve`. -/
theorem contDiff_helmholtzBoundaryCurve : ContDiff ℝ (⊤ : ℕ∞) helmholtzBoundaryCurve := by
  have heq : helmholtzBoundaryCurve = fun θ : ℝ ↦
      (helmholtzPolarRadius θ * Real.cos θ) • !₂[(1 : ℝ), 0] +
        (helmholtzPolarRadius θ * Real.sin θ) • !₂[(0 : ℝ), 1] := by
    ext θ i
    fin_cases i <;> simp [helmholtzBoundaryCurve]
  rw [heq]
  have hr := contDiff_helmholtzPolarRadius
  fun_prop

/-- Euclidean norm of `helmholtzBoundaryCurve θ` equals `helmholtzPolarRadius θ`. -/
@[simp, grind =]
theorem norm_helmholtzBoundaryCurve (θ : ℝ) :
    ‖helmholtzBoundaryCurve θ‖ = helmholtzPolarRadius θ := by
  have hpos := (helmholtzPolarRadius_pos θ).le
  refine (sq_eq_sq₀ (norm_nonneg _) hpos).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [helmholtzBoundaryCurve]
  calc (helmholtzPolarRadius θ * Real.cos θ) ^ 2 + (helmholtzPolarRadius θ * Real.sin θ) ^ 2
      = helmholtzPolarRadius θ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = helmholtzPolarRadius θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Angle-periodicity invariance: evaluating `helmholtzPolarRadius` at the principal polar angle
`polarAngle (helmholtzBoundaryCurve θ)` recovers `helmholtzPolarRadius θ`. -/
@[simp, grind =]
theorem helmholtzPolarRadius_polarAngle_boundaryCurve (θ : ℝ) :
    helmholtzPolarRadius (polarAngle (helmholtzBoundaryCurve θ)) = helmholtzPolarRadius θ := by
  have hr : 0 < helmholtzPolarRadius θ := helmholtzPolarRadius_pos θ
  have hcplx : (⟨helmholtzBoundaryCurve θ 0, helmholtzBoundaryCurve θ 1⟩ : ℂ) =
      (helmholtzPolarRadius θ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext <;> simp [helmholtzBoundaryCurve, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have harg : polarAngle (helmholtzBoundaryCurve θ) =
      θ + (⌊(Real.pi - θ) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
    have hsub := Complex.arg_mul_cos_add_sin_mul_I_sub hr θ
    rw [polarAngle_def, hcplx]
    linarith
  rw [harg]
  exact helmholtzPolarRadius_periodic.int_mul ⌊(Real.pi - θ) / (2 * Real.pi)⌋ θ

/-- Open polar star-shaped interior domain
$\Omega = \{x \in \mathbb{R}^2 : \|x\|_2 < r(\mathrm{arg}(x))\}$. -/
def helmholtzDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ < helmholtzPolarRadius (polarAngle x)}

/-- Definitional formula for `helmholtzDomain`. -/
theorem helmholtzDomain_def :
    helmholtzDomain = {x | ‖x‖ < helmholtzPolarRadius (polarAngle x)} := rfl

/-- Membership characterization for `helmholtzDomain`. -/
@[simp, grind =]
theorem mem_helmholtzDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ helmholtzDomain ↔ ‖x‖ < helmholtzPolarRadius (polarAngle x) := Iff.rfl

/-- The origin belongs to `helmholtzDomain`. -/
theorem zero_mem_helmholtzDomain : (0 : EuclideanSpace ℝ (Fin 2)) ∈ helmholtzDomain := by
  simp [helmholtzDomain, helmholtzPolarRadius_pos]

/-- `helmholtzDomain` is nonempty. -/
theorem helmholtzDomain_nonempty : helmholtzDomain.Nonempty :=
  ⟨0, zero_mem_helmholtzDomain⟩

/-- Inner disk inclusion $B(0, \frac{3}{5}) \subseteq \Omega$. -/
theorem ball_subset_helmholtzDomain :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 5) ⊆ helmholtzDomain := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact lt_of_lt_of_le hx (helmholtzPolarRadius_bounds (polarAngle x)).1

/-- Outer disk containment $\Omega \subseteq B(0, 1)$. -/
theorem helmholtzDomain_subset_ball :
    helmholtzDomain ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_lt_of_le hx (helmholtzPolarRadius_bounds (polarAngle x)).2

/-- `helmholtzDomain` is metrically bounded in $\mathbb{R}^2$. -/
theorem isBounded_helmholtzDomain : Bornology.IsBounded helmholtzDomain :=
  Metric.isBounded_ball.subset helmholtzDomain_subset_ball

/-- `helmholtzDomain` is star-convex with respect to the origin. -/
theorem starConvex_zero_helmholtzDomain : StarConvex ℝ 0 helmholtzDomain := by
  intro x hx a b ha hb hab
  simp only [smul_zero, zero_add]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa using zero_mem_helmholtzDomain
  · rw [mem_helmholtzDomain_iff, norm_smul, Real.norm_of_nonneg hb_pos.le,
      polarAngle_smul x hb_pos]
    have hb_le : b ≤ 1 := by linarith
    have hmul : b * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hb_le (norm_nonneg x)
    linarith [mem_helmholtzDomain_iff.mp hx]

/-- Every point on `helmholtzBoundaryCurve` lies outside the open interior `helmholtzDomain`. -/
theorem helmholtzBoundaryCurve_not_mem (θ : ℝ) :
    helmholtzBoundaryCurve θ ∉ helmholtzDomain := by
  rw [mem_helmholtzDomain_iff, norm_helmholtzBoundaryCurve,
    helmholtzPolarRadius_polarAngle_boundaryCurve]
  exact lt_irrefl _

/-- Exact ray membership characterization: for $t \ge 0$ and $\theta \in \mathbb{R}$,
$t \cdot \gamma(\theta) \in \Omega$ if and only if $t < 1$. -/
theorem smul_helmholtzBoundaryCurve_mem_iff {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    t • helmholtzBoundaryCurve θ ∈ helmholtzDomain ↔ t < 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [helmholtzPolarRadius_pos]
  · rw [mem_helmholtzDomain_iff, norm_smul, Real.norm_of_nonneg ht,
      norm_helmholtzBoundaryCurve, polarAngle_smul _ ht_pos,
      helmholtzPolarRadius_polarAngle_boundaryCurve]
    exact ⟨fun h ↦ (mul_lt_iff_lt_one_left (helmholtzPolarRadius_pos θ)).mp h,
      fun h ↦ (mul_lt_iff_lt_one_left (helmholtzPolarRadius_pos θ)).mpr h⟩

/-! ### 2. Inverse Multiquadric (IMQ) Strict Positive Definiteness -/

/-- Unit-scale inverse multiquadric radial profile $\varphi(r) = (1 + r^2)^{-1/2}$. -/
noncomputable def imqProfile (r : ℝ) : ℝ :=
  RadialBasis.inverseMultiquadric 1 r

/-- Definitional formula for `imqProfile`. -/
theorem imqProfile_def (r : ℝ) : imqProfile r = RadialBasis.inverseMultiquadric 1 r := rfl

/-- Closed-form square-root formula $\varphi(r) = 1 / \sqrt{1 + r^2}$ for `imqProfile`. -/
theorem imqProfile_eq (r : ℝ) : imqProfile r = 1 / Real.sqrt (1 + r ^ 2) := by
  rw [imqProfile_def, RadialBasis.inverseMultiquadric_eq_inv_sqrt, one_pow, one_div]

/-- Pointwise closed-form evaluation of a scaled IMQ basis function centered at `y`. -/
theorem rbfAt_imqProfile_apply {d : ℕ} (ε : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    rbfAt imqProfile ε y x = 1 / Real.sqrt (1 + (ε * ‖x - y‖) ^ 2) := by
  rw [rbfAt_apply, imqProfile_eq]

private lemma norm_sub_sq_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

private lemma one_add_mul_norm_sub_sq_eq {d : ℕ} (ε : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    1 + (ε * ‖x - y‖) ^ 2 = 1 + ε ^ 2 * ∑ i : Fin d, (x i - y i) ^ 2 := by
  rw [mul_pow, norm_sub_sq_eq_sum]

/-- Every scaled IMQ basis function `rbfAt imqProfile ε y` is globally $C^\infty$ on
`EuclideanSpace ℝ (Fin d)`, including at the center $x = y$. -/
theorem contDiff_rbfAt_imqProfile {d : ℕ} (ε : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (rbfAt imqProfile ε y) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ 1 + ε ^ 2 * ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i x - y i) ^ 2
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_const.add <| contDiff_const.mul <|
      ContDiff.sum fun i _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const).pow 2
  have hq_pos : ∀ x, 0 < q x := fun x ↦ by
    have hnn : 0 ≤ ε ^ 2 * ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i x - y i) ^ 2 :=
      mul_nonneg (sq_nonneg ε) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  have heq : rbfAt imqProfile ε y = fun x ↦ (Real.sqrt (q x))⁻¹ := by
    ext x
    rw [rbfAt_imqProfile_apply, one_div, one_add_mul_norm_sub_sq_eq]
    rfl
  rw [heq]
  exact (hq_smooth.sqrt fun x ↦ (hq_pos x).ne').inv
    fun x ↦ (Real.sqrt_pos.mpr (hq_pos x)).ne'

private lemma integrableOn_inv_sqrt_laplace {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t)) (Set.Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := a)
    (by norm_num) zero_lt_one ha).congr_fun
    (fun t _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi

private lemma inv_sqrt_eq_integral_Ioi {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a)⁻¹ =
      (Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t) := by
  have hint := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2)) (b := a)
    zero_lt_one (by norm_num) ha
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t ^ (1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]
  have hexp1 : -(-(1 / 2 : ℝ) + 1) / (1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  have hexp2 : (-(1 / 2 : ℝ) + 1) / (1 : ℝ) = 1 / 2 := by norm_num
  rw [hcongr, hint, hexp1, hexp2, div_one, mul_one, Real.Gamma_one_half_eq,
    Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- **Unconditional strict positive definiteness of the inverse multiquadric kernel**: for every
spatial dimension $d \in \mathbb{N}$ and shape parameter $\varepsilon > 0$,
`rbfKernel imqProfile ε` is strictly positive definite (strictly CPD relative to $\bot$). -/
theorem isStrictlyCPD_bot_imqKernel {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
      (rbfKernel imqProfile ε) := by
  rw [Matrix.isStrictlyCPD_iff]
  refine ⟨rbfKernel_symm imqProfile ε, fun N x hx c hc _ ↦ ?_⟩
  let a : Fin (N + 1) → Fin (N + 1) → ℝ := fun j k ↦ 1 + (ε * ‖x j - x k‖) ^ 2
  have ha_pos : ∀ j k, 0 < a j k := fun j k ↦ by positivity
  let term : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ :=
    fun j k t ↦ c j * c k * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-a j k * t))
  have hterm_int : ∀ j k, IntegrableOn (term j k) (Set.Ioi 0) := fun j k ↦
    (integrableOn_inv_sqrt_laplace (ha_pos j k)).const_mul (c j * c k)
  let F : ℝ → ℝ := fun t ↦ ∑ j : Fin (N + 1), ∑ k : Fin (N + 1), term j k t
  have hF_int : IntegrableOn F (Set.Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k
  have hquad_eq : (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
      c j * c k * rbfKernel imqProfile ε (x j) (x k)) =
      (Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F t := by
    calc ∑ j, ∑ k, c j * c k * rbfKernel imqProfile ε (x j) (x k)
        = ∑ j, ∑ k, (Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), term j k t := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [rbfKernel_def, imqProfile_eq, one_div, inv_sqrt_eq_integral_Ioi (ha_pos j k)]
          have hpull : c j * c k *
              ((Real.sqrt Real.pi)⁻¹ *
                ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-a j k * t)) =
              (Real.sqrt Real.pi)⁻¹ *
                ((c j * c k) *
                  ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-a j k * t)) := by ring
          rw [hpull, ← integral_const_mul]
      _ = (Real.sqrt Real.pi)⁻¹ * ∑ j, ∑ k, ∫ t in Set.Ioi (0 : ℝ), term j k t := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F t := by
          congr 1
          symm
          rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k]
          exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hterm_int j k
  have hF_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < F t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have htε : 0 < t * ε ^ 2 := mul_pos ht (sq_pos_of_pos hε)
    have hgauss := (Matrix.isStrictlyCPD_iff.mp
      (RadialBasis.isStrictlyCPD_bot_gaussianKernel
        (V := EuclideanSpace ℝ (Fin d)) htε)).2 N x hx c hc (by simp)
    have hF_fact : F t = t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          c j * c k * RadialBasis.gaussianKernel (t * ε ^ 2) (x j) (x k) := by
      simp only [F, term, a, RadialBasis.gaussianKernel_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Real.exp (-(1 + (ε * ‖x j - x k‖) ^ 2) * t) =
          Real.exp (-t) * Real.exp (-(t * ε ^ 2) * ‖x j - x k‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hF_fact]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)) hgauss
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), F t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
    have hsupp : Function.support F ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) :=
      Set.inter_eq_self_of_subset_right fun t ht ↦ (hF_pos t ht).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [hquad_eq]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) hint_pos

/-- For any shape parameter $\varepsilon > 0$ and pairwise distinct stencil nodes `xStencil`, the
local IMQ Gram matrix `localRbfMatrix imqProfile ε xStencil` is symmetric positive definite. -/
theorem posDef_localRbfMatrix_imq {d nLoc : ℕ} {ε : ℝ} (hε : 0 < ε)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil) :
    (localRbfMatrix imqProfile ε xStencil).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact localRbfMatrix_transpose imqProfile ε xStencil
  · cases nLoc with
    | zero => exact (hc (Subsingleton.elim c 0)).elim
    | succ N =>
      have hquad : star c ⬝ᵥ (localRbfMatrix imqProfile ε xStencil *ᵥ c) =
          ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
            c j * c k * rbfKernel imqProfile ε (xStencil j) (xStencil k) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, localRbfMatrix_def, Matrix.of_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hquad]
      exact (Matrix.isStrictlyCPD_iff.mp (isStrictlyCPD_bot_imqKernel hε)).2
        N xStencil hx c hc (by simp)

/-- Invertibility of the local IMQ Gram matrix `localRbfMatrix imqProfile ε xStencil` for distinct
stencil nodes and $\varepsilon > 0$. -/
theorem isUnit_localRbfMatrix_imq {d nLoc : ℕ} {ε : ℝ} (hε : 0 < ε)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil) :
    IsUnit (localRbfMatrix imqProfile ε xStencil) :=
  (posDef_localRbfMatrix_imq hε hx).isUnit

/-- Polynomial-free IMQ RBF-FD stencil weight system: for $\varepsilon > 0$ and distinct stencil
nodes `xStencil`, $A^i w^i = \mathcal{L}\Phi^i$. -/
theorem imq_rbfFdWeights_system {d nLoc : ℕ} {ε : ℝ} (hε : 0 < ε)
    {xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective xStencil)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) :
    localRbfMatrix imqProfile ε xStencil *ᵥ
      rbfFdWeights imqProfile ε xStencil (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin d) → ℝ) LOp xi =
      fun m : Fin nLoc ↦ LOp (rbfAt imqProfile ε (xStencil m)) xi :=
  rbfFdWeights_polyFree_system (isStrictlyCPD_bot_imqKernel hε) hx LOp xi

/-! ### 3. 2D Parametric Helmholtz Differential Operator -/

/-- Parameter box $\mathcal{D} = [\frac{1}{10}, 4] \times [0, 2] \subseteq \mathbb{R}^2$ for the
two-dimensional parametric Helmholtz equation. -/
def helmholtzParamDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {μ | μ 0 ∈ Set.Icc (1 / 10 : ℝ) 4 ∧ μ 1 ∈ Set.Icc (0 : ℝ) 2}

/-- Definitional formula for `helmholtzParamDomain`. -/
theorem helmholtzParamDomain_def :
    helmholtzParamDomain = {μ | μ 0 ∈ Set.Icc (1 / 10 : ℝ) 4 ∧ μ 1 ∈ Set.Icc (0 : ℝ) 2} := rfl

/-- Membership characterization for `helmholtzParamDomain`. -/
@[simp, grind =]
theorem mem_helmholtzParamDomain_iff {μ : EuclideanSpace ℝ (Fin 2)} :
    μ ∈ helmholtzParamDomain ↔ μ 0 ∈ Set.Icc (1 / 10 : ℝ) 4 ∧ μ 1 ∈ Set.Icc (0 : ℝ) 2 := Iff.rfl

/-- `helmholtzParamDomain` is nonempty. -/
theorem helmholtzParamDomain_nonempty : helmholtzParamDomain.Nonempty := by
  refine ⟨!₂[(1 : ℝ), 1], ?_⟩
  simp only [mem_helmholtzParamDomain_iff, Set.mem_Icc]
  norm_num

/-- `helmholtzParamDomain` is convex in $\mathbb{R}^2$. -/
theorem convex_helmholtzParamDomain : Convex ℝ helmholtzParamDomain := by
  have heq : helmholtzParamDomain =
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap ⁻¹' Set.Icc (1 / 10 : ℝ) 4) ∩
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap ⁻¹' Set.Icc (0 : ℝ) 2) := rfl
  rw [heq]
  exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)

/-- `helmholtzParamDomain` is compact in $\mathbb{R}^2$. -/
theorem isCompact_helmholtzParamDomain : IsCompact helmholtzParamDomain := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have heq : helmholtzParamDomain =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ⁻¹' Set.Icc (1 / 10 : ℝ) 4) ∩
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ⁻¹' Set.Icc (0 : ℝ) 2) := rfl
    rw [heq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 5)).subset ?_
    intro μ hμ
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ := mem_helmholtzParamDomain_iff.mp hμ
    refine (sq_le_sq₀ (norm_nonneg μ) (by norm_num)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith

/-- Spatial forcing term $f(x_0, x_1) = -10 \sin(8 x_0 (x_1 - 1))$ of the 2D Helmholtz problem. -/
noncomputable def helmholtzForcing (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -10 * Real.sin (8 * x 0 * (x 1 - 1))

/-- Definitional formula for `helmholtzForcing`. -/
theorem helmholtzForcing_def (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzForcing x = -10 * Real.sin (8 * x 0 * (x 1 - 1)) := rfl

/-- Pointwise evaluation of `helmholtzForcing`. -/
@[simp, grind =]
theorem helmholtzForcing_apply (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzForcing x = -10 * Real.sin (8 * x 0 * (x 1 - 1)) := rfl

/-- Global $C^\infty$ smoothness of `helmholtzForcing`. -/
theorem contDiff_helmholtzForcing : ContDiff ℝ (⊤ : ℕ∞) helmholtzForcing := by
  have heq : helmholtzForcing = fun x : EuclideanSpace ℝ (Fin 2) ↦
      -10 * Real.sin (8 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x *
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x - 1)) := rfl
  rw [heq]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (⊤ : ℕ∞))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (⊤ : ℕ∞))
  fun_prop

/-- Homogeneous Dirichlet boundary datum $g \equiv 0$ on $\mathbb{R}^2$. -/
def helmholtzBoundaryData : EuclideanSpace ℝ (Fin 2) → ℝ := 0

/-- Definitional formula for `helmholtzBoundaryData`. -/
theorem helmholtzBoundaryData_def : helmholtzBoundaryData = 0 := rfl

/-- Pointwise evaluation of `helmholtzBoundaryData`. -/
@[simp, grind =]
theorem helmholtzBoundaryData_apply (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzBoundaryData x = 0 := rfl

/-- Pointwise second-order differential expression
$(\mathcal{L}_{\mathrm{expr}}(\mu) u)(x) = -u_{x_0 x_0}(x) - \mu_0 u_{x_1 x_1}(x) - \mu_1 u(x)$
evaluated via iterated directional coordinate derivatives. -/
noncomputable def helmholtzDiffExpr (μ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  - deriv (fun t ↦ deriv (fun s ↦ u (!₂[s, x 1])) t) (x 0) -
    μ 0 * deriv (fun t ↦ deriv (fun s ↦ u (!₂[x 0, s])) t) (x 1) -
    μ 1 * u x

/-- Definitional formula for `helmholtzDiffExpr`. -/
theorem helmholtzDiffExpr_def (μ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDiffExpr μ u x =
      - deriv (fun t ↦ deriv (fun s ↦ u (!₂[s, x 1])) t) (x 0) -
        μ 0 * deriv (fun t ↦ deriv (fun s ↦ u (!₂[x 0, s])) t) (x 1) -
        μ 1 * u x := rfl

/-- Submodule $C^\infty(\mathbb{R}^d, \mathbb{R})$ of smooth real-valued functions on
`EuclideanSpace ℝ (Fin d)`. -/
def smoothFuncSubmodule (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {u | ContDiff ℝ (⊤ : ℕ∞) u}
  zero_mem' := by change ContDiff ℝ (⊤ : ℕ∞) (fun _ ↦ (0 : ℝ)); exact contDiff_const
  add_mem' {u v} hu hv := by change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ u x + v x); exact hu.add hv
  smul_mem' c u hu := by change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ c * u x); exact contDiff_const.mul hu

/-- Membership characterization for `smoothFuncSubmodule`. -/
@[simp, grind =]
theorem mem_smoothFuncSubmodule_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    u ∈ smoothFuncSubmodule d ↔ ContDiff ℝ (⊤ : ℕ∞) u := Iff.rfl

/-- Every scaled IMQ basis function belongs to `smoothFuncSubmodule d`. -/
theorem rbfAt_imqProfile_mem_smoothFuncSubmodule {d : ℕ} (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    rbfAt imqProfile ε y ∈ smoothFuncSubmodule d :=
  contDiff_rbfAt_imqProfile ε y

/-- Every multivariate polynomial in `psiPolySpace d ℓ` belongs to `smoothFuncSubmodule d`. -/
theorem psiPolySpace_le_smoothFuncSubmodule (d ℓ : ℕ) :
    psiPolySpace d ℓ ≤ smoothFuncSubmodule d :=
  fun _ hq ↦ RadialBasis.contDiff_of_mem_euclideanPolySubspace hq (⊤ : ℕ∞)

private lemma sliceX_eq (y₁ s : ℝ) :
    (!₂[s, y₁] : EuclideanSpace ℝ (Fin 2)) = s • !₂[(1 : ℝ), 0] + !₂[(0 : ℝ), y₁] := by
  ext i; fin_cases i <;> simp

private lemma sliceY_eq (x₀ s : ℝ) :
    (!₂[x₀, s] : EuclideanSpace ℝ (Fin 2)) = s • !₂[(0 : ℝ), 1] + !₂[x₀, (0 : ℝ)] := by
  ext i; fin_cases i <;> simp

private lemma contDiff_sliceX {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (y₁ : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ u (!₂[s, y₁])) := by
  have heq : (fun s : ℝ ↦ u (!₂[s, y₁])) =
      u ∘ (fun s : ℝ ↦ s • !₂[(1 : ℝ), 0] + !₂[(0 : ℝ), y₁]) := by
    ext s; rw [Function.comp_apply, sliceX_eq]
  rw [heq]
  exact (hu.of_le (by simp)).comp ((contDiff_id.smul contDiff_const).add contDiff_const)

private lemma contDiff_sliceY {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x₀ : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ u (!₂[x₀, s])) := by
  have heq : (fun s : ℝ ↦ u (!₂[x₀, s])) =
      u ∘ (fun s : ℝ ↦ s • !₂[(0 : ℝ), 1] + !₂[x₀, (0 : ℝ)]) := by
    ext s; rw [Function.comp_apply, sliceY_eq]
  rw [heq]
  exact (hu.of_le (by simp)).comp ((contDiff_id.smul contDiff_const).add contDiff_const)

private lemma secondDeriv_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ f r + g r) s) t =
      deriv (deriv f) t + deriv (deriv g) t := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hd1 : (fun s ↦ deriv (fun r ↦ f r + g r) s) = fun s ↦ deriv f s + deriv g s := by
    ext s; exact deriv_add (hf1 s) (hg1 s)
  rw [hd1]
  exact deriv_add (hf.differentiable_deriv_two t) (hg.differentiable_deriv_two t)

private lemma secondDeriv_smul (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ c * f r) s) t = c * deriv (deriv f) t := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hd1 : (fun s ↦ deriv (fun r ↦ c * f r) s) = fun s ↦ c * deriv f s := by
    ext s; exact deriv_const_mul c (hf1 s)
  rw [hd1]
  exact deriv_const_mul c (hf.differentiable_deriv_two t)

/-- Second partial derivative operator $\partial_{x_0 x_0}$ as a genuine $\mathbb{R}$-linear map on
`smoothFuncSubmodule 2`. -/
noncomputable def partialXXSmooth :
    smoothFuncSubmodule 2 →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun u x := deriv (fun t ↦ deriv (fun s ↦ u.1 (!₂[s, x 1])) t) (x 0)
  map_add' u v := by
    ext x
    exact secondDeriv_add (contDiff_sliceX u.2 (x 1)) (contDiff_sliceX v.2 (x 1)) (x 0)
  map_smul' c u := by
    ext x
    exact secondDeriv_smul c (contDiff_sliceX u.2 (x 1)) (x 0)

/-- Pointwise evaluation of `partialXXSmooth`. -/
@[simp, grind =]
theorem partialXXSmooth_apply (u : smoothFuncSubmodule 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialXXSmooth u x = deriv (fun t ↦ deriv (fun s ↦ u.1 (!₂[s, x 1])) t) (x 0) := rfl

/-- Second partial derivative operator $\partial_{x_1 x_1}$ as a genuine $\mathbb{R}$-linear map on
`smoothFuncSubmodule 2`. -/
noncomputable def partialYYSmooth :
    smoothFuncSubmodule 2 →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun u x := deriv (fun t ↦ deriv (fun s ↦ u.1 (!₂[x 0, s])) t) (x 1)
  map_add' u v := by
    ext x
    exact secondDeriv_add (contDiff_sliceY u.2 (x 0)) (contDiff_sliceY v.2 (x 0)) (x 1)
  map_smul' c u := by
    ext x
    exact secondDeriv_smul c (contDiff_sliceY u.2 (x 0)) (x 1)

/-- Pointwise evaluation of `partialYYSmooth`. -/
@[simp, grind =]
theorem partialYYSmooth_apply (u : smoothFuncSubmodule 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialYYSmooth u x = deriv (fun t ↦ deriv (fun s ↦ u.1 (!₂[x 0, s])) t) (x 1) := rfl

/-- Global $\mathbb{R}$-linear extension of $\partial_{x_0 x_0}$ from `smoothFuncSubmodule 2` to
all functions `EuclideanSpace ℝ (Fin 2) → ℝ`. -/
noncomputable def partialXXLin :
    (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  partialXXSmooth.exists_extend.choose

/-- Global $\mathbb{R}$-linear extension of $\partial_{x_1 x_1}$ from `smoothFuncSubmodule 2` to
all functions `EuclideanSpace ℝ (Fin 2) → ℝ`. -/
noncomputable def partialYYLin :
    (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  partialYYSmooth.exists_extend.choose

/-- On every $C^\infty$ function $u$, `partialXXLin u` coincides pointwise with the iterated
first-coordinate partial derivative $\partial_{x_0 x_0} u$. -/
theorem partialXXLin_apply_of_contDiff {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : EuclideanSpace ℝ (Fin 2)) :
    partialXXLin u x = deriv (fun t ↦ deriv (fun s ↦ u (!₂[s, x 1])) t) (x 0) := by
  have hext := partialXXSmooth.exists_extend.choose_spec
  have happ := LinearMap.congr_fun hext ⟨u, hu⟩
  exact congrFun happ x

/-- On every $C^\infty$ function $u$, `partialYYLin u` coincides pointwise with the iterated
second-coordinate partial derivative $\partial_{x_1 x_1} u$. -/
theorem partialYYLin_apply_of_contDiff {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : EuclideanSpace ℝ (Fin 2)) :
    partialYYLin u x = deriv (fun t ↦ deriv (fun s ↦ u (!₂[x 0, s])) t) (x 1) := by
  have hext := partialYYSmooth.exists_extend.choose_spec
  have happ := LinearMap.congr_fun hext ⟨u, hu⟩
  exact congrFun happ x

/-- Global $\mathbb{R}$-linear 2D parametric Helmholtz operator
$\mathcal{L}(\mu) = -\partial_{x_0 x_0} - \mu_0 \partial_{x_1 x_1} - \mu_1 \mathrm{id}$. -/
noncomputable def helmholtzLinearOp (μ : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  -partialXXLin - μ 0 • partialYYLin - μ 1 • LinearMap.id

/-- Definitional formula for `helmholtzLinearOp`. -/
theorem helmholtzLinearOp_def (μ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzLinearOp μ = -partialXXLin - μ 0 • partialYYLin - μ 1 • LinearMap.id := rfl

/-- Affine-in-$\mu$ decomposition of `helmholtzLinearOp`. -/
theorem helmholtzLinearOp_affine_decomp (μ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzLinearOp μ = (-partialXXLin) + μ 0 • (-partialYYLin) + μ 1 • (-LinearMap.id) := by
  ext u x
  simp [helmholtzLinearOp_def, sub_eq_add_neg]

/-- For every $C^\infty$ function $u$ (including all IMQ basis functions and polynomials),
`helmholtzLinearOp μ u` evaluates pointwise to the genuine differential expression
`helmholtzDiffExpr μ u`. -/
theorem helmholtzLinearOp_apply_of_contDiff (μ : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzLinearOp μ u x = helmholtzDiffExpr μ u x := by
  simp only [helmholtzLinearOp_def, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    partialXXLin_apply_of_contDiff hu x, partialYYLin_apply_of_contDiff hu x, helmholtzDiffExpr_def]

private lemma secondDeriv_imq_1d (ε y₀ c t : ℝ) (hc : 0 < c) :
    deriv (fun r ↦ deriv (fun s ↦ 1 / Real.sqrt (c + ε ^ 2 * (s - y₀) ^ 2)) r) t =
      ε ^ 2 * (3 * ε ^ 2 * (t - y₀) ^ 2 - (c + ε ^ 2 * (t - y₀) ^ 2)) *
        (c + ε ^ 2 * (t - y₀) ^ 2) ^ (-(5 / 2 : ℝ)) := by
  let q : ℝ → ℝ := fun s ↦ c + ε ^ 2 * (s - y₀) ^ 2
  have hq_pos : ∀ s, 0 < q s := fun s ↦ by dsimp [q]; positivity
  have hq_deriv : ∀ s, HasDerivAt q (2 * ε ^ 2 * (s - y₀)) s := fun s ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - y₀) 1 s := (hasDerivAt_id s).sub_const y₀
    have hsq : HasDerivAt (fun r : ℝ ↦ (r - y₀) ^ 2) (2 * (s - y₀) ^ (2 - 1) * 1) s := hsub.pow 2
    have hmul : HasDerivAt q (ε ^ 2 * (2 * (s - y₀) ^ (2 - 1) * 1)) s :=
      (hsq.const_mul (ε ^ 2)).const_add c
    exact hmul.congr_deriv (by ring)
  have hf_eq : (fun s ↦ 1 / Real.sqrt (c + ε ^ 2 * (s - y₀) ^ 2)) =
      fun s ↦ (q s) ^ (-(1 / 2 : ℝ)) := by
    ext s
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (hq_pos s).le]
  have hd1 : ∀ s, HasDerivAt (fun r ↦ 1 / Real.sqrt (c + ε ^ 2 * (r - y₀) ^ 2))
      (-ε ^ 2 * (s - y₀) * (q s) ^ (-(3 / 2 : ℝ))) s := fun s ↦ by
    rw [hf_eq]
    refine ((hq_deriv s).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hq_pos s).ne')).congr_deriv ?_
    rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by norm_num]
    ring
  have hd1_fun : (fun r ↦ deriv (fun s ↦ 1 / Real.sqrt (c + ε ^ 2 * (s - y₀) ^ 2)) r) =
      fun r ↦ (-ε ^ 2 * (r - y₀)) * (q r) ^ (-(3 / 2 : ℝ)) :=
    funext fun s ↦ (hd1 s).deriv
  rw [hd1_fun]
  have hlin_d : HasDerivAt (fun r ↦ -ε ^ 2 * (r - y₀)) (-ε ^ 2) t := by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - y₀) 1 t := (hasDerivAt_id t).sub_const y₀
    exact (hsub.const_mul (-ε ^ 2)).congr_deriv (by ring)
  have hrpow_d : HasDerivAt (fun r ↦ (q r) ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * (q t) ^ (-(5 / 2 : ℝ)) * (2 * ε ^ 2 * (t - y₀))) t := by
    refine ((hq_deriv t).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (hq_pos t).ne')).congr_deriv ?_
    rw [show (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  have hd2 : HasDerivAt (fun r ↦ (-ε ^ 2 * (r - y₀)) * (q r) ^ (-(3 / 2 : ℝ)))
      ((-ε ^ 2) * (q t) ^ (-(3 / 2 : ℝ)) +
        (-ε ^ 2 * (t - y₀)) *
          (-(3 / 2 : ℝ) * (q t) ^ (-(5 / 2 : ℝ)) * (2 * ε ^ 2 * (t - y₀)))) t :=
    hlin_d.mul hrpow_d
  rw [hd2.deriv]
  have hpow_split : (q t) ^ (-(3 / 2 : ℝ)) = q t * (q t) ^ (-(5 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = 1 + (-(5 / 2 : ℝ)) by norm_num,
      Real.rpow_add (hq_pos t), Real.rpow_one]
  rw [hpow_split]
  dsimp [q]
  ring

/-- Explicit closed-form formula for the first-coordinate second partial derivative
`partialXXLin (rbfAt imqProfile ε y) x` of a scaled IMQ basis function. -/
theorem partialXXLin_rbfAt_imqProfile (ε : ℝ) (y x : EuclideanSpace ℝ (Fin 2)) :
    partialXXLin (rbfAt imqProfile ε y) x =
      ε ^ 2 * (3 * ε ^ 2 * (x 0 - y 0) ^ 2 - (1 + (ε * ‖x - y‖) ^ 2)) *
        (1 + (ε * ‖x - y‖) ^ 2) ^ (-(5 / 2 : ℝ)) := by
  rw [partialXXLin_apply_of_contDiff (contDiff_rbfAt_imqProfile ε y) x]
  let c : ℝ := 1 + ε ^ 2 * (x 1 - y 1) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hslice : (fun s : ℝ ↦ rbfAt imqProfile ε y (!₂[s, x 1])) =
      fun s : ℝ ↦ 1 / Real.sqrt (c + ε ^ 2 * (s - y 0) ^ 2) := by
    ext s
    rw [rbfAt_imqProfile_apply, one_add_mul_norm_sub_sq_eq, Fin.sum_univ_two]
    refine congrArg (fun z ↦ 1 / Real.sqrt z) ?_
    have h0 : (!₂[s, x 1] : EuclideanSpace ℝ (Fin 2)) 0 = s := rfl
    have h1 : (!₂[s, x 1] : EuclideanSpace ℝ (Fin 2)) 1 = x 1 := rfl
    rw [h0, h1]; dsimp [c]; ring
  have htot : c + ε ^ 2 * (x 0 - y 0) ^ 2 = 1 + (ε * ‖x - y‖) ^ 2 := by
    rw [one_add_mul_norm_sub_sq_eq, Fin.sum_univ_two]
    dsimp [c]; ring
  rw [hslice, secondDeriv_imq_1d ε (y 0) c (x 0) hc, htot]

/-- Explicit closed-form formula for the second-coordinate second partial derivative
`partialYYLin (rbfAt imqProfile ε y) x` of a scaled IMQ basis function. -/
theorem partialYYLin_rbfAt_imqProfile (ε : ℝ) (y x : EuclideanSpace ℝ (Fin 2)) :
    partialYYLin (rbfAt imqProfile ε y) x =
      ε ^ 2 * (3 * ε ^ 2 * (x 1 - y 1) ^ 2 - (1 + (ε * ‖x - y‖) ^ 2)) *
        (1 + (ε * ‖x - y‖) ^ 2) ^ (-(5 / 2 : ℝ)) := by
  rw [partialYYLin_apply_of_contDiff (contDiff_rbfAt_imqProfile ε y) x]
  let c : ℝ := 1 + ε ^ 2 * (x 0 - y 0) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hslice : (fun s : ℝ ↦ rbfAt imqProfile ε y (!₂[x 0, s])) =
      fun s : ℝ ↦ 1 / Real.sqrt (c + ε ^ 2 * (s - y 1) ^ 2) := by
    ext s
    rw [rbfAt_imqProfile_apply, one_add_mul_norm_sub_sq_eq, Fin.sum_univ_two]
    refine congrArg (fun z ↦ 1 / Real.sqrt z) ?_
    have h0 : (!₂[x 0, s] : EuclideanSpace ℝ (Fin 2)) 0 = x 0 := rfl
    have h1 : (!₂[x 0, s] : EuclideanSpace ℝ (Fin 2)) 1 = s := rfl
    rw [h0, h1]; dsimp [c]; ring
  have htot : c + ε ^ 2 * (x 1 - y 1) ^ 2 = 1 + (ε * ‖x - y‖) ^ 2 := by
    rw [one_add_mul_norm_sub_sq_eq, Fin.sum_univ_two]
    dsimp [c]; ring
  rw [hslice, secondDeriv_imq_1d ε (y 1) c (x 1) hc, htot]

/-- Explicit closed-form evaluation of `helmholtzLinearOp μ` on a scaled IMQ basis function
`rbfAt imqProfile ε y` at any node $x \in \mathbb{R}^2$. -/
theorem helmholtzLinearOp_rbfAt_imqProfile (μ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (y x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzLinearOp μ (rbfAt imqProfile ε y) x =
      - (ε ^ 2 * (3 * ε ^ 2 * (x 0 - y 0) ^ 2 - (1 + (ε * ‖x - y‖) ^ 2)) *
          (1 + (ε * ‖x - y‖) ^ 2) ^ (-(5 / 2 : ℝ))) -
        μ 0 * (ε ^ 2 * (3 * ε ^ 2 * (x 1 - y 1) ^ 2 - (1 + (ε * ‖x - y‖) ^ 2)) *
          (1 + (ε * ‖x - y‖) ^ 2) ^ (-(5 / 2 : ℝ))) -
        μ 1 * (1 / Real.sqrt (1 + (ε * ‖x - y‖) ^ 2)) := by
  simp only [helmholtzLinearOp_def, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    partialXXLin_rbfAt_imqProfile, partialYYLin_rbfAt_imqProfile, rbfAt_imqProfile_apply]

/-! ### 4. Affine-in-$\mu$ RBF-FD Stiffness & Exact Depth-1 ReLU Realizability -/

/-- Additivity of `rbfFdWeights` with respect to the differential operator `LOp`. -/
theorem rbfFdWeights_add {d nLoc Q : ℕ} (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (LOp₁ LOp₂ : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) :
    rbfFdWeights φ ε xStencil bPoly (LOp₁ + LOp₂) xi =
      rbfFdWeights φ ε xStencil bPoly LOp₁ xi + rbfFdWeights φ ε xStencil bPoly LOp₂ xi := by
  ext j; simp [rbfFdWeights_apply]

/-- Scalar homogeneity of `rbfFdWeights` with respect to the differential operator `LOp`. -/
theorem rbfFdWeights_smul {d nLoc Q : ℕ} (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (LOp : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (xi : EuclideanSpace ℝ (Fin d)) :
    rbfFdWeights φ ε xStencil bPoly (c • LOp) xi =
      c • rbfFdWeights φ ε xStencil bPoly LOp xi := by
  ext j; simp [rbfFdWeights_apply]

/-- Affine-in-$\mu$ decomposition of local RBF-FD stencil weights when
$\mathcal{L}(\mu) = \mathcal{L}_0 + \sum_{r=0}^{p-1} \mu_r \mathcal{L}_r$. -/
theorem rbfFdWeights_affine_decomp {d nLoc Q p : ℕ} (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (LOp₀ : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (LOp : Fin p → ((EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)))
    (xi : EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin p)) :
    rbfFdWeights φ ε xStencil bPoly (LOp₀ + ∑ r : Fin p, μ r • LOp r) xi =
      rbfFdWeights φ ε xStencil bPoly LOp₀ xi +
        ∑ r : Fin p, μ r • rbfFdWeights φ ε xStencil bPoly (LOp r) xi := by
  ext j
  simp [rbfFdWeights_apply, Finset.sum_apply]

/-- Affine-in-$\mu$ decomposition of the global RBF-FD row-wise stencil matrix
`globalStencilMatrix`. -/
theorem globalStencilMatrix_affine_decomp {N_I N_B nLoc p : ℕ}
    (stencilIdx : Fin N_I → Fin nLoc → Fin (N_I + N_B))
    (w₀ : Fin N_I → Fin nLoc → ℝ) (w : Fin p → Fin N_I → Fin nLoc → ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    globalStencilMatrix stencilIdx (fun i ↦ w₀ i + ∑ r : Fin p, μ r • w r i) =
      globalStencilMatrix stencilIdx w₀ +
        ∑ r : Fin p, μ r • globalStencilMatrix stencilIdx (w r) := by
  ext i k
  simp only [globalStencilMatrix_def, Matrix.of_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  have hsplit : (∑ j : Fin nLoc,
      if k = stencilIdx i j then w₀ i j + ∑ r : Fin p, μ r * w r i j else 0) =
      (∑ j : Fin nLoc, if k = stencilIdx i j then w₀ i j else 0) +
        ∑ j : Fin nLoc, ∑ r : Fin p, if k = stencilIdx i j then μ r * w r i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Homogeneous $(N_I + N_B) \times (N_I + N_B)$ block lift
$\begin{bmatrix} L^I & L^B \\ 0 & 0 \end{bmatrix}$ with zero bottom-right boundary block,
representing parameter-dependent stiffness increments in `rbfFdSystemMatrix`. -/
def rbfFdHomogMatrix {N_I N_B : ℕ} (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    Matrix (Fin (N_I + N_B)) (Fin (N_I + N_B)) ℝ :=
  (Matrix.fromBlocks (interiorStiffnessMatrix L) (boundaryWeightMatrix L) 0 0).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional formula for `rbfFdHomogMatrix`. -/
theorem rbfFdHomogMatrix_def {N_I N_B : ℕ} (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    rbfFdHomogMatrix L =
      (Matrix.fromBlocks (interiorStiffnessMatrix L) (boundaryWeightMatrix L) 0 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Additivity of `rbfFdHomogMatrix`. -/
theorem rbfFdHomogMatrix_add {N_I N_B : ℕ}
    (L₁ L₂ : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    rbfFdHomogMatrix (L₁ + L₂) = rbfFdHomogMatrix L₁ + rbfFdHomogMatrix L₂ := by
  ext idx₁ idx₂
  obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective idx₁
  obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective idx₂
  cases s₁ <;> cases s₂ <;> simp [rbfFdHomogMatrix_def]

/-- Scalar homogeneity of `rbfFdHomogMatrix`. -/
theorem rbfFdHomogMatrix_smul {N_I N_B : ℕ} (c : ℝ)
    (L : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    rbfFdHomogMatrix (c • L) = c • rbfFdHomogMatrix L := by
  ext idx₁ idx₂
  obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective idx₁
  obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective idx₂
  cases s₁ <;> cases s₂ <;> simp [rbfFdHomogMatrix_def]

/-- Incremental decomposition `rbfFdSystemMatrix (L₀ + L') = rbfFdSystemMatrix L₀ +
rbfFdHomogMatrix L'` isolating the constant boundary identity block $I_{N_B}$ inside `L₀`. -/
theorem rbfFdSystemMatrix_add_eq {N_I N_B : ℕ}
    (L₀ L' : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    rbfFdSystemMatrix (L₀ + L') = rbfFdSystemMatrix L₀ + rbfFdHomogMatrix L' := by
  ext idx₁ idx₂
  obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective idx₁
  obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective idx₂
  cases s₁ <;> cases s₂ <;> simp [rbfFdSystemMatrix_def, rbfFdHomogMatrix_def]

private lemma rbfFdHomogMatrix_sum {N_I N_B p : ℕ}
    (f : Fin p → Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ) :
    rbfFdHomogMatrix (∑ r : Fin p, f r) = ∑ r : Fin p, rbfFdHomogMatrix (f r) := by
  let hom : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ →+ Matrix (Fin (N_I + N_B)) (Fin (N_I + N_B)) ℝ :=
    { toFun := rbfFdHomogMatrix
      map_zero' := by
        ext idx₁ idx₂
        obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective idx₁
        obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective idx₂
        cases s₁ <;> cases s₂ <;> simp [rbfFdHomogMatrix_def]
      map_add' := rbfFdHomogMatrix_add }
  exact map_sum hom f Finset.univ

/-- Affine-in-$\mu$ decomposition of the full Dirichlet system matrix `rbfFdSystemMatrix`:
for $L(\mu) = L_0 + \sum_r \mu_r L_r$, the constant boundary identity block stays in
`rbfFdSystemMatrix L₀` while each $\mu_r$-block is lifted homogeneously via `rbfFdHomogMatrix`. -/
theorem rbfFdSystemMatrix_affine_decomp {N_I N_B p : ℕ}
    (L₀ : Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ)
    (L : Fin p → Matrix (Fin N_I) (Fin (N_I + N_B)) ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    rbfFdSystemMatrix (L₀ + ∑ r : Fin p, μ r • L r) =
      rbfFdSystemMatrix L₀ + ∑ r : Fin p, μ r • rbfFdHomogMatrix (L r) := by
  rw [rbfFdSystemMatrix_add_eq, rbfFdHomogMatrix_sum]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ rbfFdHomogMatrix_smul (μ r) (L r)

/-- End-to-end affine-in-$\mu$ decomposition of the POD reduced system matrix $B_\mu = A(\mu) V$
assembled from an affine family of linear differential operators
$\mathcal{L}(\mu) = \mathcal{L}_0 + \sum_{r=0}^{p-1} \mu_r \mathcal{L}_r$. -/
theorem reducedMatrix_rbfFd_affine_decomp {d nLoc Q N_I N_B nPOD p : ℕ}
    (φ : ℝ → ℝ) (ε : ℝ)
    (xStencil : Fin N_I → Fin nLoc → EuclideanSpace ℝ (Fin d))
    (bPoly : Fin N_I → Fin Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (xi : Fin N_I → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N_I → Fin nLoc → Fin (N_I + N_B))
    (LOp₀ : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (LOp : Fin p → ((EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)))
    (V : Matrix (Fin (N_I + N_B)) (Fin nPOD) ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    let wOf := fun Op (i : Fin N_I) ↦ rbfFdWeights φ ε (xStencil i) (bPoly i) Op (xi i)
    let L₀ := globalStencilMatrix stencilIdx (wOf LOp₀)
    let Lr := fun r : Fin p ↦ globalStencilMatrix stencilIdx (wOf (LOp r))
    reducedMatrix
      (fun ν ↦ rbfFdSystemMatrix
        (globalStencilMatrix stencilIdx (wOf (LOp₀ + ∑ r : Fin p, ν r • LOp r)))) V μ =
      (rbfFdSystemMatrix L₀ * V) +
        ∑ r : Fin p, μ r • (rbfFdHomogMatrix (Lr r) * V) := by
  intro wOf L₀ Lr
  rw [reducedMatrix_def]
  have hw : wOf (LOp₀ + ∑ r : Fin p, μ r • LOp r) =
      fun i ↦ wOf LOp₀ i + ∑ r : Fin p, μ r • wOf (LOp r) i := by
    ext i j
    exact congrFun (rbfFdWeights_affine_decomp φ ε (xStencil i) (bPoly i) LOp₀ LOp (xi i) μ) j
  rw [hw, globalStencilMatrix_affine_decomp, rbfFdSystemMatrix_affine_decomp, Matrix.add_mul]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ mul_assoc _ _ _

/-- Specialization of `reducedMatrix_rbfFd_affine_decomp` to the 2D parametric Helmholtz operator
`helmholtzLinearOp μ` with polynomial-free IMQ RBF-FD discretization: the reduced system matrix
$B_\mu$ is an exact two-parameter affine combination $B_0 + \mu_0 B^{(1)} + \mu_1 B^{(2)}$. -/
theorem helmholtzReducedMatrix_affine_decomp {nLoc N_I N_B nPOD : ℕ}
    (ε : ℝ)
    (xStencil : Fin N_I → Fin nLoc → EuclideanSpace ℝ (Fin 2))
    (xi : Fin N_I → EuclideanSpace ℝ (Fin 2))
    (stencilIdx : Fin N_I → Fin nLoc → Fin (N_I + N_B))
    (V : Matrix (Fin (N_I + N_B)) (Fin nPOD) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    let bEmpty : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ := Fin.elim0
    let wOf := fun Op (i : Fin N_I) ↦ rbfFdWeights imqProfile ε (xStencil i) bEmpty Op (xi i)
    let B₀ := rbfFdSystemMatrix (globalStencilMatrix stencilIdx (wOf (-partialXXLin))) * V
    let B₁ := rbfFdHomogMatrix (globalStencilMatrix stencilIdx (wOf (-partialYYLin))) * V
    let B₂ := rbfFdHomogMatrix (globalStencilMatrix stencilIdx (wOf (-LinearMap.id))) * V
    reducedMatrix
      (fun ν ↦ rbfFdSystemMatrix
        (globalStencilMatrix stencilIdx (wOf (helmholtzLinearOp ν)))) V μ =
      B₀ + (μ 0 • B₁ + μ 1 • B₂) := by
  intro bEmpty wOf B₀ B₁ B₂
  let LOp : Fin 2 → ((EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    ![-partialYYLin, -LinearMap.id]
  have hhelm : ∀ ν : EuclideanSpace ℝ (Fin 2),
      helmholtzLinearOp ν = (-partialXXLin) + ∑ r : Fin 2, ν r • LOp r := fun ν ↦ by
    rw [Fin.sum_univ_two, helmholtzLinearOp_affine_decomp]
    simp [LOp, add_assoc]
  have hred := reducedMatrix_rbfFd_affine_decomp imqProfile ε xStencil (fun _ ↦ bEmpty) xi
    stencilIdx (-partialXXLin) LOp V μ
  dsimp only at hred
  simp_rw [← hhelm] at hred
  rw [hred, Fin.sum_univ_two]
  rfl

/-! #### Exact Depth-1 ReLU Realizability of Affine Matrix and Vector Parameter Maps -/

/-- Explicit depth-1 ReLU neural network realizing the affine vector-valued parameter map
$\mu \mapsto v_0 + \sum_{r=0}^{p-1} \mu_r v_r$ on $\mathbb{R}^p \to \mathbb{R}^N$. -/
def affineVecNet {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.affineANN (Matrix.of fun i r ↦ v r i) v₀.ofLp

/-- Definitional formula for `affineVecNet`. -/
theorem affineVecNet_def {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    affineVecNet v₀ v = NeuralNetwork.ANN.affineANN (Matrix.of fun i r ↦ v r i) v₀.ofLp := rfl

/-- Input dimension of `affineVecNet` equals $p$. -/
@[simp, grind =]
theorem inDim_affineVecNet {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : (affineVecNet v₀ v).inDim = p := rfl

/-- Output dimension of `affineVecNet` equals $N$. -/
@[simp, grind =]
theorem outDim_affineVecNet {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : (affineVecNet v₀ v).outDim = N := rfl

/-- Depth of `affineVecNet` equals $1$. -/
@[simp, grind =]
theorem length_affineVecNet {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : (affineVecNet v₀ v).length = 1 := rfl

/-- Total $\ell_0$ nonzero parameter count bound $M(\Phi) \le N (p + 1)$ for `affineVecNet`. -/
theorem nnzCount_affineVecNet_le {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    nnzCount (affineVecNet v₀ v) ≤ N * (p + 1) :=
  (nnzCount_le_paramCount _).trans_eq (NeuralNetwork.ANN.paramCount_affineANN _ _)

/-- For a $\mu$-independent right-hand side ($v = 0$), `nnzCount (affineVecNet v₀ 0)` equals the
nonzero entry count `nnzVec v₀.ofLp` ($\le N$). -/
@[simp, grind =]
theorem nnzCount_affineVecNet_zero {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N)) :
    nnzCount (affineVecNet v₀ (0 : Fin p → EuclideanSpace ℝ (Fin N))) = nnzVec v₀.ofLp := by
  have hW : (Matrix.of fun (i : Fin N) (r : Fin p) ↦
      (0 : Fin p → EuclideanSpace ℝ (Fin N)) r i) = 0 := by ext i r; rfl
  rw [affineVecNet_def, hW, nnzCount_affineANN, nnzMatrix_zero, zero_add]

/-- Exact Euclidean ReLU realization of `affineVecNet`:
$R(\Phi)(\mu) = v_0 + \sum_{r=0}^{p-1} \mu_r v_r$ for every $\mu \in \mathbb{R}^p$. -/
@[simp, grind =]
theorem realizeRelu_affineVecNet {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (μ : EuclideanSpace ℝ (Fin p)) :
    realizeRelu (affineVecNet v₀ v) μ = v₀ + ∑ r : Fin p, μ r • v r := by
  change (WithLp.toLp 2 ((Matrix.of fun i r ↦ v r i).mulVec μ.ofLp + v₀.ofLp) :
      EuclideanSpace ℝ (Fin N)) = v₀ + ∑ r : Fin p, μ r • v r
  apply PiLp.ext
  intro i
  have hsum : (∑ r : Fin p, μ r • v r).ofLp i = ∑ r : Fin p, μ r * v r i := by
    change EuclideanSpace.proj (𝕜 := ℝ) i (∑ r : Fin p, μ r • v r) = _
    rw [map_sum]
    rfl
  change (∑ r : Fin p, v r i * μ r) + v₀ i = v₀ i + (∑ r : Fin p, μ r • v r).ofLp i
  rw [hsum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm (v r i) (μ r)

/-- Dimension-indexed Euclidean ReLU realization of `affineVecNet`. -/
@[simp, grind =]
theorem realizeReluAt_affineVecNet {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (μ : EuclideanSpace ℝ (Fin p)) :
    realizeReluAt (affineVecNet v₀ v) (inDim_affineVecNet v₀ v) (outDim_affineVecNet v₀ v) μ =
      v₀ + ∑ r : Fin p, μ r • v r :=
  realizeRelu_affineVecNet v₀ v μ

/-- Zero Euclidean approximation error of `affineVecNet` on $\mathbb{R}^p$. -/
theorem norm_sub_realizeReluAt_affineVecNet {p N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N))
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (μ : EuclideanSpace ℝ (Fin p)) :
    ‖(v₀ + ∑ r : Fin p, μ r • v r) -
        realizeReluAt (affineVecNet v₀ v)
          (inDim_affineVecNet v₀ v) (outDim_affineVecNet v₀ v) μ‖ = 0 := by
  rw [realizeReluAt_affineVecNet, sub_self, norm_zero]

/-- Explicit depth-1 ReLU neural network realizing the vectorized affine matrix parameter map
$\mu \mapsto \mathrm{vec}(M_0 + \sum_{r=0}^{p-1} \mu_r M_r)$ on
$\mathbb{R}^p \to \mathbb{R}^{m k}$. -/
def affineMatrixNet {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.affineANN (Matrix.of fun idx r ↦ vecMat (M r) idx) (vecMat M₀).ofLp

/-- Definitional formula for `affineMatrixNet`. -/
theorem affineMatrixNet_def {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) :
    affineMatrixNet M₀ M =
      NeuralNetwork.ANN.affineANN (Matrix.of fun idx r ↦ vecMat (M r) idx) (vecMat M₀).ofLp := rfl

/-- Input dimension of `affineMatrixNet` equals $p$. -/
@[simp, grind =]
theorem inDim_affineMatrixNet {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) : (affineMatrixNet M₀ M).inDim = p := rfl

/-- Output dimension of `affineMatrixNet` equals $m k$. -/
@[simp, grind =]
theorem outDim_affineMatrixNet {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) : (affineMatrixNet M₀ M).outDim = m * k := rfl

/-- Depth of `affineMatrixNet` equals $1$. -/
@[simp, grind =]
theorem length_affineMatrixNet {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) : (affineMatrixNet M₀ M).length = 1 := rfl

/-- Total $\ell_0$ nonzero parameter count bound $M(\Phi) \le (m k)(p + 1)$ for
`affineMatrixNet`. -/
theorem nnzCount_affineMatrixNet_le {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) :
    nnzCount (affineMatrixNet M₀ M) ≤ (m * k) * (p + 1) :=
  (nnzCount_le_paramCount _).trans_eq (NeuralNetwork.ANN.paramCount_affineANN _ _)

private lemma matrVec_sum {m k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin (m * k))) :
    matrVec (n := m) (k := k) (∑ r ∈ s, f r) =
      ∑ r ∈ s, matrVec (n := m) (k := k) (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, matrVec_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, matrVec_add, ih, Finset.sum_insert ha]

/-- Exact vectorized ReLU realization of `affineMatrixNet`:
$R(\Phi)(\mu) = \mathrm{vec}(M_0) + \sum_{r=0}^{p-1} \mu_r \mathrm{vec}(M_r)$. -/
@[simp, grind =]
theorem realizeRelu_affineMatrixNet {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    realizeRelu (affineMatrixNet M₀ M) μ = vecMat M₀ + ∑ r : Fin p, μ r • vecMat (M r) :=
  realizeRelu_affineVecNet (vecMat M₀) (fun r ↦ vecMat (M r)) μ

/-- Exact matricized ReLU realization of `affineMatrixNet`:
$\mathrm{matr}(R(\Phi)(\mu)) = M_0 + \sum_{r=0}^{p-1} \mu_r M_r$ for every
$\mu \in \mathbb{R}^p$. -/
theorem matrVec_realizeRelu_affineMatrixNet {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    matrVec (realizeRelu (affineMatrixNet M₀ M) μ) = M₀ + ∑ r : Fin p, μ r • M r := by
  rw [realizeRelu_affineMatrixNet, matrVec_add, matrVec_vecMat, matrVec_sum]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [matrVec_smul, matrVec_vecMat]

/-- Zero spectral-norm approximation error of `affineMatrixNet` on $\mathbb{R}^p$. -/
theorem opNorm_sub_matrVec_realizeRelu_affineMatrixNet {p m k : ℕ}
    (M₀ : Matrix (Fin m) (Fin k) ℝ) (M : Fin p → Matrix (Fin m) (Fin k) ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    ‖(M₀ + ∑ r : Fin p, μ r • M r) - matrVec (realizeRelu (affineMatrixNet M₀ M) μ)‖ = 0 := by
  rw [matrVec_realizeRelu_affineMatrixNet, sub_self, norm_zero]

/-- The $\ell_0$ nonzero entry count of `vecMat A` equals `nnzMatrix A`. -/
theorem nnzVec_vecMat {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    nnzVec (vecMat A).ofLp = nnzMatrix A := by
  classical
  rw [nnzVec_eq_sum_ite, nnzMatrix_eq_sum_ite, ← Equiv.sum_comp (colMajorEquiv m k),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (if vecMat A (colMajorEquiv m k (j, i)) ≠ 0 then 1 else 0) =
    if A i j ≠ 0 then 1 else 0
  rw [vecMat_apply_colMajorEquiv]

/-- Exact $\ell_0$ sparsity formula for `affineMatrixNet`:
`nnzCount (affineMatrixNet M₀ M) = ∑ r, nnzMatrix (M r) + nnzMatrix M₀`. -/
theorem nnzCount_affineMatrixNet_eq {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) :
    nnzCount (affineMatrixNet M₀ M) = (∑ r : Fin p, nnzMatrix (M r)) + nnzMatrix M₀ := by
  classical
  rw [affineMatrixNet_def, nnzCount_affineANN, nnzVec_vecMat]
  congr 1
  rw [nnzMatrix_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← nnzVec_vecMat (M r), nnzVec_eq_sum_ite]
  rfl

/-- **Exact transpose sparsity invariance of `affineMatrixNet`**: the transposed affine network
`affineMatrixNet M₀ᵀ (fun r ↦ (M r)ᵀ)` has the exact same $\ell_0$ nonzero parameter count
`nnzCount` (and the same depth $1$) as `affineMatrixNet M₀ M`. -/
theorem nnzCount_affineMatrixNet_transpose {p m k : ℕ} (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (M : Fin p → Matrix (Fin m) (Fin k) ℝ) :
    nnzCount (affineMatrixNet M₀ᵀ fun r ↦ (M r)ᵀ) = nnzCount (affineMatrixNet M₀ M) := by
  rw [nnzCount_affineMatrixNet_eq, nnzCount_affineMatrixNet_eq]
  simp [nnzMatrix_transpose]

/-- Matricizing the output of `affineMatrixNet M₀ᵀ (fun r ↦ (M r)ᵀ)` yields the exact transpose
$(M_0 + \sum_{r=0}^{p-1} \mu_r M_r)^T$ at every $\mu \in \mathbb{R}^p$. -/
theorem matrVec_realizeRelu_affineMatrixNet_transpose {p m k : ℕ}
    (M₀ : Matrix (Fin m) (Fin k) ℝ) (M : Fin p → Matrix (Fin m) (Fin k) ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    matrVec (realizeRelu (affineMatrixNet M₀ᵀ fun r ↦ (M r)ᵀ) μ) =
      (M₀ + ∑ r : Fin p, μ r • M r)ᵀ := by
  rw [matrVec_realizeRelu_affineMatrixNet, Matrix.transpose_add, Matrix.transpose_sum]
  rfl

end Papers.arxiv_2404_06834
