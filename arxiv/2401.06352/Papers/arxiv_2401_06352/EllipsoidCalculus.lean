module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Liu, Chris Manzie, Peter M. Dower,
   "A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for
   Linear Time-Varying Systems", arXiv:2401.06352 (v2), https://arxiv.org/abs/2401.06352, DOI:
   https://doi.org/10.1109/TAC.2024.3512619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Sqrt
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.ParametricLinear
public import PaperLib.Optimization.Conic.SProcedure

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Ellipsoidal Set Calculus and Linear Time-Varying State-Transition Theory

This module formalizes the geometric, matrix-analytic, and linear time-varying (LTV) state-space
foundations of Section 4 and the Appendix of Vincent Liu, Chris Manzie, and Peter M. Dower,
*A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for Linear
Time-Varying Systems*, `arXiv:2401.06352v2`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.06352».ellipsoidSet`, `Papers.«arxiv-2401.06352».ellipsoidQuad`:
  ellipsoidal sets `{x | ⟪x - q, Q⁻¹ (x - q)⟫ ≤ 1}` (`ellipsoidSet` aliases the canonical
  `PaperLib` carrier `Matrix.quadraticEllipsoid` from
  `PaperLib.Optimization.Conic.SProcedure`) and their quadratic level functions, together with
  matrix square-root identities (`posDef_sqrt`, `isSymm_sqrt`, `posDef_inv_sqrt`,
  `isSymm_inv_sqrt`, `sqrt_mul_sqrt_of_posDef`, `inner_toEuclideanLin_eq_norm_sqrt_sq`,
  `inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq`), affine unit-ball representations, compactness,
  convexity, antipodal symmetry, and exact interior and boundary characterizations in all
  dimensions `n : ℕ`.
* `Papers.«arxiv-2401.06352».underApproxEllipsoidVal`,
  `Papers.«arxiv-2401.06352».overApproxEllipsoidVal`,
  `Papers.«arxiv-2401.06352».iUnion_ellipsoidSet_eq_sublevel`,
  `Papers.«arxiv-2401.06352».iInter_ellipsoidSet_eq_sublevel`,
  `Papers.«arxiv-2401.06352».exists_ball_lt_zero_underApproxEllipsoidVal`: finite-family minimum
  and maximum quadratic value functions characterizing unions and intersections of ellipsoids, and
  the strict-interior ball-interpolation property on the zero level set.
* `Papers.«arxiv-2401.06352».half_inner_sqrt_orthog_le_norm`,
  `Papers.«arxiv-2401.06352».half_inner_sqrt_orthog_eq_norm`,
  `Papers.«arxiv-2401.06352».norm_sqrt_le_half_inner_scaled`,
  `Papers.«arxiv-2401.06352».norm_sqrt_eq_half_inner_scaled`,
  `Papers.«arxiv-2401.06352».ellipsoidMaximizer`: tight orthogonal lower bounds and positive
  scalar upper bounds on `‖Q^{1/2} w‖`, together with the closed-form support-function maximizer
  over `ellipsoidSet p P`.
* `Papers.«arxiv-2401.06352».vecOuter`, `Papers.«arxiv-2401.06352».jacobiRotation`,
  `Papers.«arxiv-2401.06352».jacobi_gramSchmidt_antipodal_counterexample`,
  `Papers.«arxiv-2401.06352».orthogonalAlign`: rank-one outer products, planar Jacobi rotations on
  non-collinear unit vectors, the `Fin 2` antipodal Gram-Schmidt degeneracy witness, and the total
  orthogonal alignment construction valid for all unit vectors.
* `Papers.«arxiv-2401.06352».ltvField`, `Papers.«arxiv-2401.06352».ltvPropagator`,
  `Papers.«arxiv-2401.06352».ltvPropagator_transpose`,
  `Papers.«arxiv-2401.06352».ltv_variation_of_constants`: LTV control-affine vector field,
  two-parameter state-transition matrix on `[0, T]`, adjoint transpose identity
  `(Φ_A(t, s))ᵀ = Φ_{-Aᵀ}(s, t)`, and variation of constants for absolutely continuous LTV
  trajectories driven by bounded measurable controls.

## Source correspondence

- `def: ellipsoidal approx: ellipsoidal set`,
  `eq: ellipsoidal approx: ellipsoidal set def`: `ellipsoidSet`, `ellipsoidQuad`.
- `remark: ellipsoidal approx: ellipsoid is affine transformation`,
  `eq: ellipsoidal approx: ellipsoidal set at affine transformation`:
  `ellipsoidSet_eq_affine_unitBall`, `ellipsoidSet_eq_affine_closedBall`,
  `interior_ellipsoidSet_eq`, `frontier_ellipsoidSet_eq`.
- `text/numerical_examples.tex:30` (centre-antipodal symmetry):
  `mem_ellipsoidSet_antipodal_iff`, `mem_frontier_ellipsoidSet_antipodal_iff`.
- `eq: ellipsoidal approx: min over quadratics is union`,
  `eq: ellipsoidal approx: max over quadratics is intersect`,
  `lemma: ellipsoidal approx: min over quadratics attached sublevel set`
  (`text/appendices.tex:31-42`): `underApproxEllipsoidVal`, `overApproxEllipsoidVal`,
  `iUnion_ellipsoidSet_eq_sublevel`, `iInter_ellipsoidSet_eq_sublevel`,
  `exists_ball_lt_zero_underApproxEllipsoidVal`.
- `lemma: ellipsoidal approx: lower bound on norm over transformed unit ball`:
  `half_inner_sqrt_orthog_le_norm`, `sqrt_toEuclideanLin_ne_zero_of_orthog_align`,
  `half_inner_sqrt_orthog_eq_norm`.
- `lemma: ellipsoidal approx: upper bound on norm over transformed unit ball`:
  `norm_sqrt_le_half_inner_scaled`, `norm_sqrt_eq_half_inner_scaled`.
- `eq: ellipsoidal approx: under-approx BRS proof 5`,
  `eq: ellipsoidal approx: maximising control for boundary solutions`:
  `ellipsoidMaximizer`, `ellipsoidMaximizer_mem_ellipsoidSet`,
  `inner_neg_ellipsoidMaximizer_eq_sqrt`, `inner_neg_le_ellipsoidMaximizer`,
  `sSup_image_inner_neg_ellipsoidSet`.
- `remark: ellipsoidal approx: rodrigues rotation formula`,
  `eq: remark regarding choice of S matrix`: `vecOuter`, `jacobiRotation`,
  `jacobi_gramSchmidt_ne_zero`, `jacobiRotation_mem_orthogonalGroup`,
  `jacobiRotation_toEuclideanLin_self`, `jacobi_gramSchmidt_antipodal_counterexample`,
  `orthogonalAlign`, `orthogonalAlign_mem_orthogonalGroup`,
  `orthogonalAlign_toEuclideanLin_self`, `orthogonalAlign_spec`.
- `eq: ellipsoidal approx: linear system`, `text/LTV_reachability.tex:272-282`:
  `ltvField`, `ltvPropagator`, `ltvPropagator_transpose`, `ltv_variation_of_constants`.

## Formalization notes

In `text/LTV_reachability.tex:308-324` (`remark: ellipsoidal approx: rodrigues rotation formula`),
for unit vectors `w ≠ w_star` the text asserts that `{w, w_star}` spans a two-dimensional plane
admitting a Gram-Schmidt unit vector `r_perp = (w_star - ⟪w_star, w⟫ w) / ‖w_star - ⟪w_star, w⟫ w‖`.
When `w_star = -w` (antipodal unit vectors), `w ≠ w_star` holds yet `span {w, w_star}` is
one-dimensional and `w_star - ⟪w_star, w⟫ w = 0` (`jacobi_gramSchmidt_antipodal_counterexample`).
Adding the hypothesis `w_star ≠ -w` validates the Jacobi rotation (`jacobiRotation`), while
handling `w_star = -w` via the Householder reflection `1 - 2 • vecOuter w w` yields a total
orthogonal alignment matrix `orthogonalAlign w w_star` for all unit vectors `w, w_star`.
-/

public section

namespace Papers.arxiv_2401_06352

open Set Filter MeasureTheory intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology ContDiff

private lemma toEuclideanLin_one (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.toEuclideanLin (1 : Matrix n n ℝ) = LinearMap.id := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma toEuclideanLin_mul {m k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-! ### 1. Ellipsoidal Sets, Matrix Square Roots, and Topological Structure -/

section EllipsoidSet

/-- Ellipsoidal subset `{x | ⟪x - q, Q⁻¹ (x - q)⟫_ℝ ≤ 1}` of `EuclideanSpace ℝ (Fin n)` with
centre `q` and shape matrix `Q`, aliasing `Matrix.quadraticEllipsoid`. -/
abbrev ellipsoidSet {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Matrix.quadraticEllipsoid q Q

/-- Set-comprehension unfolding of `ellipsoidSet`. -/
theorem ellipsoidSet_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidSet q Q = {x | ⟪x - q, Q⁻¹.toEuclideanLin (x - q)⟫_ℝ ≤ 1} :=
  Matrix.quadraticEllipsoid_def q Q

/-- Membership characterization for `ellipsoidSet`, aliasing `Matrix.mem_quadraticEllipsoid_iff`. -/
theorem mem_ellipsoidSet_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ellipsoidSet q Q ↔ ⟪x - q, Q⁻¹.toEuclideanLin (x - q)⟫_ℝ ≤ 1 :=
  Matrix.mem_quadraticEllipsoid_iff

/-- Quadratic level function `x ↦ ⟪x - q, Q⁻¹ (x - q)⟫_ℝ - 1` whose zero sublevel set is
`ellipsoidSet q Q`. -/
noncomputable def ellipsoidQuad {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x - q, Q⁻¹.toEuclideanLin (x - q)⟫_ℝ - 1

/-- Function-level unfolding of `ellipsoidQuad`. -/
theorem ellipsoidQuad_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidQuad q Q = fun x ↦ ⟪x - q, Q⁻¹.toEuclideanLin (x - q)⟫_ℝ - 1 := by rfl

@[simp, grind =]
theorem ellipsoidQuad_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidQuad q Q x = ⟪x - q, Q⁻¹.toEuclideanLin (x - q)⟫_ℝ - 1 := by rfl

/-- Membership in `ellipsoidSet q Q` is equivalent to nonpositivity of `ellipsoidQuad q Q`. -/
theorem mem_ellipsoidSet_iff_ellipsoidQuad_nonpos {n : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ellipsoidSet q Q ↔ ellipsoidQuad q Q x ≤ 0 := by
  rw [mem_ellipsoidSet_iff, ellipsoidQuad_apply, sub_nonpos]

theorem ellipsoidQuad_center {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidQuad q Q q = -1 := by
  simp [ellipsoidQuad_apply]

/-- The centre `q` always belongs to `ellipsoidSet q Q`. -/
theorem center_mem_ellipsoidSet {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    q ∈ ellipsoidSet q Q :=
  Matrix.center_mem_quadraticEllipsoid q Q

/-- Every ellipsoidal set `ellipsoidSet q Q` is nonempty. -/
theorem nonempty_ellipsoidSet {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (ellipsoidSet q Q).Nonempty :=
  ⟨q, center_mem_ellipsoidSet q Q⟩

/-- The quadratic level function `ellipsoidQuad q Q` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_ellipsoidQuad {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (ellipsoidQuad q Q) := by
  rw [ellipsoidQuad_def]
  have hsub : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x - q :=
    continuous_id.sub continuous_const
  have hlin : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ Q⁻¹.toEuclideanLin (x - q) :=
    (Q⁻¹.toEuclideanLin).continuous_of_finiteDimensional.comp hsub
  exact (hsub.inner hlin).sub continuous_const

/-- Every ellipsoidal set `ellipsoidSet q Q` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_ellipsoidSet {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsClosed (ellipsoidSet q Q) :=
  Matrix.isClosed_quadraticEllipsoid q Q

private lemma posSemidef_sqrt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt Q).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)

/-- The continuous-functional-calculus square root of any real square matrix is symmetric. -/
theorem isSymm_sqrt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt Q).IsSymm := by
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_sqrt Q).isHermitian.eq

private lemma sqrt_mul_sqrt_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) :
    CFC.sqrt Q * CFC.sqrt Q = Q :=
  CFC.sqrt_mul_sqrt_self Q hQ.nonneg

/-- For positive-semidefinite `Q`, the quadratic form `⟪v, Q v⟫_ℝ` equals the squared Euclidean
norm `‖Q^{1/2} v‖ ^ 2`. -/
theorem inner_toEuclideanLin_eq_norm_sqrt_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, Q.toEuclideanLin v⟫_ℝ = ‖(CFC.sqrt Q).toEuclideanLin v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt Q) (1 : Matrix (Fin n) (Fin n) ℝ) v
  rw [toEuclideanLin_one, LinearMap.id_apply, Matrix.mul_one,
    (posSemidef_sqrt Q).isHermitian.eq, sqrt_mul_sqrt_of_posSemidef hQ] at h
  exact h.symm

/-- For positive-definite `Q`, its square root `CFC.sqrt Q` is positive definite. -/
theorem posDef_sqrt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (CFC.sqrt Q).PosDef :=
  (posSemidef_sqrt Q).posDef_iff_isUnit.mpr (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)

/-- For positive-definite `Q`, `CFC.sqrt Q * CFC.sqrt Q = Q`. -/
theorem sqrt_mul_sqrt_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    CFC.sqrt Q * CFC.sqrt Q = Q :=
  sqrt_mul_sqrt_of_posSemidef hQ.posSemidef

/-- For positive-definite `Q`, `(CFC.sqrt Q)⁻¹` is positive definite. -/
theorem posDef_inv_sqrt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ((CFC.sqrt Q)⁻¹).PosDef :=
  (posDef_sqrt hQ).inv

/-- For positive-definite `Q`, `(CFC.sqrt Q)⁻¹` is symmetric. -/
theorem isSymm_inv_sqrt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ((CFC.sqrt Q)⁻¹).IsSymm := by
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_inv_sqrt hQ).isHermitian.eq

private lemma inv_sqrt_mul_inv_sqrt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ = Q⁻¹ := by
  rw [hQ.posSemidef.inv_sqrt, sqrt_mul_sqrt_of_posSemidef hQ.inv.posSemidef]

private lemma sqrt_mul_inv_sqrt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    CFC.sqrt Q * (CFC.sqrt Q)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (CFC.sqrt Q) (posDef_sqrt hQ).det_pos.ne'.isUnit

private lemma inv_sqrt_mul_sqrt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (CFC.sqrt Q)⁻¹ * CFC.sqrt Q = 1 :=
  Matrix.nonsing_inv_mul (CFC.sqrt Q) (posDef_sqrt hQ).det_pos.ne'.isUnit

/-- For positive-definite `Q`, `⟪x - q, Q⁻¹ (x - q)⟫_ℝ = ‖(Q^{1/2})⁻¹ (x - q)‖ ^ 2`. -/
theorem inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (q x : EuclideanSpace ℝ (Fin n)) :
    ⟪x - q, Q⁻¹.toEuclideanLin (x - q)⟫_ℝ = ‖((CFC.sqrt Q)⁻¹).toEuclideanLin (x - q)‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_norm_sqrt_sq hQ.inv.posSemidef, hQ.posSemidef.inv_sqrt]

/-- Affine unit-ball characterization of an ellipsoid: for positive-definite `Q`,
`ellipsoidSet q Q = {Q^{1/2} w + q | ‖w‖ ^ 2 ≤ 1}`. -/
theorem ellipsoidSet_eq_affine_unitBall {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ellipsoidSet q Q =
      {y | ∃ w : EuclideanSpace ℝ (Fin n),
        ‖w‖ ^ 2 ≤ 1 ∧ (CFC.sqrt Q).toEuclideanLin w + q = y} := by
  ext y
  rw [mem_ellipsoidSet_iff, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQ, mem_ofPred_eq]
  constructor
  · intro hy
    refine ⟨((CFC.sqrt Q)⁻¹).toEuclideanLin (y - q), hy, ?_⟩
    rw [← toEuclideanLin_mul, sqrt_mul_inv_sqrt hQ, toEuclideanLin_one, LinearMap.id_apply,
      sub_add_cancel]
  · rintro ⟨w, hw, rfl⟩
    have hmul : ((CFC.sqrt Q)⁻¹).toEuclideanLin ((CFC.sqrt Q).toEuclideanLin w + q - q) = w := by
      rw [add_sub_cancel_right, ← toEuclideanLin_mul, inv_sqrt_mul_sqrt hQ, toEuclideanLin_one,
        LinearMap.id_apply]
    rwa [hmul]

/-- Closed-unit-ball form of the affine ellipsoid characterization (`‖w‖ ≤ 1`). -/
theorem ellipsoidSet_eq_affine_closedBall {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ellipsoidSet q Q =
      {y | ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ ≤ 1 ∧ (CFC.sqrt Q).toEuclideanLin w + q = y} := by
  have hfac : Q = CFC.sqrt Q * (CFC.sqrt Q)ᵀ := by
    rw [(isSymm_sqrt Q).eq, sqrt_mul_sqrt_of_posDef hQ]
  change Matrix.quadraticEllipsoid q Q = _
  rw [Matrix.quadraticEllipsoid_eq_factorizedEllipsoid q hQ hfac]
  ext y
  simp [Matrix.mem_factorizedEllipsoid_iff, add_comm]

/-- For positive-definite `Q`, `ellipsoidSet q Q` is compact. -/
theorem isCompact_ellipsoidSet {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    IsCompact (ellipsoidSet q Q) :=
  Matrix.isCompact_quadraticEllipsoid q hQ

/-- For positive-definite `Q`, `ellipsoidSet q Q` is convex over `ℝ`. -/
theorem convex_ellipsoidSet {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Convex ℝ (ellipsoidSet q Q) :=
  Matrix.convex_quadraticEllipsoid q hQ

/-- Reflection across the centre `q` leaves `ellipsoidQuad q Q` invariant. -/
theorem ellipsoidQuad_antipodal {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidQuad q Q ((2 : ℝ) • q - x) = ellipsoidQuad q Q x := by
  have hsub : (2 : ℝ) • q - x - q = -(x - q) := by
    rw [two_smul]; abel
  rw [ellipsoidQuad_apply, ellipsoidQuad_apply, hsub, map_neg, inner_neg_left, inner_neg_right,
    neg_neg]

/-- Antipodal symmetry of `ellipsoidSet q Q` with respect to its centre `q`. -/
theorem mem_ellipsoidSet_antipodal_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ellipsoidSet q Q ↔ (2 : ℝ) • q - x ∈ ellipsoidSet q Q := by
  rw [mem_ellipsoidSet_iff_ellipsoidQuad_nonpos, mem_ellipsoidSet_iff_ellipsoidQuad_nonpos,
    ellipsoidQuad_antipodal]

/-- Antipodal symmetry of the topological boundary `frontier (ellipsoidSet q Q)` with respect to
its centre `q`. -/
theorem mem_frontier_ellipsoidSet_antipodal_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier (ellipsoidSet q Q) ↔ (2 : ℝ) • q - x ∈ frontier (ellipsoidSet q Q) := by
  let symm : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ (2 : ℝ) • q - y
      invFun := fun y ↦ (2 : ℝ) • q - y
      left_inv := fun y ↦ by module
      right_inv := fun y ↦ by module
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  have hpre : symm ⁻¹' ellipsoidSet q Q = ellipsoidSet q Q := by
    ext y
    change (2 : ℝ) • q - y ∈ ellipsoidSet q Q ↔ y ∈ ellipsoidSet q Q
    exact mem_ellipsoidSet_antipodal_iff.symm
  have hfr : symm ⁻¹' frontier (ellipsoidSet q Q) = frontier (ellipsoidSet q Q) := by
    rw [symm.preimage_frontier, hpre]
  exact Set.ext_iff.mp hfr.symm x

private lemma interior_closedBall_zero_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    interior (Metric.closedBall (0 : E) 1) = Metric.ball (0 : E) 1 := by
  apply Subset.antisymm
  · intro w hw
    have hle : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using interior_subset hw
    rw [Metric.mem_ball, dist_zero_right]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
      have hy_mem : ((1 : ℝ) + ε / 2) • w ∈ Metric.ball w ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : ((1 : ℝ) + ε / 2) • w - w = (ε / 2) • w := by
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [hsub, norm_smul, heq, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      have hy_le : ‖((1 : ℝ) + ε / 2) • w‖ ≤ 1 := by
        simpa [Metric.mem_closedBall] using hball hy_mem
      rw [norm_smul, heq, mul_one, Real.norm_of_nonneg (by linarith)] at hy_le
      linarith
  · exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball

private lemma frontier_closedBall_zero_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    frontier (Metric.closedBall (0 : E) 1) = Metric.sphere (0 : E) 1 := by
  rw [frontier, Metric.isClosed_closedBall.closure_eq, interior_closedBall_zero_one,
    Metric.closedBall_sdiff_ball]

private noncomputable def ellipsoidStandardizeHomeomorph {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (Homeomorph.subRight q).trans
    (((CFC.sqrt Q)⁻¹).toEuclideanCLE (posDef_inv_sqrt hQ).det_pos.ne').toHomeomorph

private lemma ellipsoidSet_eq_preimage_closedBall {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ellipsoidSet q Q =
      ellipsoidStandardizeHomeomorph q hQ ⁻¹'
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x
  simp only [ellipsoidStandardizeHomeomorph, Homeomorph.trans_apply, Homeomorph.subRight_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, Matrix.toEuclideanCLE_apply, mem_preimage,
    Metric.mem_closedBall, dist_zero_right, mem_ellipsoidSet_iff,
    inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQ, sq_le_one_iff_abs_le_one,
    abs_of_nonneg (norm_nonneg _)]

/-- Exact interior characterization of a positive-definite ellipsoid in any dimension `n : ℕ`:
`interior (ellipsoidSet q Q) = {x | ellipsoidQuad q Q x < 0}`. -/
theorem interior_ellipsoidSet_eq {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    interior (ellipsoidSet q Q) = {x | ellipsoidQuad q Q x < 0} := by
  rw [ellipsoidSet_eq_preimage_closedBall q hQ,
    ← (ellipsoidStandardizeHomeomorph q hQ).preimage_interior, interior_closedBall_zero_one]
  ext x
  simp only [ellipsoidStandardizeHomeomorph, Homeomorph.trans_apply, Homeomorph.subRight_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, Matrix.toEuclideanCLE_apply, mem_preimage,
    Metric.mem_ball, dist_zero_right, mem_ofPred_eq, ellipsoidQuad_apply,
    inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQ, sub_neg, sq_lt_one_iff_abs_lt_one,
    abs_of_nonneg (norm_nonneg _)]

/-- Exact topological boundary characterization of a positive-definite ellipsoid in any dimension
`n : ℕ`: `frontier (ellipsoidSet q Q) = {x | ellipsoidQuad q Q x = 0}`. -/
theorem frontier_ellipsoidSet_eq {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    frontier (ellipsoidSet q Q) = {x | ellipsoidQuad q Q x = 0} := by
  rw [ellipsoidSet_eq_preimage_closedBall q hQ,
    ← (ellipsoidStandardizeHomeomorph q hQ).preimage_frontier, frontier_closedBall_zero_one]
  ext x
  simp only [ellipsoidStandardizeHomeomorph, Homeomorph.trans_apply, Homeomorph.subRight_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, Matrix.toEuclideanCLE_apply, mem_preimage,
    Metric.mem_sphere, dist_zero_right, mem_ofPred_eq, ellipsoidQuad_apply,
    inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQ, sub_eq_zero, sq_eq_one_iff]
  exact ⟨Or.inl, fun h ↦ h.elim id fun hneg ↦
    absurd hneg (by linarith [norm_nonneg (((CFC.sqrt Q)⁻¹).toEuclideanLin (x - q))])⟩

/-- Quadratic-form version of `mem_frontier` for a positive-definite ellipsoid. -/
theorem mem_frontier_ellipsoidSet_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier (ellipsoidSet q Q) ↔ ⟪x - q, Q⁻¹.toEuclideanLin (x - q)⟫_ℝ = 1 := by
  rw [frontier_ellipsoidSet_eq q hQ, mem_ofPred_eq, ellipsoidQuad_apply, sub_eq_zero]

end EllipsoidSet

/-! ### 2. Union and Intersection of Ellipsoids and Strict-Interior Ball Interpolation -/

section EllipsoidCollections

/-- Minimum over a finite collection of ellipsoidal quadratic functions, whose zero sublevel set
characterizes the union of the ellipsoids `ellipsoidSet (q i t) (Q i t)`. -/
noncomputable def underApproxEllipsoidVal {n n_q : ℕ}
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ i : Fin n_q, ellipsoidQuad (q i t) (Q i t) x

/-- Function-level unfolding of `underApproxEllipsoidVal`. -/
theorem underApproxEllipsoidVal_def {n n_q : ℕ}
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) :
    underApproxEllipsoidVal q Q = fun t x ↦ ⨅ i : Fin n_q, ellipsoidQuad (q i t) (Q i t) x := by
  rfl

@[simp, grind =]
theorem underApproxEllipsoidVal_apply {n n_q : ℕ}
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    underApproxEllipsoidVal q Q t x = ⨅ i : Fin n_q, ellipsoidQuad (q i t) (Q i t) x := by rfl

/-- Maximum over a finite collection of ellipsoidal quadratic functions, whose zero sublevel set
characterizes the intersection of the ellipsoids `ellipsoidSet (q i t) (Q i t)`. -/
noncomputable def overApproxEllipsoidVal {n n_q : ℕ}
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ i : Fin n_q, ellipsoidQuad (q i t) (Q i t) x

/-- Function-level unfolding of `overApproxEllipsoidVal`. -/
theorem overApproxEllipsoidVal_def {n n_q : ℕ}
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) :
    overApproxEllipsoidVal q Q = fun t x ↦ ⨆ i : Fin n_q, ellipsoidQuad (q i t) (Q i t) x := by
  rfl

@[simp, grind =]
theorem overApproxEllipsoidVal_apply {n n_q : ℕ}
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    overApproxEllipsoidVal q Q t x = ⨆ i : Fin n_q, ellipsoidQuad (q i t) (Q i t) x := by rfl

/-- The union of a finite nonempty family of ellipsoids equals the zero sublevel set of
`underApproxEllipsoidVal`. -/
theorem iUnion_ellipsoidSet_eq_sublevel {n n_q : ℕ} [NeZero n_q]
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (⋃ i : Fin n_q, ellipsoidSet (q i t) (Q i t)) =
      {x | underApproxEllipsoidVal q Q t x ≤ 0} := by
  ext x
  simp only [mem_iUnion, mem_ellipsoidSet_iff_ellipsoidQuad_nonpos, mem_ofPred_eq,
    underApproxEllipsoidVal_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact (ciInf_le (Set.finite_range _).bddBelow i).trans hi
  · intro hle
    obtain ⟨i, hi⟩ :=
      exists_eq_ciInf_of_finite (f := fun i : Fin n_q ↦ ellipsoidQuad (q i t) (Q i t) x)
    exact ⟨i, hi ▸ hle⟩

/-- The intersection of a finite nonempty family of ellipsoids equals the zero sublevel set of
`overApproxEllipsoidVal`. -/
theorem iInter_ellipsoidSet_eq_sublevel {n n_q : ℕ} [NeZero n_q]
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (⋂ i : Fin n_q, ellipsoidSet (q i t) (Q i t)) =
      {x | overApproxEllipsoidVal q Q t x ≤ 0} := by
  ext x
  simp only [mem_iInter, mem_ellipsoidSet_iff_ellipsoidQuad_nonpos, mem_ofPred_eq,
    overApproxEllipsoidVal_apply]
  exact (ciSup_le_iff (Set.finite_range _).bddAbove).symm

/-- Every zero-level point `x_bar` of `underApproxEllipsoidVal q Q t` with positive-definite shape
matrices `Q i t` admits points of strictly negative value inside every open ball around `x_bar`,
constructed explicitly by radial contraction toward an active ellipsoid centre `q n_bar t`. -/
theorem exists_ball_lt_zero_underApproxEllipsoidVal {n n_q : ℕ} [NeZero n_q]
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hQ : ∀ i : Fin n_q, (Q i t).PosDef)
    {x_bar : EuclideanSpace ℝ (Fin n)} (hx : underApproxEllipsoidVal q Q t x_bar = 0) :
    ∀ r > 0, ∃ x ∈ Metric.ball x_bar r, underApproxEllipsoidVal q Q t x < 0 := by
  obtain ⟨n_bar, hn_bar⟩ :=
    exists_eq_ciInf_of_finite (f := fun i : Fin n_q ↦ ellipsoidQuad (q i t) (Q i t) x_bar)
  rw [← underApproxEllipsoidVal_apply, hx] at hn_bar
  have hnorm_one : ‖((CFC.sqrt (Q n_bar t))⁻¹).toEuclideanLin (x_bar - q n_bar t)‖ = 1 := by
    rw [ellipsoidQuad_apply, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq (hQ n_bar),
      sub_eq_zero, sq_eq_one_iff] at hn_bar
    exact hn_bar.resolve_right fun hneg ↦
      by linarith [norm_nonneg (((CFC.sqrt (Q n_bar t))⁻¹).toEuclideanLin (x_bar - q n_bar t))]
  have hdiff_ne : x_bar - q n_bar t ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hnorm_one
    norm_num at hnorm_one
  have hd_pos : 0 < ‖x_bar - q n_bar t‖ := norm_pos_iff.mpr hdiff_ne
  intro r hr
  let d := ‖x_bar - q n_bar t‖
  let a := min r d
  have ha_pos : 0 < a := lt_min hr hd_pos
  have ha_le_r : a ≤ r := min_le_left r d
  have ha_le_d : a ≤ d := min_le_right r d
  let c := a / (2 * d)
  have hc_pos : 0 < c := div_pos ha_pos (by linarith)
  have hc_le_half : c ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let x_tilde := x_bar - c • (x_bar - q n_bar t)
  refine ⟨x_tilde, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x_tilde - x_bar = -(c • (x_bar - q n_bar t)) := by
      simp [x_tilde]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hcd : c * d = a / 2 := by
      dsimp only [c]
      calc a / (2 * d) * d = a / 2 * (d / d) := by ring
        _ = a / 2 * 1 := by rw [div_self hd_ne]
        _ = a / 2 := mul_one _
    linarith
  · have hshift : x_tilde - q n_bar t = (1 - c) • (x_bar - q n_bar t) := by
      dsimp [x_tilde]
      rw [sub_smul, one_smul]
      abel
    have hquad_lt : ellipsoidQuad (q n_bar t) (Q n_bar t) x_tilde < 0 := by
      rw [ellipsoidQuad_apply, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq (hQ n_bar),
        hshift, map_smul, norm_smul, hnorm_one, mul_one,
        Real.norm_of_nonneg (by linarith), sub_neg]
      nlinarith
    exact (ciInf_le (Set.finite_range _).bddBelow n_bar).trans_lt hquad_lt

end EllipsoidCollections

/-! ### 3. Norm Bounds over Transformed Balls and the Ellipsoid Support Maximizer -/

section NormBoundsAndSupport

private lemma half_inner_sqrt_symm_eq {n : ℕ} (Q S : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ((1 : ℝ) / 2) * ⟪w, (CFC.sqrt Q * S + Sᵀ * CFC.sqrt Q).toEuclideanLin w⟫_ℝ =
      ⟪(CFC.sqrt Q).toEuclideanLin w, S.toEuclideanLin w⟫_ℝ := by
  have h1 : ⟪w, (CFC.sqrt Q * S).toEuclideanLin w⟫_ℝ =
      ⟪(CFC.sqrt Q).toEuclideanLin w, S.toEuclideanLin w⟫_ℝ := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (CFC.sqrt Q)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_sqrt Q).eq] at h
    calc ⟪w, (CFC.sqrt Q * S).toEuclideanLin w⟫_ℝ
        = ⟪w, (CFC.sqrt Q).toEuclideanLin (S.toEuclideanLin w)⟫_ℝ := by
            rw [toEuclideanLin_mul]
      _ = ⟪(CFC.sqrt Q).toEuclideanLin w, S.toEuclideanLin w⟫_ℝ := by
            rw [← LinearMap.adjoint_inner_left, ← h]
  have h2 : ⟪w, (Sᵀ * CFC.sqrt Q).toEuclideanLin w⟫_ℝ =
      ⟪(CFC.sqrt Q).toEuclideanLin w, S.toEuclideanLin w⟫_ℝ := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    calc ⟪w, (Sᵀ * CFC.sqrt Q).toEuclideanLin w⟫_ℝ
        = ⟪w, Sᵀ.toEuclideanLin ((CFC.sqrt Q).toEuclideanLin w)⟫_ℝ := by
            rw [toEuclideanLin_mul]
      _ = ⟪S.toEuclideanLin w, (CFC.sqrt Q).toEuclideanLin w⟫_ℝ := by
            rw [h, LinearMap.adjoint_inner_right]
      _ = ⟪(CFC.sqrt Q).toEuclideanLin w, S.toEuclideanLin w⟫_ℝ := real_inner_comm _ _
  rw [map_add, LinearMap.add_apply, inner_add_right, h1, h2]
  ring

private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖S.toEuclideanLin w‖ = ‖w‖ := by
  have hsq : ‖S.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin S (1 : Matrix (Fin n) (Fin n) ℝ) w
    rw [toEuclideanLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hS, toEuclideanLin_one,
      LinearMap.id_apply] at h
    exact h
  nlinarith [norm_nonneg (S.toEuclideanLin w), norm_nonneg w]

/-- Orthogonal lower bound on `‖Q^{1/2} w‖` over the closed unit ball `‖w‖ ≤ 1`: for
`Q.PosSemidef` and `S ∈ Matrix.orthogonalGroup (Fin n) ℝ`,
`(1 / 2) * ⟪w, (Q^{1/2} S + Sᵀ Q^{1/2}) w⟫_ℝ ≤ ‖Q^{1/2} w‖`. -/
theorem half_inner_sqrt_orthog_le_norm {n : ℕ} {Q S : Matrix (Fin n) (Fin n) ℝ}
    (_hQ : Q.PosSemidef) (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ 1) :
    ((1 : ℝ) / 2) * ⟪w, (CFC.sqrt Q * S + Sᵀ * CFC.sqrt Q).toEuclideanLin w⟫_ℝ ≤
      ‖(CFC.sqrt Q).toEuclideanLin w‖ := by
  rw [half_inner_sqrt_symm_eq]
  calc ⟪(CFC.sqrt Q).toEuclideanLin w, S.toEuclideanLin w⟫_ℝ
      ≤ ‖(CFC.sqrt Q).toEuclideanLin w‖ * ‖S.toEuclideanLin w‖ := real_inner_le_norm _ _
    _ = ‖(CFC.sqrt Q).toEuclideanLin w‖ * ‖w‖ := by
          rw [norm_toEuclideanLin_of_mem_orthogonalGroup hS]
    _ ≤ ‖(CFC.sqrt Q).toEuclideanLin w‖ * 1 :=
          mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = ‖(CFC.sqrt Q).toEuclideanLin w‖ := mul_one _

/-- If `‖w_star‖ = 1`, `S ∈ Matrix.orthogonalGroup (Fin n) ℝ`, and
`S w_star = ‖Q^{1/2} w_star‖⁻¹ • Q^{1/2} w_star`, then automatically `Q^{1/2} w_star ≠ 0`. -/
theorem sqrt_toEuclideanLin_ne_zero_of_orthog_align {n : ℕ} {Q S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ) {w_star : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w_star‖ = 1)
    (hSw : S.toEuclideanLin w_star =
      (‖(CFC.sqrt Q).toEuclideanLin w_star‖)⁻¹ • (CFC.sqrt Q).toEuclideanLin w_star) :
    (CFC.sqrt Q).toEuclideanLin w_star ≠ 0 := by
  intro h0
  rw [h0, smul_zero] at hSw
  have h1 : ‖S.toEuclideanLin w_star‖ = 1 := by
    rw [norm_toEuclideanLin_of_mem_orthogonalGroup hS, hw]
  rw [hSw, norm_zero] at h1
  norm_num at h1

/-- Attainment of equality in `half_inner_sqrt_orthog_le_norm` at a unit vector `w_star` aligned
by `S w_star = ‖Q^{1/2} w_star‖⁻¹ • Q^{1/2} w_star`. -/
theorem half_inner_sqrt_orthog_eq_norm {n : ℕ} {Q S : Matrix (Fin n) (Fin n) ℝ}
    (_hQ : Q.PosSemidef) (hS : S ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {w_star : EuclideanSpace ℝ (Fin n)} (hw : ‖w_star‖ = 1)
    (hSw : S.toEuclideanLin w_star =
      (‖(CFC.sqrt Q).toEuclideanLin w_star‖)⁻¹ • (CFC.sqrt Q).toEuclideanLin w_star) :
    ((1 : ℝ) / 2) * ⟪w_star, (CFC.sqrt Q * S + Sᵀ * CFC.sqrt Q).toEuclideanLin w_star⟫_ℝ =
      ‖(CFC.sqrt Q).toEuclideanLin w_star‖ := by
  have hne : ‖(CFC.sqrt Q).toEuclideanLin w_star‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sqrt_toEuclideanLin_ne_zero_of_orthog_align hS hw hSw)
  rw [half_inner_sqrt_symm_eq, hSw, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hne]

/-- Positive-scalar quadratic upper bound on `‖Q^{1/2} w‖` over the exterior `1 ≤ ‖w‖`: for
`Q.PosSemidef` and `0 < κ`,
`‖Q^{1/2} w‖ ≤ (1 / 2) * ⟪w, (κ⁻¹ • Q + κ • 1) w⟫_ℝ`. -/
theorem norm_sqrt_le_half_inner_scaled {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {κ : ℝ} (hκ : 0 < κ) {w : EuclideanSpace ℝ (Fin n)} (hw : 1 ≤ ‖w‖) :
    ‖(CFC.sqrt Q).toEuclideanLin w‖ ≤
      ((1 : ℝ) / 2) * ⟪w, (κ⁻¹ • Q + κ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w⟫_ℝ := by
  have hquad : ⟪w, (κ⁻¹ • Q + κ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w⟫_ℝ =
      κ⁻¹ * ‖(CFC.sqrt Q).toEuclideanLin w‖ ^ 2 + κ * ‖w‖ ^ 2 := by
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, toEuclideanLin_one, LinearMap.id_apply, inner_add_right,
      inner_smul_right, inner_smul_right, inner_toEuclideanLin_eq_norm_sqrt_sq hQ,
      real_inner_self_eq_norm_sq]
  rw [hquad]
  have hw2 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
  have hdiff : ((1 : ℝ) / 2) * (κ⁻¹ * ‖(CFC.sqrt Q).toEuclideanLin w‖ ^ 2 + κ * ‖w‖ ^ 2) -
      ‖(CFC.sqrt Q).toEuclideanLin w‖ ≥
      ((1 : ℝ) / (2 * κ)) * (‖(CFC.sqrt Q).toEuclideanLin w‖ - κ) ^ 2 := by
    have hident : ((1 : ℝ) / 2) * (κ⁻¹ * ‖(CFC.sqrt Q).toEuclideanLin w‖ ^ 2 + κ * 1) -
        ‖(CFC.sqrt Q).toEuclideanLin w‖ =
        ((1 : ℝ) / (2 * κ)) * (‖(CFC.sqrt Q).toEuclideanLin w‖ - κ) ^ 2 := by
      field_simp [hκ.ne']
      ring
    linarith [mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ ((1 : ℝ) / 2) * κ)]
  have hsq_nonneg : 0 ≤ ((1 : ℝ) / (2 * κ)) * (‖(CFC.sqrt Q).toEuclideanLin w‖ - κ) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Attainment of equality in `norm_sqrt_le_half_inner_scaled` when `‖w_star‖ = 1`,
`Q^{1/2} w_star ≠ 0`, and `κ = ‖Q^{1/2} w_star‖`. -/
theorem norm_sqrt_eq_half_inner_scaled {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {w_star : EuclideanSpace ℝ (Fin n)} (hw : ‖w_star‖ = 1)
    (hne : (CFC.sqrt Q).toEuclideanLin w_star ≠ 0) {κ : ℝ}
    (hκ : κ = ‖(CFC.sqrt Q).toEuclideanLin w_star‖) :
    ‖(CFC.sqrt Q).toEuclideanLin w_star‖ =
      ((1 : ℝ) / 2) *
        ⟪w_star, (κ⁻¹ • Q + κ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w_star⟫_ℝ := by
  have hκ_ne : κ ≠ 0 := hκ ▸ norm_ne_zero_iff.mpr hne
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, toEuclideanLin_one, LinearMap.id_apply, inner_add_right,
    inner_smul_right, inner_smul_right, inner_toEuclideanLin_eq_norm_sqrt_sq hQ,
    real_inner_self_eq_norm_sq, hw, ← hκ]
  field_simp [hκ_ne]
  ring

/-- Closed-form maximizer of the linear functional `u ↦ ⟪-l, u⟫_ℝ` over `ellipsoidSet p P`:
returns `p` when `l = 0` and `p - ‖P^{1/2} l‖⁻¹ • P l` when `l ≠ 0`. -/
noncomputable def ellipsoidMaximizer {m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    (P : Matrix (Fin m) (Fin m) ℝ) (l : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  if l = 0 then p else p - (‖(CFC.sqrt P).toEuclideanLin l‖)⁻¹ • P.toEuclideanLin l

/-- Function-level unfolding of `ellipsoidMaximizer`. -/
theorem ellipsoidMaximizer_def {m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    (P : Matrix (Fin m) (Fin m) ℝ) :
    ellipsoidMaximizer p P = fun l ↦
      if l = 0 then p else p - (‖(CFC.sqrt P).toEuclideanLin l‖)⁻¹ • P.toEuclideanLin l := by
  rfl

@[simp, grind =]
theorem ellipsoidMaximizer_apply {m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    (P : Matrix (Fin m) (Fin m) ℝ) (l : EuclideanSpace ℝ (Fin m)) :
    ellipsoidMaximizer p P l =
      if l = 0 then p else p - (‖(CFC.sqrt P).toEuclideanLin l‖)⁻¹ • P.toEuclideanLin l := by
  rfl

private lemma sqrt_posDef_ne_zero {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef)
    {l : EuclideanSpace ℝ (Fin m)} (hl : l ≠ 0) :
    (CFC.sqrt P).toEuclideanLin l ≠ 0 := by
  intro h0
  apply hl
  have hcomp : ((CFC.sqrt P)⁻¹).toEuclideanLin ((CFC.sqrt P).toEuclideanLin l) = l := by
    rw [← toEuclideanLin_mul, inv_sqrt_mul_sqrt hP, toEuclideanLin_one, LinearMap.id_apply]
  rw [h0, map_zero] at hcomp
  exact hcomp.symm

/-- For positive-definite `P`, `ellipsoidMaximizer p P l` lies in `ellipsoidSet p P`. -/
theorem ellipsoidMaximizer_mem_ellipsoidSet {m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (l : EuclideanSpace ℝ (Fin m)) :
    ellipsoidMaximizer p P l ∈ ellipsoidSet p P := by
  rw [ellipsoidMaximizer_apply]
  split_ifs with hl
  · exact center_mem_ellipsoidSet p P
  · rw [mem_ellipsoidSet_iff, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hP]
    have hsub : p - (‖(CFC.sqrt P).toEuclideanLin l‖)⁻¹ • P.toEuclideanLin l - p =
        -((‖(CFC.sqrt P).toEuclideanLin l‖)⁻¹ • P.toEuclideanLin l) := by abel
    have hmul : (CFC.sqrt P)⁻¹ * P = CFC.sqrt P := by
      calc (CFC.sqrt P)⁻¹ * P = (CFC.sqrt P)⁻¹ * (CFC.sqrt P * CFC.sqrt P) := by
            rw [sqrt_mul_sqrt_of_posDef hP]
        _ = ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * CFC.sqrt P := by rw [Matrix.mul_assoc]
        _ = CFC.sqrt P := by rw [inv_sqrt_mul_sqrt hP, Matrix.one_mul]
    have hlin : ((CFC.sqrt P)⁻¹).toEuclideanLin (P.toEuclideanLin l) =
        (CFC.sqrt P).toEuclideanLin l := by
      rw [← toEuclideanLin_mul, hmul]
    have hne : ‖(CFC.sqrt P).toEuclideanLin l‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sqrt_posDef_ne_zero hP hl)
    rw [hsub, map_neg, map_smul, hlin, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne, one_pow]

/-- Norm-form evaluation of `⟪-l, ellipsoidMaximizer p P l⟫_ℝ` for positive-definite `P`. -/
theorem inner_neg_ellipsoidMaximizer {m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (l : EuclideanSpace ℝ (Fin m)) :
    ⟪-l, ellipsoidMaximizer p P l⟫_ℝ = ⟪-l, p⟫_ℝ + ‖(CFC.sqrt P).toEuclideanLin l‖ := by
  rw [ellipsoidMaximizer_apply]
  split_ifs with hl
  · subst hl; simp
  · have hne : ‖(CFC.sqrt P).toEuclideanLin l‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sqrt_posDef_ne_zero hP hl)
    rw [inner_sub_right, inner_smul_right, inner_neg_left, inner_neg_left,
      inner_toEuclideanLin_eq_norm_sqrt_sq hP.posSemidef]
    field_simp [hne]
    ring

/-- Quadratic-form square-root evaluation of `⟪-l, ellipsoidMaximizer p P l⟫_ℝ` for
positive-definite `P`. -/
theorem inner_neg_ellipsoidMaximizer_eq_sqrt {m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (l : EuclideanSpace ℝ (Fin m)) :
    ⟪-l, ellipsoidMaximizer p P l⟫_ℝ = ⟪-l, p⟫_ℝ + √⟪l, P.toEuclideanLin l⟫_ℝ := by
  rw [inner_neg_ellipsoidMaximizer p hP l, inner_toEuclideanLin_eq_norm_sqrt_sq hP.posSemidef,
    Real.sqrt_sq (norm_nonneg _)]

/-- For positive-definite `P`, `ellipsoidMaximizer p P l` maximizes `u ↦ ⟪-l, u⟫_ℝ` over all
`u ∈ ellipsoidSet p P`. -/
theorem inner_neg_le_ellipsoidMaximizer {m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (l : EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ ellipsoidSet p P) :
    ⟪-l, u⟫_ℝ ≤ ⟪-l, ellipsoidMaximizer p P l⟫_ℝ := by
  rw [ellipsoidSet_eq_affine_closedBall p hP] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  rw [inner_neg_ellipsoidMaximizer p hP l, inner_add_right]
  have hadj : ⟪-l, (CFC.sqrt P).toEuclideanLin w⟫_ℝ =
      ⟪-(CFC.sqrt P).toEuclideanLin l, w⟫_ℝ := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (CFC.sqrt P)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_sqrt P).eq] at h
    rw [inner_neg_left, inner_neg_left, ← LinearMap.adjoint_inner_left, ← h]
  have hbound : ⟪-l, (CFC.sqrt P).toEuclideanLin w⟫_ℝ ≤ ‖(CFC.sqrt P).toEuclideanLin l‖ := by
    rw [hadj]
    calc ⟪-(CFC.sqrt P).toEuclideanLin l, w⟫_ℝ
        ≤ ‖-(CFC.sqrt P).toEuclideanLin l‖ * ‖w‖ := real_inner_le_norm _ _
      _ = ‖(CFC.sqrt P).toEuclideanLin l‖ * ‖w‖ := by rw [norm_neg]
      _ ≤ ‖(CFC.sqrt P).toEuclideanLin l‖ * 1 :=
            mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = ‖(CFC.sqrt P).toEuclideanLin l‖ := mul_one _
  linarith

/-- Exact support function of a positive-definite ellipsoid `ellipsoidSet p P` in direction `-l`:
`sSup ((fun u ↦ ⟪-l, u⟫_ℝ) '' ellipsoidSet p P) = ⟪-l, p⟫_ℝ + √⟪l, P l⟫_ℝ`. -/
theorem sSup_image_inner_neg_ellipsoidSet {m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (l : EuclideanSpace ℝ (Fin m)) :
    sSup ((fun u ↦ ⟪-l, u⟫_ℝ) '' ellipsoidSet p P) =
      ⟪-l, p⟫_ℝ + √⟪l, P.toEuclideanLin l⟫_ℝ := by
  rw [← inner_neg_ellipsoidMaximizer_eq_sqrt p hP l]
  apply IsGreatest.csSup_eq
  refine ⟨⟨ellipsoidMaximizer p P l, ellipsoidMaximizer_mem_ellipsoidSet p hP l, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact inner_neg_le_ellipsoidMaximizer p hP l hu

end NormBoundsAndSupport

/-! ### 4. Planar Jacobi Rotation, Antipodal Counterexample, and Orthogonal Alignment -/

section OrthogonalAlignment

/-- Rank-one outer product matrix `u vᵀ` on `EuclideanSpace ℝ (Fin n)` with `(i, j)`-entry
`u_i * v_j`. -/
def vecOuter {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

/-- Unfolded matrix representation of `vecOuter`. -/
theorem vecOuter_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    vecOuter u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j := by rfl

@[simp, grind =]
theorem vecOuter_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    vecOuter u v i j = u.ofLp i * v.ofLp j := by rfl

/-- Applying `vecOuter u v` as a Euclidean linear map sends `x` to `⟪v, x⟫_ℝ • u`. -/
@[simp]
theorem vecOuter_toEuclideanLin_apply {n : ℕ} (u v x : EuclideanSpace ℝ (Fin n)) :
    (vecOuter u v).toEuclideanLin x = ⟪v, x⟫_ℝ • u := by
  ext i
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
  simp only [vecOuter_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Transposing `vecOuter u v` swaps the two vectors. -/
@[simp]
theorem transpose_vecOuter {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    (vecOuter u v)ᵀ = vecOuter v u := by
  ext i j
  simp [mul_comm]

private lemma vecOuter_mul_vecOuter {n : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n)) :
    vecOuter u₁ v₁ * vecOuter u₂ v₂ = ⟪v₁, u₂⟫_ℝ • vecOuter u₁ v₂ := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [toEuclideanLin_mul, vecOuter_toEuclideanLin_apply, vecOuter_toEuclideanLin_apply,
    inner_smul_right, map_smul, LinearMap.smul_apply, vecOuter_toEuclideanLin_apply,
    smul_smul, mul_comm]

/-- Planar Gram-Schmidt Jacobi rotation matrix rotating a unit vector `w` toward a non-collinear
unit vector `w_star` in `span {w, w_star}`. -/
noncomputable def jacobiRotation {n : ℕ} (w w_star : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let r := w
  let u := w_star - ⟪w_star, w⟫_ℝ • w
  let r_perp := (‖u‖)⁻¹ • u
  let cosθ := ⟪r, w_star⟫_ℝ
  let sinθ := ⟪r_perp, w_star⟫_ℝ
  1 + sinθ • (vecOuter r_perp r - vecOuter r r_perp) +
    (cosθ - 1) • (vecOuter r r + vecOuter r_perp r_perp)

/-- Unfolded formula for `jacobiRotation`. -/
theorem jacobiRotation_def {n : ℕ} (w w_star : EuclideanSpace ℝ (Fin n)) :
    jacobiRotation w w_star =
      let r := w
      let u := w_star - ⟪w_star, w⟫_ℝ • w
      let r_perp := (‖u‖)⁻¹ • u
      1 + ⟪r_perp, w_star⟫_ℝ • (vecOuter r_perp r - vecOuter r r_perp) +
        (⟪r, w_star⟫_ℝ - 1) • (vecOuter r r + vecOuter r_perp r_perp) := by rfl

@[simp, grind =]
theorem jacobiRotation_apply {n : ℕ} (w w_star : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobiRotation w w_star i j =
      (let r := w
       let u := w_star - ⟪w_star, w⟫_ℝ • w
       let r_perp := (‖u‖)⁻¹ • u
       (1 : Matrix (Fin n) (Fin n) ℝ) +
         ⟪r_perp, w_star⟫_ℝ • (vecOuter r_perp r - vecOuter r r_perp) +
         (⟪r, w_star⟫_ℝ - 1) • (vecOuter r r + vecOuter r_perp r_perp)) i j := by rfl

/-- For unit vectors `w, w_star` satisfying `w ≠ w_star` and `w_star ≠ -w`, the Gram-Schmidt
orthogonal component `w_star - ⟪w_star, w⟫_ℝ • w` is strictly nonzero. -/
theorem jacobi_gramSchmidt_ne_zero {n : ℕ} {w w_star : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (hws : ‖w_star‖ = 1) (hne : w ≠ w_star) (hant : w_star ≠ -w) :
    w_star - ⟪w_star, w⟫_ℝ • w ≠ 0 := by
  intro h0
  have heq : w_star = ⟪w_star, w⟫_ℝ • w := sub_eq_zero.mp h0
  have hnorm : |⟪w_star, w⟫_ℝ| = 1 := by
    have h1 := congrArg norm heq
    rwa [hws, norm_smul, hw, mul_one, Real.norm_eq_abs, eq_comm] at h1
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with hc1 | hcm1
  · apply hne
    rw [heq, hc1, one_smul]
  · apply hant
    rw [heq, hcm1, neg_one_smul]

/-- For non-collinear unit vectors (`‖w‖ = 1`, `‖w_star‖ = 1`, `w ≠ w_star`, `w_star ≠ -w`),
`jacobiRotation w w_star` maps `w` to `w_star`. -/
theorem jacobiRotation_toEuclideanLin_self {n : ℕ} {w w_star : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (hws : ‖w_star‖ = 1) (hne : w ≠ w_star) (hant : w_star ≠ -w) :
    (jacobiRotation w w_star).toEuclideanLin w = w_star := by
  set u := w_star - ⟪w_star, w⟫_ℝ • w
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (jacobi_gramSchmidt_ne_zero hw hws hne hant)
  set r_perp := (‖u‖)⁻¹ • u
  have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have huw : ⟪u, w⟫_ℝ = 0 := by
    dsimp only [u]
    rw [inner_sub_left, real_inner_smul_left, hww, mul_one, sub_self]
  have hrpw : ⟪r_perp, w⟫_ℝ = 0 := by
    dsimp only [r_perp]
    rw [real_inner_smul_left, huw, mul_zero]
  have hsin : ⟪r_perp, w_star⟫_ℝ = ‖u‖ := by
    have hws_decomp : w_star = u + ⟪w_star, w⟫_ℝ • w := by dsimp only [u]; abel
    rw [hws_decomp, inner_add_right, inner_smul_right, hrpw, mul_zero, add_zero]
    dsimp only [r_perp]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hu_ne]
  have hmat : jacobiRotation w w_star =
      1 + ⟪r_perp, w_star⟫_ℝ • (vecOuter r_perp w - vecOuter w r_perp) +
        (⟪w, w_star⟫_ℝ - 1) • (vecOuter w w + vecOuter r_perp r_perp) := by
    rw [jacobiRotation_def]
  rw [hmat]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one, LinearMap.id_apply, vecOuter_toEuclideanLin_apply]
  rw [hww, hrpw, hsin, zero_smul, sub_zero, one_smul]
  dsimp only [r_perp, u]
  rw [smul_smul, mul_inv_cancel₀ hu_ne, one_smul, real_inner_comm w w_star]
  module

/-- For non-collinear unit vectors (`‖w‖ = 1`, `‖w_star‖ = 1`, `w ≠ w_star`, `w_star ≠ -w`),
`jacobiRotation w w_star` belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem jacobiRotation_mem_orthogonalGroup {n : ℕ} {w w_star : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (hws : ‖w_star‖ = 1) (hne : w ≠ w_star) (hant : w_star ≠ -w) :
    jacobiRotation w w_star ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  set u := w_star - ⟪w_star, w⟫_ℝ • w
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (jacobi_gramSchmidt_ne_zero hw hws hne hant)
  set r_perp := (‖u‖)⁻¹ • u
  have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have huw : ⟪u, w⟫_ℝ = 0 := by
    dsimp only [u]
    rw [inner_sub_left, real_inner_smul_left, hww, mul_one, sub_self]
  have hrpw : ⟪r_perp, w⟫_ℝ = 0 := by
    dsimp only [r_perp]
    rw [real_inner_smul_left, huw, mul_zero]
  have hwrp : ⟪w, r_perp⟫_ℝ = 0 := by rw [real_inner_comm, hrpw]
  have hrprp : ⟪r_perp, r_perp⟫_ℝ = 1 := by
    simp only [r_perp, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hu_ne, one_pow]
  set c := ⟪w, w_star⟫_ℝ
  set s := ⟪r_perp, w_star⟫_ℝ
  have hdecomp : w_star = c • w + s • r_perp := by
    have hsin : s = ‖u‖ := by
      have hws_decomp : w_star = u + ⟪w_star, w⟫_ℝ • w := by dsimp only [u]; abel
      dsimp only [s]
      rw [hws_decomp, inner_add_right, inner_smul_right, hrpw, mul_zero, add_zero]
      dsimp only [r_perp]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hu_ne]
    rw [hsin]
    dsimp only [c, r_perp]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hu_ne, one_smul, real_inner_comm w w_star]
    abel
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 : ⟪w_star, w_star⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hws, one_pow]
    rw [hdecomp] at h1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hww, hrpw, hwrp, hrprp] at h1
    linarith
  have hmat : jacobiRotation w w_star =
      1 + s • (vecOuter r_perp w - vecOuter w r_perp) +
        (c - 1) • (vecOuter w w + vecOuter r_perp r_perp) := by
    rw [jacobiRotation_def]
  rw [Matrix.mem_orthogonalGroup_iff']
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  have haction : ∀ y : EuclideanSpace ℝ (Fin n),
      (jacobiRotation w w_star).toEuclideanLin y =
        y + (s * ⟪w, y⟫_ℝ + (c - 1) * ⟪r_perp, y⟫_ℝ) • r_perp +
          ((c - 1) * ⟪w, y⟫_ℝ - s * ⟪r_perp, y⟫_ℝ) • w := by
    intro y
    rw [hmat]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, toEuclideanLin_one, LinearMap.id_apply, vecOuter_toEuclideanLin_apply]
    module
  have hactionT : ∀ y : EuclideanSpace ℝ (Fin n),
      (jacobiRotation w w_star)ᵀ.toEuclideanLin y =
        y + (-s * ⟪w, y⟫_ℝ + (c - 1) * ⟪r_perp, y⟫_ℝ) • r_perp +
          ((c - 1) * ⟪w, y⟫_ℝ + s * ⟪r_perp, y⟫_ℝ) • w := by
    intro y
    rw [hmat]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, transpose_vecOuter, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one, LinearMap.id_apply,
      vecOuter_toEuclideanLin_apply]
    module
  rw [toEuclideanLin_mul, toEuclideanLin_one, LinearMap.id_apply, haction x, hactionT]
  simp only [inner_add_right, inner_smul_right, hww, hrpw, hwrp, hrprp, mul_one, mul_zero,
    add_zero]
  have hcoef1 : s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ +
      (-s * (⟪w, x⟫_ℝ + ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ)) +
        (c - 1) * (⟪r_perp, x⟫_ℝ + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ))) = 0 := by
    calc s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ +
          (-s * (⟪w, x⟫_ℝ + ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ)) +
            (c - 1) * (⟪r_perp, x⟫_ℝ + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ)))
        = (c ^ 2 + s ^ 2 - 1) * ⟪r_perp, x⟫_ℝ := by ring
      _ = 0 := by rw [hcs]; ring
  have hcoef2 : (c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ +
      ((c - 1) * (⟪w, x⟫_ℝ + ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ)) +
        s * (⟪r_perp, x⟫_ℝ + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ))) = 0 := by
    calc (c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ +
          ((c - 1) * (⟪w, x⟫_ℝ + ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ)) +
            s * (⟪r_perp, x⟫_ℝ + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ)))
        = (c ^ 2 + s ^ 2 - 1) * ⟪w, x⟫_ℝ := by ring
      _ = 0 := by rw [hcs]; ring
  calc x + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ) • r_perp +
        ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ) • w +
        (-s * (⟪w, x⟫_ℝ + ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ)) +
          (c - 1) * (⟪r_perp, x⟫_ℝ + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ))) • r_perp +
        ((c - 1) * (⟪w, x⟫_ℝ + ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ)) +
          s * (⟪r_perp, x⟫_ℝ + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ))) • w
      = x + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ +
          (-s * (⟪w, x⟫_ℝ + ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ)) +
            (c - 1) * (⟪r_perp, x⟫_ℝ + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ)))) • r_perp +
        ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ +
          ((c - 1) * (⟪w, x⟫_ℝ + ((c - 1) * ⟪w, x⟫_ℝ - s * ⟪r_perp, x⟫_ℝ)) +
            s * (⟪r_perp, x⟫_ℝ + (s * ⟪w, x⟫_ℝ + (c - 1) * ⟪r_perp, x⟫_ℝ)))) • w := by module
    _ = x := by rw [hcoef1, hcoef2, zero_smul, zero_smul, add_zero, add_zero]

/-- Antipodal counterexample in `EuclideanSpace ℝ (Fin 2)`: for `w = e_0` and `w_star = -e_0`,
both vectors have unit norm and satisfy `w ≠ w_star`, yet the Gram-Schmidt numerator
`w_star - ⟪w_star, w⟫_ℝ • w` vanishes and `span {w, w_star}` has dimension `1`. -/
theorem jacobi_gramSchmidt_antipodal_counterexample :
    let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let w_star : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    ‖w‖ = 1 ∧ ‖w_star‖ = 1 ∧ w ≠ w_star ∧
      w_star - ⟪w_star, w⟫_ℝ • w = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ ({w, w_star} : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
  dsimp only
  set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hw_norm : ‖w‖ = 1 := by simp [w, EuclideanSpace.single]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    norm_num at hw_norm
  have hne : w ≠ -w := by
    intro h
    apply hw_ne
    have h2 : (2 : ℝ) • w = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hgs : -w - ⟪-w, w⟫_ℝ • w = 0 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hw_norm, one_pow, neg_one_smul, sub_neg_eq_add,
      neg_add_cancel]
  have hspan : Submodule.span ℝ ({w, -w} : Set (EuclideanSpace ℝ (Fin 2))) =
      Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact Submodule.subset_span (mem_singleton w)
      · exact Submodule.neg_mem _ (Submodule.subset_span (mem_singleton w))
    · exact Submodule.span_mono (subset_insert (-w) {w} |>.trans (by simp [pair_comm]))
  refine ⟨hw_norm, by rw [norm_neg, hw_norm], hne, hgs, ?_⟩
  rw [hspan, finrank_span_singleton hw_ne]

/-- Total orthogonal alignment matrix mapping any unit vector `w` to any unit vector `w_star`:
returns `1` when `w = w_star`, the Householder reflection `1 - 2 • vecOuter w w` when
`w_star = -w`, and `jacobiRotation w w_star` on non-collinear pairs. -/
noncomputable def orthogonalAlign {n : ℕ} (w w_star : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if w = w_star then 1
  else if w_star = -w then 1 - (2 : ℝ) • vecOuter w w
  else jacobiRotation w w_star

/-- Unfolded definition of `orthogonalAlign`. -/
theorem orthogonalAlign_def {n : ℕ} (w w_star : EuclideanSpace ℝ (Fin n)) :
    orthogonalAlign w w_star =
      if w = w_star then 1
      else if w_star = -w then 1 - (2 : ℝ) • vecOuter w w
      else jacobiRotation w w_star := by rfl

@[simp, grind =]
theorem orthogonalAlign_apply {n : ℕ} (w w_star : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    orthogonalAlign w w_star i j =
      (if w = w_star then (1 : Matrix (Fin n) (Fin n) ℝ)
       else if w_star = -w then 1 - (2 : ℝ) • vecOuter w w
       else jacobiRotation w w_star) i j := by rfl

/-- For any two unit vectors `w, w_star`, `orthogonalAlign w w_star` is an orthogonal matrix. -/
theorem orthogonalAlign_mem_orthogonalGroup {n : ℕ} {w w_star : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (hws : ‖w_star‖ = 1) :
    orthogonalAlign w w_star ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [orthogonalAlign_def]
  split_ifs with heq hant
  · exact Submonoid.one_mem _
  · rw [Matrix.mem_orthogonalGroup_iff']
    have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have hsymm : (1 - (2 : ℝ) • vecOuter w w)ᵀ = 1 - (2 : ℝ) • vecOuter w w := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, transpose_vecOuter]
    rw [hsymm]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [vecOuter_mul_vecOuter, hww, one_smul]
    module
  · exact jacobiRotation_mem_orthogonalGroup hw hws heq hant

/-- For any two unit vectors `w, w_star`, `orthogonalAlign w w_star` maps `w` to `w_star`. -/
theorem orthogonalAlign_toEuclideanLin_self {n : ℕ} {w w_star : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (hws : ‖w_star‖ = 1) :
    (orthogonalAlign w w_star).toEuclideanLin w = w_star := by
  rw [orthogonalAlign_def]
  split_ifs with heq hant
  · rw [toEuclideanLin_one, LinearMap.id_apply, heq]
  · have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one,
      LinearMap.id_apply, vecOuter_toEuclideanLin_apply, hww, one_smul, hant, two_smul]
    abel
  · exact jacobiRotation_toEuclideanLin_self hw hws heq hant

/-- Combined specification of `orthogonalAlign` on arbitrary unit vectors `w, w_star` in any
dimension `n : ℕ`. -/
theorem orthogonalAlign_spec {n : ℕ} {w w_star : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (hws : ‖w_star‖ = 1) :
    orthogonalAlign w w_star ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (orthogonalAlign w w_star).toEuclideanLin w = w_star :=
  ⟨orthogonalAlign_mem_orthogonalGroup hw hws, orthogonalAlign_toEuclideanLin_self hw hws⟩

end OrthogonalAlignment

/-! ### 5. LTV State-Transition Matrix, Adjoint Transpose, and Variation of Constants -/

section LTVPropagator

/-- Linear time-varying control-affine vector field `(s, x, u) ↦ A(s) x + B(s) u` on
`EuclideanSpace ℝ (Fin n)` with input in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def ltvField {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (A s).toEuclideanLin x + (B s).toEuclideanLin u

/-- Function-level unfolding of `ltvField`. -/
theorem ltvField_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) :
    ltvField A B = fun s x u ↦ (A s).toEuclideanLin x + (B s).toEuclideanLin u := by rfl

@[simp, grind =]
theorem ltvField_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    ltvField A B s x u = (A s).toEuclideanLin x + (B s).toEuclideanLin u := by rfl

/-- Two-parameter state-transition matrix `Φ_A(t, s)` of `ẋ(s) = A(s) x(s)` on `[0, T]`, defined
via `TauCeti.linearPropagator` of the clamped generator `TauCeti.extendIcc 0 T hT A` when `0 ≤ T`
and `1` otherwise. -/
noncomputable def ltvPropagator {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (t s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if hT : 0 ≤ T then TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT A) t s else 1

/-- Function-level unfolding of `ltvPropagator`. -/
theorem ltvPropagator_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    ltvPropagator A T = fun t s ↦
      if hT : 0 ≤ T then TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT A) t s else 1 := by
  rfl

@[simp, grind =]
theorem ltvPropagator_apply {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T t s : ℝ) :
    ltvPropagator A T t s =
      if hT : 0 ≤ T then TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT A) t s else 1 := by
  rfl

/-- For `0 ≤ T`, `ltvPropagator A T t s` reduces to the Dyson propagator of
`TauCeti.extendIcc 0 T hT A`. -/
theorem ltvPropagator_of_nonneg {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {T : ℝ}
    (hT : 0 ≤ T) (t s : ℝ) :
    ltvPropagator A T t s = TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT A) t s := by
  simp [ltvPropagator_apply, hT]

/-- At equal times, `ltvPropagator A T t t = 1` whenever `A` is continuous on `[0, T]`. -/
theorem ltvPropagator_self {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (t : ℝ) :
    ltvPropagator A T t t = 1 := by
  rw [ltvPropagator_of_nonneg A hT]
  exact TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn hT hA) t

/-- Cocycle identity `Φ_A(t, u) * Φ_A(u, s) = Φ_A(t, s)` for `ltvPropagator`. -/
theorem ltvPropagator_mul {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (t u s : ℝ) :
    ltvPropagator A T t u * ltvPropagator A T u s = ltvPropagator A T t s := by
  simp only [ltvPropagator_of_nonneg A hT]
  exact TauCeti.linearPropagator_mul_linearPropagator
    (TauCeti.continuous_extendIcc_of_continuousOn hT hA) t u s

/-- Time-swap inverse identity `Φ_A(t, s) * Φ_A(s, t) = 1` for `ltvPropagator`. -/
theorem ltvPropagator_mul_swap {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (t s : ℝ) :
    ltvPropagator A T t s * ltvPropagator A T s t = 1 := by
  simp only [ltvPropagator_of_nonneg A hT]
  exact TauCeti.linearPropagator_mul_swap
    (TauCeti.continuous_extendIcc_of_continuousOn hT hA) t s

/-- Invertibility of `ltvPropagator A T t s`. -/
theorem isUnit_ltvPropagator {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (t s : ℝ) :
    IsUnit (ltvPropagator A T t s) := by
  rw [ltvPropagator_of_nonneg A hT]
  exact TauCeti.isUnit_linearPropagator
    (TauCeti.continuous_extendIcc_of_continuousOn hT hA) t s

/-- Joint continuity of `(t, s) ↦ ltvPropagator A T t s` on `ℝ × ℝ`. -/
theorem continuous_ltvPropagator {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) :
    Continuous fun q : ℝ × ℝ ↦ ltvPropagator A T q.1 q.2 := by
  simp only [ltvPropagator_of_nonneg A hT]
  exact TauCeti.continuous_linearPropagator
    (TauCeti.continuous_extendIcc_of_continuousOn hT hA)

/-- Forward differential equation `(d/dt) Φ_A(t, s) = A(t) * Φ_A(t, s)` at every `t ∈ [0, T]`. -/
theorem hasDerivAt_ltvPropagator_left {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    HasDerivAt (fun τ ↦ ltvPropagator A T τ s) (A t * ltvPropagator A T t s) t := by
  simp only [ltvPropagator_of_nonneg A hT]
  exact TauCeti.hasDerivAt_linearPropagator_extendIcc_left hT hA ht s

/-- Within-`[0, T]` forward differential equation for `ltvPropagator`. -/
theorem hasDerivWithinAt_ltvPropagator_left {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    HasDerivWithinAt (fun τ ↦ ltvPropagator A T τ s) (A t * ltvPropagator A T t s) (Icc 0 T) t :=
  (hasDerivAt_ltvPropagator_left hT hA ht s).hasDerivWithinAt

/-- Backward differential equation `(d/ds) Φ_A(t, s) = -(Φ_A(t, s) * A(s))` at every
`s ∈ [0, T]`. -/
theorem hasDerivAt_ltvPropagator_right {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivAt (fun σ ↦ ltvPropagator A T t σ) (-(ltvPropagator A T t s * A s)) s := by
  simp only [ltvPropagator_of_nonneg A hT]
  exact TauCeti.hasDerivAt_linearPropagator_extendIcc_right hT hA t hs

/-- Within-`[0, T]` backward differential equation for `ltvPropagator`. -/
theorem hasDerivWithinAt_ltvPropagator_right {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun σ ↦ ltvPropagator A T t σ) (-(ltvPropagator A T t s * A s))
      (Icc 0 T) s :=
  (hasDerivAt_ltvPropagator_right hT hA t hs).hasDerivWithinAt

private noncomputable def transposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap

private lemma continuous_matrix_transpose (n : ℕ) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ Mᵀ := by
  change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ transposeCLM n M
  exact (transposeCLM n).continuous

/-- Adjoint transpose identity `(Φ_A(t, s))ᵀ = Φ_{-Aᵀ}(s, t)` for the LTV state-transition
matrix. -/
theorem ltvPropagator_transpose {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (t s : ℝ) :
    (ltvPropagator A T t s)ᵀ = ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s t := by
  rw [ltvPropagator_of_nonneg A hT, ltvPropagator_of_nonneg _ hT]
  have hA_ext : Continuous (TauCeti.extendIcc 0 T hT A) :=
    TauCeti.continuous_extendIcc_of_continuousOn hT hA
  have hnegT_ext : Continuous (fun τ ↦ -(TauCeti.extendIcc 0 T hT A τ)ᵀ) :=
    ((continuous_matrix_transpose n).comp hA_ext).neg
  have hext_eq : TauCeti.extendIcc 0 T hT (fun τ ↦ -(A τ)ᵀ) =
      fun τ ↦ -(TauCeti.extendIcc 0 T hT A τ)ᵀ := by
    funext τ
    simp [TauCeti.extendIcc_apply]
  rw [hext_eq]
  have hY : ∀ σ : ℝ,
      HasDerivAt (fun r ↦ (TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT A) t r)ᵀ)
      ((-(TauCeti.extendIcc 0 T hT A σ)ᵀ) *
        (TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT A) t σ)ᵀ) σ := by
    intro σ
    have hd := (transposeCLM n).hasFDerivAt.comp_hasDerivAt σ
      (TauCeti.hasDerivAt_linearPropagator_right hA_ext t σ)
    refine (HasDerivAt.congr_of_eventuallyEq hd
      (Filter.Eventually.of_forall fun _ ↦ by simp [transposeCLM])).congr_deriv ?_
    simp [transposeCLM, Matrix.transpose_mul]
  have htrans := TauCeti.eq_linearPropagator_mul hnegT_ext hY s t
  rw [TauCeti.linearPropagator_self hA_ext t, Matrix.transpose_one, Matrix.mul_one] at htrans
  exact htrans

/-- Variation-of-constants formula on `[t, T]` for absolutely continuous LTV trajectories driven
by bounded measurable inputs `u`: if `ẋ(s) = A(s) x(s) + B(s) u(s)` a.e. on `[t, T]`, then
`x T = Φ_A(T, t) x(t) + ∫ s in t..T, (Φ_A(T, s) * B(s)) u(s)`. -/
theorem ltv_variation_of_constants {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc t T)))
    (hu_bdd : ∃ M, ∀ s ∈ Icc t T, ‖u s‖ ≤ M)
    (hx_ac : AbsolutelyContinuousOnInterval x t T)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt x (ltvField A B s (x s) (u s)) s) :
    x T = (ltvPropagator A T T t).toEuclideanLin (x t) +
      ∫ s in t..T, (ltvPropagator A T T s * B s).toEuclideanLin (u s) := by
  have hT : 0 ≤ T := ht0.trans htT
  have hsub_Icc : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht0
  have hA_ext : Continuous (TauCeti.extendIcc 0 T hT A) :=
    TauCeti.continuous_extendIcc_of_continuousOn hT hA
  let toCLM_nn : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toLinearMap :=
        { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M
          map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) M N
          map_smul' := fun c M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c M }
      cont := Matrix.continuous_toEuclideanCLM }
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ toCLM_nn (ltvPropagator A T T s)
  let Φ' : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ toCLM_nn (-(ltvPropagator A T T s * TauCeti.extendIcc 0 T hT A s))
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (Φ' s) s := by
    intro s
    have hd : HasDerivAt (fun σ ↦ ltvPropagator A T T σ)
        (-(ltvPropagator A T T s * TauCeti.extendIcc 0 T hT A s)) s := by
      simp only [ltvPropagator_of_nonneg A hT]
      exact TauCeti.hasDerivAt_linearPropagator_right hA_ext T s
    exact toCLM_nn.hasFDerivAt.comp_hasDerivAt s hd
  have hΦ'_cont : Continuous Φ' := by
    refine toCLM_nn.continuous.comp (Continuous.neg (Continuous.mul ?_ hA_ext))
    exact (continuous_ltvPropagator hT hA).comp (continuous_const.prodMk continuous_id)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t T := by
    refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      htT hΦ'_cont.continuousOn.integrableOn_Icc).mpr ?_).1
    intro r _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hΦ_deriv s) (hΦ'_cont.intervalIntegrable t r)
    rw [hftc, add_sub_cancel]
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Φ s (x s)
  have hz_ac : AbsolutelyContinuousOnInterval z t T :=
    (hΦ_ac.prodMk hx_ac).comp_of_contDiffAt
      (φ := fun q : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) ↦ q.1 q.2)
      fun _ _ ↦ isBoundedBilinearMap_apply.contDiff.contDiffAt
  let toCLM_nm : Matrix (Fin n) (Fin m) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ({ toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
       map_add' := fun M N ↦ by ext v; simp
       map_smul' := fun c M ↦ by ext v; simp } :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  let L : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun s ↦ (Φ s).comp (toCLM_nm (B s))
  have hL_cont : ContinuousOn L (Icc t T) := by
    have hΦ_cont : Continuous Φ := toCLM_nn.continuous.comp
      ((continuous_ltvPropagator hT hA).comp (continuous_const.prodMk continuous_id))
    exact hΦ_cont.continuousOn.clm_comp (toCLM_nm.continuous.comp_continuousOn (hB.mono hsub_Icc))
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (ltvPropagator A T T s * B s).toEuclideanLin (u s)
  have hg_eq : ∀ s, g s = L s (u s) := fun s ↦ by
    simp only [L, Φ, toCLM_nn, toCLM_nm, g, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.toEuclideanCLM_apply, LinearMap.coe_toContinuousLinearMap', toEuclideanLin_mul]
  have hg_int : IntegrableOn g (Icc t T) := by
    obtain ⟨C_L, hC_L⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont
    obtain ⟨M_u, hM_u⟩ := hu_bdd
    set K := max C_L 0 * max M_u 0
    have hL_meas : AEStronglyMeasurable L (volume.restrict (Icc t T)) :=
      hL_cont.aestronglyMeasurable measurableSet_Icc
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc t T)) :=
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hL_meas.prodMk hu_meas)).congr (Filter.Eventually.of_forall fun s ↦ (hg_eq s).symm)
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := K)).mono' hg_meas ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun s hs ↦ by
      rw [hg_eq s]
      calc ‖L s (u s)‖ ≤ ‖L s‖ * ‖u s‖ := ContinuousLinearMap.le_opNorm (L s) (u s)
        _ ≤ max C_L 0 * max M_u 0 :=
            mul_le_mul ((hC_L s hs).trans (le_max_left _ _))
              ((hM_u s hs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt z (g s) s := by
    rw [ae_restrict_iff' measurableSet_Icc] at hx_deriv ⊢
    filter_upwards [hx_deriv] with s hxs hs
    have hd := (hΦ_deriv s).clm_apply (hxs hs)
    refine hd.congr_deriv ?_
    have hA_mem : TauCeti.extendIcc 0 T hT A s = A s :=
      TauCeti.extendIcc_of_mem hT A (hsub_Icc hs)
    simp only [Φ, Φ', toCLM_nn, g, ltvField_apply, hA_mem, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.toEuclideanCLM_apply, map_neg,
      neg_apply, map_add, toEuclideanLin_mul]
    abel
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htT hg_int).mp ⟨hz_ac, hz_deriv⟩ T (right_mem_Icc.mpr htT)
  simpa only [z, Φ, toCLM_nn, g, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.toEuclideanCLM_apply, ltvPropagator_self hT hA T, toEuclideanLin_one,
    LinearMap.id_apply] using hftc

end LTVPropagator

end Papers.arxiv_2401_06352
