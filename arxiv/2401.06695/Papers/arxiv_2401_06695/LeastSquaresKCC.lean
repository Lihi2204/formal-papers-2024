module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mircea Neagu and Elena Ovsiyuk, "A note on the Jacobi stability of dynamical systems via
Lagrange geometry and KCC theory", arXiv:2401.06695v1,
https://arxiv.org/abs/2401.06695. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.Finsler.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Least Squares Lagrange Geometry and KCC Invariants for Dynamical Systems

Coordinate-chart formalization of Section 1 of Mircea Neagu and Elena Ovsiyuk,
*A note on the Jacobi stability of dynamical systems via Lagrange geometry and KCC theory*
(`arXiv:2401.06695v1`). Given a vector field
`X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` producing the first-order dynamical
system `dx^i / dt = X^i(x(t))`, this module develops:

- **Least squares Lagrangian**: `leastSquaresLagrangian`, its nonnegativity and global-minimum
  characterization of solutions `IsDynamicalSolution`, and its first and mixed coordinate partials;
- **Euler–Lagrange SODE and semispray**: `semispray`, equivalence of the Euler–Lagrange equations
  with `x'' + 2 G(x, x') = 0`, and the closed-form formula for `G` in terms of `X` and `J`;
- **Nonlinear connection, horizontal derivative, and $d$-torsions**: `nonlinearConnection`,
  `horizDeriv`, the canonical KCC torsion tensor `kccTorsion`, and the paper's partial-derivative
  formula `partialNonlinearConnection` (`\partial N / \partial x^k`);
- **First invariant and deviation curvature tensor**: `firstInvariant`, `firstInvariantMatrix`,
  `baseSymmetricPart`, the canonical KCC `deviationTensor`, and `paperDeviationTensor`, together
  with the exact identities showing `P = R_k y^k - \mathcal{E}` (rather than `+ \mathcal{E}`),
  universal symmetry `Pᵀ = P`, and the Rayleigh identity `yᵀ P y = -yᵀ \mathcal{E} y`.

## Main declarations

- `Papers.arxiv_2401_06695.IsDynamicalSolution`,
  `Papers.arxiv_2401_06695.leastSquaresLagrangian`,
  `Papers.arxiv_2401_06695.isMin_leastSquaresLagrangian_of_isDynamicalSolution`,
  `Papers.arxiv_2401_06695.isDynamicalSolution_of_leastSquaresLagrangian_eq_zero`.
- `Papers.arxiv_2401_06695.semispray`, `Papers.arxiv_2401_06695.semispray_apply_eq`,
  `Papers.arxiv_2401_06695.eulerLagrange_iff_sode`,
  `Papers.arxiv_2401_06695.sode_of_isDynamicalSolution`.
- `Papers.arxiv_2401_06695.nonlinearConnection`,
  `Papers.arxiv_2401_06695.nonlinearConnection_eq_neg_half_skew_jacobian`,
  `Papers.arxiv_2401_06695.nonlinearConnection_isSkew`, `Papers.arxiv_2401_06695.horizDeriv`.
- `Papers.arxiv_2401_06695.kccTorsion`, `Papers.arxiv_2401_06695.partialNonlinearConnection`,
  `Papers.arxiv_2401_06695.partialNonlinearConnection_apply_eq`,
  `Papers.arxiv_2401_06695.partialNonlinearConnection_isSkew`,
  `Papers.arxiv_2401_06695.partialNonlinearConnection_cyclic_sum`,
  `Papers.arxiv_2401_06695.kccTorsion_apply_eq_sub`,
  `Papers.arxiv_2401_06695.kccTorsion_apply_eq`, `Papers.arxiv_2401_06695.kccTorsion_skew_jk`.
- `Papers.arxiv_2401_06695.firstInvariant`, `Papers.arxiv_2401_06695.firstInvariant_apply_eq`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix_apply_eq`,
  `Papers.arxiv_2401_06695.baseSymmetricPart`, `Papers.arxiv_2401_06695.baseSymmetricPart_isSymm`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix_zero_vel`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix_eq_zero_of_forall_vel_skew`.
- `Papers.arxiv_2401_06695.deviationTensor`, `Papers.arxiv_2401_06695.paperDeviationTensor`,
  `Papers.arxiv_2401_06695.deviationTensor_eq_kccTorsion_sub_firstInvariantMatrix`,
  `Papers.arxiv_2401_06695.deviationTensor_eq_baseSymmetricPart_sub_sym`,
  `Papers.arxiv_2401_06695.deviationTensor_isSymm`,
  `Papers.arxiv_2401_06695.deviationTensor_eq_zero_of_forall_vel_skew`,
  `Papers.arxiv_2401_06695.dotProduct_mulVec_deviationTensor_self`.

## Source correspondence

From `main.tex` (`arXiv:2401.06695v1`):
- Equation (1) (`main.tex:69-72`): `Papers.arxiv_2401_06695.IsDynamicalSolution`.
- Equation (2) (`main.tex:74-81`): `Papers.arxiv_2401_06695.leastSquaresLagrangian`,
  `Papers.arxiv_2401_06695.isMin_leastSquaresLagrangian_of_isDynamicalSolution`,
  `Papers.arxiv_2401_06695.isDynamicalSolution_of_leastSquaresLagrangian_eq_zero`.
- Equation (3) and semispray `G` (`main.tex:82-96`): `Papers.arxiv_2401_06695.semispray`,
  `Papers.arxiv_2401_06695.semispray_apply_eq`, `Papers.arxiv_2401_06695.eulerLagrange_iff_sode`,
  `Papers.arxiv_2401_06695.sode_of_isDynamicalSolution`.
- Nonlinear connection `N` (`main.tex:112-118`): `Papers.arxiv_2401_06695.nonlinearConnection`,
  `Papers.arxiv_2401_06695.nonlinearConnection_eq_neg_half_skew_jacobian`,
  `Papers.arxiv_2401_06695.nonlinearConnection_isSkew`.
- $d$-torsions `R_k` (`main.tex:120-127`): `Papers.arxiv_2401_06695.kccTorsion`,
  `Papers.arxiv_2401_06695.partialNonlinearConnection`,
  `Papers.arxiv_2401_06695.kccTorsion_apply_eq`, `Papers.arxiv_2401_06695.kccTorsion_skew_jk`.
- Deviation tensor `P` and first invariant `\mathcal{E}` (`main.tex:129-161`):
  `Papers.arxiv_2401_06695.firstInvariant`, `Papers.arxiv_2401_06695.firstInvariantMatrix`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix_apply_eq`,
  `Papers.arxiv_2401_06695.deviationTensor`, `Papers.arxiv_2401_06695.paperDeviationTensor`,
  `Papers.arxiv_2401_06695.deviationTensor_eq_kccTorsion_sub_firstInvariantMatrix`,
  `Papers.arxiv_2401_06695.deviationTensor_isSymm`,
  `Papers.arxiv_2401_06695.dotProduct_mulVec_deviationTensor_self`.
  See `README.md#formalization-notes` and `Papers/arxiv_2401_06695/Counterexamples.lean` for
  formalization notes on Section 1 formulas.
-/

@[expose] public section

open Filter Matrix Set
open scoped ContDiff Topology

namespace Papers.arxiv_2401_06695

section Helpers

variable {n : ℕ}

private noncomputable def coordProj (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private lemma coordProj_apply (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordProj j x = x j := rfl

private lemma hasFDerivAt_coord_apply {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x) (i : Fin n) :
    HasFDerivAt (fun z ↦ X z i) ((coordProj i).comp (fderiv ℝ X x)) x :=
  (coordProj i).hasFDerivAt.comp x hX.hasFDerivAt

private lemma hasFDerivAt_eval_coord (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (coordProj j) y :=
  (coordProj j).hasFDerivAt

private lemma fderiv_coord_single (j k : Fin n) :
    coordProj j (EuclideanSpace.single k (1 : ℝ)) = if j = k then (1 : ℝ) else 0 := by
  change (EuclideanSpace.single k (1 : ℝ)) j = if j = k then 1 else 0
  simp [PiLp.single_apply]

private lemma partialDeriv_linear_coord_add_const (c : Fin n → ℝ) (d : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    FinslerGeometry.partialDeriv (fun v ↦ (∑ j : Fin n, c j * v j) + d) y k = c k := by
  have hf : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (∑ j : Fin n, c j * v j) + d)
      (∑ j : Fin n, c j • coordProj j) y := by
    have hsum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, c j * v j)
        (∑ j : Fin n, c j • coordProj j) y := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      exact ((hasFDerivAt_eval_coord j y).const_mul (c j)).congr_fderiv (by
        ext u; simp [smul_eq_mul])
    exact (hsum.add (hasFDerivAt_const d y)).congr_fderiv (by
      ext u; simp [sum_apply])
  rw [FinslerGeometry.partialDeriv_apply, hf.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, fderiv_coord_single, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma partialDeriv_jacobianMatrix {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) (a b k : Fin n) :
    FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.jacobianMatrix X z a b) x k =
      FinslerGeometry.partialDeriv2 X x a b k := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
  have hev : (fun z ↦ FinslerGeometry.jacobianMatrix X z a b) =ᶠ[𝓝 x]
      fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w a) z b := by
    filter_upwards [(hU_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_mem]
      with z hz
    exact FinslerGeometry.jacobianMatrix_eq_partialDeriv hz a b
  rw [FinslerGeometry.partialDeriv_apply, hev.fderiv_eq, ← FinslerGeometry.partialDeriv_apply]
  exact FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX a b k

private lemma differentiableAt_jacobian_entry
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (a b : Fin n) :
    DifferentiableAt ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z a b) x := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
  have hev : (fun z ↦ FinslerGeometry.jacobianMatrix X z a b) =ᶠ[𝓝 x]
      fun z ↦ FinslerGeometry.partialDeriv (fun w ↦ X w a) z b := by
    filter_upwards [(hU_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_mem]
      with z hz
    exact FinslerGeometry.jacobianMatrix_eq_partialDeriv hz a b
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hcoord : ContDiffAt ℝ 2 (fun w ↦ X w a) x :=
    (coordProj a).contDiff.contDiffAt.comp x hX
  have hdf : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ X w a)) x :=
    (hcoord.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).hasFDerivAt.comp x
    hdf.hasFDerivAt).differentiableAt

end Helpers

/-! ### 1. Dynamical System and Least Squares Lagrangian -/

section LeastSquares

variable {n : ℕ}

/-- A differentiable curve `γ : ℝ → EuclideanSpace ℝ (Fin n)` is a solution of the first-order
dynamical system `dx^i / dt = X^i(x(t))` when `HasDerivAt γ (X (γ t)) t` for every `t : ℝ`. -/
def IsDynamicalSolution (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (X (γ t)) t

/-- Definitional formula for `Papers.arxiv_2401_06695.IsDynamicalSolution`. -/
theorem isDynamicalSolution_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDynamicalSolution X γ = (∀ t : ℝ, HasDerivAt γ (X (γ t)) t) := rfl

/-- Characterization of `Papers.arxiv_2401_06695.IsDynamicalSolution`. -/
@[simp, grind =]
theorem isDynamicalSolution_iff (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDynamicalSolution X γ ↔ ∀ t : ℝ, HasDerivAt γ (X (γ t)) t := Iff.rfl

/-- Coordinatewise characterization of `Papers.arxiv_2401_06695.IsDynamicalSolution`: `γ` solves
the dynamical system if and only if each coordinate satisfies
`HasDerivAt (fun s ↦ γ s i) (X (γ t) i) t`. -/
theorem isDynamicalSolution_iff_coord (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDynamicalSolution X γ ↔
      ∀ t : ℝ, ∀ i : Fin n, HasDerivAt (fun s ↦ γ s i) (X (γ t) i) t := by
  constructor
  · intro h t i
    exact (coordProj i).hasFDerivAt.comp_hasDerivAt t (h t)
  · intro h t
    let L : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
    have h_fderiv : HasFDerivAt (fun s i ↦ γ s i)
        (ContinuousLinearMap.pi fun i ↦
          (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t) i)) t :=
      hasFDerivAt_pi.mpr fun i ↦ (h t i).hasFDerivAt
    refine (L.hasFDerivAt.comp t h_fderiv).hasDerivAt.congr_deriv ?_
    ext i
    simp [L]

/-- The **least squares Lagrangian** `L(x, y) = ∑ i, (y^i - X^i(x))^2` associated to a vector
field `X` in local Euclidean coordinates. -/
noncomputable def leastSquaresLagrangian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (y i - X x i) ^ 2

/-- Definitional formula for `Papers.arxiv_2401_06695.leastSquaresLagrangian`. -/
theorem leastSquaresLagrangian_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    leastSquaresLagrangian X x y = ∑ i : Fin n, (y i - X x i) ^ 2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2401_06695.leastSquaresLagrangian`. -/
@[simp, grind =]
theorem leastSquaresLagrangian_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    leastSquaresLagrangian X x y = ∑ i : Fin n, (y i - X x i) ^ 2 := rfl

/-- The least squares Lagrangian is everywhere nonnegative. -/
theorem leastSquaresLagrangian_nonneg (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : 0 ≤ leastSquaresLagrangian X x y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The least squares Lagrangian equals `‖y - X x‖^2`. -/
theorem leastSquaresLagrangian_eq_norm_sq (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    leastSquaresLagrangian X x y = ‖y - X x‖ ^ 2 := by
  rw [leastSquaresLagrangian_apply, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The least squares Lagrangian vanishes at `(x, y)` if and only if `y = X x`. -/
theorem leastSquaresLagrangian_eq_zero_iff
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : leastSquaresLagrangian X x y = 0 ↔ y = X x := by
  rw [leastSquaresLagrangian_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- **Variational minimization property.** Every solution `γ` of `dx/dt = X(x)` attains the global
minimum `0` of `leastSquaresLagrangian X (γ t) (deriv γ t)` at every `t : ℝ`. -/
theorem isMin_leastSquaresLagrangian_of_isDynamicalSolution
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsDynamicalSolution X γ) (t : ℝ) :
    leastSquaresLagrangian X (γ t) (deriv γ t) = 0 ∧
      ∀ x y, leastSquaresLagrangian X (γ t) (deriv γ t) ≤ leastSquaresLagrangian X x y := by
  have h0 : leastSquaresLagrangian X (γ t) (deriv γ t) = 0 := by
    rw [leastSquaresLagrangian_eq_zero_iff, (hγ t).deriv]
  exact ⟨h0, fun x y ↦ h0.symm ▸ leastSquaresLagrangian_nonneg X x y⟩

/-- Conversely, any differentiable curve along which the least squares Lagrangian vanishes solves
the dynamical system `dx/dt = X(x)`. -/
theorem isDynamicalSolution_of_leastSquaresLagrangian_eq_zero
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hd : ∀ t, DifferentiableAt ℝ γ t)
    (hL : ∀ t, leastSquaresLagrangian X (γ t) (deriv γ t) = 0) :
    IsDynamicalSolution X γ := by
  intro t
  have heq : deriv γ t = X (γ t) :=
    (leastSquaresLagrangian_eq_zero_iff X (γ t) (deriv γ t)).mp (hL t)
  exact heq ▸ (hd t).hasDerivAt

end LeastSquares

/-! ### 2. Partial Derivatives of the Least Squares Lagrangian and Semispray -/

section Semispray

variable {n : ℕ}

/-- Coordinate position partial derivative `\partial L / \partial x^i` of the least squares
Lagrangian `L(x, y)`. -/
theorem partialDeriv_pos_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    FinslerGeometry.partialDeriv (fun z ↦ leastSquaresLagrangian X z y) x i =
      -2 * ∑ j : Fin n, (y j - X x j) * FinslerGeometry.jacobianMatrix X x j i := by
  have hderiv (j : Fin n) : HasFDerivAt (fun z ↦ (y j - X z j) ^ 2)
      ((-2 * (y j - X x j)) • ((coordProj j).comp (fderiv ℝ X x))) x := by
    have hsub : HasFDerivAt (fun z ↦ y j - X z j)
        (-((coordProj j).comp (fderiv ℝ X x))) x :=
      ((hasFDerivAt_const (y j) x).sub (hasFDerivAt_coord_apply hX j)).congr_fderiv (by
        ext u; simp)
    refine (hsub.pow 2).congr_fderiv ?_
    ext u
    simp only [smul_apply, neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun z ↦ leastSquaresLagrangian X z y)
      (∑ j : Fin n, (-2 * (y j - X x j)) • ((coordProj j).comp (fderiv ℝ X x))) x := by
    simpa [leastSquaresLagrangian_def] using HasFDerivAt.fun_sum fun j _ ↦ hderiv j
  rw [FinslerGeometry.partialDeriv_apply, hsum.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    coordProj_apply, smul_eq_mul, FinslerGeometry.jacobianMatrix_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Coordinate velocity partial derivative `\partial L / \partial y^i` of the least squares
Lagrangian `L(x, y)`. -/
theorem partialDeriv_vel_leastSquaresLagrangian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    FinslerGeometry.partialDeriv (fun v ↦ leastSquaresLagrangian X x v) y i =
      2 * (y i - X x i) := by
  have hderiv (j : Fin n) : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (v j - X x j) ^ 2)
      ((2 * (y j - X x j)) • coordProj j) y := by
    have hsub : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ v j - X x j) (coordProj j) y :=
      ((hasFDerivAt_eval_coord j y).sub (hasFDerivAt_const (X x j) y)).congr_fderiv (by
        ext u; simp)
    refine (hsub.pow 2).congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun v ↦ leastSquaresLagrangian X x v)
      (∑ j : Fin n, (2 * (y j - X x j)) • coordProj j) y := by
    simpa [leastSquaresLagrangian_def] using HasFDerivAt.fun_sum fun j _ ↦ hderiv j
  rw [FinslerGeometry.partialDeriv_apply, hsum.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, fderiv_coord_single, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Mixed coordinate partial derivative `\partial^2 L / (\partial x^j \partial y^i)` of the
least squares Lagrangian. -/
theorem partialDeriv_pos_vel_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    FinslerGeometry.partialDeriv
        (fun z ↦ FinslerGeometry.partialDeriv (fun v ↦ leastSquaresLagrangian X z v) y i) x j =
      -2 * FinslerGeometry.jacobianMatrix X x i j := by
  have heq : (fun z ↦ FinslerGeometry.partialDeriv
        (fun v ↦ leastSquaresLagrangian X z v) y i) =
      fun z ↦ 2 * (y i - X z i) := funext fun z ↦ partialDeriv_vel_leastSquaresLagrangian X z y i
  have hf : HasFDerivAt (fun z ↦ 2 * (y i - X z i))
      ((-2 : ℝ) • ((coordProj i).comp (fderiv ℝ X x))) x := by
    have hsub : HasFDerivAt (fun z ↦ y i - X z i)
        (-((coordProj i).comp (fderiv ℝ X x))) x :=
      ((hasFDerivAt_const (y i) x).sub (hasFDerivAt_coord_apply hX i)).congr_fderiv (by
        ext u; simp)
    refine (hsub.const_mul (2 : ℝ)).congr_fderiv ?_
    ext u
    simp only [smul_apply, neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul]
    ring
  rw [FinslerGeometry.partialDeriv_apply, heq, hf.fderiv]
  simp [smul_eq_mul, FinslerGeometry.jacobianMatrix_apply, coordProj_apply]

/-- The **semispray** `G = (G^i)_{i}` of the least squares Lagrangian `L`, defined by
`G^i(x, y) = \frac{1}{4} (\sum_j \partial^2 L / (\partial x^j \partial y^i) y^j -`
`\partial L / \partial x^i)`. -/
noncomputable def semispray (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (1 / 4 : ℝ) *
    ((∑ j : Fin n, FinslerGeometry.partialDeriv
        (fun z ↦ FinslerGeometry.partialDeriv (fun v ↦ leastSquaresLagrangian X z v) y i) x j *
        y j) -
      FinslerGeometry.partialDeriv (fun z ↦ leastSquaresLagrangian X z y) x i)

/-- Definitional formula for `Papers.arxiv_2401_06695.semispray`. -/
theorem semispray_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    semispray X x y = WithLp.toLp 2 fun i ↦ (1 / 4 : ℝ) *
      ((∑ j : Fin n, FinslerGeometry.partialDeriv
          (fun z ↦ FinslerGeometry.partialDeriv (fun v ↦ leastSquaresLagrangian X z v) y i) x j *
          y j) -
        FinslerGeometry.partialDeriv (fun z ↦ leastSquaresLagrangian X z y) x i) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2401_06695.semispray`. -/
@[simp, grind =]
theorem semispray_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    semispray X x y i = (1 / 4 : ℝ) *
      ((∑ j : Fin n, FinslerGeometry.partialDeriv
          (fun z ↦ FinslerGeometry.partialDeriv (fun v ↦ leastSquaresLagrangian X z v) y i) x j *
          y j) -
        FinslerGeometry.partialDeriv (fun z ↦ leastSquaresLagrangian X z y) x i) := rfl

/-- Closed-form expression for the least squares semispray `G^i(x, y)` in terms of `X` and its
Jacobian matrix `J = (\partial X^i / \partial x^j)`. -/
theorem semispray_apply_eq {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    semispray X x y i = -(1 / 2 : ℝ) *
      ((∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X x i j - FinslerGeometry.jacobianMatrix X x j i) * y j) +
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j i * X x j) := by
  rw [semispray_apply, partialDeriv_pos_leastSquaresLagrangian hX]
  have hmix : ∑ j : Fin n, FinslerGeometry.partialDeriv
        (fun z ↦ FinslerGeometry.partialDeriv (fun v ↦ leastSquaresLagrangian X z v) y i) x j *
        y j =
      -2 * ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x i j * y j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_pos_vel_leastSquaresLagrangian hX y i j]
    ring
  rw [hmix]
  have hdiff : ∑ j : Fin n,
        (FinslerGeometry.jacobianMatrix X x i j - FinslerGeometry.jacobianMatrix X x j i) * y j =
      (∑ j : Fin n, FinslerGeometry.jacobianMatrix X x i j * y j) -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j i * y j := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hsplit : ∑ j : Fin n, (y j - X x j) * FinslerGeometry.jacobianMatrix X x j i =
      (∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j i * y j) -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j i * X x j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff, hsplit]
  ring

/-- **Euler–Lagrange SODE equivalence.** Along a curve `γ` with velocity `y = γ'` and acceleration
`a = y'` at `t`, the Euler–Lagrange equation
`\partial L/\partial x^i - d/dt (\partial L/\partial y^i) = 0` holds at `t` if and only if
`a^i + 2 G^i(\gamma(t), y(t)) = 0`. -/
theorem eulerLagrange_iff_sode {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ y : ℝ → EuclideanSpace ℝ (Fin n)} {a : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : DifferentiableAt ℝ X (γ t)) (hγ : HasDerivAt γ (y t) t) (hy : HasDerivAt y a t)
    (i : Fin n) :
    HasDerivAt
        (fun s ↦ FinslerGeometry.partialDeriv (fun v ↦ leastSquaresLagrangian X (γ s) v) (y s) i)
        (FinslerGeometry.partialDeriv (fun z ↦ leastSquaresLagrangian X z (y t)) (γ t) i) t ↔
      a i + 2 * semispray X (γ t) (y t) i = 0 := by
  have hfun : (fun s ↦ FinslerGeometry.partialDeriv
        (fun v ↦ leastSquaresLagrangian X (γ s) v) (y s) i) =
      fun s ↦ 2 * (y s i - X (γ s) i) := funext fun s ↦
    partialDeriv_vel_leastSquaresLagrangian X (γ s) (y s) i
  have hyi : HasDerivAt (fun s ↦ y s i) (a i) t :=
    (coordProj i).hasFDerivAt.comp_hasDerivAt t hy
  have hXi : HasDerivAt (fun s ↦ X (γ s) i) (((coordProj i).comp (fderiv ℝ X (γ t))) (y t)) t :=
    (hasFDerivAt_coord_apply hX i).comp_hasDerivAt t hγ
  have hjac : ((coordProj i).comp (fderiv ℝ X (γ t))) (y t) =
      ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) i j * y t j := by
    change fderiv ℝ X (γ t) (y t) i = _
    rw [← FinslerGeometry.mulVec_jacobianMatrix_eq_fderiv X (γ t) (y t) i]
    rfl
  have hder : HasDerivAt (fun s ↦ 2 * (y s i - X (γ s) i))
      (2 * (a i - ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) i j * y t j)) t := by
    have h1 := (hyi.sub hXi).const_mul (2 : ℝ)
    rwa [hjac] at h1
  rw [hfun]
  have hiff : HasDerivAt (fun s ↦ 2 * (y s i - X (γ s) i))
        (FinslerGeometry.partialDeriv (fun z ↦ leastSquaresLagrangian X z (y t)) (γ t) i) t ↔
      2 * (a i - ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) i j * y t j) =
        FinslerGeometry.partialDeriv (fun z ↦ leastSquaresLagrangian X z (y t)) (γ t) i :=
    ⟨fun h ↦ hder.unique h, fun h ↦ h ▸ hder⟩
  rw [hiff, partialDeriv_pos_leastSquaresLagrangian hX, semispray_apply_eq hX]
  have hdiff : ∑ j : Fin n, (FinslerGeometry.jacobianMatrix X (γ t) i j -
        FinslerGeometry.jacobianMatrix X (γ t) j i) * y t j =
      (∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) i j * y t j) -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) j i * y t j := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hsplit : ∑ j : Fin n, (y t j - X (γ t) j) *
        FinslerGeometry.jacobianMatrix X (γ t) j i =
      (∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) j i * y t j) -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) j i * X (γ t) j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff, hsplit]
  constructor <;> intro h <;> linarith

/-- Every solution `γ` of the dynamical system `dx/dt = X(x)` for a differentiable vector field `X`
automatically solves the Euler–Lagrange SODE `γ''(t) + 2 G(γ(t), X(γ(t))) = 0`. -/
theorem sode_of_isDynamicalSolution {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hX : Differentiable ℝ X)
    (hγ : IsDynamicalSolution X γ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ deriv γ s i) (-2 * semispray X (γ t) (X (γ t)) i) t := by
  have hcomp : (fun s ↦ deriv γ s i) = fun s ↦ X (γ s) i := funext fun s ↦ by
    rw [(hγ s).deriv]
  rw [hcomp]
  have hXi : HasDerivAt (fun s ↦ X (γ s) i)
      (((coordProj i).comp (fderiv ℝ X (γ t))) (X (γ t))) t :=
    (hasFDerivAt_coord_apply (hX (γ t)) i).comp_hasDerivAt t (hγ t)
  have hjac : ((coordProj i).comp (fderiv ℝ X (γ t))) (X (γ t)) =
      ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) i j * X (γ t) j := by
    change fderiv ℝ X (γ t) (X (γ t)) i = _
    rw [← FinslerGeometry.mulVec_jacobianMatrix_eq_fderiv X (γ t) (X (γ t)) i]
    rfl
  rw [hjac] at hXi
  have heq : ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) i j * X (γ t) j =
      -2 * semispray X (γ t) (X (γ t)) i := by
    rw [semispray_apply_eq (hX (γ t))]
    have hdiff : ∑ j : Fin n, (FinslerGeometry.jacobianMatrix X (γ t) i j -
          FinslerGeometry.jacobianMatrix X (γ t) j i) * X (γ t) j =
        (∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) i j * X (γ t) j) -
          ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (γ t) j i * X (γ t) j := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hdiff]
    ring
  rwa [heq] at hXi

end Semispray

/-! ### 3. Nonlinear Connection, Horizontal Derivative, and $d$-Torsions -/

section ConnectionAndTorsion

variable {n : ℕ}

/-- The **Lagrangian nonlinear connection** `N = (N^i_j)`, defined by
`N^i_j(x, y) = \partial G^i / \partial y^j`. -/
noncomputable def nonlinearConnection (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ FinslerGeometry.partialDeriv (fun v ↦ semispray X x v i) y j

/-- Definitional formula for `Papers.arxiv_2401_06695.nonlinearConnection`. -/
theorem nonlinearConnection_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    nonlinearConnection X x y =
      Matrix.of fun i j ↦ FinslerGeometry.partialDeriv (fun v ↦ semispray X x v i) y j := rfl

/-- Entrywise evaluation of `Papers.arxiv_2401_06695.nonlinearConnection`. -/
@[simp, grind =]
theorem nonlinearConnection_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    nonlinearConnection X x y i j =
      FinslerGeometry.partialDeriv (fun v ↦ semispray X x v i) y j := rfl

/-- Exact matrix identity `N(x, y) = -\frac{1}{2} (J(x) - J(x)ᵀ)`. -/
theorem nonlinearConnection_eq_neg_half_skew_jacobian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ X x) (y : EuclideanSpace ℝ (Fin n)) :
    nonlinearConnection X x y =
      -(1 / 2 : ℝ) •
        (FinslerGeometry.jacobianMatrix X x - (FinslerGeometry.jacobianMatrix X x)ᵀ) := by
  ext i j
  rw [nonlinearConnection_apply]
  have heq : (fun v ↦ semispray X x v i) = fun v ↦
      (∑ k : Fin n, (-(1 / 2 : ℝ) *
          (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i)) *
          v k) +
        (-(1 / 2 : ℝ) * ∑ k : Fin n, FinslerGeometry.jacobianMatrix X x k i * X x k) := by
    ext v
    rw [semispray_apply_eq hX v i, mul_add]
    have hmul : -(1 / 2 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i) *
          v k =
        ∑ k : Fin n, (-(1 / 2 : ℝ) *
            (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i)) *
            v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul]
  rw [heq, partialDeriv_linear_coord_add_const]
  simp [smul_eq_mul]

/-- Entrywise formula `N^i_j(x, y) = -\frac{1}{2} (\partial_j X^i - \partial_i X^j)`. -/
theorem nonlinearConnection_apply_eq {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    nonlinearConnection X x y i j =
      -(1 / 2 : ℝ) *
        (FinslerGeometry.jacobianMatrix X x i j - FinslerGeometry.jacobianMatrix X x j i) := by
  rw [nonlinearConnection_eq_neg_half_skew_jacobian hX y]
  simp [smul_eq_mul]

/-- The nonlinear connection matrix `N(x, y)` is skew-symmetric: `N(x, y)ᵀ = -N(x, y)`. -/
theorem nonlinearConnection_isSkew {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) :
    (nonlinearConnection X x y)ᵀ = -nonlinearConnection X x y := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, nonlinearConnection_apply_eq hX y j i,
    nonlinearConnection_apply_eq hX y i j]
  ring

/-- The nonlinear connection `N(x, y)` is independent of the fiber velocity `y`. -/
theorem nonlinearConnection_indep_vel {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y y' : EuclideanSpace ℝ (Fin n)) :
    nonlinearConnection X x y = nonlinearConnection X x y' := by
  rw [nonlinearConnection_eq_neg_half_skew_jacobian hX y,
    nonlinearConnection_eq_neg_half_skew_jacobian hX y']

/-- The Berwald/Cartan **horizontal derivative** operator `\delta / \delta x^k` on scalar fields
`f(x, y)`, defined by `\partial_k f - N^r_k \partial_{y^r} f`. -/
noncomputable def horizDeriv (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ℝ :=
  FinslerGeometry.partialDeriv (fun z ↦ f z y) x k -
    ∑ r : Fin n, nonlinearConnection X x y r k * FinslerGeometry.partialDeriv (fun v ↦ f x v) y r

/-- Definitional formula for `Papers.arxiv_2401_06695.horizDeriv`. -/
theorem horizDeriv_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    horizDeriv X f x y k =
      FinslerGeometry.partialDeriv (fun z ↦ f z y) x k -
        ∑ r : Fin n,
          nonlinearConnection X x y r k * FinslerGeometry.partialDeriv (fun v ↦ f x v) y r := rfl

/-- Evaluation of `Papers.arxiv_2401_06695.horizDeriv`. -/
@[simp, grind =]
theorem horizDeriv_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    horizDeriv X f x y k =
      FinslerGeometry.partialDeriv (fun z ↦ f z y) x k -
        ∑ r : Fin n,
          nonlinearConnection X x y r k * FinslerGeometry.partialDeriv (fun v ↦ f x v) y r := rfl

/-- When `f(x, y)` is constant in `y`, its horizontal derivative reduces to
`\partial f / \partial x^k`. -/
theorem horizDeriv_eq_partialDeriv_of_indep_vel
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hind : ∀ v, f x v = f x y) (k : Fin n) :
    horizDeriv X f x y k = FinslerGeometry.partialDeriv (fun z ↦ f z y) x k := by
  have heq : (fun v ↦ f x v) = fun _ ↦ f x y := funext hind
  rw [horizDeriv_apply, heq]
  simp [FinslerGeometry.partialDeriv_apply]

/-- The canonical **KCC torsion tensor** (`d`-torsion) `R_k = (R^i_{jk})`, defined by
`R^i_{jk} = \frac{\delta N^i_j}{\delta x^k} - \frac{\delta N^i_k}{\delta x^j}`. -/
noncomputable def kccTorsion (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    horizDeriv X (fun z v ↦ nonlinearConnection X z v i j) x y k -
      horizDeriv X (fun z v ↦ nonlinearConnection X z v i k) x y j

/-- Definitional formula for `Papers.arxiv_2401_06695.kccTorsion`. -/
theorem kccTorsion_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    kccTorsion X x y k = Matrix.of fun i j ↦
      horizDeriv X (fun z v ↦ nonlinearConnection X z v i j) x y k -
        horizDeriv X (fun z v ↦ nonlinearConnection X z v i k) x y j := rfl

/-- Entrywise evaluation of `Papers.arxiv_2401_06695.kccTorsion`. -/
@[simp, grind =]
theorem kccTorsion_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    kccTorsion X x y k i j =
      horizDeriv X (fun z v ↦ nonlinearConnection X z v i j) x y k -
        horizDeriv X (fun z v ↦ nonlinearConnection X z v i k) x y j := rfl

/-- The coordinate partial derivative `\partial N / \partial x^k` of the nonlinear connection. -/
noncomputable def partialNonlinearConnection
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    FinslerGeometry.partialDeriv (fun z ↦ nonlinearConnection X z 0 i j) x k

/-- Definitional formula for `Papers.arxiv_2401_06695.partialNonlinearConnection`. -/
theorem partialNonlinearConnection_def
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    partialNonlinearConnection X x k = Matrix.of fun i j ↦
      FinslerGeometry.partialDeriv (fun z ↦ nonlinearConnection X z 0 i j) x k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2401_06695.partialNonlinearConnection`. -/
@[simp, grind =]
theorem partialNonlinearConnection_apply
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    partialNonlinearConnection X x k i j =
      FinslerGeometry.partialDeriv (fun z ↦ nonlinearConnection X z 0 i j) x k := rfl

/-- Explicit second-partial formula for `\partial N^i_j / \partial x^k`. -/
theorem partialNonlinearConnection_apply_eq
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (k i j : Fin n) :
    partialNonlinearConnection X x k i j =
      -(1 / 2 : ℝ) *
        (FinslerGeometry.partialDeriv2 X x i j k - FinslerGeometry.partialDeriv2 X x j i k) := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
  have hev : (fun z ↦ nonlinearConnection X z 0 i j) =ᶠ[𝓝 x] fun z ↦
      -(1 / 2 : ℝ) * (FinslerGeometry.jacobianMatrix X z i j -
        FinslerGeometry.jacobianMatrix X z j i) := by
    filter_upwards [(hU_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_mem]
      with z hz
    exact nonlinearConnection_apply_eq hz 0 i j
  have h1 := differentiableAt_jacobian_entry hX i j
  have h2 := differentiableAt_jacobian_entry hX j i
  have hmul : HasFDerivAt
      (fun z ↦ -(1 / 2 : ℝ) * (FinslerGeometry.jacobianMatrix X z i j -
        FinslerGeometry.jacobianMatrix X z j i))
      (-(1 / 2 : ℝ) • (fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z i j) x -
        fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z j i) x)) x :=
    ((h1.hasFDerivAt.sub h2.hasFDerivAt).const_mul (-(1 / 2 : ℝ))).congr_fderiv (by
      ext u; simp)
  rw [partialNonlinearConnection_apply, FinslerGeometry.partialDeriv_apply, hev.fderiv_eq,
    hmul.fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul]
  rw [← FinslerGeometry.partialDeriv_apply, ← FinslerGeometry.partialDeriv_apply,
    partialDeriv_jacobianMatrix hX i j k, partialDeriv_jacobianMatrix hX j i k]

/-- Each partial derivative matrix `\partial N / \partial x^k` is skew-symmetric. -/
theorem partialNonlinearConnection_isSkew
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (k : Fin n) :
    (partialNonlinearConnection X x k)ᵀ = -partialNonlinearConnection X x k := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, partialNonlinearConnection_apply_eq hX k j i,
    partialNonlinearConnection_apply_eq hX k i j]
  ring

/-- Closedness (Bianchi) identity for the skew-symmetric connection 2-form `N`:
`\partial_j N^i_k + \partial_k N^j_i + \partial_i N^k_j = 0`. -/
theorem partialNonlinearConnection_cyclic_sum
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (i j k : Fin n) :
    partialNonlinearConnection X x j i k + partialNonlinearConnection X x k j i +
      partialNonlinearConnection X x i k j = 0 := by
  rw [partialNonlinearConnection_apply_eq hX j i k,
    partialNonlinearConnection_apply_eq hX k j i,
    partialNonlinearConnection_apply_eq hX i k j,
    FinslerGeometry.partialDeriv2_comm hX i k j,
    FinslerGeometry.partialDeriv2_comm hX j i k,
    FinslerGeometry.partialDeriv2_comm hX k j i]
  ring

/-- Expression of the canonical KCC torsion tensor `R^i_{jk}` as a difference of partial
derivatives of `N`: `R^i_{jk} = \partial N^i_j / \partial x^k - \partial N^i_k / \partial x^j`. -/
theorem kccTorsion_apply_eq_sub {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    kccTorsion X x y k i j =
      partialNonlinearConnection X x k i j - partialNonlinearConnection X x j i k := by
  have hx : DifferentiableAt ℝ X x := hX.differentiableAt (by simp)
  have hind₁ : ∀ v, nonlinearConnection X x v i j = nonlinearConnection X x y i j := fun v ↦ by
    rw [nonlinearConnection_indep_vel hx v y]
  have hind₂ : ∀ v, nonlinearConnection X x v i k = nonlinearConnection X x y i k := fun v ↦ by
    rw [nonlinearConnection_indep_vel hx v y]
  rw [kccTorsion_apply, horizDeriv_eq_partialDeriv_of_indep_vel X hind₁ k,
    horizDeriv_eq_partialDeriv_of_indep_vel X hind₂ j]
  have heq₁ : (fun z ↦ nonlinearConnection X z y i j) =ᶠ[𝓝 x]
      fun z ↦ nonlinearConnection X z 0 i j := by
    obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
    filter_upwards [(hU_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_mem]
      with z hz
    rw [nonlinearConnection_indep_vel hz y 0]
  have heq₂ : (fun z ↦ nonlinearConnection X z y i k) =ᶠ[𝓝 x]
      fun z ↦ nonlinearConnection X z 0 i k := by
    obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
    filter_upwards [(hU_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_mem]
      with z hz
    rw [nonlinearConnection_indep_vel hz y 0]
  rw [partialNonlinearConnection_apply, partialNonlinearConnection_apply,
    FinslerGeometry.partialDeriv_apply, FinslerGeometry.partialDeriv_apply,
    heq₁.fderiv_eq, heq₂.fderiv_eq]
  rfl

/-- Explicit second-partial formula for the KCC torsion tensor `R^i_{jk}`:
`R^i_{jk} = \frac{1}{2} (\partial_i \partial_k X^j - \partial_i \partial_j X^k)`. -/
theorem kccTorsion_apply_eq {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    kccTorsion X x y k i j =
      (1 / 2 : ℝ) *
        (FinslerGeometry.partialDeriv2 X x j i k - FinslerGeometry.partialDeriv2 X x k i j) := by
  rw [kccTorsion_apply_eq_sub hX y k i j,
    partialNonlinearConnection_apply_eq hX k i j,
    partialNonlinearConnection_apply_eq hX j i k,
    FinslerGeometry.partialDeriv2_comm hX i j k,
    FinslerGeometry.partialDeriv2_comm hX i k j]
  ring

/-- The KCC torsion tensor `R^i_{jk}` is skew-symmetric in its lower indices `(j, k)`. -/
theorem kccTorsion_skew_jk {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    kccTorsion X x y k i j = -kccTorsion X x y j i k := by
  rw [kccTorsion_apply_eq hX y k i j, kccTorsion_apply_eq hX y j i k]
  ring

end ConnectionAndTorsion

/-! ### 4. First Invariant, Base Symmetric Part, and Deviation Curvature Tensor -/

section DeviationTensor

variable {n : ℕ}

/-- The **first invariant** `\mathcal{E}^i = 2 G^i - N^i_j y^j` of the semispray `G`. -/
noncomputable def firstInvariant (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • semispray X x y - WithLp.toLp 2 (nonlinearConnection X x y *ᵥ y.ofLp)

/-- Definitional formula for `Papers.arxiv_2401_06695.firstInvariant`. -/
theorem firstInvariant_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    firstInvariant X x y =
      (2 : ℝ) • semispray X x y - WithLp.toLp 2 (nonlinearConnection X x y *ᵥ y.ofLp) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2401_06695.firstInvariant`. -/
@[simp, grind =]
theorem firstInvariant_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    firstInvariant X x y i =
      2 * semispray X x y i - ∑ j : Fin n, nonlinearConnection X x y i j * y j := by
  change (2 : ℝ) * semispray X x y i - (nonlinearConnection X x y *ᵥ y.ofLp) i = _
  simp [mulVec, dotProduct]

/-- Closed-form expression for `\mathcal{E}^i(x, y)`:
`\mathcal{E}^i(x, y) = -\frac{1}{2} (\partial_j X^i - \partial_i X^j) y^j - \partial_i X^j X^j`. -/
theorem firstInvariant_apply_eq {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    firstInvariant X x y i =
      -(1 / 2 : ℝ) * ∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X x i j - FinslerGeometry.jacobianMatrix X x j i) *
          y j -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j i * X x j := by
  rw [firstInvariant_apply, semispray_apply_eq hX]
  have hN : ∑ j : Fin n, nonlinearConnection X x y i j * y j =
      -(1 / 2 : ℝ) * ∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X x i j - FinslerGeometry.jacobianMatrix X x j i) *
          y j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nonlinearConnection_apply_eq hX y i j]
    ring
  rw [hN]
  ring

/-- The **first-invariant horizontal derivative matrix**
`\mathcal{E} = (\delta \mathcal{E}^i / \delta x^j)`. -/
noncomputable def firstInvariantMatrix (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ horizDeriv X (fun z v ↦ firstInvariant X z v i) x y j

/-- Definitional formula for `Papers.arxiv_2401_06695.firstInvariantMatrix`. -/
theorem firstInvariantMatrix_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    firstInvariantMatrix X x y =
      Matrix.of fun i j ↦ horizDeriv X (fun z v ↦ firstInvariant X z v i) x y j := rfl

/-- Entrywise evaluation of `Papers.arxiv_2401_06695.firstInvariantMatrix`. -/
@[simp, grind =]
theorem firstInvariantMatrix_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    firstInvariantMatrix X x y i j =
      horizDeriv X (fun z v ↦ firstInvariant X z v i) x y j := rfl

private lemma hasFDerivAt_jacobian_sum1
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasFDerivAt (fun z ↦ ∑ k : Fin n,
        (FinslerGeometry.jacobianMatrix X z i k - FinslerGeometry.jacobianMatrix X z k i) * y k)
      (∑ k : Fin n, y k •
        (fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z i k) x -
          fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x)) x := by
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  have hd1 := differentiableAt_jacobian_entry hX i k
  have hd2 := differentiableAt_jacobian_entry hX k i
  have hsub := (hd1.hasFDerivAt.sub hd2.hasFDerivAt).mul_const (y k)
  refine hsub.congr_fderiv ?_
  ext u
  simp only [smul_apply, sub_apply, smul_eq_mul]

private lemma hasFDerivAt_jacobian_sum2
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (i : Fin n) :
    HasFDerivAt (fun z ↦ ∑ k : Fin n, FinslerGeometry.jacobianMatrix X z k i * X z k)
      (∑ k : Fin n, (X x k • fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x +
        FinslerGeometry.jacobianMatrix X x k i • ((coordProj k).comp (fderiv ℝ X x)))) x := by
  have hx : DifferentiableAt ℝ X x := hX.differentiableAt (by simp)
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  have hd1 := differentiableAt_jacobian_entry hX k i
  have hd2 := hasFDerivAt_coord_apply hx k
  have hmul : HasFDerivAt (fun z ↦ FinslerGeometry.jacobianMatrix X z k i * X z k)
      (FinslerGeometry.jacobianMatrix X x k i • ((coordProj k).comp (fderiv ℝ X x)) +
        X x k • fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x) x :=
    HasFDerivAt.mul hd1.hasFDerivAt hd2
  refine hmul.congr_fderiv ?_
  ext u
  simp [smul_eq_mul]
  ring

/-- Closed-form coordinate expression for `\delta \mathcal{E}^i / \delta x^j` in terms of first and
second coordinate partial derivatives of `X`. -/
theorem firstInvariantMatrix_apply_eq
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    firstInvariantMatrix X x y i j =
      -(1 / 2 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.partialDeriv2 X x i k j - FinslerGeometry.partialDeriv2 X x k i j) *
          y k -
        ∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k i j * X x k -
        ∑ k : Fin n,
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j -
        (1 / 4 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) *
            (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i) := by
  have hx : DifferentiableAt ℝ X x := hX.differentiableAt (by simp)
  obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
  have h_ev : (fun z ↦ firstInvariant X z y i) =ᶠ[𝓝 x] fun z ↦
      -(1 / 2 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.jacobianMatrix X z i k - FinslerGeometry.jacobianMatrix X z k i) *
          y k -
        ∑ k : Fin n, FinslerGeometry.jacobianMatrix X z k i * X z k := by
    filter_upwards [(hU_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_mem]
      with z hz
    exact firstInvariant_apply_eq hz y i
  have hd_pos : FinslerGeometry.partialDeriv (fun z ↦ firstInvariant X z y i) x j =
      -(1 / 2 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.partialDeriv2 X x i k j - FinslerGeometry.partialDeriv2 X x k i j) *
          y k -
        ∑ k : Fin n, (FinslerGeometry.partialDeriv2 X x k i j * X x k +
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j) := by
    have hsum1 := hasFDerivAt_jacobian_sum1 hX y i
    have hsum2 := hasFDerivAt_jacobian_sum2 hX i
    have htot : HasFDerivAt (fun z ↦ -(1 / 2 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.jacobianMatrix X z i k - FinslerGeometry.jacobianMatrix X z k i) *
          y k - ∑ k : Fin n, FinslerGeometry.jacobianMatrix X z k i * X z k)
        (-(1 / 2 : ℝ) • (∑ k : Fin n, y k •
          (fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z i k) x -
            fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x)) -
          ∑ k : Fin n, (X x k • fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x +
            FinslerGeometry.jacobianMatrix X x k i • ((coordProj k).comp (fderiv ℝ X x)))) x :=
      ((hsum1.const_mul (-(1 / 2 : ℝ))).sub hsum2).congr_fderiv (by
        ext u; simp [sub_apply, smul_apply])
    rw [FinslerGeometry.partialDeriv_apply, h_ev.fderiv_eq, htot.fderiv]
    simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul]
    change -(1 / 2 : ℝ) * ∑ k : Fin n, y k *
        (FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.jacobianMatrix X z i k) x j -
          FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x j) -
        ∑ k : Fin n, (X x k *
          FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x j +
          FinslerGeometry.jacobianMatrix X x k i *
            (((coordProj k).comp (fderiv ℝ X x)) (EuclideanSpace.single j 1))) = _
    simp only [partialDeriv_jacobianMatrix hX]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (X x).ofLp k * FinslerGeometry.partialDeriv2 X x k i j +
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j =
        FinslerGeometry.partialDeriv2 X x k i j * (X x).ofLp k +
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j
      ring
  have hd_vel (r : Fin n) :
      FinslerGeometry.partialDeriv (fun v ↦ firstInvariant X x v i) y r =
        -(1 / 2 : ℝ) *
          (FinslerGeometry.jacobianMatrix X x i r - FinslerGeometry.jacobianMatrix X x r i) := by
    have heqv : (fun v ↦ firstInvariant X x v i) = fun v ↦
        (∑ k : Fin n, (-(1 / 2 : ℝ) *
            (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i)) *
            v k) +
          (-∑ k : Fin n, FinslerGeometry.jacobianMatrix X x k i * X x k) := by
      ext v
      rw [firstInvariant_apply_eq hx v i]
      have hmul : -(1 / 2 : ℝ) * ∑ k : Fin n,
            (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i) *
            v k =
          ∑ k : Fin n, (-(1 / 2 : ℝ) *
              (FinslerGeometry.jacobianMatrix X x i k -
                FinslerGeometry.jacobianMatrix X x k i)) * v k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul]
      ring
    rw [heqv, partialDeriv_linear_coord_add_const]
  rw [firstInvariantMatrix_apply, horizDeriv_apply, hd_pos, Finset.sum_add_distrib]
  have hcorr : ∑ r : Fin n, nonlinearConnection X x y r j *
        FinslerGeometry.partialDeriv (fun v ↦ firstInvariant X x v i) y r =
      (1 / 4 : ℝ) * ∑ r : Fin n,
        (FinslerGeometry.jacobianMatrix X x r j - FinslerGeometry.jacobianMatrix X x j r) *
          (FinslerGeometry.jacobianMatrix X x i r - FinslerGeometry.jacobianMatrix X x r i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [nonlinearConnection_apply_eq hx y r j, hd_vel r]
    ring
  rw [hcorr]
  ring

/-- The velocity-independent symmetric matrix `M(X, x)` appearing in `firstInvariantMatrix` and
`deviationTensor`:
`M_{ij} = -\sum_k \partial_i\partial_j X^k X^k - \sum_k \partial_i X^k \partial_j X^k -`
`\frac{1}{4} \sum_k (\partial_j X^k - \partial_k X^j)(\partial_k X^i - \partial_i X^k)`. -/
noncomputable def baseSymmetricPart (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    -∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k i j * X x k -
      ∑ k : Fin n,
        FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j -
      (1 / 4 : ℝ) * ∑ k : Fin n,
        (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) *
          (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i)

/-- Definitional formula for `Papers.arxiv_2401_06695.baseSymmetricPart`. -/
theorem baseSymmetricPart_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    baseSymmetricPart X x = Matrix.of fun i j ↦
      -∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k i j * X x k -
        ∑ k : Fin n,
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j -
        (1 / 4 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) *
            (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2401_06695.baseSymmetricPart`. -/
@[simp, grind =]
theorem baseSymmetricPart_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    baseSymmetricPart X x i j =
      -∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k i j * X x k -
        ∑ k : Fin n,
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j -
        (1 / 4 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) *
            (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i) :=
  rfl

/-- `baseSymmetricPart X x` is always symmetric for any `C^2` vector field `X`. -/
theorem baseSymmetricPart_isSymm {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) :
    (baseSymmetricPart X x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, baseSymmetricPart_apply]
  have h1 : ∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k j i * X x k =
      ∑ k : Fin n, FinslerGeometry.partialDeriv2 X x k i j * X x k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [FinslerGeometry.partialDeriv2_comm hX k j i]
  have h2 : ∑ k : Fin n,
        FinslerGeometry.jacobianMatrix X x k j * FinslerGeometry.jacobianMatrix X x k i =
      ∑ k : Fin n,
        FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h3 : ∑ k : Fin n,
        (FinslerGeometry.jacobianMatrix X x k i - FinslerGeometry.jacobianMatrix X x i k) *
          (FinslerGeometry.jacobianMatrix X x j k - FinslerGeometry.jacobianMatrix X x k j) =
      ∑ k : Fin n,
        (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) *
          (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, h3]

/-- At zero velocity `y = 0`, `firstInvariantMatrix X x 0 = baseSymmetricPart X x`. -/
theorem firstInvariantMatrix_zero_vel {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) :
    firstInvariantMatrix X x 0 = baseSymmetricPart X x := by
  ext i j
  rw [firstInvariantMatrix_apply_eq hX 0 i j, baseSymmetricPart_apply]
  simp

/-- Relation between `firstInvariantMatrix X x y` and `baseSymmetricPart X x`:
`\mathcal{E}^i_j = \sum_k (\partial_j N^i_k) y^k + M_{ij}`. -/
theorem firstInvariantMatrix_apply_eq_add_baseSymmetricPart
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    firstInvariantMatrix X x y i j =
      (∑ k : Fin n, y k * partialNonlinearConnection X x j i k) + baseSymmetricPart X x i j := by
  rw [firstInvariantMatrix_apply_eq hX y i j, baseSymmetricPart_apply]
  have hsum : ∑ k : Fin n, y k * partialNonlinearConnection X x j i k =
      -(1 / 2 : ℝ) * ∑ k : Fin n,
          (FinslerGeometry.partialDeriv2 X x i k j - FinslerGeometry.partialDeriv2 X x k i j) *
          y k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialNonlinearConnection_apply_eq hX j i k]
    ring
  rw [hsum]
  ring

/-- The **canonical KCC deviation curvature tensor** `P = (P^i_j)`, defined directly by the
classical KCC formula
`P^i_j = -2 \partial_j G^i - 2 G^l \partial_{y^l} N^i_j + (\partial_{x^l} N^i_j) y^l +`
`N^i_l N^l_j`. -/
noncomputable def deviationTensor (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    -2 * FinslerGeometry.partialDeriv (fun z ↦ semispray X z y i) x j -
      2 * ∑ l : Fin n, semispray X x y l *
        FinslerGeometry.partialDeriv (fun v ↦ nonlinearConnection X x v i j) y l +
      ∑ l : Fin n,
        FinslerGeometry.partialDeriv (fun z ↦ nonlinearConnection X z y i j) x l * y l +
      ∑ l : Fin n, nonlinearConnection X x y i l * nonlinearConnection X x y l j

/-- Definitional formula for `Papers.arxiv_2401_06695.deviationTensor`. -/
theorem deviationTensor_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    deviationTensor X x y = Matrix.of fun i j ↦
      -2 * FinslerGeometry.partialDeriv (fun z ↦ semispray X z y i) x j -
        2 * ∑ l : Fin n, semispray X x y l *
          FinslerGeometry.partialDeriv (fun v ↦ nonlinearConnection X x v i j) y l +
        ∑ l : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ nonlinearConnection X z y i j) x l * y l +
        ∑ l : Fin n, nonlinearConnection X x y i l * nonlinearConnection X x y l j := rfl

/-- Entrywise evaluation of `Papers.arxiv_2401_06695.deviationTensor`. -/
@[simp, grind =]
theorem deviationTensor_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    deviationTensor X x y i j =
      -2 * FinslerGeometry.partialDeriv (fun z ↦ semispray X z y i) x j -
        2 * ∑ l : Fin n, semispray X x y l *
          FinslerGeometry.partialDeriv (fun v ↦ nonlinearConnection X x v i j) y l +
        ∑ l : Fin n,
          FinslerGeometry.partialDeriv (fun z ↦ nonlinearConnection X z y i j) x l * y l +
        ∑ l : Fin n, nonlinearConnection X x y i l * nonlinearConnection X x y l j := rfl

/-- The alternative deviation combination `(\partial N / \partial x^k) y^k + \mathcal{E}` formed
from the partial derivatives of the nonlinear connection and the first-invariant matrix. -/
noncomputable def paperDeviationTensor (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ k : Fin n, y k • partialNonlinearConnection X x k) + firstInvariantMatrix X x y

/-- Definitional formula for `Papers.arxiv_2401_06695.paperDeviationTensor`. -/
theorem paperDeviationTensor_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    paperDeviationTensor X x y =
      (∑ k : Fin n, y k • partialNonlinearConnection X x k) + firstInvariantMatrix X x y := rfl

/-- Entrywise evaluation of `Papers.arxiv_2401_06695.paperDeviationTensor`. -/
@[simp, grind =]
theorem paperDeviationTensor_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    paperDeviationTensor X x y i j =
      (∑ k : Fin n, y k * partialNonlinearConnection X x k i j) +
        firstInvariantMatrix X x y i j := by
  rw [paperDeviationTensor_def, Matrix.add_apply, Matrix.sum_apply]
  simp [Matrix.smul_apply, smul_eq_mul]

/-- Closed-form second-partial formula for `deviationTensor X x y i j`:
`P^i_j = \sum_k y^k (\partial_k N^i_j - 2 \partial_j N^i_k) - M_{ij}`. -/
theorem deviationTensor_apply_eq {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    deviationTensor X x y i j =
      (∑ k : Fin n, y k *
          (partialNonlinearConnection X x k i j - 2 * partialNonlinearConnection X x j i k)) -
        baseSymmetricPart X x i j := by
  have hx : DifferentiableAt ℝ X x := hX.differentiableAt (by simp)
  obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
  have hev_G : (fun z ↦ semispray X z y i) =ᶠ[𝓝 x] fun z ↦
      -(1 / 2 : ℝ) *
        ((∑ k : Fin n,
            (FinslerGeometry.jacobianMatrix X z i k - FinslerGeometry.jacobianMatrix X z k i) *
            y k) +
          ∑ k : Fin n, FinslerGeometry.jacobianMatrix X z k i * X z k) := by
    filter_upwards [(hU_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_mem]
      with z hz
    exact semispray_apply_eq hz y i
  have hdG : FinslerGeometry.partialDeriv (fun z ↦ semispray X z y i) x j =
      -(1 / 2 : ℝ) *
        ((∑ k : Fin n,
            (FinslerGeometry.partialDeriv2 X x i k j - FinslerGeometry.partialDeriv2 X x k i j) *
            y k) +
          ∑ k : Fin n, (FinslerGeometry.partialDeriv2 X x k i j * X x k +
            FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j)) := by
    have hsum1 := hasFDerivAt_jacobian_sum1 hX y i
    have hsum2 := hasFDerivAt_jacobian_sum2 hX i
    have htot : HasFDerivAt (fun z ↦ -(1 / 2 : ℝ) *
          ((∑ k : Fin n,
              (FinslerGeometry.jacobianMatrix X z i k - FinslerGeometry.jacobianMatrix X z k i) *
              y k) +
            ∑ k : Fin n, FinslerGeometry.jacobianMatrix X z k i * X z k))
        (-(1 / 2 : ℝ) •
          ((∑ k : Fin n, y k •
            (fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z i k) x -
              fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x)) +
            ∑ k : Fin n, (X x k • fderiv ℝ (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x +
              FinslerGeometry.jacobianMatrix X x k i • ((coordProj k).comp (fderiv ℝ X x)))))
        x :=
      ((hsum1.add hsum2).const_mul (-(1 / 2 : ℝ))).congr_fderiv (by
        ext u; simp [add_apply, smul_apply])
    rw [FinslerGeometry.partialDeriv_apply, hev_G.fderiv_eq, htot.fderiv]
    simp only [smul_apply, add_apply, sum_apply, sub_apply, smul_eq_mul]
    change -(1 / 2 : ℝ) * ((∑ k : Fin n, y k *
        (FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.jacobianMatrix X z i k) x j -
          FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x j)) +
        ∑ k : Fin n, (X x k *
          FinslerGeometry.partialDeriv (fun z ↦ FinslerGeometry.jacobianMatrix X z k i) x j +
          FinslerGeometry.jacobianMatrix X x k i *
            (((coordProj k).comp (fderiv ℝ X x)) (EuclideanSpace.single j 1)))) = _
    simp only [partialDeriv_jacobianMatrix hX]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (X x).ofLp k * FinslerGeometry.partialDeriv2 X x k i j +
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j =
        FinslerGeometry.partialDeriv2 X x k i j * (X x).ofLp k +
          FinslerGeometry.jacobianMatrix X x k i * FinslerGeometry.jacobianMatrix X x k j
      ring
  have hdNv (l : Fin n) :
      FinslerGeometry.partialDeriv (fun v ↦ nonlinearConnection X x v i j) y l = 0 := by
    have hconst : (fun v ↦ nonlinearConnection X x v i j) =
        fun _ ↦ nonlinearConnection X x 0 i j := funext fun v ↦ by
      rw [nonlinearConnection_indep_vel hx v 0]
    rw [FinslerGeometry.partialDeriv_apply, hconst]
    simp
  have hdNx (k : Fin n) :
      FinslerGeometry.partialDeriv (fun z ↦ nonlinearConnection X z y i j) x k =
        partialNonlinearConnection X x k i j := by
    have hevN : (fun z ↦ nonlinearConnection X z y i j) =ᶠ[𝓝 x]
        fun z ↦ nonlinearConnection X z 0 i j := by
      filter_upwards [(hU_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_mem]
        with z hz
      rw [nonlinearConnection_indep_vel hz y 0]
    rw [partialNonlinearConnection_apply, FinslerGeometry.partialDeriv_apply,
      FinslerGeometry.partialDeriv_apply, hevN.fderiv_eq]
  have hNN : ∑ l : Fin n, nonlinearConnection X x y i l * nonlinearConnection X x y l j =
      (1 / 4 : ℝ) * ∑ k : Fin n,
        (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) *
          (FinslerGeometry.jacobianMatrix X x i k - FinslerGeometry.jacobianMatrix X x k i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nonlinearConnection_apply_eq hx y i k, nonlinearConnection_apply_eq hx y k j]
    ring
  have h_pnj : ∑ k : Fin n, y k * partialNonlinearConnection X x j i k =
      -(1 / 2 : ℝ) * ∑ k : Fin n,
        (FinslerGeometry.partialDeriv2 X x i k j - FinslerGeometry.partialDeriv2 X x k i j) *
        y k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialNonlinearConnection_apply_eq hX j i k]
    ring
  rw [deviationTensor_apply, hdG, Finset.sum_add_distrib, hNN]
  simp only [hdNv, mul_zero, Finset.sum_const_zero, sub_zero, hdNx]
  rw [baseSymmetricPart_apply]
  have hsplit : ∑ k : Fin n, y k *
        (partialNonlinearConnection X x k i j - 2 * partialNonlinearConnection X x j i k) =
      (∑ k : Fin n, partialNonlinearConnection X x k i j * y k) -
        2 * ∑ k : Fin n, y k * partialNonlinearConnection X x j i k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit, h_pnj]
  ring

/-- **Exact KCC Identity.** For every `C^2` vector field `X`, the canonical KCC deviation
curvature tensor satisfies `P = \sum_k y^k R_k - \mathcal{E}`. -/
theorem deviationTensor_eq_kccTorsion_sub_firstInvariantMatrix
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) :
    deviationTensor X x y =
      (∑ k : Fin n, y k • kccTorsion X x y k) - firstInvariantMatrix X x y := by
  ext i j
  rw [deviationTensor_apply_eq hX y i j, Matrix.sub_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, kccTorsion_apply_eq_sub hX y _ i j]
  rw [firstInvariantMatrix_apply_eq_add_baseSymmetricPart hX y i j]
  have hsum : ∑ k : Fin n,
        y k * (partialNonlinearConnection X x k i j - partialNonlinearConnection X x j i k) =
      (∑ k : Fin n, y k * partialNonlinearConnection X x k i j) -
        ∑ k : Fin n, y k * partialNonlinearConnection X x j i k := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hsum2 : ∑ k : Fin n, y k *
        (partialNonlinearConnection X x k i j - 2 * partialNonlinearConnection X x j i k) =
      (∑ k : Fin n, y k * partialNonlinearConnection X x k i j) -
        2 * ∑ k : Fin n, y k * partialNonlinearConnection X x j i k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, hsum2]
  ring

/-- Relation between `deviationTensor`, `baseSymmetricPart`, and the symmetrization of
`firstInvariantMatrix`:
`P = M - (\mathcal{E} + \mathcal{E}ᵀ)`. -/
theorem deviationTensor_eq_baseSymmetricPart_sub_sym
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) :
    deviationTensor X x y =
      baseSymmetricPart X x -
        (firstInvariantMatrix X x y + (firstInvariantMatrix X x y)ᵀ) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply]
  rw [deviationTensor_apply_eq hX y i j,
    firstInvariantMatrix_apply_eq_add_baseSymmetricPart hX y i j,
    firstInvariantMatrix_apply_eq_add_baseSymmetricPart hX y j i]
  have hM : baseSymmetricPart X x j i = baseSymmetricPart X x i j := by
    have hs := baseSymmetricPart_isSymm hX
    exact congrFun (congrFun hs i) j
  have hsum_rel : ∑ k : Fin n, y k *
        (partialNonlinearConnection X x k i j - 2 * partialNonlinearConnection X x j i k) =
      -(∑ k : Fin n, y k * partialNonlinearConnection X x j i k +
        ∑ k : Fin n, y k * partialNonlinearConnection X x i j k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialNonlinearConnection_apply_eq hX k i j,
      partialNonlinearConnection_apply_eq hX j i k,
      partialNonlinearConnection_apply_eq hX i j k,
      FinslerGeometry.partialDeriv2_comm hX i j k,
      FinslerGeometry.partialDeriv2_comm hX j k i,
      FinslerGeometry.partialDeriv2_comm hX k j i]
    ring
  rw [hM, hsum_rel]
  ring

/-- **Universal Symmetry of the KCC Deviation Curvature Tensor.** For every `C^2` vector field
`X` and every `(x, y)`, the deviation curvature matrix `P(x, y)` is symmetric: `P(x, y)ᵀ = P(x,
y)`. -/
theorem deviationTensor_isSymm {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) :
    (deviationTensor X x y).IsSymm := by
  rw [deviationTensor_eq_baseSymmetricPart_sub_sym hX y]
  ext i j
  have hM : baseSymmetricPart X x j i = baseSymmetricPart X x i j := by
    have hs := baseSymmetricPart_isSymm hX
    exact congrFun (congrFun hs i) j
  change baseSymmetricPart X x j i -
      (firstInvariantMatrix X x y j i + firstInvariantMatrix X x y i j) =
    baseSymmetricPart X x i j -
      (firstInvariantMatrix X x y i j + firstInvariantMatrix X x y j i)
  rw [hM, add_comm]

/-- At zero velocity `y = 0`, `deviationTensor X x 0 = -baseSymmetricPart X x`. -/
theorem deviationTensor_zero_vel {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x) :
    deviationTensor X x 0 = -baseSymmetricPart X x := by
  ext i j
  rw [deviationTensor_apply_eq hX 0 i j]
  simp

/-- If `firstInvariantMatrix X x y` is skew-symmetric for every velocity `y` at a point `x` where
`X` is `C^2`, then `firstInvariantMatrix X x y = 0` for every `y`. -/
theorem firstInvariantMatrix_eq_zero_of_forall_vel_skew
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x)
    (hskew : ∀ y : EuclideanSpace ℝ (Fin n),
      (firstInvariantMatrix X x y)ᵀ = -firstInvariantMatrix X x y)
    (y : EuclideanSpace ℝ (Fin n)) :
    firstInvariantMatrix X x y = 0 := by
  have hM0 : baseSymmetricPart X x = 0 := by
    have h0 := hskew 0
    rw [firstInvariantMatrix_zero_vel hX] at h0
    have hMsym := baseSymmetricPart_isSymm hX
    ext i j
    have h1 : baseSymmetricPart X x j i = baseSymmetricPart X x i j :=
      congrFun (congrFun hMsym i) j
    have h2 : baseSymmetricPart X x j i = -baseSymmetricPart X x i j :=
      congrFun (congrFun h0 i) j
    change baseSymmetricPart X x i j = 0
    linarith
  have hS1 (a b c : Fin n) :
      partialNonlinearConnection X x a b c = -partialNonlinearConnection X x b a c := by
    have he := congrFun (congrFun (hskew (EuclideanSpace.single c 1)) b) a
    change firstInvariantMatrix X x (EuclideanSpace.single c 1) a b =
      -firstInvariantMatrix X x (EuclideanSpace.single c 1) b a at he
    rw [firstInvariantMatrix_apply_eq_add_baseSymmetricPart hX _ a b,
      firstInvariantMatrix_apply_eq_add_baseSymmetricPart hX _ b a, hM0] at he
    have heval (p q : Fin n) :
        ∑ k : Fin n, (EuclideanSpace.single c (1 : ℝ)) k * partialNonlinearConnection X x p q k =
          partialNonlinearConnection X x p q c := by
      simp
    rw [heval b a, heval a b] at he
    simp only [Matrix.zero_apply, add_zero] at he
    linarith
  have hS2 (a b c : Fin n) :
      partialNonlinearConnection X x a b c = -partialNonlinearConnection X x a c b := by
    have hsk := partialNonlinearConnection_isSkew hX a
    have hc := congrFun (congrFun hsk c) b
    change partialNonlinearConnection X x a b c = -partialNonlinearConnection X x a c b at hc
    exact hc
  have hPN0 (j i k : Fin n) : partialNonlinearConnection X x j i k = 0 := by
    have hcyc := partialNonlinearConnection_cyclic_sum hX i j k
    have h1 : partialNonlinearConnection X x k j i = partialNonlinearConnection X x j i k := by
      rw [hS1 k j i, hS2 j k i, neg_neg]
    have h2 : partialNonlinearConnection X x i k j = partialNonlinearConnection X x j i k := by
      rw [hS2 i k j, hS1 i j k, neg_neg]
    linarith
  ext i j
  rw [firstInvariantMatrix_apply_eq_add_baseSymmetricPart hX y i j, hM0]
  simp_rw [hPN0]
  simp

/-- If `firstInvariantMatrix X x y` is skew-symmetric for every velocity `y` at a point `x` where
`X` is `C^2`, then `deviationTensor X x y = 0` for every `y`. -/
theorem deviationTensor_eq_zero_of_forall_vel_skew
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x)
    (hskew : ∀ y : EuclideanSpace ℝ (Fin n),
      (firstInvariantMatrix X x y)ᵀ = -firstInvariantMatrix X x y)
    (y : EuclideanSpace ℝ (Fin n)) :
    deviationTensor X x y = 0 := by
  have hE0 := firstInvariantMatrix_eq_zero_of_forall_vel_skew hX hskew
  have hM0 : baseSymmetricPart X x = 0 := by
    rw [← firstInvariantMatrix_zero_vel hX]
    exact hE0 0
  rw [deviationTensor_eq_baseSymmetricPart_sub_sym hX y, hM0, hE0 y]
  simp

/-- **Rayleigh-Quotient Identity Along Velocity.** For every `C^2` vector field `X` and every
`(x, y)`, the torsion contribution vanishes quadratically along `y`, giving
`yᵀ P(x, y) y = -yᵀ \mathcal{E}(x, y) y`. -/
theorem dotProduct_mulVec_deviationTensor_self
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x) (y : EuclideanSpace ℝ (Fin n)) :
    y.ofLp ⬝ᵥ (deviationTensor X x y *ᵥ y.ofLp) =
      -(y.ofLp ⬝ᵥ (firstInvariantMatrix X x y *ᵥ y.ofLp)) := by
  rw [deviationTensor_eq_kccTorsion_sub_firstInvariantMatrix hX y, sub_mulVec, dotProduct_sub]
  have htor : y.ofLp ⬝ᵥ ((∑ k : Fin n, y k • kccTorsion X x y k) *ᵥ y.ofLp) = 0 := by
    have hsum : y.ofLp ⬝ᵥ ((∑ k : Fin n, y k • kccTorsion X x y k) *ᵥ y.ofLp) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, y i * y j * y k * kccTorsion X x y k i j := by
      simp only [dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        change y.ofLp i * (y.ofLp k * kccTorsion X x y k i j * y.ofLp j) = _
        ring
    rw [hsum]
    have hneg : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, y i * y j * y k * kccTorsion X x y k i j =
        -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, y i * y j * y k * kccTorsion X x y k i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [kccTorsion_skew_jk hX y k i j]
      ring
    linarith
  rw [htor, zero_sub]

end DeviationTensor

end Papers.arxiv_2401_06695
