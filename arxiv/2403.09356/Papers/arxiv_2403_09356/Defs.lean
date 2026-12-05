module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Very Weak Solutions and Operators for the 2-Hessian Equation

Foundational definitions, pointwise calculus identities, and distributional solution predicates for
the 2-Hessian equation `\sigma_2(\nabla^2 v) = f` on open domains `\Omega \subset \mathbb{R}^n`
modeled on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.«arxiv-2403.09356».partialDeriv`, `Papers.«arxiv-2403.09356».secondPartialDeriv`,
  `Papers.«arxiv-2403.09356».gradVec`, `Papers.«arxiv-2403.09356».gradOuter`,
  `Papers.«arxiv-2403.09356».symGrad`, `Papers.«arxiv-2403.09356».hessianMatrix`: classical partial
  derivatives, gradient vector, rank-one gradient outer product, symmetric gradient, and Hessian
  matrix on `EuclideanSpace ℝ (Fin n)`, together with symmetry, linearity, locality, and
  regularity lemmas.
* `Papers.«arxiv-2403.09356».sigma2`, `Papers.«arxiv-2403.09356».sigma2Coeff`,
  `Papers.«arxiv-2403.09356».sigma2_eq_laplacian_sq_sub_frob_sq`,
  `Papers.«arxiv-2403.09356».sigma2_le_newton`,
  `Papers.«arxiv-2403.09356».sigma2_nonpos_of_laplacian_eq_zero`,
  `Papers.«arxiv-2403.09356».contDiff_quad_diff`,
  `Papers.«arxiv-2403.09356».sigma2_quad_diff`: the 2-Hessian operator, cofactor tensor, Newton
  inequality, and quadratic saddle witness.
* `Papers.«arxiv-2403.09356».IsVeryWeakSolution`,
  `Papers.«arxiv-2403.09356».isVeryWeakSolution_of_contDiffOn_one`,
  `Papers.«arxiv-2403.09356».IsVeryWeakDirichletSolution`,
  `Papers.«arxiv-2403.09356».IsC1AlphaOn`,
  `Papers.«arxiv-2403.09356».IsC1AlphaVecOn`,
  `Papers.«arxiv-2403.09356».IsC2AlphaOn`: distributional `W^{1,2}_{\mathrm{loc}}` very weak
  solutions, Dirichlet boundary conditions, and `C^{1,\alpha}`/`C^{2,\alpha}` regularity
  predicates on a domain.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`):

* `\label{sigma2}` — `Papers.«arxiv-2403.09356».sigma2`.
* `\label{def1}`, `\label{eq1}`, `\label{1}` — `Papers.«arxiv-2403.09356».IsVeryWeakSolution`,
  `Papers.«arxiv-2403.09356».IsVeryWeakDirichletSolution`, `Papers.«arxiv-2403.09356».sigma2Coeff`.
* Section 1 (`\label{mainthm2}`, `\label{mainthm}`), Section 2.2, and Section 3 —
  `Papers.«arxiv-2403.09356».IsC1AlphaOn`, `Papers.«arxiv-2403.09356».IsC1AlphaVecOn`,
  `Papers.«arxiv-2403.09356».IsC2AlphaOn`, `Papers.«arxiv-2403.09356».gradOuter`,
  `Papers.«arxiv-2403.09356».symGrad`, `Papers.«arxiv-2403.09356».sigma2_le_newton`,
  `Papers.«arxiv-2403.09356».sigma2_quad_diff`.

-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open MeasureTheory TopologicalSpace
open scoped Distributions ContDiff NNReal Laplacian Topology

section Derivatives

variable {n : ℕ}

/-- Classical `i`-th partial derivative of a scalar function on `EuclideanSpace ℝ (Fin n)`. -/
def partialDeriv (i : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single i 1)

/-- Definitional formula for `partialDeriv`. -/
theorem partialDeriv_def (i : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    partialDeriv i v = fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1) := by
  unfold partialDeriv; rfl

/-- Pointwise evaluation of `partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply (i : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i v x = fderiv ℝ v x (EuclideanSpace.single i 1) := by
  unfold partialDeriv; rfl

/-- Classical `(i, j)`-th second partial derivative of a scalar function on
`EuclideanSpace ℝ (Fin n)`. -/
def secondPartialDeriv (i j : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional formula for `secondPartialDeriv`. -/
theorem secondPartialDeriv_def (i j : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    secondPartialDeriv i j v =
      fun x ↦ fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  unfold secondPartialDeriv; rfl

/-- Pointwise evaluation of `secondPartialDeriv`. -/
@[simp, grind =]
theorem secondPartialDeriv_apply (i j : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    secondPartialDeriv i j v x =
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  unfold secondPartialDeriv; rfl

/-- Classical gradient vector of a scalar function on `EuclideanSpace ℝ (Fin n)`. -/
def gradVec (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ partialDeriv i v x)

/-- Definitional formula for `gradVec`. -/
theorem gradVec_def (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradVec v x = WithLp.toLp 2 (fun i ↦ partialDeriv i v x) := by
  unfold gradVec; rfl

/-- Coordinate evaluation of `gradVec`. -/
@[simp, grind =]
theorem gradVec_apply (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : gradVec v x i = partialDeriv i v x := by
  unfold gradVec; rfl

/-- Rank-one gradient outer product `\nabla v \otimes \nabla v` as an `n × n` matrix. -/
def gradOuter (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ partialDeriv i v x * partialDeriv j v x

/-- Definitional formula for `gradOuter`. -/
theorem gradOuter_def (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradOuter v x = Matrix.of fun i j ↦ partialDeriv i v x * partialDeriv j v x := by
  unfold gradOuter; rfl

/-- Entrywise evaluation of `gradOuter`. -/
@[simp, grind =]
theorem gradOuter_apply (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : gradOuter v x i j = partialDeriv i v x * partialDeriv j v x := by
  unfold gradOuter; rfl

/-- Symmetric gradient `\mathrm{sym}\,\nabla w = \frac{1}{2}(\nabla w + \nabla w^{\mathsf{T}})`
of a vector field `w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. -/
def symGrad (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) *
      (fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1))

/-- Definitional formula for `symGrad`. -/
theorem symGrad_def (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    symGrad w x = Matrix.of fun i j ↦
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1)) := by
  unfold symGrad; rfl

/-- Entrywise evaluation of `symGrad`. -/
@[simp, grind =]
theorem symGrad_apply (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    symGrad w x i j =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1)) := by
  unfold symGrad; rfl

/-- Classical Hessian matrix `(\partial_{ij} v)_{i,j}` on `EuclideanSpace ℝ (Fin n)`. -/
def hessianMatrix (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ secondPartialDeriv i j v x

/-- Definitional formula for `hessianMatrix`. -/
theorem hessianMatrix_def (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix v x = Matrix.of fun i j ↦ secondPartialDeriv i j v x := by
  unfold hessianMatrix; rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : hessianMatrix v x i j = secondPartialDeriv i j v x := by
  unfold hessianMatrix; rfl

/-! ### Symmetry, congruence, linearity, and regularity of derivatives -/

/-- `partialDeriv` depends only on the germ of the function near `x`. -/
theorem partialDeriv_congr_nhds (i : Fin n) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : v₁ =ᶠ[𝓝 x] v₂) :
    partialDeriv i v₁ x = partialDeriv i v₂ x := by
  simp only [partialDeriv_apply, h.fderiv_eq]

/-- `secondPartialDeriv` depends only on the germ of the function near `x`. -/
theorem secondPartialDeriv_congr_nhds (i j : Fin n) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : v₁ =ᶠ[𝓝 x] v₂) :
    secondPartialDeriv i j v₁ x = secondPartialDeriv i j v₂ x := by
  simp only [secondPartialDeriv_apply, (Filter.EventuallyEq.fderiv (𝕜 := ℝ) h).fderiv_eq]

/-- `gradVec` depends only on the germ of the function near `x`. -/
theorem gradVec_congr_nhds {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : v₁ =ᶠ[𝓝 x] v₂) :
    gradVec v₁ x = gradVec v₂ x := by
  ext i
  exact partialDeriv_congr_nhds i h

/-- `gradOuter` depends only on the germ of the function near `x`. -/
theorem gradOuter_congr_nhds {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : v₁ =ᶠ[𝓝 x] v₂) :
    gradOuter v₁ x = gradOuter v₂ x := by
  ext i j
  rw [gradOuter_apply, gradOuter_apply, partialDeriv_congr_nhds i h,
    partialDeriv_congr_nhds j h]

/-- `symGrad` depends only on the germ of the vector field near `x`. -/
theorem symGrad_congr_nhds {w₁ w₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : w₁ =ᶠ[𝓝 x] w₂) :
    symGrad w₁ x = symGrad w₂ x := by
  ext i j
  have hcomp : ∀ k, (fun y ↦ w₁ y k) =ᶠ[𝓝 x] fun y ↦ w₂ y k := fun k ↦
    h.mono fun y hy ↦ congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u k) hy
  simp only [symGrad_apply, (hcomp j).fderiv_eq, (hcomp i).fderiv_eq]

/-- `hessianMatrix` depends only on the germ of the function near `x`. -/
theorem hessianMatrix_congr_nhds {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : v₁ =ᶠ[𝓝 x] v₂) :
    hessianMatrix v₁ x = hessianMatrix v₂ x := by
  ext i j
  exact secondPartialDeriv_congr_nhds i j h

/-- The partial derivative of a constant function is `0`. -/
theorem partialDeriv_const (i : Fin n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv_apply]

/-- The partial derivative commutes with negation. -/
theorem partialDeriv_neg (i : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (-v) x = -partialDeriv i v x := by
  simp [partialDeriv_apply, fderiv_neg]

/-- The partial derivative commutes with scalar multiplication. -/
theorem partialDeriv_smul (i : Fin n) (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (c • v) x = c * partialDeriv i v x := by
  simp [partialDeriv_apply, fderiv_const_smul_field]

/-- The partial derivative commutes with constant multiplication. -/
theorem partialDeriv_const_mul (i : Fin n) (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (fun y ↦ c * v y) x = c * partialDeriv i v x :=
  partialDeriv_smul i c v x

/-- Additivity of `partialDeriv` at points of differentiability. -/
theorem partialDeriv_add (i : Fin n) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : DifferentiableAt ℝ v₁ x)
    (h₂ : DifferentiableAt ℝ v₂ x) :
    partialDeriv i (v₁ + v₂) x = partialDeriv i v₁ x + partialDeriv i v₂ x := by
  simp [partialDeriv_apply, fderiv_add h₁ h₂]

/-- Subtraction of `partialDeriv` at points of differentiability. -/
theorem partialDeriv_sub (i : Fin n) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : DifferentiableAt ℝ v₁ x)
    (h₂ : DifferentiableAt ℝ v₂ x) :
    partialDeriv i (v₁ - v₂) x = partialDeriv i v₁ x - partialDeriv i v₂ x := by
  simp [partialDeriv_apply, fderiv_sub h₁ h₂]

/-- Product rule for `partialDeriv` at points of differentiability. -/
theorem partialDeriv_mul (i : Fin n) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : DifferentiableAt ℝ v₁ x)
    (h₂ : DifferentiableAt ℝ v₂ x) :
    partialDeriv i (fun y ↦ v₁ y * v₂ y) x =
      partialDeriv i v₁ x * v₂ x + v₁ x * partialDeriv i v₂ x := by
  simp only [partialDeriv_apply]
  change fderiv ℝ (v₁ * v₂) x (EuclideanSpace.single i 1) = _
  rw [fderiv_mul h₁ h₂]
  simp
  ring

/-- The second partial derivative of a constant function is `0`. -/
theorem secondPartialDeriv_const (i j : Fin n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    secondPartialDeriv i j (fun _ ↦ c) x = 0 := by
  simp [secondPartialDeriv_apply]

/-- The second partial derivative commutes with negation. -/
theorem secondPartialDeriv_neg (i j : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    secondPartialDeriv i j (-v) x = -secondPartialDeriv i j v x := by
  have h : fderiv ℝ (-v) = -fderiv ℝ v := funext fun _ ↦ fderiv_neg
  simp only [secondPartialDeriv_apply, h, fderiv_neg, neg_apply]

/-- The second partial derivative commutes with scalar multiplication. -/
theorem secondPartialDeriv_smul (i j : Fin n) (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    secondPartialDeriv i j (c • v) x = c * secondPartialDeriv i j v x := by
  have h1 : fderiv ℝ (c • v) = c • fderiv ℝ v := fderiv_const_smul_field c
  have h2 : fderiv ℝ (c • fderiv ℝ v) = c • fderiv ℝ (fderiv ℝ v) :=
    fderiv_const_smul_field (f := fderiv ℝ v) c
  simp only [secondPartialDeriv_apply, h1, h2, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Additivity of `secondPartialDeriv` when first derivatives are differentiable at `x`. -/
theorem secondPartialDeriv_add (i j : Fin n) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : ContDiffAt ℝ 2 v₁ x) (h₂ : ContDiffAt ℝ 2 v₂ x) :
    secondPartialDeriv i j (v₁ + v₂) x =
      secondPartialDeriv i j v₁ x + secondPartialDeriv i j v₂ x := by
  have hev : fderiv ℝ (v₁ + v₂) =ᶠ[𝓝 x] fderiv ℝ v₁ + fderiv ℝ v₂ := by
    filter_upwards [(h₁.of_le one_le_two).eventually (by simp),
      (h₂.of_le one_le_two).eventually (by simp)] with y hy₁ hy₂
    exact fderiv_add (hy₁.differentiableAt one_ne_zero) (hy₂.differentiableAt one_ne_zero)
  have hd₁ : DifferentiableAt ℝ (fderiv ℝ v₁) x := (h₁.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hd₂ : DifferentiableAt ℝ (fderiv ℝ v₂) x := (h₂.hasFDerivAt_fderiv le_rfl).differentiableAt
  simp only [secondPartialDeriv_apply, hev.fderiv_eq, fderiv_add hd₁ hd₂, add_apply]

/-- Where `fderiv ℝ v` is differentiable at `x`, `secondPartialDeriv i j v x` is the `i`-th
partial derivative of `partialDeriv j v`. -/
theorem secondPartialDeriv_eq_partialDeriv {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hv : DifferentiableAt ℝ (fderiv ℝ v) x) (i j : Fin n) :
    secondPartialDeriv i j v x = partialDeriv i (partialDeriv j v) x := by
  simp only [secondPartialDeriv_apply, partialDeriv_def]
  exact (TauCeti.fderiv_clm_apply_const_apply hv (EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1)).symm

/-- Symmetry of mixed second partial derivatives for `C²` functions at `x`. -/
theorem secondPartialDeriv_comm {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hv : ContDiffAt ℝ 2 v x) (i j : Fin n) :
    secondPartialDeriv i j v x = secondPartialDeriv j i v x :=
  (hv.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The Laplacian equals the sum of diagonal second partial derivatives. -/
theorem laplacian_eq_sum_secondPartialDeriv (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ v x = ∑ i : Fin n, secondPartialDeriv i i v x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, secondPartialDeriv_apply]

/-- `gradOuter v x` is always a symmetric matrix. -/
theorem gradOuter_isSymm (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (gradOuter v x).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Negating `v` leaves `gradOuter v x` unchanged. -/
theorem gradOuter_neg (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradOuter (-v) x = gradOuter v x := by
  ext i j
  simp only [gradOuter_apply, partialDeriv_neg, neg_mul_neg]

/-- Scaling `v` by `c` scales `gradOuter v x` by `c ^ 2`. -/
theorem gradOuter_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradOuter (c • v) x = (c ^ 2) • gradOuter v x := by
  ext i j
  simp only [gradOuter_apply, partialDeriv_smul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `symGrad w x` is always a symmetric matrix. -/
theorem symGrad_isSymm (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : (symGrad w x).IsSymm := by
  ext i j
  simp [add_comm]

/-- Additivity of `symGrad` at points where `w₁` and `w₂` are differentiable. -/
theorem symGrad_add {w₁ w₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : DifferentiableAt ℝ w₁ x)
    (h₂ : DifferentiableAt ℝ w₂ x) :
    symGrad (w₁ + w₂) x = symGrad w₁ x + symGrad w₂ x := by
  ext i j
  have hd₁ : ∀ k, DifferentiableAt ℝ (fun y ↦ w₁ y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x h₁
  have hd₂ : ∀ k, DifferentiableAt ℝ (fun y ↦ w₂ y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x h₂
  have heq : ∀ k, (fun y ↦ (w₁ + w₂) y k) = (fun y ↦ w₁ y k) + (fun y ↦ w₂ y k) := fun k ↦ rfl
  simp only [symGrad_apply, Matrix.add_apply, heq, fderiv_add (hd₁ _) (hd₂ _), add_apply]
  ring

/-- Negation of `symGrad`. -/
theorem symGrad_neg (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    symGrad (-w) x = -symGrad w x := by
  ext i j
  have heq : ∀ k, (fun y ↦ (-w) y k) = -(fun y ↦ w y k) := fun k ↦ rfl
  simp only [symGrad_apply, Matrix.neg_apply, heq, fderiv_neg, neg_apply]
  ring

/-- Homogeneity of `symGrad` under scalar multiplication. -/
theorem symGrad_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    symGrad (c • w) x = c • symGrad w x := by
  ext i j
  have heq : ∀ k, (fun y ↦ c • w y k) = c • (fun y ↦ w y k) := fun k ↦ rfl
  simp only [symGrad_apply, Matrix.smul_apply, smul_eq_mul]
  change (1 / 2 : ℝ) *
      (fderiv ℝ (fun y ↦ c • w y j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ c • w y i) x (EuclideanSpace.single j 1)) =
    c * ((1 / 2 : ℝ) *
      (fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1)))
  rw [heq j, heq i, fderiv_const_smul_field, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- Subtraction for `symGrad` at points of differentiability. -/
theorem symGrad_sub {w₁ w₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : DifferentiableAt ℝ w₁ x)
    (h₂ : DifferentiableAt ℝ w₂ x) :
    symGrad (w₁ - w₂) x = symGrad w₁ x - symGrad w₂ x := by
  rw [sub_eq_add_neg, symGrad_add h₁ h₂.neg, symGrad_neg, sub_eq_add_neg]

/-- The Hessian matrix of a `C²` function at `x` is symmetric. -/
theorem hessianMatrix_isSymm {v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) : (hessianMatrix v x).IsSymm := by
  ext i j
  exact secondPartialDeriv_comm hv j i

/-- Trace of the Hessian matrix equals the Laplacian. -/
theorem hessianMatrix_trace (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix v x).trace = Δ v x := by
  rw [Matrix.trace, laplacian_eq_sum_secondPartialDeriv]
  simp [Matrix.diag]

/-- Partial derivatives of a `C^{m+1}` function on an open set are `C^m` there. -/
theorem contDiffOn_partialDeriv {m : WithTop ℕ∞} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s) (hv : ContDiffOn ℝ (m + 1) v s)
    (i : Fin n) : ContDiffOn ℝ m (partialDeriv i v) s :=
  (hv.fderiv_of_isOpen hs le_rfl).clm_apply contDiffOn_const

/-- Partial derivatives of a `C^1` function on an open set are continuous there. -/
theorem continuousOn_partialDeriv {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s) (hv : ContDiffOn ℝ 1 v s)
    (i : Fin n) : ContinuousOn (partialDeriv i v) s :=
  (contDiffOn_partialDeriv (m := 0) hs (by simpa using hv) i).continuousOn

/-- Partial derivatives of a `C^{m+1}` function are `C^m`. -/
theorem contDiff_partialDeriv {m : WithTop ℕ∞} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ (m + 1) v) (i : Fin n) : ContDiff ℝ m (partialDeriv i v) :=
  (hv.fderiv_right le_rfl).clm_apply contDiff_const

/-- Second partial derivatives of a `C^{m+2}` function on an open set are `C^m` there. -/
theorem contDiffOn_secondPartialDeriv {m : WithTop ℕ∞} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s) (hv : ContDiffOn ℝ (m + 2) v s)
    (i j : Fin n) : ContDiffOn ℝ m (secondPartialDeriv i j v) s := by
  have h1 : ContDiffOn ℝ (m + 1) (fderiv ℝ v) s :=
    hv.fderiv_of_isOpen hs (by rw [add_assoc]; exact le_rfl)
  exact ((h1.fderiv_of_isOpen hs le_rfl).clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- Second partial derivatives of a `C^2` function on an open set are continuous there. -/
theorem continuousOn_secondPartialDeriv {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s) (hv : ContDiffOn ℝ 2 v s)
    (i j : Fin n) : ContinuousOn (secondPartialDeriv i j v) s :=
  (contDiffOn_secondPartialDeriv (m := 0) hs (by simpa using hv) i j).continuousOn

/-- Second partial derivatives of a `C^{m+2}` function are `C^m`. -/
theorem contDiff_secondPartialDeriv {m : WithTop ℕ∞} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ (m + 2) v) (i j : Fin n) : ContDiff ℝ m (secondPartialDeriv i j v) := by
  have h1 : ContDiff ℝ (m + 1) (fderiv ℝ v) := hv.fderiv_right (by rw [add_assoc]; exact le_rfl)
  exact ((h1.fderiv_right le_rfl).clm_apply contDiff_const).clm_apply contDiff_const

/-- The topological support of `partialDeriv i v` is contained in `tsupport v`. -/
theorem tsupport_partialDeriv_subset (i : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (partialDeriv i v) ⊆ tsupport v := by
  rw [partialDeriv_def]
  exact tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)

/-- The topological support of `secondPartialDeriv i j v` is contained in `tsupport v`. -/
theorem tsupport_secondPartialDeriv_subset (i j : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (secondPartialDeriv i j v) ⊆ tsupport v := by
  rw [secondPartialDeriv_def]
  refine (tsupport_comp_subset (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j 1)) (by simp) _).trans ?_
  exact (tsupport_fderiv_apply_subset ℝ (f := fderiv ℝ v) (EuclideanSpace.single i 1)).trans
    (tsupport_fderiv_subset ℝ)

end Derivatives

section Sigma2

variable {n : ℕ}

/-- The 2-Hessian operator
`\sigma_2(\nabla^2 v) = \sum_{i, j} (\partial_{ii} v \partial_{jj} v - (\partial_{ij} v)^2)`.
Note that this normalization differs from the elementary symmetric polynomial `S_2` by a factor
of `2`. -/
def sigma2 (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (secondPartialDeriv i i v x * secondPartialDeriv j j v x -
      (secondPartialDeriv i j v x) ^ 2)

/-- Definitional formula for `sigma2`. -/
theorem sigma2_def (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    sigma2 v = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      (secondPartialDeriv i i v x * secondPartialDeriv j j v x -
        (secondPartialDeriv i j v x) ^ 2) := by
  unfold sigma2; rfl

/-- Pointwise evaluation of `sigma2`. -/
theorem sigma2_apply (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sigma2 v x = ∑ i : Fin n, ∑ j : Fin n,
      (secondPartialDeriv i i v x * secondPartialDeriv j j v x -
        (secondPartialDeriv i j v x) ^ 2) := by
  unfold sigma2; rfl

/-- The cofactor tensor `\sigma_2^{ij}(\nabla^2 \phi) = \Delta\phi \, \delta_{ij} -
\partial_{ij}\phi` used in the distributional formulation of `\sigma_2`. -/
def sigma2Coeff (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : ℝ :=
  Δ φ x * (if i = j then 1 else 0) - secondPartialDeriv i j φ x

/-- Definitional formula for `sigma2Coeff`. -/
theorem sigma2Coeff_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sigma2Coeff φ x = fun i j ↦ Δ φ x * (if i = j then 1 else 0) - secondPartialDeriv i j φ x := by
  unfold sigma2Coeff; rfl

/-- Pointwise evaluation of `sigma2Coeff`. -/
theorem sigma2Coeff_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    sigma2Coeff φ x i j = Δ φ x * (if i = j then 1 else 0) - secondPartialDeriv i j φ x := by
  unfold sigma2Coeff; rfl

/-- Symmetry of `sigma2Coeff` for `C²` functions. -/
theorem sigma2Coeff_symm {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (i j : Fin n) :
    sigma2Coeff φ x i j = sigma2Coeff φ x j i := by
  simp only [sigma2Coeff_apply, eq_comm, secondPartialDeriv_comm hφ i j]

/-- Topological support containment for `sigma2Coeff`. -/
theorem tsupport_sigma2Coeff_subset (φ : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n) :
    tsupport (fun x ↦ sigma2Coeff φ x i j) ⊆ tsupport φ := by
  rw [show (fun x ↦ sigma2Coeff φ x i j) = fun x ↦
      Δ φ x * (if i = j then 1 else 0) - secondPartialDeriv i j φ x by
    ext x; rw [sigma2Coeff_apply]]
  refine (tsupport_sub _ _).trans (Set.union_subset ?_ (tsupport_secondPartialDeriv_subset i j φ))
  exact tsupport_mul_subset_left.trans (TauCeti.tsupport_laplacian_subset φ)

/-- Identity `\sigma_2(\nabla^2 v) = (\Delta v)^2 - \sum_{i,j} (\partial_{ij} v)^2`. -/
theorem sigma2_eq_laplacian_sq_sub_frob_sq (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sigma2 v x = (Δ v x) ^ 2 - ∑ i : Fin n, ∑ j : Fin n, (secondPartialDeriv i j v x) ^ 2 := by
  simp only [sigma2_apply, Finset.sum_sub_distrib, laplacian_eq_sum_secondPartialDeriv, sq]
  congr 1
  rw [Finset.sum_mul_sum]

/-- **Newton's inequality** for `\sigma_2`: for `n > 0`,
`\sigma_2(\nabla^2 v) \le \frac{n - 1}{n} (\Delta v)^2`. -/
theorem sigma2_le_newton (hn : 0 < n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sigma2 v x ≤ ((n : ℝ) - 1) / (n : ℝ) * (Δ v x) ^ 2 := by
  rw [sigma2_eq_laplacian_sq_sub_frob_sq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcs : (Δ v x) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (secondPartialDeriv i i v x) ^ 2 := by
    rw [laplacian_eq_sum_secondPartialDeriv]
    simpa [Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i ↦ secondPartialDeriv i i v x)
  have hdiag : ∑ i : Fin n, (secondPartialDeriv i i v x) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (secondPartialDeriv i j v x) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (secondPartialDeriv i j v x))
      (Finset.mem_univ i)
  have hbound : (Δ v x) ^ 2 / (n : ℝ) ≤
      ∑ i : Fin n, ∑ j : Fin n, (secondPartialDeriv i j v x) ^ 2 :=
    (div_le_iff₀ hn_pos).mpr <| by
      linarith [mul_le_mul_of_nonneg_left hdiag hn_pos.le]
  calc (Δ v x) ^ 2 - ∑ i : Fin n, ∑ j : Fin n, (secondPartialDeriv i j v x) ^ 2
      ≤ (Δ v x) ^ 2 - (Δ v x) ^ 2 / (n : ℝ) := sub_le_sub_left hbound _
    _ = ((n : ℝ) - 1) / (n : ℝ) * (Δ v x) ^ 2 := by field_simp

/-- Harmonic functions satisfy `\sigma_2(\nabla^2 v) \le 0` whenever `n > 0`. -/
theorem sigma2_nonpos_of_laplacian_eq_zero (hn : 0 < n) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : Δ v x = 0) :
    sigma2 v x ≤ 0 := by
  have hnewton := sigma2_le_newton hn v x
  rw [h, zero_pow two_ne_zero, mul_zero] at hnewton
  exact hnewton

/-- Smoothness of the quadratic saddle `x \mapsto c (x_{i_0}^2 - x_{i_1}^2)`. -/
theorem contDiff_quad_diff (c : ℝ) (i₀ i₁ : Fin n) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ c * (x i₀ ^ 2 - x i₁ ^ 2)) := by
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₁) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₁).contDiff
  exact contDiff_const.mul ((h0.pow 2).sub (h1.pow 2))

private lemma secondPartialDeriv_coord_sq (k : Fin n) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    secondPartialDeriv i j (fun y : EuclideanSpace ℝ (Fin n) ↦ y k ^ 2) x =
      if i = k ∧ j = k then 2 else 0 := by
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hp : ∀ y : EuclideanSpace ℝ (Fin n), y k ^ 2 = p y * p y := fun y ↦ sq (p y)
  have hfd1 : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k ^ 2) y = (2 * p y) • p := by
    intro y
    ext w
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ p z * p z)
        (p y • p + p y • p) y := p.hasFDerivAt.mul p.hasFDerivAt
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ z k ^ 2) =
        fun z ↦ p z * p z := funext hp
    rw [hfun, h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k ^ 2)) x =
      ((2 : ℝ) • p).smulRight p := by
    have heq : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k ^ 2) =
        fun y ↦ (2 * p y) • p := funext hfd1
    have h2p : HasFDerivAt (fun y ↦ 2 * p y) ((2 : ℝ) • p) x := by
      simpa using p.hasFDerivAt.const_mul (2 : ℝ)
    rw [heq, (h2p.smul_const p).fderiv]
  rw [secondPartialDeriv_apply, hfd2]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, p]
  have hpi : ∀ a : Fin n, EuclideanSpace.proj (𝕜 := ℝ) k (EuclideanSpace.single a (1 : ℝ)) =
      if a = k then 1 else 0 := fun a ↦ by
    simp [EuclideanSpace.proj, PiLp.single_apply, eq_comm]
  rw [hpi i, hpi j]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

/-- Explicit 2-Hessian evaluation on the quadratic saddle `x \mapsto c (x_{i_0}^2 - x_{i_1}^2)`
for `i₀ ≠ i₁`. -/
theorem sigma2_quad_diff {i₀ i₁ : Fin n} (h : i₀ ≠ i₁) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sigma2 (fun y ↦ c * (y i₀ ^ 2 - y i₁ ^ 2)) x = -8 * c ^ 2 := by
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y i₀ ^ 2
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y i₁ ^ 2
  have hf₀ : ContDiffAt ℝ 2 f₀ x := ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.pow 2).contDiffAt
  have hf₁ : ContDiffAt ℝ 2 f₁ x := ((EuclideanSpace.proj (𝕜 := ℝ) i₁).contDiff.pow 2).contDiffAt
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ c * (y i₀ ^ 2 - y i₁ ^ 2)) =
      c • (f₀ + (-f₁)) := by
    ext y
    simp [f₀, f₁, sub_eq_add_neg]
  have hf₁_neg : ContDiffAt ℝ 2 (-f₁) x := hf₁.neg
  have hsp (i j : Fin n) :
      secondPartialDeriv i j (fun y : EuclideanSpace ℝ (Fin n) ↦ c * (y i₀ ^ 2 - y i₁ ^ 2)) x =
        c * ((if i = i₀ ∧ j = i₀ then 2 else 0) -
          (if i = i₁ ∧ j = i₁ then 2 else 0)) := by
    rw [hfun, secondPartialDeriv_smul, secondPartialDeriv_add i j hf₀ hf₁_neg,
      secondPartialDeriv_neg, secondPartialDeriv_coord_sq i₀, secondPartialDeriv_coord_sq i₁]
    ring
  have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ c * (y i₀ ^ 2 - y i₁ ^ 2)) x = 0 := by
    rw [laplacian_eq_sum_secondPartialDeriv]
    simp_rw [hsp, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hs0 : ∑ i : Fin n, (if i = i₀ ∧ i = i₀ then (2 : ℝ) else 0) = 2 := by
      simp
    have hs1 : ∑ i : Fin n, (if i = i₁ ∧ i = i₁ then (2 : ℝ) else 0) = 2 := by
      simp
    rw [hs0, hs1, sub_self, mul_zero]
  rw [sigma2_eq_laplacian_sq_sub_frob_sq, hΔ, zero_pow two_ne_zero, zero_sub]
  have hfrob : ∑ i : Fin n, ∑ j : Fin n,
      (secondPartialDeriv i j
        (fun y : EuclideanSpace ℝ (Fin n) ↦ c * (y i₀ ^ 2 - y i₁ ^ 2)) x) ^ 2 =
        8 * c ^ 2 := by
    have hterm (i j : Fin n) :
        (secondPartialDeriv i j
          (fun y : EuclideanSpace ℝ (Fin n) ↦ c * (y i₀ ^ 2 - y i₁ ^ 2)) x) ^ 2 =
          (if i = i₀ ∧ j = i₀ then 4 * c ^ 2 else 0) +
            (if i = i₁ ∧ j = i₁ then 4 * c ^ 2 else 0) := by
      rw [hsp i j]
      by_cases h0 : i = i₀ ∧ j = i₀ <;> by_cases h1 : i = i₁ ∧ j = i₁
      · exfalso
        exact h (h0.1.symm.trans h1.1)
      · simp [h0, h]; ring
      · simp [h1, h.symm]; ring
      · simp [h0, h1]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum0 : ∑ i : Fin n, ∑ j : Fin n, (if i = i₀ ∧ j = i₀ then (4 * c ^ 2 : ℝ) else 0) =
        4 * c ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    have hsum1 : ∑ i : Fin n, ∑ j : Fin n, (if i = i₁ ∧ j = i₁ then (4 * c ^ 2 : ℝ) else 0) =
        4 * c ^ 2 := by
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [hsum0, hsum1]
    ring
  rw [hfrob]
  ring

end Sigma2

section VeryWeak

variable {n : ℕ}

/-- A function `v : EuclideanSpace ℝ (Fin n) → ℝ` is a **very weak solution** of
`\sigma_2(\nabla^2 v) = f` on the open domain `\Omega` if `v \in W^{1,2}_{\mathrm{loc}}(\Omega)`
and for every test function `\phi \in C_c^\infty(\Omega)`,
`-\sum_{i,j} \int_\Omega \sigma_2^{ij}(\nabla^2 \phi)\, \partial_i v\, \partial_j v =
\int_\Omega f \phi`. -/
def IsVeryWeakSolution (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
    TauCeti.HasWeakFDerivOn volume Ω v dv ∧
      LocallyIntegrableOn (fun x ↦ (v x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume ∧
      (∀ i : Fin n,
        LocallyIntegrableOn (fun x ↦ (dv x (EuclideanSpace.single i 1)) ^ 2)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume) ∧
      ∀ φ : 𝓓(Ω, ℝ),
        -∑ i : Fin n, ∑ j : Fin n,
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              sigma2Coeff φ x i j * (dv x (EuclideanSpace.single i 1)) *
                (dv x (EuclideanSpace.single j 1)) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x

/-- Characterization of `IsVeryWeakSolution`. -/
theorem isVeryWeakSolution_iff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsVeryWeakSolution Ω f v ↔
      ∃ dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        TauCeti.HasWeakFDerivOn volume Ω v dv ∧
          LocallyIntegrableOn (fun x ↦ (v x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume ∧
          (∀ i : Fin n,
            LocallyIntegrableOn (fun x ↦ (dv x (EuclideanSpace.single i 1)) ^ 2)
              (Ω : Set (EuclideanSpace ℝ (Fin n))) volume) ∧
          ∀ φ : 𝓓(Ω, ℝ),
            -∑ i : Fin n, ∑ j : Fin n,
                ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                  sigma2Coeff φ x i j * (dv x (EuclideanSpace.single i 1)) *
                    (dv x (EuclideanSpace.single j 1)) =
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x := by
  rw [IsVeryWeakSolution]

/-- For a `C^1(\Omega)` function, `IsVeryWeakSolution` is equivalent to the distributional
identity written in terms of the classical partial derivatives `partialDeriv`. -/
theorem isVeryWeakSolution_iff_of_contDiffOn_one {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 1 v (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsVeryWeakSolution Ω f v ↔
      ∀ φ : 𝓓(Ω, ℝ),
        -∑ i : Fin n, ∑ j : Fin n,
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x := by
  have hv_diff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ v x :=
    fun x hx ↦ (hv.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hfd_cont : ContinuousOn (fderiv ℝ v) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    hv.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hweak : TauCeti.HasWeakFDerivOn volume Ω v (fderiv ℝ v) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hfd_cont.locallyIntegrableOn Ω.isOpen.measurableSet) hv_diff
  constructor
  · rintro ⟨dv, hdv, _, _, hid⟩ φ
    have hae : dv =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fderiv ℝ v :=
      hdv.ae_eq_fderiv (hfd_cont.locallyIntegrableOn Ω.isOpen.measurableSet) hv_diff
    rw [← hid φ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hae] with x hx hxΩ
    rw [hx hxΩ, partialDeriv_apply, partialDeriv_apply]
  · intro hid
    refine ⟨fderiv ℝ v, hweak, ?_, ?_, ?_⟩
    · exact (hv.continuousOn.pow 2).locallyIntegrableOn Ω.isOpen.measurableSet
    · intro i
      exact ((continuousOn_partialDeriv Ω.isOpen hv i).pow 2).locallyIntegrableOn
        Ω.isOpen.measurableSet
    · intro φ
      simpa only [partialDeriv_apply] using hid φ

/-- A `C^1(\Omega)` function satisfying the distributional identity with classical partial
derivatives is a very weak solution. -/
theorem isVeryWeakSolution_of_contDiffOn_one {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 1 v (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (h : ∀ φ : 𝓓(Ω, ℝ),
      -∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x) :
    IsVeryWeakSolution Ω f v :=
  (isVeryWeakSolution_iff_of_contDiffOn_one hv).mpr h

/-- A very weak solution of the Dirichlet problem `\sigma_2(\nabla^2 v) = f` in `\Omega`,
`v = g` on `\partial\Omega`. -/
def IsVeryWeakDirichletSolution (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f g v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsVeryWeakSolution Ω f v ∧
    ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    Set.EqOn v g (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))

/-- Characterization of `IsVeryWeakDirichletSolution`. -/
theorem isVeryWeakDirichletSolution_iff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f g v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsVeryWeakDirichletSolution Ω f g v ↔
      IsVeryWeakSolution Ω f v ∧
        ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        Set.EqOn v g (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [IsVeryWeakDirichletSolution]

/-- `C^{1,\alpha}(\overline{\Omega})` regularity of a scalar function `v` on a domain `\Omega`:
`v` is continuous on `\overline{\Omega}`, `C^1` on `\Omega` with uniformly continuous Fréchet
derivative on `\Omega`, uniformly bounded with uniformly bounded derivative on `\Omega`, and its
Fréchet derivative is `\alpha`-Hölder on `\Omega`. -/
def IsC1AlphaOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn v (closure Ω) ∧
    ContDiffOn ℝ 1 v Ω ∧
    UniformContinuousOn (fderiv ℝ v) Ω ∧
    (∃ M : ℝ, ∀ x ∈ Ω, |v x| ≤ M ∧ ‖fderiv ℝ v x‖ ≤ M) ∧
    ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ v) Ω

/-- Characterization of `IsC1AlphaOn`. -/
theorem isC1AlphaOn_iff (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC1AlphaOn Ω α v ↔
      ContinuousOn v (closure Ω) ∧
        ContDiffOn ℝ 1 v Ω ∧
        UniformContinuousOn (fderiv ℝ v) Ω ∧
        (∃ M : ℝ, ∀ x ∈ Ω, |v x| ≤ M ∧ ‖fderiv ℝ v x‖ ≤ M) ∧
        ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ v) Ω := by
  rw [IsC1AlphaOn]

/-- `C^{1,\alpha}(\overline{\Omega})` regularity of a vector field `w` on a domain `\Omega`:
`w` is continuous on `\overline{\Omega}`, `C^1` on `\Omega` with uniformly continuous Fréchet
derivative on `\Omega`, uniformly bounded with uniformly bounded derivative on `\Omega`, and its
Fréchet derivative is `\alpha`-Hölder on `\Omega`. -/
def IsC1AlphaVecOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn w (closure Ω) ∧
    ContDiffOn ℝ 1 w Ω ∧
    UniformContinuousOn (fderiv ℝ w) Ω ∧
    (∃ M : ℝ, ∀ x ∈ Ω, ‖w x‖ ≤ M ∧ ‖fderiv ℝ w x‖ ≤ M) ∧
    ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ w) Ω

/-- Characterization of `IsC1AlphaVecOn`. -/
theorem isC1AlphaVecOn_iff (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0)
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsC1AlphaVecOn Ω α w ↔
      ContinuousOn w (closure Ω) ∧
        ContDiffOn ℝ 1 w Ω ∧
        UniformContinuousOn (fderiv ℝ w) Ω ∧
        (∃ M : ℝ, ∀ x ∈ Ω, ‖w x‖ ≤ M ∧ ‖fderiv ℝ w x‖ ≤ M) ∧
        ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ w) Ω := by
  rw [IsC1AlphaVecOn]

/-- `C^{2,\alpha}(\overline{\Omega})` regularity of a scalar function `g` on a domain `\Omega`:
`g` is continuous on `\overline{\Omega}`, `C^2` on `\Omega` with uniformly continuous second
Fréchet derivative on `\Omega`, uniformly bounded together with its first and second derivatives
on `\Omega`, and its second Fréchet derivative is `\alpha`-Hölder on `\Omega`. -/
def IsC2AlphaOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn g (closure Ω) ∧
    ContDiffOn ℝ 2 g Ω ∧
    UniformContinuousOn (iteratedFDeriv ℝ 2 g) Ω ∧
    (∃ M : ℝ, ∀ x ∈ Ω, |g x| ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ M) ∧
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 g) Ω

/-- Characterization of `IsC2AlphaOn`. -/
theorem isC2AlphaOn_iff (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC2AlphaOn Ω α g ↔
      ContinuousOn g (closure Ω) ∧
        ContDiffOn ℝ 2 g Ω ∧
        UniformContinuousOn (iteratedFDeriv ℝ 2 g) Ω ∧
        (∃ M : ℝ, ∀ x ∈ Ω, |g x| ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ M) ∧
        ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 g) Ω := by
  rw [IsC2AlphaOn]

end VeryWeak

end Papers.arxiv_2403_09356

end
