module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Waqas Bin Hamed, Hans De
   Sterck, "Sum-of-norms regularized Nonnegative Matrix Factorization", arXiv:2407.00706 (v2),
   https://arxiv.org/abs/2407.00706v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2407_00706.Defs
public import Papers.arxiv_2407_00706.ProximalAverage

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BCD Algorithm, Proximal Average W-Update, and Rank-1 / Synthetic Analysis

Formalization of Sections 3, 4.2, and 5 of Ang, Bin Hamed, and De Sterck:
the block coordinate descent (`BCD`) framework (`Algorithm 1`), the simplex-constrained
$\mathbf{H}$-subproblem and multicollinearity singularity (`Section 3`), the column-wise
$\mathbf{W}$-subproblem and closed-form proximal-average update (`Section 4.2`, `Algorithm 3`),
the rank-1 Perron–Frobenius leading-eigenvector characterization (`Proposition 1`), and the
rank-3 / nonnegative-rank-4 synthetic matrix $\mathbf{Z}$ (`Section 5.1.1`). All results are
proved under standard Lean axioms.

## Main declarations

- `toEuclidean`, `fromEuclidean`: conversions between coordinate functions `d → ℝ` and
  `EuclideanSpace ℝ d`.
- `half_norm_sq_mulVec_sub_eq`, `hSubproblemGrad`, `hasGradientAt_half_norm_sq_mulVec_sub`:
  quadratic expansion and exact Euclidean gradient of the $\mathbf{H}$-subproblem least-squares
  objective (Eq. (3)).
- `hSubproblemColStep`, `hSubproblemStep`, `hSubproblemStep_colVec_eq`,
  `hasSimplexCols_hSubproblemStep`: column-wise and matrix projected gradient step on $\Delta^r$
  (Eq. (4)).
- `not_isUnit_transpose_mul_self_of_col_eq`: singularity of $\mathbf{W}^\top\mathbf{W}$ when
  $\mathbf{W}$ has duplicate columns (`Section 3`, line 715).
- `colResidual`, `mul_sub_eq_outerProd_sub_colResidual`, `half_frobeniusNormSq_sub_eq_col`,
  `wSubproblem_grad_step_eq`: rank-1 column residual decomposition and smooth gradient step
  simplification for the $\mathbf{W}$-subproblem (`Section 4.2`, Eq. (6)).
- `proxAvgWColUpdate`, `proxAvgWColUpdate_eq_weighted_proxOp`, `proxAvgWUpdate`,
  `bcdSonNmfStep`, `hasSimplexCols_bcdSonNmfStep`: closed-form proximal average column update
  (`Algorithm 3`) and full BCD iteration (`Algorithm 1`).
- `mul_transpose_eq_rankOne_of_rankOne_nmf`, `mul_transpose_mulVec_leading_eigenvector`,
  `rayleigh_mul_transpose_le_frobeniusNormSq`, `leading_eigenvector_mul_transpose_eq_smul`,
  `leading_eigenvector_mul_transpose_eq_self`: rank-1 NMF leading-eigenvector theorem
  (`Proposition 1`).
- `syntheticZ`, `syntheticZ_nonneg`, `syntheticZ_rank_eq_three`,
  `syntheticZ_nonnegRank_eq_four`: $4 \times 4$ synthetic matrix $\mathbf{Z}$ with
  $\mathrm{rank}(\mathbf{Z}) = 3 < 4 = \mathrm{rank}_+(\mathbf{Z})$ (`Section 5.1.1`).

## Source correspondence

- `main.tex` (`arXiv:2407.00706v2`):
  - Section 3, Algorithm 1,
    Eqs. (2)–(4): `half_norm_sq_mulVec_sub_eq`,
    `hSubproblemGrad`, `hasGradientAt_half_norm_sq_mulVec_sub`, `hSubproblemColStep`,
    `hSubproblemStep`, `hSubproblemStep_colVec_eq`, `hasSimplexCols_hSubproblemStep`,
    `not_isUnit_transpose_mul_self_of_col_eq`.
  - Section 4.2, Eq. (6), Algorithm 3: `colResidual`,
    `mul_sub_eq_outerProd_sub_colResidual`,
    `half_frobeniusNormSq_sub_eq_col`, `wSubproblem_grad_step_eq`, `proxAvgWColUpdate`,
    `proxAvgWColUpdate_eq_weighted_proxOp`, `proxAvgWUpdate`, `bcdSonNmfStep`.
  - Section 5.1.1: `syntheticZ`, `syntheticZ_nonneg`,
    `syntheticZ_rank_eq_three`, `syntheticZ_nonnegRank_eq_four`.
  - Section 5.1.3, Proposition 1:
    `mul_transpose_eq_rankOne_of_rankOne_nmf`, `mul_transpose_mulVec_leading_eigenvector`,
    `rayleigh_mul_transpose_le_frobeniusNormSq`, `leading_eigenvector_mul_transpose_eq_smul`,
    `leading_eigenvector_mul_transpose_eq_self`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2407_00706

/-! ### Euclidean Coordinate Conversions -/

/-- Embed a coordinate function `d → ℝ` into `EuclideanSpace ℝ d`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toEuclidean {d : Type*} (v : d → ℝ) : EuclideanSpace ℝ d :=
  WithLp.toLp 2 v

theorem toEuclidean_def {d : Type*} (v : d → ℝ) :
    toEuclidean v = WithLp.toLp 2 v := rfl

@[simp, grind =]
theorem toEuclidean_apply {d : Type*} (v : d → ℝ) (i : d) :
    toEuclidean v i = v i := rfl

/-- Extract the underlying coordinate function `d → ℝ` from a vector in `EuclideanSpace ℝ d`. -/
@[expose, nolint defsWithUnderscore]
def fromEuclidean {d : Type*} (v : EuclideanSpace ℝ d) : d → ℝ :=
  v.ofLp

theorem fromEuclidean_def {d : Type*} (v : EuclideanSpace ℝ d) :
    fromEuclidean v = v.ofLp := rfl

@[simp, grind =]
theorem fromEuclidean_apply {d : Type*} (v : EuclideanSpace ℝ d) (i : d) :
    fromEuclidean v i = v i := rfl

@[simp]
theorem toEuclidean_ofLp {d : Type*} (v : EuclideanSpace ℝ d) :
    toEuclidean v.ofLp = v := rfl

@[simp]
theorem ofLp_toEuclidean {d : Type*} (v : d → ℝ) :
    (toEuclidean v).ofLp = v := rfl

private lemma inner_toEuclidean_eq_sum {d : Type*} [Fintype d]
    (u v : EuclideanSpace ℝ d) :
    inner ℝ u v = ∑ i : d, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma norm_sq_euclidean_eq_sum {d : Type*} [Fintype d]
    (u : EuclideanSpace ℝ d) :
    ‖u‖ ^ 2 = ∑ i : d, (u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-! ### Section 3: BCD Framework, H-Subproblem, and Multicollinearity -/

private lemma inner_mulVec_eq_inner_transpose_mulVec {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (x : EuclideanSpace ℝ r) (y : EuclideanSpace ℝ d) :
    inner ℝ (toEuclidean (W *ᵥ x.ofLp)) y =
      inner ℝ (toEuclidean (Wᵀ *ᵥ y.ofLp)) x := by
  rw [inner_toEuclidean_eq_sum, inner_toEuclidean_eq_sum]
  simp only [toEuclidean_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma norm_sq_mulVec_eq_inner_gram {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (x : EuclideanSpace ℝ r) :
    ‖toEuclidean (W *ᵥ x.ofLp)‖ ^ 2 =
      inner ℝ (toEuclidean ((Wᵀ * W) *ᵥ x.ofLp)) x := by
  rw [← real_inner_self_eq_norm_sq, inner_mulVec_eq_inner_transpose_mulVec,
    ofLp_toEuclidean, Matrix.mulVec_mulVec]

/-- Quadratic expansion of the column-wise $\mathbf{H}$-subproblem objective
(Eq. (3), line 666):
$$\frac{1}{2}\|\mathbf{W}\mathbf{x} - \mathbf{m}\|_2^2 =
\frac{1}{2}\langle \mathbf{W}^\top\mathbf{W}\mathbf{x}, \mathbf{x}\rangle -
\langle \mathbf{W}^\top\mathbf{m}, \mathbf{x}\rangle + \frac{1}{2}\|\mathbf{m}\|_2^2.$$ -/
theorem half_norm_sq_mulVec_sub_eq {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (m : EuclideanSpace ℝ d) (x : EuclideanSpace ℝ r) :
    (1 / 2 : ℝ) * ‖toEuclidean (W *ᵥ x.ofLp) - m‖ ^ 2 =
      (1 / 2 : ℝ) * inner ℝ (toEuclidean ((Wᵀ * W) *ᵥ x.ofLp)) x -
        inner ℝ (toEuclidean (Wᵀ *ᵥ m.ofLp)) x +
        (1 / 2 : ℝ) * ‖m‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sq_mulVec_eq_inner_gram, inner_mulVec_eq_inner_transpose_mulVec W x m]
  ring

/-- Euclidean gradient
$\nabla_{\mathbf{x}}\bigl(\frac{1}{2}\|\mathbf{W}\mathbf{x} - \mathbf{m}\|_2^2\bigr)
= \mathbf{W}^\top\mathbf{W}\mathbf{x} - \mathbf{W}^\top\mathbf{m}$ of the $\mathbf{H}$-subproblem
least-squares objective (Eq. (4)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def hSubproblemGrad {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (m : EuclideanSpace ℝ d) (x : EuclideanSpace ℝ r) :
    EuclideanSpace ℝ r :=
  toEuclidean ((Wᵀ * W) *ᵥ x.ofLp - Wᵀ *ᵥ m.ofLp)

theorem hSubproblemGrad_def {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (m : EuclideanSpace ℝ d) (x : EuclideanSpace ℝ r) :
    hSubproblemGrad W m x = toEuclidean ((Wᵀ * W) *ᵥ x.ofLp - Wᵀ *ᵥ m.ofLp) := rfl

@[simp, grind =]
theorem hSubproblemGrad_apply {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (m : EuclideanSpace ℝ d) (x : EuclideanSpace ℝ r) (k : r) :
    hSubproblemGrad W m x k = ((Wᵀ * W) *ᵥ x.ofLp - Wᵀ *ᵥ m.ofLp) k := rfl

private noncomputable def mulVecCLM {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) : EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ toEuclidean (W *ᵥ x.ofLp)
      map_add' := fun x y ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        ext i
        simp [Matrix.mulVec_smul] }

/-- Exact Fréchet gradient certificate for the $\mathbf{H}$-subproblem least-squares objective:
$\nabla_{\mathbf{x}}\bigl(\frac{1}{2}\|\mathbf{W}\mathbf{x} - \mathbf{m}\|_2^2\bigr) =
\mathbf{W}^\top\mathbf{W}\mathbf{x} - \mathbf{W}^\top\mathbf{m}$. -/
theorem hasGradientAt_half_norm_sq_mulVec_sub {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (m : EuclideanSpace ℝ d) (x : EuclideanSpace ℝ r) :
    HasGradientAt
      (fun u : EuclideanSpace ℝ r ↦ (1 / 2 : ℝ) * ‖toEuclidean (W *ᵥ u.ofLp) - m‖ ^ 2)
      (hSubproblemGrad W m x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let A : EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ d := mulVecCLM W
  have haff : HasFDerivAt (fun u : EuclideanSpace ℝ r ↦ A u - m) A x :=
    A.hasFDerivAt.sub_const m
  have hsq : HasFDerivAt
      (fun u : EuclideanSpace ℝ r ↦ (1 / 2 : ℝ) * ‖A u - m‖ ^ 2)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (A x - m, A x - m)).comp (A.prod A))) x := by
    have h1 := (haff.inner ℝ haff).const_mul (1 / 2 : ℝ)
    simpa only [real_inner_self_eq_norm_sq] using h1
  refine hsq.congr_fderiv ?_
  ext v
  change (1 / 2 : ℝ) * (inner ℝ (A x - m) (A v) + inner ℝ (A v) (A x - m)) =
    inner ℝ (hSubproblemGrad W m x) v
  have hAv : A v = toEuclidean (W *ᵥ v.ofLp) := rfl
  have hAx : A x = toEuclidean (W *ᵥ x.ofLp) := rfl
  rw [hAv, hAx]
  have hid : inner ℝ (toEuclidean (W *ᵥ v.ofLp)) (toEuclidean (W *ᵥ x.ofLp) - m) =
      inner ℝ (hSubproblemGrad W m x) v := by
    rw [inner_sub_right,
      inner_mulVec_eq_inner_transpose_mulVec W v (toEuclidean (W *ᵥ x.ofLp)),
      inner_mulVec_eq_inner_transpose_mulVec W v m, ← inner_sub_left]
    congr 1
    ext k
    simp only [PiLp.sub_apply, hSubproblemGrad_apply, ofLp_toEuclidean, Pi.sub_apply,
      Matrix.mulVec_mulVec]
  rw [real_inner_comm, hid]
  ring

/-- One projected gradient step on the unit sub-simplex $\Delta^r$ for a single column of
$\mathbf{H}$ (Eq. (4)):
$\mathrm{proj}_{\Delta^r}\bigl(\mathbf{x} - \frac{1}{L}(\mathbf{W}^\top\mathbf{W}\mathbf{x} -
\mathbf{W}^\top\mathbf{m})\bigr)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hSubproblemColStep {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (m : EuclideanSpace ℝ d) (L : ℝ) (x : EuclideanSpace ℝ r) :
    EuclideanSpace ℝ r :=
  projSubSimplex (x - (1 / L) • hSubproblemGrad W m x)

theorem hSubproblemColStep_def {d r : Type*} [Fintype d] [Fintype r]
    (W : Matrix d r ℝ) (m : EuclideanSpace ℝ d) (L : ℝ) (x : EuclideanSpace ℝ r) :
    hSubproblemColStep W m L x = projSubSimplex (x - (1 / L) • hSubproblemGrad W m x) := rfl

/-- Parallel matrix projected gradient step on $\mathbf{H}$ (Algorithm 1 & Section 3, line 689):
$\mathbf{H}^+ = \mathrm{proj}_{\Delta^r}(\mathbf{Q}\mathbf{H} + \mathbf{R})$ with
$\mathbf{Q} = \mathbf{I}_r - \frac{1}{L}\mathbf{W}^\top\mathbf{W}$ and
$\mathbf{R} = \frac{1}{L}\mathbf{W}^\top\mathbf{M}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hSubproblemStep {d r n : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    (W : Matrix d r ℝ) (M : Matrix d n ℝ) (L : ℝ) (H : Matrix r n ℝ) : Matrix r n ℝ :=
  let Q : Matrix r r ℝ := 1 - (1 / L) • (Wᵀ * W)
  let R : Matrix r n ℝ := (1 / L) • (Wᵀ * M)
  Matrix.of fun i j ↦ projSubSimplex (colVec (Q * H + R) j) i

theorem hSubproblemStep_def {d r n : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    (W : Matrix d r ℝ) (M : Matrix d n ℝ) (L : ℝ) (H : Matrix r n ℝ) :
    hSubproblemStep W M L H =
      let Q : Matrix r r ℝ := 1 - (1 / L) • (Wᵀ * W)
      let R : Matrix r n ℝ := (1 / L) • (Wᵀ * M)
      Matrix.of fun i j ↦ projSubSimplex (colVec (Q * H + R) j) i := rfl

/-- Column-by-column equivalence between the matrix update `hSubproblemStep` (line 689) and the
vector update `hSubproblemColStep` (Eq. (4)). -/
theorem hSubproblemStep_colVec_eq {d r n : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    (W : Matrix d r ℝ) (M : Matrix d n ℝ) (L : ℝ) (H : Matrix r n ℝ) (j : n) :
    colVec (hSubproblemStep W M L H) j =
      hSubproblemColStep W (colVec M j) L (colVec H j) := by
  rw [hSubproblemStep_def, hSubproblemColStep_def]
  dsimp only
  ext i
  rw [colVec_apply, Matrix.of_apply]
  refine congrFun (congrArg (fun z : EuclideanSpace ℝ r ↦ z.ofLp) (congrArg projSubSimplex ?_)) i
  ext k
  simp only [colVec_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    hSubproblemGrad_apply, Pi.sub_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  ring

/-- Every column of `hSubproblemStep W M L H` lies in the unit sub-simplex $\Delta^r$. -/
theorem hasSimplexCols_hSubproblemStep {d r n : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    (W : Matrix d r ℝ) (M : Matrix d n ℝ) (L : ℝ) (H : Matrix r n ℝ) :
    HasSimplexCols (hSubproblemStep W M L H) := by
  intro j
  rw [hSubproblemStep_colVec_eq]
  exact projSubSimplex_mem _

/-- Multicollinearity singularity (`Section 3`, line 715): if $\mathbf{W}$ has two identical
columns $\mathbf{w}_i = \mathbf{w}_j$ ($i \ne j$), then $\mathbf{W}^\top\mathbf{W}$ is not
invertible (`¬ IsUnit (Wᵀ * W)`), as $\mathbf{e}_i - \mathbf{e}_j \ne \mathbf{0}$ lies in
$\ker(\mathbf{W}^\top\mathbf{W})$. -/
theorem not_isUnit_transpose_mul_self_of_col_eq {d r : Type*}
    [Fintype d] [Fintype r] [DecidableEq r]
    {W : Matrix d r ℝ} {i j : r} (hij : i ≠ j) (hcol : colVec W i = colVec W j) :
    ¬ IsUnit (Wᵀ * W) := by
  intro hunit
  rcases hunit with ⟨u, hu⟩
  let v : r → ℝ := Pi.single i 1 - Pi.single j 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hvi := congrFun hv0 i
    simp [v, hij] at hvi
  have hWv : W *ᵥ v = 0 := by
    ext k
    simp only [v, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.single_apply, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.zero_apply]
    have hk := congrFun (congrArg WithLp.ofLp hcol) k
    simpa [colVec_apply] using sub_eq_zero.mpr hk
  have hWtWv : (Wᵀ * W) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hWv, Matrix.mulVec_zero]
  have hv0 : v = 0 := by
    calc v = (1 : Matrix r r ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((↑u⁻¹ : Matrix r r ℝ) * (↑u : Matrix r r ℝ)) *ᵥ v := by rw [Units.inv_mul]
      _ = (↑u⁻¹ : Matrix r r ℝ) *ᵥ ((Wᵀ * W) *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hu]
      _ = (↑u⁻¹ : Matrix r r ℝ) *ᵥ 0 := by rw [hWtWv]
      _ = 0 := Matrix.mulVec_zero _
  exact hv_ne hv0

/-! ### Section 4.2: Column-Wise W-Subproblem and Proximal Average Update -/

/-- Rank-1 deflated residual matrix
$\mathbf{M}_j = \mathbf{M} - \mathbf{W}\mathbf{H} + \mathbf{w}_j \mathbf{h}^j$
used in the column-wise $\mathbf{W}$-subproblem (`Section 4.2`, line 781). -/
@[expose, nolint defsWithUnderscore]
noncomputable def colResidual {d r n : Type*} [Fintype r]
    (M : Matrix d n ℝ) (W : Matrix d r ℝ) (H : Matrix r n ℝ) (j : r) : Matrix d n ℝ :=
  M - W * H + outerProd (colVec W j) (rowVec H j)

theorem colResidual_def {d r n : Type*} [Fintype r]
    (M : Matrix d n ℝ) (W : Matrix d r ℝ) (H : Matrix r n ℝ) (j : r) :
    colResidual M W H j = M - W * H + outerProd (colVec W j) (rowVec H j) := rfl

@[simp, grind =]
theorem colResidual_apply {d r n : Type*} [Fintype r]
    (M : Matrix d n ℝ) (W : Matrix d r ℝ) (H : Matrix r n ℝ) (j : r) (i : d) (k : n) :
    colResidual M W H j i k = M i k - (W * H) i k + W i j * H j k := rfl

/-- Decomposition $\mathbf{W}\mathbf{H} - \mathbf{M} = \mathbf{w}_j\mathbf{h}^j - \mathbf{M}_j$. -/
theorem mul_sub_eq_outerProd_sub_colResidual {d r n : Type*} [Fintype r]
    (M : Matrix d n ℝ) (W : Matrix d r ℝ) (H : Matrix r n ℝ) (j : r) :
    W * H - M = outerProd (colVec W j) (rowVec H j) - colResidual M W H j := by
  ext i k
  simp only [colResidual_apply, outerProd_apply, colVec_apply, rowVec_apply, Matrix.sub_apply]
  ring

/-- Quadratic column decomposition of the Frobenius data-fidelity term
(Eq. (6), line 786):
$$\frac{1}{2}\|\mathbf{W}\mathbf{H} - \mathbf{M}\|_F^2 =
\frac{\|\mathbf{h}^j\|_2^2}{2}\|\mathbf{w}_j\|_2^2 -
\langle \mathbf{M}_j \mathbf{h}^{j\top}, \mathbf{w}_j \rangle +
\frac{1}{2}\|\mathbf{M}_j\|_F^2.$$ -/
theorem half_frobeniusNormSq_sub_eq_col {d r n : Type*} [Fintype d] [Fintype r] [Fintype n]
    (M : Matrix d n ℝ) (W : Matrix d r ℝ) (H : Matrix r n ℝ) (j : r) :
    (1 / 2 : ℝ) * frobeniusNormSq (W * H - M) =
      (‖rowVec H j‖ ^ 2 / 2) * ‖colVec W j‖ ^ 2 -
        inner ℝ (toEuclidean (colResidual M W H j *ᵥ (rowVec H j).ofLp)) (colVec W j) +
        (1 / 2 : ℝ) * frobeniusNormSq (colResidual M W H j) := by
  rw [mul_sub_eq_outerProd_sub_colResidual M W H j, frobeniusNormSq_def, frobeniusNormSq_def,
    norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum, inner_toEuclidean_eq_sum]
  simp only [Matrix.sub_apply, outerProd_apply, colVec_apply, rowVec_apply, toEuclidean_apply,
    Matrix.mulVec, dotProduct]
  have hsum :
      ∑ i : d, ∑ k : n, (W i j * H j k - colResidual M W H j i k) ^ 2 =
        (∑ k : n, (H j k) ^ 2) * (∑ i : d, (W i j) ^ 2) -
          2 * (∑ i : d, (∑ k : n, colResidual M W H j i k * H j k) * W i j) +
          ∑ i : d, ∑ k : n, (colResidual M W H j i k) ^ 2 := by
    have hexp :
        ∑ i : d, ∑ k : n, (W i j * H j k - colResidual M W H j i k) ^ 2 =
          (∑ i : d, ∑ k : n, (W i j) ^ 2 * (H j k) ^ 2) -
            2 * (∑ i : d, ∑ k : n, (colResidual M W H j i k * H j k) * W i j) +
            ∑ i : d, ∑ k : n, (colResidual M W H j i k) ^ 2 := by
      have hpoint :
          ∑ i : d, ∑ k : n, (W i j * H j k - colResidual M W H j i k) ^ 2 =
            ∑ i : d, ∑ k : n,
              ((W i j) ^ 2 * (H j k) ^ 2 -
                2 * ((colResidual M W H j i k * H j k) * W i j) +
                (colResidual M W H j i k) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpoint]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 2
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
    rw [hexp]
    congr 1
    congr 1
    · conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [Finset.sum_mul]
  rw [hsum]
  ring

/-- Smooth gradient step simplification for the scaled column-wise $\mathbf{W}$-subproblem
(`Section 4.2`, line 899): for $\sigma > 0$, $\|\mathbf{h}^j\|_2 > 0$,
$L_j = \|\mathbf{h}^j\|_2^2 / \sigma$, and
$\nabla\phi(\mathbf{w}) = \frac{\|\mathbf{h}^j\|_2^2}{\sigma}\mathbf{w} -
\frac{1}{\sigma}\mathbf{M}_j\mathbf{h}^{j\top}$, the gradient step collapses to
$\overline{\mathbf{w}} = \mathbf{w} - \frac{1}{L_j}\nabla\phi(\mathbf{w}) =
\frac{1}{\|\mathbf{h}^j\|_2^2}\mathbf{M}_j\mathbf{h}^{j\top}$. -/
theorem wSubproblem_grad_step_eq {d r n : Type*} [Fintype r] [Fintype n]
    (M : Matrix d n ℝ) (W : Matrix d r ℝ) (H : Matrix r n ℝ) {sigma : ℝ} (hsigma : 0 < sigma)
    {j : r} (hh : 0 < ‖rowVec H j‖) (w : EuclideanSpace ℝ d) :
    let L_j : ℝ := ‖rowVec H j‖ ^ 2 / sigma
    let gradPhi : EuclideanSpace ℝ d → EuclideanSpace ℝ d := fun u ↦
      (‖rowVec H j‖ ^ 2 / sigma) • u -
        (1 / sigma) • toEuclidean (colResidual M W H j *ᵥ (rowVec H j).ofLp)
    w - (1 / L_j) • gradPhi w =
      (1 / ‖rowVec H j‖ ^ 2) • toEuclidean (colResidual M W H j *ᵥ (rowVec H j).ofLp) := by
  dsimp only
  have hh2 : ‖rowVec H j‖ ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hs : sigma ≠ 0 := hsigma.ne'
  ext k
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hh2, hs]
  ring

/-- Closed-form proximal-average column update for column $j$ of $\mathbf{W}$
(`Algorithm 3`, lines 961–975):
$$\mathbf{w}_j^+ =
\sum_{i \ne j} \frac{\lambda}{\sigma}
  \Bigl(\overline{\mathbf{w}} - \frac{\overline{\mathbf{w}} - \mathbf{w}_i}
    {\max\{1, \|\overline{\mathbf{w}} - \mathbf{w}_i\|_2 / (\lambda / \|\mathbf{h}^j\|_2^2)\}}\Bigr)
+ \frac{\gamma}{\sigma}\,\mathrm{median}\Bigl(\overline{\mathbf{w}} +
    \frac{\gamma}{\|\mathbf{h}^j\|_2^2}\mathbf{1}, \mathbf{0}, \overline{\mathbf{w}}\Bigr),$$
where $\overline{\mathbf{w}} = \frac{1}{\|\mathbf{h}^j\|_2^2}\mathbf{M}_j\mathbf{h}^{j\top}$
and $\sigma = (r - 1)\lambda + \gamma$. -/
@[nolint defsWithUnderscore]
noncomputable def proxAvgWColUpdate {m r n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (lam gamma : ℝ) (j : Fin r) :
    EuclideanSpace ℝ (Fin m) :=
  let hNormSq : ℝ := ‖rowVec H j‖ ^ 2
  let wBar : EuclideanSpace ℝ (Fin m) :=
    (1 / hNormSq) • toEuclidean (colResidual M W H j *ᵥ (rowVec H j).ofLp)
  let sigma : ℝ := ((r - 1 : ℕ) : ℝ) * lam + gamma
  let muSon : ℝ := lam / hNormSq
  let muNeg : ℝ := gamma / hNormSq
  (∑ i ∈ Finset.univ.erase j,
    (lam / sigma) •
      (wBar - (1 / max 1 (‖wBar - colVec W i‖ / muSon)) • (wBar - colVec W i))) +
  (gamma / sigma) •
    WithLp.toLp 2 (fun k : Fin m ↦ realMedian (wBar k + muNeg) 0 (wBar k))

/-- Equivalence of `proxAvgWColUpdate` (`Algorithm 3`, lines 965–975) with the weighted sum of
proximal operators
$\mathrm{P}_{(\lambda/\sigma)\|\cdot - \mathbf{w}_i\|_2}^{1/L_j}(\overline{\mathbf{w}})$
and $\mathrm{P}_{(\gamma/\sigma)\|\max\{-\cdot,\mathbf{0}\}\|_1}^{1/L_j}(\overline{\mathbf{w}})$
via Lemmas 5–7 (`proxOp_smul`, `proxOp_norm_sub`, `proxOp_negPartL1_eq_median`). -/
theorem proxAvgWColUpdate_eq_weighted_proxOp {m r n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma)
    {j : Fin r} (hh : 0 < ‖rowVec H j‖) :
    let hNormSq : ℝ := ‖rowVec H j‖ ^ 2
    let wBar : EuclideanSpace ℝ (Fin m) :=
      (1 / hNormSq) • toEuclidean (colResidual M W H j *ᵥ (rowVec H j).ofLp)
    let sigma : ℝ := ((r - 1 : ℕ) : ℝ) * lam + gamma
    let L_j : ℝ := hNormSq / sigma
    proxAvgWColUpdate M W H lam gamma j =
      (∑ i ∈ Finset.univ.erase j,
        (lam / sigma) •
          proxOp (fun x ↦ (((lam / sigma) * ‖x - colVec W i‖ : ℝ) : EReal)) (1 / L_j) wBar) +
      (gamma / sigma) •
        proxOp (fun x ↦ (((gamma / sigma) * negPartL1 x : ℝ) : EReal)) (1 / L_j) wBar := by
  dsimp only [proxAvgWColUpdate]
  set hNormSq : ℝ := ‖rowVec H j‖ ^ 2
  set wBar : EuclideanSpace ℝ (Fin m) :=
    (1 / hNormSq) • toEuclidean (colResidual M W H j *ᵥ (rowVec H j).ofLp)
  set sigma : ℝ := ((r - 1 : ℕ) : ℝ) * lam + gamma
  set L_j : ℝ := hNormSq / sigma
  have hh2 : 0 < hNormSq := sq_pos_of_pos hh
  have hsigma : 0 < sigma := by
    have hr1 : 0 ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod : 0 ≤ ((r - 1 : ℕ) : ℝ) * lam := mul_nonneg hr1 hlam.le
    linarith
  have hL : 0 < L_j := div_pos hh2 hsigma
  have hinvL : 0 < 1 / L_j := one_div_pos.mpr hL
  have hlam_div : 0 < lam / sigma := div_pos hlam hsigma
  have hgamma_div : 0 < gamma / sigma := div_pos hgamma hsigma
  have hmuSon : 0 < lam / hNormSq := div_pos hlam hh2
  have hmuNeg : 0 < gamma / hNormSq := div_pos hgamma hh2
  have hstepSon : (lam / sigma) * (1 / L_j) = lam / hNormSq := by
    dsimp only [L_j]
    field_simp [hsigma.ne', hh2.ne']
  have hstepNeg : (gamma / sigma) * (1 / L_j) = (gamma / hNormSq) * 1 := by
    dsimp only [L_j]
    field_simp [hsigma.ne', hh2.ne']
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x - colVec W i‖) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only
      have hsplit : (a • x + b • y) - colVec W i =
          a • (x - colVec W i) + b • (y - colVec W i) := by
        calc (a • x + b • y) - colVec W i
            = (a • x + b • y) - (a + b) • colVec W i := by rw [hab, one_smul]
          _ = a • (x - colVec W i) + b • (y - colVec W i) := by
              rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsplit]
      calc ‖a • (x - colVec W i) + b • (y - colVec W i)‖
          ≤ ‖a • (x - colVec W i)‖ + ‖b • (y - colVec W i)‖ := norm_add_le _ _
        _ = a * ‖x - colVec W i‖ + b * ‖y - colVec W i‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x - colVec W i‖) :=
      (continuous_id.sub continuous_const).norm
    rw [proxOp_coe_smul hconv hcont hlam_div hinvL wBar, hstepSon, proxOp_norm_sub hmuSon wBar]
  · congr 1
    have hconvNeg : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin m) ↦ negPartL1 x) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [negPartL1_def, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine max_le ?_
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
      have h1 : -x k ≤ max (-x k) 0 := le_max_left _ _
      have h2 : -y k ≤ max (-y k) 0 := le_max_left _ _
      nlinarith
    have hcontNeg : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ negPartL1 x) := by
      simp only [negPartL1_def]
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | cons a s _ ih =>
        simp only [Finset.sum_cons]
        exact ((continuous_neg.comp (EuclideanSpace.proj a).continuous).max continuous_const).add ih
    have hproxEq :
        proxOp (fun x ↦ (((gamma / sigma) * negPartL1 x : ℝ) : EReal)) (1 / L_j) wBar =
          proxOp (fun x ↦ (((gamma / hNormSq) * negPartL1 x : ℝ) : EReal)) 1 wBar := by
      rw [proxOp_coe_smul hconvNeg hcontNeg hgamma_div hinvL wBar,
        proxOp_coe_smul hconvNeg hcontNeg hmuNeg zero_lt_one wBar, hstepNeg]
    rw [hproxEq]
    ext k
    exact (proxOp_negPartL1_eq_median hmuNeg wBar k).symm

/-- Replace column $j$ of $\mathbf{W}$ by $\mathbf{w}$. -/
@[nolint defsWithUnderscore]
noncomputable def setCol {d r : Type*} [DecidableEq r]
    (W : Matrix d r ℝ) (j : r) (w : EuclideanSpace ℝ d) : Matrix d r ℝ :=
  Matrix.of fun i k ↦ if k = j then w i else W i k

/-- One cyclic sweep over columns $j = 0, \dots, r - 1$ of Algorithm 3 (lines 955–979). -/
@[nolint defsWithUnderscore]
noncomputable def proxAvgWUpdate {m r n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (lam gamma : ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  (List.finRange r).foldl
    (fun Wcur j ↦ setCol Wcur j (proxAvgWColUpdate M Wcur H lam gamma j)) W

/-- One outer iteration of the inexact BCD algorithm for SON-NMF
(`Algorithm 1`, lines 630–646):
1. Update $\mathbf{H}_{k+1} = \mathrm{proj}_{\Delta^r}(\mathbf{Q}\mathbf{H}_k + \mathbf{R})$
   via `hSubproblemStep` with step-size bound $L_H$;
2. Perform `innerSteps` ($\ell_{\max}$) cyclic proximal-average sweeps `proxAvgWUpdate` on
   $\mathbf{W}_k$. -/
@[nolint defsWithUnderscore]
noncomputable def bcdSonNmfStep {m r n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (lam gamma L_H : ℝ) (innerSteps : ℕ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
  let HNext := hSubproblemStep W M L_H H
  let WNext := Nat.iterate (fun Wcur ↦ proxAvgWUpdate M Wcur HNext lam gamma) innerSteps W
  (WNext, HNext)

/-- Feasibility invariant of Algorithm 1: after `bcdSonNmfStep`, every column of $\mathbf{H}_{k+1}$
lies in the unit sub-simplex $\Delta^r$. -/
theorem hasSimplexCols_bcdSonNmfStep {m r n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (lam gamma L_H : ℝ) (innerSteps : ℕ) :
    HasSimplexCols (bcdSonNmfStep M W H lam gamma L_H innerSteps).snd :=
  hasSimplexCols_hSubproblemStep W M L_H H

/-! ### Section 5: Rank-1 Leading Eigenvector Proposition and Synthetic Matrix Z -/

/-- Rank-1 covariance factorization (`Proposition 1`, line 1178):
if $\mathbf{M} = \mathbf{W}\mathbf{H}$ is an exact rank-1 NMF with $\mathbf{w}_1 = \mathbf{W}_{:,0}$
and $\mathbf{h}^1 = \mathbf{H}_{0,:}$, then
$\mathbf{M}\mathbf{M}^\top = \|\mathbf{h}^1\|_2^2\,\mathbf{w}_1 \mathbf{w}_1^\top$. -/
theorem mul_transpose_eq_rankOne_of_rankOne_nmf {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin 1) ℝ}
    {H : Matrix (Fin 1) (Fin n) ℝ} (hNMF : IsExactNMF M 1 W H) :
    M * Mᵀ = (‖rowVec H 0‖ ^ 2) • outerProd (colVec W 0) (colVec W 0) := by
  have hM : M = W * H := hNMF.2.2
  rw [norm_sq_euclidean_eq_sum]
  ext i j
  simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.smul_apply,
    outerProd_apply, colVec_apply, rowVec_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma frobeniusNormSq_eq_mul_of_rankOne_nmf {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin 1) ℝ}
    {H : Matrix (Fin 1) (Fin n) ℝ} (hNMF : IsExactNMF M 1 W H) :
    frobeniusNormSq M = ‖colVec W 0‖ ^ 2 * ‖rowVec H 0‖ ^ 2 := by
  have hM : M = W * H := hNMF.2.2
  rw [frobeniusNormSq_def, norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hM, Matrix.mul_apply, Fin.sum_univ_one, colVec_apply, rowVec_apply]
  ring

/-- Leading eigenvector identity (`Proposition 1`, lines 1175–1186):
for a rank-1 NMF $\mathbf{M} = \mathbf{w}_1 \mathbf{h}^1$ with $\mathbf{w}_1 \ne \mathbf{0}$ and
$\mathbf{h}^1 \ne \mathbf{0}$, $\mathbf{w}_1$ is an eigenvector of $\mathbf{M}\mathbf{M}^\top$
with strictly positive eigenvalue
$\|\mathbf{M}\|_F^2 = \|\mathbf{w}_1\|_2^2 \|\mathbf{h}^1\|_2^2$. -/
theorem mul_transpose_mulVec_leading_eigenvector {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin 1) ℝ}
    {H : Matrix (Fin 1) (Fin n) ℝ} (hNMF : IsExactNMF M 1 W H)
    (hw₁ : colVec W 0 ≠ 0) (hh₁ : rowVec H 0 ≠ 0) :
    toEuclidean ((M * Mᵀ) *ᵥ (colVec W 0).ofLp) = frobeniusNormSq M • colVec W 0 ∧
      0 < frobeniusNormSq M := by
  have hfrob : frobeniusNormSq M = ‖colVec W 0‖ ^ 2 * ‖rowVec H 0‖ ^ 2 :=
    frobeniusNormSq_eq_mul_of_rankOne_nmf hNMF
  have hw_pos : 0 < ‖colVec W 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₁)
  have hh_pos : 0 < ‖rowVec H 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh₁)
  refine ⟨?_, by rw [hfrob]; exact mul_pos hw_pos hh_pos⟩
  rw [mul_transpose_eq_rankOne_of_rankOne_nmf hNMF, hfrob]
  ext i
  simp only [toEuclidean_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, outerProd_apply,
    colVec_apply, smul_eq_mul, PiLp.smul_apply]
  have hsum :
      ∑ j : Fin m, (‖rowVec H 0‖ ^ 2 * (W i 0 * W j 0)) * W j 0 =
        (∑ j : Fin m, (W j 0) ^ 2) * ‖rowVec H 0‖ ^ 2 * W i 0 := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  congr 2
  rw [norm_sq_euclidean_eq_sum]
  simp only [colVec_apply]

/-- Spectral upper bound (`Proposition 1`): for every $\mathbf{u} \in \mathbb{R}^m$,
$\langle \mathbf{M}\mathbf{M}^\top \mathbf{u}, \mathbf{u}\rangle \le
\|\mathbf{M}\|_F^2 \|\mathbf{u}\|_2^2$. -/
theorem rayleigh_mul_transpose_le_frobeniusNormSq {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin 1) ℝ}
    {H : Matrix (Fin 1) (Fin n) ℝ} (hNMF : IsExactNMF M 1 W H)
    (u : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (toEuclidean ((M * Mᵀ) *ᵥ u.ofLp)) u ≤ frobeniusNormSq M * ‖u‖ ^ 2 := by
  rw [mul_transpose_eq_rankOne_of_rankOne_nmf hNMF, frobeniusNormSq_eq_mul_of_rankOne_nmf hNMF,
    inner_toEuclidean_eq_sum]
  simp only [toEuclidean_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, outerProd_apply,
    colVec_apply, smul_eq_mul]
  have hquad :
      ∑ i : Fin m, (∑ j : Fin m, (‖rowVec H 0‖ ^ 2 * (W i 0 * W j 0)) * u j) * u i =
        ‖rowVec H 0‖ ^ 2 * (inner ℝ (colVec W 0) u) ^ 2 := by
    have hrhs :
        ‖rowVec H 0‖ ^ 2 * (inner ℝ (colVec W 0) u) ^ 2 =
          ∑ i : Fin m, ‖rowVec H 0‖ ^ 2 * ((W i 0 * u i) * ∑ j : Fin m, W j 0 * u j) := by
      rw [sq (inner ℝ (colVec W 0) u), inner_toEuclidean_eq_sum, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [colVec_apply]
      ring
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  have hcs : |inner ℝ (colVec W 0) u| ≤ ‖colVec W 0‖ * ‖u‖ :=
    abs_real_inner_le_norm (colVec W 0) u
  have hcs_sq : (inner ℝ (colVec W 0) u) ^ 2 ≤ ‖colVec W 0‖ ^ 2 * ‖u‖ ^ 2 := by
    calc (inner ℝ (colVec W 0) u) ^ 2 = |inner ℝ (colVec W 0) u| ^ 2 := (sq_abs _).symm
      _ ≤ (‖colVec W 0‖ * ‖u‖) ^ 2 := by nlinarith [abs_nonneg (inner ℝ (colVec W 0) u)]
      _ = ‖colVec W 0‖ ^ 2 * ‖u‖ ^ 2 := by ring
  calc ‖rowVec H 0‖ ^ 2 * (inner ℝ (colVec W 0) u) ^ 2
      ≤ ‖rowVec H 0‖ ^ 2 * (‖colVec W 0‖ ^ 2 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg _)
    _ = ‖colVec W 0‖ ^ 2 * ‖rowVec H 0‖ ^ 2 * ‖u‖ ^ 2 := by ring

/-- Simplicity of the leading eigenspace (`Proposition 1`, line 1184): any eigenvector
$\mathbf{u}$ of $\mathbf{M}\mathbf{M}^\top$ with eigenvalue $\|\mathbf{M}\|_F^2$ is a scalar
multiple of $\mathbf{w}_1$:
$\mathbf{u} = \frac{\langle \mathbf{u}, \mathbf{w}_1\rangle}{\|\mathbf{w}_1\|_2^2}\mathbf{w}_1$. -/
theorem leading_eigenvector_mul_transpose_eq_smul {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin 1) ℝ}
    {H : Matrix (Fin 1) (Fin n) ℝ} (hNMF : IsExactNMF M 1 W H)
    (hw₁ : colVec W 0 ≠ 0) (hh₁ : rowVec H 0 ≠ 0)
    {u : EuclideanSpace ℝ (Fin m)}
    (hu : toEuclidean ((M * Mᵀ) *ᵥ u.ofLp) = frobeniusNormSq M • u) :
    u = (inner ℝ u (colVec W 0) / ‖colVec W 0‖ ^ 2) • colVec W 0 := by
  have hw2 : ‖colVec W 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw₁)
  have hh2 : ‖rowVec H 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hh₁)
  rw [mul_transpose_eq_rankOne_of_rankOne_nmf hNMF,
    frobeniusNormSq_eq_mul_of_rankOne_nmf hNMF] at hu
  ext i
  have hui := congrFun (congrArg WithLp.ofLp hu) i
  simp only [toEuclidean_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, outerProd_apply,
    colVec_apply, smul_eq_mul, PiLp.smul_apply] at hui ⊢
  have hsum :
      ∑ j : Fin m, (‖rowVec H 0‖ ^ 2 * (W i 0 * W j 0)) * u j =
        ‖rowVec H 0‖ ^ 2 * W i 0 * inner ℝ u (colVec W 0) := by
    rw [inner_toEuclidean_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [colVec_apply]
    ring
  rw [hsum] at hui
  have hcancel : W i 0 * inner ℝ u (colVec W 0) = ‖colVec W 0‖ ^ 2 * u i :=
    mul_left_cancel₀ hh2 (by linarith)
  field_simp [hw2]
  linarith

/-- Nonnegative normalization corollary (`Proposition 1`, line 1184): any entrywise nonnegative
leading eigenvector $\mathbf{u} \ge \mathbf{0}$ of $\mathbf{M}\mathbf{M}^\top$ with
$\|\mathbf{u}\|_2 = \|\mathbf{w}_1\|_2$ equals $\mathbf{w}_1$. -/
theorem leading_eigenvector_mul_transpose_eq_self {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin 1) ℝ}
    {H : Matrix (Fin 1) (Fin n) ℝ} (hNMF : IsExactNMF M 1 W H)
    (hw₁ : colVec W 0 ≠ 0) (hh₁ : rowVec H 0 ≠ 0)
    {u : EuclideanSpace ℝ (Fin m)}
    (hu : toEuclidean ((M * Mᵀ) *ᵥ u.ofLp) = frobeniusNormSq M • u)
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_norm : ‖u‖ = ‖colVec W 0‖) :
    u = colVec W 0 := by
  set c : ℝ := inner ℝ u (colVec W 0) / ‖colVec W 0‖ ^ 2
  have hsmul : u = c • colVec W 0 :=
    leading_eigenvector_mul_transpose_eq_smul hNMF hw₁ hh₁ hu
  have hw_norm_ne : ‖colVec W 0‖ ≠ 0 := norm_ne_zero_iff.mpr hw₁
  have habs : |c| = 1 := by
    have hn : |c| * ‖colVec W 0‖ = 1 * ‖colVec W 0‖ := by
      calc |c| * ‖colVec W 0‖ = ‖c • colVec W 0‖ := (norm_smul c (colVec W 0)).symm
        _ = ‖u‖ := by rw [← hsmul]
        _ = 1 * ‖colVec W 0‖ := by rw [hu_norm, one_mul]
    exact mul_right_cancel₀ hw_norm_ne hn
  rcases abs_eq zero_le_one |>.mp habs with hc1 | hcm1
  · rw [hsmul, hc1, one_smul]
  · exfalso
    have hex : ∃ i₀ : Fin m, colVec W 0 i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw₁
      ext i
      exact hall i
    rcases hex with ⟨i₀, hi₀⟩
    have hw_nonneg : 0 ≤ colVec W 0 i₀ := hNMF.1 i₀ 0
    have hw_pos : 0 < colVec W 0 i₀ := lt_of_le_of_ne hw_nonneg (Ne.symm hi₀)
    have hu_i₀ : u i₀ = -colVec W 0 i₀ := by
      have := congrFun (congrArg WithLp.ofLp hsmul) i₀
      simpa [hcm1] using this
    have hu_ge := hu_nonneg i₀
    linarith

/-! ### Section 5.1.1: Synthetic Rank-3 / Nonnegative-Rank-4 Benchmark Matrix Z -/

/-- Synthetic $4 \times 4$ benchmark matrix $\mathbf{Z}$ (`Section 5.1.1`, lines 1026–1036):
$$\mathbf{Z} = \begin{bmatrix}
1 & 1 & 0 & 0 \\
0 & 0 & 1 & 1 \\
0 & 1 & 1 & 0 \\
1 & 0 & 0 & 1
\end{bmatrix}.$$ -/
@[nolint defsWithUnderscore]
def syntheticZ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
       (i = 2 ∧ (j = 1 ∨ j = 2)) ∨ (i = 3 ∧ (j = 0 ∨ j = 3)) then 1 else 0

/-- Entrywise nonnegativity $\mathbf{Z} \ge \mathbf{0}$. -/
theorem syntheticZ_nonneg : ∀ i j, 0 ≤ syntheticZ i j := by
  intro i j
  unfold syntheticZ
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

/-- Ordinary matrix rank $\mathrm{rank}(\mathbf{Z}) = 3$ (`Section 5.1.1`, line 1036). -/
theorem syntheticZ_rank_eq_three : syntheticZ.rank = 3 := by
  refine le_antisymm ?_ ?_
  · let B : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun i k ↦ syntheticZ i (Fin.castAdd 1 k)
    let C : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun k j ↦
        if j.1 < 3 then (if k.1 = j.1 then 1 else 0)
        else if k = 0 then 1 else if k = 1 then -1 else 1
    have hBC : B * C = syntheticZ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, C, syntheticZ, Matrix.mul_apply, Fin.sum_univ_three]
    rw [← hBC]
    exact (Matrix.rank_mul_le_left B C).trans (Matrix.rank_le_width B)
  · let Z3 : Matrix (Fin 3) (Fin 3) ℝ :=
      syntheticZ.submatrix (Fin.castAdd 1) (Fin.castAdd 1)
    have hdet : Z3.det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [Z3, syntheticZ]
    have hZ3_rank : Z3.rank = 3 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    rw [← hZ3_rank]
    exact Matrix.rank_submatrix_le syntheticZ (Fin.castAdd 1) (Fin.castAdd 1)

private lemma not_hasNonnegRankLe_syntheticZ_three : ¬ HasNonnegRankLe syntheticZ 3 := by
  rintro ⟨W, H, hW, hH, hWH⟩
  have hzero (i j : Fin 4) (hZ0 : syntheticZ i j = 0) (l : Fin 3) :
      W i l * H l j = 0 := by
    have hsum0 : ∑ k : Fin 3, W i k * H k j = 0 := by
      have hij := congrFun (congrFun hWH i) j
      simpa [hZ0, Matrix.mul_apply] using hij.symm
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (hW i k) (hH k j))).mp hsum0 l (Finset.mem_univ l)
  have hex (i j : Fin 4) (hZ1 : syntheticZ i j = 1) :
      ∃ l : Fin 3, W i l ≠ 0 ∧ H l j ≠ 0 := by
    have hsum1 : ∑ k : Fin 3, W i k * H k j = 1 := by
      have hij := congrFun (congrFun hWH i) j
      simpa [hZ1, Matrix.mul_apply] using hij.symm
    have hne : ∃ k ∈ (Finset.univ : Finset (Fin 3)), W i k * H k j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ k : Fin 3, W i k * H k j = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hall k hk
      linarith
    rcases hne with ⟨l, _, hl⟩
    exact ⟨l, left_ne_zero_of_mul hl, right_ne_zero_of_mul hl⟩
  rcases hex 0 0 (by simp [syntheticZ]) with ⟨l₀, hW0_l₀, hH_l₀_0⟩
  rcases hex 1 2 (by simp [syntheticZ]) with ⟨l₁, hW1_l₁, hH_l₁_2⟩
  rcases hex 2 1 (by simp [syntheticZ]) with ⟨l₂, hW2_l₂, hH_l₂_1⟩
  have hW1_l₀ : W 1 l₀ = 0 :=
    (mul_eq_zero.mp (hzero 1 0 (by simp [syntheticZ]) l₀)).resolve_right hH_l₀_0
  have hW2_l₀ : W 2 l₀ = 0 :=
    (mul_eq_zero.mp (hzero 2 0 (by simp [syntheticZ]) l₀)).resolve_right hH_l₀_0
  have hH_l₀_3 : H l₀ 3 = 0 :=
    (mul_eq_zero.mp (hzero 0 3 (by simp [syntheticZ]) l₀)).resolve_left hW0_l₀
  have hH_l₁_1 : H l₁ 1 = 0 :=
    (mul_eq_zero.mp (hzero 1 1 (by simp [syntheticZ]) l₁)).resolve_left hW1_l₁
  have hW3_l₁ : W 3 l₁ = 0 :=
    (mul_eq_zero.mp (hzero 3 2 (by simp [syntheticZ]) l₁)).resolve_right hH_l₁_2
  have hW3_l₂ : W 3 l₂ = 0 :=
    (mul_eq_zero.mp (hzero 3 1 (by simp [syntheticZ]) l₂)).resolve_right hH_l₂_1
  have hH_l₂_3 : H l₂ 3 = 0 :=
    (mul_eq_zero.mp (hzero 2 3 (by simp [syntheticZ]) l₂)).resolve_left hW2_l₂
  have hl10 : l₁ ≠ l₀ := fun h ↦ hW1_l₁ (h ▸ hW1_l₀)
  have hl20 : l₂ ≠ l₀ := fun h ↦ hW2_l₂ (h ▸ hW2_l₀)
  have hl21 : l₂ ≠ l₁ := fun h ↦ hH_l₂_1 (h ▸ hH_l₁_1)
  have hsum33 : ∑ k : Fin 3, W 3 k * H k 3 = 1 := by
    have h33 := congrFun (congrFun hWH 3) 3
    simpa [syntheticZ, Matrix.mul_apply] using h33.symm
  have hall_zero : ∀ k : Fin 3, W 3 k * H k 3 = 0 := by
    have huniv : ({l₀, l₁, l₂} : Finset (Fin 3)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp
      · rw [Finset.mem_singleton]
        exact hl21.symm
      · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hl10.symm, hl20.symm⟩
    intro k
    have hk : k ∈ ({l₀, l₁, l₂} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · rw [hH_l₀_3, mul_zero]
    · rw [hW3_l₁, zero_mul]
    · rw [hW3_l₂, zero_mul]
  have hsum0 : ∑ k : Fin 3, W 3 k * H k 3 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hall_zero k
  linarith

/-- Nonnegative rank $\mathrm{rank}_+(\mathbf{Z}) = 4$ (`Section 5.1.1`, line 1036), establishing
$\mathrm{rank}(\mathbf{Z}) = 3 < 4 = \mathrm{rank}_+(\mathbf{Z})$. -/
theorem syntheticZ_nonnegRank_eq_four : nonnegRank syntheticZ = 4 := by
  refine le_antisymm ?_ ?_
  · exact nonnegRank_le_of_isExactNMF
      ⟨syntheticZ_nonneg, fun i j ↦ by simp [Matrix.one_apply]; split_ifs <;> norm_num,
        (Matrix.mul_one syntheticZ).symm⟩
  · refine le_nonnegRank_of_forall_not_hasNonnegRankLe syntheticZ_nonneg fun r hr hle ↦ ?_
    rcases hle with ⟨W, H, hW, hH, hWH⟩
    apply not_hasNonnegRankLe_syntheticZ_three
    let W' : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun i l ↦ if h : l.1 < r then W i ⟨l.1, h⟩ else 0
    let H' : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun l j ↦ if h : l.1 < r then H ⟨l.1, h⟩ j else 0
    refine ⟨W', H', ?_, ?_, ?_⟩
    · intro i l; dsimp only [W', Matrix.of_apply]; split_ifs with h
      · exact hW i ⟨l.1, h⟩
      · exact le_rfl
    · intro l j; dsimp only [H', Matrix.of_apply]; split_ifs with h
      · exact hH ⟨l.1, h⟩ j
      · exact le_rfl
    · ext i j
      have hWHij := congrFun (congrFun hWH i) j
      rw [hWHij]
      simp only [W', H', Matrix.mul_apply, Matrix.of_apply]
      have hterm :
          ∑ l : Fin 3, (if h : l.1 < r then W i ⟨l.1, h⟩ else 0) *
              (if h : l.1 < r then H ⟨l.1, h⟩ j else 0) =
            ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ l.1 < r),
              if h : l.1 < r then W i ⟨l.1, h⟩ * H ⟨l.1, h⟩ j else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring
      rw [hterm]
      refine Finset.sum_bij
        (s := (Finset.univ : Finset (Fin r)))
        (t := Finset.univ.filter (fun l : Fin 3 ↦ l.1 < r))
        (f := fun k : Fin r ↦ W i k * H k j)
        (g := fun l : Fin 3 ↦ if h : l.1 < r then W i ⟨l.1, h⟩ * H ⟨l.1, h⟩ j else 0)
        (fun k _ ↦ (⟨k.1, by omega⟩ : Fin 3))
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ ?_)
      simp

end Papers.arxiv_2407_00706
