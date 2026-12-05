module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kucherova, Gbocho M. Terasaki, Selma
   Strango, Maxime Theillard, "Least SQuares Discretizations (LSQD): a robust and versatile
   meshless paradigm for solving elliptic PDEs", arXiv:2406.13872,
   https://arxiv.org/abs/2406.13872. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2406_13872.EllipticProblem
public import Papers.arxiv_2406_13872.LocalBasis
public import Papers.arxiv_2406_13872.Neighborhoods
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Linear System Assembly, Normal Equations, and Error Estimator in LSQD

Formalizes the rectangular least-squares linear system assembly, normal equations, full-column-rank
uniqueness and exact polynomial recovery, exact consistency for classical solutions, pure Neumann
constant-shift nullspace, nodal error metrics, and built-in *a posteriori* jump error estimator
from Sections 2.1, 2.2.2(i), 3, 4.1, 4.4, and 5 of Kucherova, Terasaki, Strango, and Theillard,
*Least SQuares Discretizations (LSQD): a robust and versatile meshless paradigm for solving
elliptic PDEs* (`arXiv:2406.13872`).

## Main declarations

* `LsqdDiscretization`, `HasVicinityCollocation`, `hasVicinityCollocation_def`,
  `hasVicinityCollocation_iff`: data record for an LSQD discretization and standalone predicate
  asserting self-membership, convex-hull vicinity collocation, boundary placement, and `C²`
  smoothness of all local basis functions.
* `localApprox`, `localApprox_def`, `localApprox_eq_sum`, `contDiff_localApprox`,
  `fderiv_localApprox`, `gradient_localApprox`, `laplacian_localApprox`,
  `ellipticOperator_localApprox`, `robinBoundaryOperator_localApprox`: local patch expansion and
  its Fréchet derivative, gradient, Laplacian, and differential operator identities.
* `neighborPairs`, `offDiagNeighborPairs`, `LsqdRow`, `instFintypeLsqdRow`, `card_lsqdRow`,
  `card_lsqdRow_eq_sum_neighborhoodEqCount`, `card_cols_le_card_lsqdRow`: row index type for
  PDE, value-continuity, derivative-continuity, and boundary rows, exact row cardinality, and
  overdetermined system-size sufficiency.
* `lsqdMatrix`, `lsqdRhs`, `mulVec_lsqdMatrix_pde`, `mulVec_lsqdMatrix_contVal`,
  `mulVec_lsqdMatrix_contDeriv`, `mulVec_lsqdMatrix_bc`, `mulVec_lsqdMatrix_eq_lsqdRhs_iff`:
  assembled rectangular matrix and right-hand side, row evaluation formulas, and full
  characterization of exact solutions.
* `normalMatrix`, `isSymm_normalMatrix`, `posSemidef_normalMatrix`,
  `isLeastSquaresSol_lsqd_iff_normal`, `posDef_normalMatrix_of_mulVec_injective`,
  `isUnit_normalMatrix_of_mulVec_injective`, `existsUnique_lsqdSolution_of_mulVec_injective`,
  `isLeastSquaresSol_lsqd_of_exact`, `eq_of_isLeastSquaresSol_of_exact_of_mulVec_injective`:
  normal equations, positive definiteness and invertibility under full column rank, unique
  least-squares solvability, and exact polynomial recovery.
* `mulVec_lsqdMatrix_eq_lsqdRhs_of_classicalSolution`,
  `mulVec_lsqdMatrix_eq_lsqdRhs_of_classicalSolution_eq`: exact consistency of the LSQD linear
  system when local expansions agree with a classical `C²` solution near collocation points.
* `mulVec_lsqdMatrix_pureNeumann_shift`, `not_injective_mulVec_lsqdMatrix_pureNeumann`,
  `not_isUnit_normalMatrix_pureNeumann`: pure Neumann (`a = 0`, `β = 0`) constant-shift kernel
  invariance and rank deficiency when `0 < N`.
* `localErrorL1`, `globalErrorLInf`, `errorEstimator`, `errorEstimator_nonneg`,
  `abs_sub_le_errorEstimator`, `errorEstimator_eq_zero_iff`, `errorEstimator_le_two_mul_max_error`,
  `exists_errorEstimator_lt_actualError`: nodal `L¹` and `L^∞` error metrics, built-in
  *a posteriori* inter-patch jump estimator, two-sided triangle-inequality upper bound, and an
  explicit full-column-rank 1D LSQD witness with `errorEstimator = 0 < globalErrorLInf`.

## Source correspondence

* Section 2.1, eqs. (3)--(9): `LsqdDiscretization`, `HasVicinityCollocation`, `localApprox`,
  `LsqdRow`, `lsqdMatrix`, `lsqdRhs`, `mulVec_lsqdMatrix_eq_lsqdRhs_iff`, `normalMatrix`,
  `isLeastSquaresSol_lsqd_iff_normal`, `existsUnique_lsqdSolution_of_mulVec_injective`,
  `mulVec_lsqdMatrix_eq_lsqdRhs_of_classicalSolution`.
* Section 2.2.2, condition (i): `card_cols_le_card_lsqdRow`.
* Section 3, eq. (13): `card_lsqdRow`, `card_lsqdRow_eq_sum_neighborhoodEqCount`.
* Section 4.1, eqs. (22)--(23): `localErrorL1`, `globalErrorLInf`.
* Section 4.4: `mulVec_lsqdMatrix_pureNeumann_shift`,
  `not_injective_mulVec_lsqdMatrix_pureNeumann`, `not_isUnit_normalMatrix_pureNeumann`.
* Section 4.6, eq. (24) and Section 5, line 629: `errorEstimator`, `errorEstimator_nonneg`,
  `abs_sub_le_errorEstimator`, `errorEstimator_eq_zero_iff`,
  `errorEstimator_le_two_mul_max_error`, `exists_errorEstimator_lt_actualError`.
-/

@[expose] public section

namespace Papers.arxiv_2406_13872

open InnerProductSpace Laplacian
open scoped Matrix RealInnerProductSpace Topology

/-! ### 1. Discretization Record, Vicinity Collocation, and Local Expansions -/

section Discretization

/-- Data defining a meshless Least Squares Discretization (LSQD) of a second-order elliptic
boundary value problem on `EuclideanSpace ℝ (Fin d)` with `N` nodes, `Q` local basis functions per
node, and `bcCount` boundary collocation points. -/
@[ext]
structure LsqdDiscretization (d N Q : ℕ) where
  /-- Zero-order reaction coefficient `a`. -/
  a : ℝ
  /-- Diffusion coefficient `μ`. -/
  μ : ℝ
  /-- Boundary value weight `β`. -/
  β : ℝ
  /-- Boundary normal-derivative weight `γ`. -/
  γ : ℝ
  /-- Interior forcing function `f`. -/
  f : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Boundary data function `g`. -/
  g : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Outward unit normal field on the boundary. -/
  normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Discretization node positions `x_i`. -/
  nodes : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Local basis functions `φ_i^q` centered at node `i`. -/
  basis : Fin N → Fin Q → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Index neighborhood `V_i` associated with each node `i`. -/
  neighbors : Fin N → Finset (Fin N)
  /-- Interior PDE collocation points `x^{PDE}_{ij}`. -/
  xPDE : Fin N → Fin N → EuclideanSpace ℝ (Fin d)
  /-- Inter-patch continuity collocation points `x^C_{ij}`. -/
  xC : Fin N → Fin N → EuclideanSpace ℝ (Fin d)
  /-- Total number of boundary collocation points. -/
  bcCount : ℕ
  /-- Node index associated with each boundary collocation point. -/
  bcNode : Fin bcCount → Fin N
  /-- Boundary collocation point positions `x^{BC}_m`. -/
  xBC : Fin bcCount → EuclideanSpace ℝ (Fin d)

/-- Geometric and analytic admissibility predicate for an LSQD discretization relative to boundary
`∂Ω`: each neighborhood contains its center node, all PDE and continuity collocation points lie in
the convex-hull vicinity of the corresponding neighborhood's nodes, all boundary collocation points
lie on `∂Ω`, and every local basis function is `C²`. -/
def HasVicinityCollocation {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    («∂Ω» : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, i ∈ D.neighbors i) ∧
    (∀ i j, j ∈ D.neighbors i →
      D.xPDE i j ∈ vicinity (Finset.image D.nodes (D.neighbors i))) ∧
    (∀ i j, j ∈ D.neighbors i →
      D.xC i j ∈ vicinity (Finset.image D.nodes (D.neighbors i))) ∧
    (∀ m, D.xBC m ∈ «∂Ω») ∧
    (∀ i q, ContDiff ℝ 2 (D.basis i q))

/-- Definitional unfolding of `HasVicinityCollocation`. -/
theorem hasVicinityCollocation_def {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    («∂Ω» : Set (EuclideanSpace ℝ (Fin d))) :
    HasVicinityCollocation D «∂Ω» =
      ((∀ i, i ∈ D.neighbors i) ∧
        (∀ i j, j ∈ D.neighbors i →
          D.xPDE i j ∈ vicinity (Finset.image D.nodes (D.neighbors i))) ∧
        (∀ i j, j ∈ D.neighbors i →
          D.xC i j ∈ vicinity (Finset.image D.nodes (D.neighbors i))) ∧
        (∀ m, D.xBC m ∈ «∂Ω») ∧
        (∀ i q, ContDiff ℝ 2 (D.basis i q))) := rfl

/-- Simplification characterization of `HasVicinityCollocation`. -/
@[simp, grind =]
theorem hasVicinityCollocation_iff {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    («∂Ω» : Set (EuclideanSpace ℝ (Fin d))) :
    HasVicinityCollocation D «∂Ω» ↔
      (∀ i, i ∈ D.neighbors i) ∧
        (∀ i j, j ∈ D.neighbors i →
          D.xPDE i j ∈ vicinity (Finset.image D.nodes (D.neighbors i))) ∧
        (∀ i j, j ∈ D.neighbors i →
          D.xC i j ∈ vicinity (Finset.image D.nodes (D.neighbors i))) ∧
        (∀ m, D.xBC m ∈ «∂Ω») ∧
        (∀ i q, ContDiff ℝ 2 (D.basis i q)) := Iff.rfl

/-- Local expansion `u_i(x) = ∑ q, α_{i, q} φ_i^q(x)` associated with node `i`. -/
def localApprox {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ q : Fin Q, α (i, q) * D.basis i q x

/-- Definitional formula for `localApprox`. -/
theorem localApprox_def {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    localApprox D α i x = ∑ q : Fin Q, α (i, q) * D.basis i q x := rfl

/-- Function-level finite-sum representation of `localApprox D α i`. -/
theorem localApprox_eq_sum {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) :
    localApprox D α i = ∑ q : Fin Q, α (i, q) • D.basis i q := by
  ext x
  simp [localApprox_def, smul_eq_mul]

/-- Additivity of `localApprox` in the coefficient vector. -/
@[simp, grind =]
theorem localApprox_add {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α₁ α₂ : Fin N × Fin Q → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    localApprox D (α₁ + α₂) i x = localApprox D α₁ i x + localApprox D α₂ i x := by
  simp [localApprox_def, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `localApprox` in the coefficient vector. -/
@[simp, grind =]
theorem localApprox_sub {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α₁ α₂ : Fin N × Fin Q → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    localApprox D (α₁ - α₂) i x = localApprox D α₁ i x - localApprox D α₂ i x := by
  simp [localApprox_def, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `localApprox` in the coefficient vector. -/
@[simp, grind =]
theorem localApprox_smul {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (c : ℝ) (α : Fin N × Fin Q → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    localApprox D (c • α) i x = c * localApprox D α i x := by
  simp [localApprox_def, Finset.mul_sum, mul_assoc]

/-- Evaluation of `localApprox` at zero coefficients. -/
@[simp]
theorem localApprox_zero {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) : localApprox D 0 i x = 0 := by
  simp [localApprox_def]

/-- Every local expansion `localApprox D α i` is `C²` when the node's basis functions are `C²`. -/
theorem contDiff_localApprox {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q)) :
    ContDiff ℝ 2 (localApprox D α i) := by
  rw [localApprox_eq_sum]
  refine Finset.sum_induction _ (fun g ↦ ContDiff ℝ 2 g)
    (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) contDiff_const fun q _ ↦ ?_
  exact (hbasis q).const_smul (α (i, q))

/-- Every local expansion `localApprox D α i` is Fréchet differentiable when basis functions are
`C²`. -/
theorem differentiable_localApprox {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q)) :
    Differentiable ℝ (localApprox D α i) :=
  (contDiff_localApprox D α i hbasis).differentiable (by decide)

/-- Fréchet derivative of `localApprox D α i` as a linear combination of basis derivatives. -/
theorem fderiv_localApprox {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q))
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (localApprox D α i) x = ∑ q : Fin Q, α (i, q) • fderiv ℝ (D.basis i q) x := by
  rw [localApprox_eq_sum]
  exact (HasFDerivAt.sum fun q _ ↦
    ((hbasis q).differentiable (by decide) x).hasFDerivAt.const_smul (α (i, q))).fderiv

/-- Directional Fréchet derivative of `localApprox D α i` along tangent vector `v`. -/
theorem fderiv_localApprox_apply {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q))
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (localApprox D α i) x v = ∑ q : Fin Q, α (i, q) * fderiv ℝ (D.basis i q) x v := by
  simp [fderiv_localApprox D α i hbasis x]

/-- Euclidean gradient of `localApprox D α i` as a linear combination of basis gradients. -/
theorem gradient_localApprox {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q))
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (localApprox D α i) x = ∑ q : Fin Q, α (i, q) • gradient (D.basis i q) x := by
  simp only [gradient, fderiv_localApprox D α i hbasis x, map_sum, map_smul]

private lemma laplacian_finset_sum {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q))
    (s : Finset (Fin Q)) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ ∑ q ∈ s, α (i, q) • D.basis i q y) x =
      ∑ q ∈ s, α (i, q) * Δ (D.basis i q) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0
      rw [laplacian_const, Pi.zero_apply]
  | insert q s hq ih =>
      have hsum_fn : (fun y ↦ ∑ r ∈ insert q s, α (i, r) • D.basis i r y) =
          (fun y ↦ α (i, q) • D.basis i q y) +
            (fun y ↦ ∑ r ∈ s, α (i, r) • D.basis i r y) := by
        ext y
        simp [Finset.sum_insert hq]
      have hcq : ContDiffAt ℝ 2 (fun y ↦ α (i, q) • D.basis i q y) x :=
        ((hbasis q).const_smul (α (i, q))).contDiffAt
      have hcs : ContDiffAt ℝ 2 (fun y ↦ ∑ r ∈ s, α (i, r) • D.basis i r y) x := by
        have hcont : ContDiff ℝ 2 (∑ r ∈ s, α (i, r) • D.basis i r) := by
          refine Finset.sum_induction _ (fun g ↦ ContDiff ℝ 2 g)
            (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) contDiff_const fun r _ ↦ ?_
          exact (hbasis r).const_smul (α (i, r))
        have heq : (fun y ↦ ∑ r ∈ s, α (i, r) • D.basis i r y) =
            ∑ r ∈ s, α (i, r) • D.basis i r := by
          ext y
          simp
        rw [heq]
        exact hcont.contDiffAt
      have hsmul_eq : (fun y ↦ α (i, q) • D.basis i q y) = α (i, q) • D.basis i q := rfl
      rw [hsum_fn, hcq.laplacian_add hcs, hsmul_eq,
        InnerProductSpace.laplacian_smul (α (i, q)) (hbasis q).contDiffAt, ih,
        Finset.sum_insert hq, smul_eq_mul]

/-- Laplacian of `localApprox D α i` as a linear combination of basis Laplacians. -/
theorem laplacian_localApprox {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q))
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (localApprox D α i) x = ∑ q : Fin Q, α (i, q) * Δ (D.basis i q) x := by
  have hfun : localApprox D α i = fun y ↦ ∑ q ∈ Finset.univ, α (i, q) • D.basis i q y := by
    ext y
    simp [localApprox_def, smul_eq_mul]
  rw [hfun]
  exact laplacian_finset_sum D α i hbasis Finset.univ x

/-- Linearity of `ellipticOperator` on `localApprox D α i`. -/
theorem ellipticOperator_localApprox {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q))
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator D.a D.μ (localApprox D α i) x =
      ∑ q : Fin Q, α (i, q) * ellipticOperator D.a D.μ (D.basis i q) x := by
  rw [ellipticOperator_def, localApprox_def, laplacian_localApprox D α i hbasis x]
  simp only [ellipticOperator_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Linearity of `robinBoundaryOperator` on `localApprox D α i`. -/
theorem robinBoundaryOperator_localApprox {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (i : Fin N) (hbasis : ∀ q, ContDiff ℝ 2 (D.basis i q))
    (x n : EuclideanSpace ℝ (Fin d)) :
    robinBoundaryOperator D.β D.γ (localApprox D α i) x n =
      ∑ q : Fin Q, α (i, q) * robinBoundaryOperator D.β D.γ (D.basis i q) x n := by
  rw [robinBoundaryOperator_def, localApprox_def, gradient_localApprox D α i hbasis x, sum_inner]
  simp only [robinBoundaryOperator_def, real_inner_smul_left, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

end Discretization

/-! ### 2. Neighbor Pairs, Row Indexing, and Equation Count -/

section RowIndexing

/-- Finite set of all ordered neighbor pairs `(i, j)` with `j ∈ D.neighbors i`. -/
def neighborPairs {d N Q : ℕ} (D : LsqdDiscretization d N Q) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.2 ∈ D.neighbors p.1)

/-- Membership characterization for `neighborPairs`. -/
@[simp, grind =]
theorem mem_neighborPairs {d N Q : ℕ} (D : LsqdDiscretization d N Q) (p : Fin N × Fin N) :
    p ∈ neighborPairs D ↔ p.2 ∈ D.neighbors p.1 := by
  simp [neighborPairs]

/-- Exact cardinality of `neighborPairs` as the sum of neighborhood cardinalities. -/
theorem card_neighborPairs {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    (neighborPairs D).card = ∑ i : Fin N, (D.neighbors i).card := by
  have hunion : neighborPairs D =
      Finset.univ.biUnion (fun i : Fin N ↦ (D.neighbors i).image (Prod.mk i)) := by
    ext ⟨i, j⟩
    simp [mem_neighborPairs]
  rw [hunion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦
      Finset.card_image_of_injective _ (Prod.mk_right_injective i)
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨j₂, _, hmk⟩ := Finset.mem_image.mp hp₂
    exact hne (congrArg Prod.fst hmk).symm

/-- Finite set of off-diagonal neighbor pairs `(i, j)` with `j ∈ D.neighbors i` and `i ≠ j`. -/
def offDiagNeighborPairs {d N Q : ℕ} (D : LsqdDiscretization d N Q) : Finset (Fin N × Fin N) :=
  (neighborPairs D).filter (fun p ↦ p.1 ≠ p.2)

/-- Membership characterization for `offDiagNeighborPairs`. -/
@[simp, grind =]
theorem mem_offDiagNeighborPairs {d N Q : ℕ} (D : LsqdDiscretization d N Q) (p : Fin N × Fin N) :
    p ∈ offDiagNeighborPairs D ↔ p.2 ∈ D.neighbors p.1 ∧ p.1 ≠ p.2 := by
  simp [offDiagNeighborPairs]

/-- Exact cardinality of `offDiagNeighborPairs` in terms of erased neighborhood sets. -/
theorem card_offDiagNeighborPairs {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    (offDiagNeighborPairs D).card = ∑ i : Fin N, ((D.neighbors i).erase i).card := by
  have hunion : offDiagNeighborPairs D =
      Finset.univ.biUnion (fun i : Fin N ↦ ((D.neighbors i).erase i).image (Prod.mk i)) := by
    ext ⟨i, j⟩
    simp [mem_offDiagNeighborPairs, ne_comm, and_comm]
  rw [hunion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦
      Finset.card_image_of_injective _ (Prod.mk_right_injective i)
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨j₂, _, hmk⟩ := Finset.mem_image.mp hp₂
    exact hne (congrArg Prod.fst hmk).symm

/-- Cardinality of `offDiagNeighborPairs` when every node belongs to its own neighborhood. -/
theorem card_offDiagNeighborPairs_of_self_mem {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (hi : ∀ i, i ∈ D.neighbors i) :
    (offDiagNeighborPairs D).card = ∑ i : Fin N, ((D.neighbors i).card - 1) := by
  rw [card_offDiagNeighborPairs]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.card_erase_of_mem (hi i)

/-- Row index type of the assembled rectangular LSQD linear system, indexing interior PDE
evaluations, value-continuity equations, coordinatewise first-derivative continuity equations, and
boundary condition evaluations. -/
inductive LsqdRow {d N Q : ℕ} (D : LsqdDiscretization d N Q) : Type
  | pde : neighborPairs D → LsqdRow D
  | contVal : offDiagNeighborPairs D → LsqdRow D
  | contDeriv : offDiagNeighborPairs D → Fin d → LsqdRow D
  | bc : Fin D.bcCount → LsqdRow D
  deriving DecidableEq

/-- Explicit equivalence between `LsqdRow D` and a disjoint sum of finite index sets. -/
def lsqdRowEquiv {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    LsqdRow D ≃
      neighborPairs D ⊕ offDiagNeighborPairs D ⊕
        (offDiagNeighborPairs D × Fin d) ⊕ Fin D.bcCount where
  toFun
    | .pde p => Sum.inl p
    | .contVal p => Sum.inr (Sum.inl p)
    | .contDeriv p k => Sum.inr (Sum.inr (Sum.inl (p, k)))
    | .bc m => Sum.inr (Sum.inr (Sum.inr m))
  invFun
    | Sum.inl p => .pde p
    | Sum.inr (Sum.inl p) => .contVal p
    | Sum.inr (Sum.inr (Sum.inl (p, k))) => .contDeriv p k
    | Sum.inr (Sum.inr (Sum.inr m)) => .bc m
  left_inv r := by cases r <;> rfl
  right_inv s := by rcases s with p | p | ⟨p, k⟩ | m <;> rfl

instance instFintypeLsqdRow {d N Q : ℕ} (D : LsqdDiscretization d N Q) : Fintype (LsqdRow D) :=
  Fintype.ofEquiv _ (lsqdRowEquiv D).symm

/-- Exact row count of the assembled LSQD matrix. -/
theorem card_lsqdRow {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    Fintype.card (LsqdRow D) =
      (neighborPairs D).card + (offDiagNeighborPairs D).card +
        (offDiagNeighborPairs D).card * d + D.bcCount := by
  rw [Fintype.card_congr (lsqdRowEquiv D)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

/-- When every node belongs to its own neighborhood, the LSQD row count equals the sum of
per-neighborhood equation counts `neighborhoodEqCount d (D.neighbors i).card` plus `D.bcCount`. -/
theorem card_lsqdRow_eq_sum_neighborhoodEqCount {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (hi : ∀ i, i ∈ D.neighbors i) :
    Fintype.card (LsqdRow D) =
      (∑ i : Fin N, neighborhoodEqCount d (D.neighbors i).card) + D.bcCount := by
  rw [card_lsqdRow, card_neighborPairs, card_offDiagNeighborPairs_of_self_mem D hi,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg (· + D.bcCount) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [neighborhoodEqCount_def, mul_comm d ((D.neighbors i).card - 1)]

/-- System-size sufficiency: if every neighborhood satisfies the local equation-count bound
`Q ≤ neighborhoodEqCount d (D.neighbors i).card`, then the rectangular LSQD system has at least
as many rows as unknown coefficients `N * Q`. -/
theorem card_cols_le_card_lsqdRow {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (hQ : ∀ i, Q ≤ neighborhoodEqCount d (D.neighbors i).card) :
    Fintype.card (Fin N × Fin Q) ≤ Fintype.card (LsqdRow D) := by
  have herase : ∀ i : Fin N, (D.neighbors i).card - 1 ≤ ((D.neighbors i).erase i).card := by
    intro i
    by_cases him : i ∈ D.neighbors i
    · rw [Finset.card_erase_of_mem him]
    · rw [Finset.erase_eq_of_notMem him]
      exact Nat.sub_le _ 1
  have hcol : Fintype.card (Fin N × Fin Q) = ∑ _i : Fin N, Q := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum : (∑ _i : Fin N, Q) ≤ ∑ i : Fin N, neighborhoodEqCount d (D.neighbors i).card :=
    Finset.sum_le_sum fun i _ ↦ hQ i
  have hrow : (∑ i : Fin N, neighborhoodEqCount d (D.neighbors i).card) ≤
      Fintype.card (LsqdRow D) := by
    rw [card_lsqdRow, card_neighborPairs, card_offDiagNeighborPairs,
      Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.le_add_right _ D.bcCount)
    rw [neighborhoodEqCount_def, mul_comm ((D.neighbors i).erase i).card d]
    exact add_le_add (add_le_add_right (herase i) _) (Nat.mul_le_mul_left d (herase i))
  exact hcol.trans_le (hsum.trans hrow)

end RowIndexing

/-! ### 3. Rectangular Matrix Assembly and Row Characterization -/

section MatrixAssembly

/-- Rectangular LSQD matrix `A` of size `Fintype.card (LsqdRow D) × (N * Q)` assembling the
interior PDE, value continuity, coordinatewise derivative continuity, and boundary condition
equations. -/
noncomputable def lsqdMatrix {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    Matrix (LsqdRow D) (Fin N × Fin Q) ℝ :=
  Matrix.of fun r c ↦
    match r with
    | .pde p =>
        if c.1 = p.1.1 then
          D.a * D.basis p.1.1 c.2 (D.xPDE p.1.1 p.1.2) -
            D.μ * Δ (D.basis p.1.1 c.2) (D.xPDE p.1.1 p.1.2)
        else 0
    | .contVal p =>
        (if c.1 = p.1.1 then D.basis p.1.1 c.2 (D.xC p.1.1 p.1.2) else 0) -
          (if c.1 = p.1.2 then D.basis p.1.2 c.2 (D.xC p.1.1 p.1.2) else 0)
    | .contDeriv p k =>
        (if c.1 = p.1.1 then
          fderiv ℝ (D.basis p.1.1 c.2) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1)
        else 0) -
          (if c.1 = p.1.2 then
            fderiv ℝ (D.basis p.1.2 c.2) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1)
          else 0)
    | .bc m =>
        if c.1 = D.bcNode m then
          D.β * D.basis (D.bcNode m) c.2 (D.xBC m) +
            D.γ * ⟪gradient (D.basis (D.bcNode m) c.2) (D.xBC m), D.normal (D.xBC m)⟫_ℝ
        else 0

/-- Definitional formula for `lsqdMatrix`. -/
theorem lsqdMatrix_def {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    lsqdMatrix D =
      Matrix.of fun r (c : Fin N × Fin Q) ↦
        match r with
        | .pde p =>
            if c.1 = p.1.1 then
              D.a * D.basis p.1.1 c.2 (D.xPDE p.1.1 p.1.2) -
                D.μ * Δ (D.basis p.1.1 c.2) (D.xPDE p.1.1 p.1.2)
            else 0
        | .contVal p =>
            (if c.1 = p.1.1 then D.basis p.1.1 c.2 (D.xC p.1.1 p.1.2) else 0) -
              (if c.1 = p.1.2 then D.basis p.1.2 c.2 (D.xC p.1.1 p.1.2) else 0)
        | .contDeriv p k =>
            (if c.1 = p.1.1 then
              fderiv ℝ (D.basis p.1.1 c.2) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1)
            else 0) -
              (if c.1 = p.1.2 then
                fderiv ℝ (D.basis p.1.2 c.2) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1)
              else 0)
        | .bc m =>
            if c.1 = D.bcNode m then
              D.β * D.basis (D.bcNode m) c.2 (D.xBC m) +
                D.γ * ⟪gradient (D.basis (D.bcNode m) c.2) (D.xBC m), D.normal (D.xBC m)⟫_ℝ
            else 0 := rfl

/-- Matrix entry of `lsqdMatrix` on an interior PDE row. -/
@[simp]
theorem lsqdMatrix_pde {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (p : neighborPairs D) (c : Fin N × Fin Q) :
    lsqdMatrix D (LsqdRow.pde p) c =
      if c.1 = p.1.1 then
        D.a * D.basis p.1.1 c.2 (D.xPDE p.1.1 p.1.2) -
          D.μ * Δ (D.basis p.1.1 c.2) (D.xPDE p.1.1 p.1.2)
      else 0 := rfl

/-- Matrix entry of `lsqdMatrix` on a value-continuity row. -/
@[simp]
theorem lsqdMatrix_contVal {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (p : offDiagNeighborPairs D) (c : Fin N × Fin Q) :
    lsqdMatrix D (LsqdRow.contVal p) c =
      (if c.1 = p.1.1 then D.basis p.1.1 c.2 (D.xC p.1.1 p.1.2) else 0) -
        (if c.1 = p.1.2 then D.basis p.1.2 c.2 (D.xC p.1.1 p.1.2) else 0) := rfl

/-- Matrix entry of `lsqdMatrix` on a first-derivative continuity row. -/
@[simp]
theorem lsqdMatrix_contDeriv {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (p : offDiagNeighborPairs D) (k : Fin d) (c : Fin N × Fin Q) :
    lsqdMatrix D (LsqdRow.contDeriv p k) c =
      (if c.1 = p.1.1 then
        fderiv ℝ (D.basis p.1.1 c.2) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1)
      else 0) -
        (if c.1 = p.1.2 then
          fderiv ℝ (D.basis p.1.2 c.2) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1)
        else 0) := rfl

/-- Matrix entry of `lsqdMatrix` on a boundary condition row. -/
@[simp]
theorem lsqdMatrix_bc {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (m : Fin D.bcCount) (c : Fin N × Fin Q) :
    lsqdMatrix D (LsqdRow.bc m) c =
      if c.1 = D.bcNode m then
        D.β * D.basis (D.bcNode m) c.2 (D.xBC m) +
          D.γ * ⟪gradient (D.basis (D.bcNode m) c.2) (D.xBC m), D.normal (D.xBC m)⟫_ℝ
      else 0 := rfl

/-- Right-hand side vector `b : LsqdRow D → ℝ` of the assembled LSQD linear system. -/
def lsqdRhs {d N Q : ℕ} (D : LsqdDiscretization d N Q) : LsqdRow D → ℝ
  | .pde p => D.f (D.xPDE p.1.1 p.1.2)
  | .contVal _ => 0
  | .contDeriv _ _ => 0
  | .bc m => D.g (D.xBC m)

/-- Definitional formula for `lsqdRhs`. -/
theorem lsqdRhs_def {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    lsqdRhs D = fun r ↦
      match r with
      | .pde p => D.f (D.xPDE p.1.1 p.1.2)
      | .contVal _ => 0
      | .contDeriv _ _ => 0
      | .bc m => D.g (D.xBC m) := rfl

/-- Right-hand side value of `lsqdRhs` on an interior PDE row. -/
@[simp]
theorem lsqdRhs_pde {d N Q : ℕ} (D : LsqdDiscretization d N Q) (p : neighborPairs D) :
    lsqdRhs D (LsqdRow.pde p) = D.f (D.xPDE p.1.1 p.1.2) := rfl

/-- Right-hand side value of `lsqdRhs` on a value-continuity row. -/
@[simp]
theorem lsqdRhs_contVal {d N Q : ℕ} (D : LsqdDiscretization d N Q) (p : offDiagNeighborPairs D) :
    lsqdRhs D (LsqdRow.contVal p) = 0 := rfl

/-- Right-hand side value of `lsqdRhs` on a first-derivative continuity row. -/
@[simp]
theorem lsqdRhs_contDeriv {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (p : offDiagNeighborPairs D) (k : Fin d) : lsqdRhs D (LsqdRow.contDeriv p k) = 0 := rfl

/-- Right-hand side value of `lsqdRhs` on a boundary condition row. -/
@[simp]
theorem lsqdRhs_bc {d N Q : ℕ} (D : LsqdDiscretization d N Q) (m : Fin D.bcCount) :
    lsqdRhs D (LsqdRow.bc m) = D.g (D.xBC m) := rfl

/-- Row action of `lsqdMatrix D` on a coefficient vector `α` at an interior PDE row. -/
@[simp]
theorem mulVec_lsqdMatrix_pde {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (p : neighborPairs D) :
    (lsqdMatrix D *ᵥ α) (LsqdRow.pde p) =
      ∑ q : Fin Q, α (p.1.1, q) *
        (D.a * D.basis p.1.1 q (D.xPDE p.1.1 p.1.2) -
          D.μ * Δ (D.basis p.1.1 q) (D.xPDE p.1.1 p.1.2)) := by
  change (∑ c : Fin N × Fin Q, lsqdMatrix D (LsqdRow.pde p) c * α c) = _
  rw [Fintype.sum_prod_type]
  simp [lsqdMatrix_pde, mul_comm]

/-- Row action of `lsqdMatrix D` on a coefficient vector `α` at a value-continuity row. -/
@[simp]
theorem mulVec_lsqdMatrix_contVal {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (p : offDiagNeighborPairs D) :
    (lsqdMatrix D *ᵥ α) (LsqdRow.contVal p) =
      localApprox D α p.1.1 (D.xC p.1.1 p.1.2) - localApprox D α p.1.2 (D.xC p.1.1 p.1.2) := by
  change (∑ c : Fin N × Fin Q, lsqdMatrix D (LsqdRow.contVal p) c * α c) = _
  rw [Fintype.sum_prod_type, localApprox_def, localApprox_def]
  simp [lsqdMatrix_contVal, mul_comm, mul_sub]

/-- Row action of `lsqdMatrix D` on a coefficient vector `α` at a derivative-continuity row. -/
@[simp]
theorem mulVec_lsqdMatrix_contDeriv {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (p : offDiagNeighborPairs D) (k : Fin d) :
    (lsqdMatrix D *ᵥ α) (LsqdRow.contDeriv p k) =
      (∑ q : Fin Q, α (p.1.1, q) *
        fderiv ℝ (D.basis p.1.1 q) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1)) -
      (∑ q : Fin Q, α (p.1.2, q) *
        fderiv ℝ (D.basis p.1.2 q) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1)) := by
  change (∑ c : Fin N × Fin Q, lsqdMatrix D (LsqdRow.contDeriv p k) c * α c) = _
  rw [Fintype.sum_prod_type]
  simp [lsqdMatrix_contDeriv, mul_comm, mul_sub]

/-- Row action of `lsqdMatrix D` on a coefficient vector `α` at a boundary condition row. -/
@[simp]
theorem mulVec_lsqdMatrix_bc {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (m : Fin D.bcCount) :
    (lsqdMatrix D *ᵥ α) (LsqdRow.bc m) =
      ∑ q : Fin Q, α (D.bcNode m, q) *
        (D.β * D.basis (D.bcNode m) q (D.xBC m) +
          D.γ * ⟪gradient (D.basis (D.bcNode m) q) (D.xBC m), D.normal (D.xBC m)⟫_ℝ) := by
  change (∑ c : Fin N × Fin Q, lsqdMatrix D (LsqdRow.bc m) c * α c) = _
  rw [Fintype.sum_prod_type]
  simp [lsqdMatrix_bc, mul_comm]

/-- Operator-form evaluation of `(lsqdMatrix D *ᵥ α)` on a PDE row when basis functions are `C²`. -/
theorem mulVec_lsqdMatrix_pde_eq_ellipticOperator {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (α : Fin N × Fin Q → ℝ) (p : neighborPairs D)
    (hbasis : ∀ q, ContDiff ℝ 2 (D.basis p.1.1 q)) :
    (lsqdMatrix D *ᵥ α) (LsqdRow.pde p) =
      ellipticOperator D.a D.μ (localApprox D α p.1.1) (D.xPDE p.1.1 p.1.2) := by
  rw [mulVec_lsqdMatrix_pde, ellipticOperator_localApprox D α p.1.1 hbasis]
  simp only [ellipticOperator_def]

/-- Operator-form evaluation of `(lsqdMatrix D *ᵥ α)` on a derivative-continuity row when basis
functions at both neighboring nodes are `C²`. -/
theorem mulVec_lsqdMatrix_contDeriv_eq_fderiv {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (α : Fin N × Fin Q → ℝ)
    (p : offDiagNeighborPairs D) (k : Fin d)
    (hbasis₁ : ∀ q, ContDiff ℝ 2 (D.basis p.1.1 q))
    (hbasis₂ : ∀ q, ContDiff ℝ 2 (D.basis p.1.2 q)) :
    (lsqdMatrix D *ᵥ α) (LsqdRow.contDeriv p k) =
      fderiv ℝ (localApprox D α p.1.1) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1) -
        fderiv ℝ (localApprox D α p.1.2) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1) := by
  rw [mulVec_lsqdMatrix_contDeriv,
    fderiv_localApprox_apply D α p.1.1 hbasis₁,
    fderiv_localApprox_apply D α p.1.2 hbasis₂]

/-- Operator-form evaluation of `(lsqdMatrix D *ᵥ α)` on a boundary row when basis functions are
`C²`. -/
theorem mulVec_lsqdMatrix_bc_eq_robinBoundaryOperator {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (α : Fin N × Fin Q → ℝ) (m : Fin D.bcCount)
    (hbasis : ∀ q, ContDiff ℝ 2 (D.basis (D.bcNode m) q)) :
    (lsqdMatrix D *ᵥ α) (LsqdRow.bc m) =
      robinBoundaryOperator D.β D.γ (localApprox D α (D.bcNode m))
        (D.xBC m) (D.normal (D.xBC m)) := by
  rw [mulVec_lsqdMatrix_bc, robinBoundaryOperator_localApprox D α (D.bcNode m) hbasis]
  simp only [robinBoundaryOperator_def]

/-- Complete characterization of exact solutions `lsqdMatrix D *ᵥ α = lsqdRhs D` in terms of
collocated PDE equations, inter-patch value continuity, inter-patch first-derivative continuity,
and boundary conditions. -/
theorem mulVec_lsqdMatrix_eq_lsqdRhs_iff {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (α : Fin N × Fin Q → ℝ)
    (hbasis : ∀ i q, ContDiff ℝ 2 (D.basis i q)) :
    lsqdMatrix D *ᵥ α = lsqdRhs D ↔
      (∀ i j, j ∈ D.neighbors i →
        ellipticOperator D.a D.μ (localApprox D α i) (D.xPDE i j) = D.f (D.xPDE i j)) ∧
      (∀ i j, j ∈ D.neighbors i → i ≠ j →
        localApprox D α i (D.xC i j) = localApprox D α j (D.xC i j)) ∧
      (∀ i j, j ∈ D.neighbors i → i ≠ j → ∀ k : Fin d,
        fderiv ℝ (localApprox D α i) (D.xC i j) (EuclideanSpace.single k 1) =
          fderiv ℝ (localApprox D α j) (D.xC i j) (EuclideanSpace.single k 1)) ∧
      (∀ m : Fin D.bcCount,
        robinBoundaryOperator D.β D.γ (localApprox D α (D.bcNode m))
          (D.xBC m) (D.normal (D.xBC m)) = D.g (D.xBC m)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hj
      have hr := congrFun h (LsqdRow.pde ⟨(i, j), (mem_neighborPairs D _).mpr hj⟩)
      rwa [mulVec_lsqdMatrix_pde_eq_ellipticOperator D α
        ⟨(i, j), (mem_neighborPairs D _).mpr hj⟩ (hbasis i), lsqdRhs_pde] at hr
    · intro i j hj hne
      have hr := congrFun h
        (LsqdRow.contVal ⟨(i, j), (mem_offDiagNeighborPairs D _).mpr ⟨hj, hne⟩⟩)
      rwa [mulVec_lsqdMatrix_contVal, lsqdRhs_contVal, sub_eq_zero] at hr
    · intro i j hj hne k
      have hr := congrFun h
        (LsqdRow.contDeriv ⟨(i, j), (mem_offDiagNeighborPairs D _).mpr ⟨hj, hne⟩⟩ k)
      rwa [mulVec_lsqdMatrix_contDeriv_eq_fderiv D α
        ⟨(i, j), (mem_offDiagNeighborPairs D _).mpr ⟨hj, hne⟩⟩ k (hbasis i) (hbasis j),
        lsqdRhs_contDeriv, sub_eq_zero] at hr
    · intro m
      have hr := congrFun h (LsqdRow.bc m)
      rwa [mulVec_lsqdMatrix_bc_eq_robinBoundaryOperator D α m (hbasis (D.bcNode m)),
        lsqdRhs_bc] at hr
  · rintro ⟨hpde, hval, hderiv, hbc⟩
    ext r
    cases r with
    | pde p =>
        rw [mulVec_lsqdMatrix_pde_eq_ellipticOperator D α p (hbasis p.1.1), lsqdRhs_pde]
        exact hpde p.1.1 p.1.2 ((mem_neighborPairs D p.1).mp p.2)
    | contVal p =>
        rw [mulVec_lsqdMatrix_contVal, lsqdRhs_contVal, sub_eq_zero]
        have hp := (mem_offDiagNeighborPairs D p.1).mp p.2
        exact hval p.1.1 p.1.2 hp.1 hp.2
    | contDeriv p k =>
        rw [mulVec_lsqdMatrix_contDeriv_eq_fderiv D α p k (hbasis p.1.1) (hbasis p.1.2),
          lsqdRhs_contDeriv, sub_eq_zero]
        have hp := (mem_offDiagNeighborPairs D p.1).mp p.2
        exact hderiv p.1.1 p.1.2 hp.1 hp.2 k
    | bc m =>
        rw [mulVec_lsqdMatrix_bc_eq_robinBoundaryOperator D α m (hbasis (D.bcNode m)), lsqdRhs_bc]
        exact hbc m

end MatrixAssembly

/-! ### 4. Normal Equations, Full-Column-Rank Uniqueness, and Exact Recovery -/

section NormalEquations

/-- Symmetric positive semi-definite normal matrix `Aᵀ * A` of the LSQD linear system. -/
noncomputable def normalMatrix {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    Matrix (Fin N × Fin Q) (Fin N × Fin Q) ℝ :=
  (lsqdMatrix D)ᵀ * lsqdMatrix D

/-- Definitional formula for `normalMatrix`. -/
theorem normalMatrix_def {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    normalMatrix D = (lsqdMatrix D)ᵀ * lsqdMatrix D := rfl

/-- Symmetry of the LSQD normal matrix `Aᵀ * A`. -/
theorem isSymm_normalMatrix {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    (normalMatrix D).IsSymm := by
  rw [normalMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma dotProduct_normalMatrix_mulVec {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (x : Fin N × Fin Q → ℝ) :
    star x ⬝ᵥ (normalMatrix D *ᵥ x) =
      ∑ r : LsqdRow D, (lsqdMatrix D *ᵥ x) r * (lsqdMatrix D *ᵥ x) r := by
  rw [normalMatrix_def, star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  rfl

/-- Positive semi-definiteness of the LSQD normal matrix `Aᵀ * A`. -/
theorem posSemidef_normalMatrix {d N Q : ℕ} (D : LsqdDiscretization d N Q) :
    (normalMatrix D).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_normalMatrix D, fun x ↦ ?_⟩
  rw [dotProduct_normalMatrix_mulVec]
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _

/-- Normal equations characterization: `α` minimizes the Euclidean least-squares residual
`‖A α - b‖₂` if and only if `(Aᵀ * A) *ᵥ α = Aᵀ *ᵥ b`. -/
theorem isLeastSquaresSol_lsqd_iff_normal {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (α : Fin N × Fin Q → ℝ) :
    (lsqdMatrix D).IsLeastSquaresSol (WithLp.toLp 2 (lsqdRhs D)) (WithLp.toLp 2 α) ↔
      normalMatrix D *ᵥ α = (lsqdMatrix D)ᵀ *ᵥ lsqdRhs D := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  rfl

/-- When the LSQD matrix `A` has full column rank (`Function.Injective A.mulVec`), its normal
matrix `Aᵀ * A` is strictly positive definite. -/
theorem posDef_normalMatrix_of_mulVec_injective {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (hinj : Function.Injective (lsqdMatrix D).mulVec) :
    (normalMatrix D).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_normalMatrix D) fun x hx ↦ ?_
  rw [dotProduct_normalMatrix_mulVec]
  have hne : lsqdMatrix D *ᵥ x ≠ 0 :=
    fun h ↦ hx (hinj (h.trans (Matrix.mulVec_zero (lsqdMatrix D)).symm))
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  exact lt_of_lt_of_le (mul_self_pos.mpr hr)
    (Finset.single_le_sum (fun r' _ ↦ mul_self_nonneg ((lsqdMatrix D *ᵥ x) r'))
      (Finset.mem_univ r))

/-- When the LSQD matrix `A` has full column rank, its normal matrix `Aᵀ * A` is invertible. -/
theorem isUnit_normalMatrix_of_mulVec_injective {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (hinj : Function.Injective (lsqdMatrix D).mulVec) :
    IsUnit (normalMatrix D) :=
  (posDef_normalMatrix_of_mulVec_injective D hinj).isUnit

/-- Existence and uniqueness of the LSQD least-squares solution when `A` has full column rank. -/
theorem existsUnique_lsqdSolution_of_mulVec_injective {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (hinj : Function.Injective (lsqdMatrix D).mulVec) :
    ∃! α : Fin N × Fin Q → ℝ,
      (lsqdMatrix D).IsLeastSquaresSol (WithLp.toLp 2 (lsqdRhs D)) (WithLp.toLp 2 α) := by
  have hu : IsUnit (normalMatrix D) := isUnit_normalMatrix_of_mulVec_injective D hinj
  have hdet : IsUnit (normalMatrix D).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨(normalMatrix D)⁻¹ *ᵥ ((lsqdMatrix D)ᵀ *ᵥ lsqdRhs D), ?_, ?_⟩
  · dsimp only
    rw [isLeastSquaresSol_lsqd_iff_normal, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro α hα
    rw [isLeastSquaresSol_lsqd_iff_normal] at hα
    calc
      α = (1 : Matrix (Fin N × Fin Q) (Fin N × Fin Q) ℝ) *ᵥ α := (Matrix.one_mulVec α).symm
      _ = ((normalMatrix D)⁻¹ * normalMatrix D) *ᵥ α := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (normalMatrix D)⁻¹ *ᵥ (normalMatrix D *ᵥ α) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (normalMatrix D)⁻¹ *ᵥ ((lsqdMatrix D)ᵀ *ᵥ lsqdRhs D) := by rw [hα]

/-- Every exact solution of the rectangular LSQD system `A *ᵥ α = b` is a Euclidean least-squares
minimizer. -/
theorem isLeastSquaresSol_lsqd_of_exact {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) {α : Fin N × Fin Q → ℝ}
    (hexact : lsqdMatrix D *ᵥ α = lsqdRhs D) :
    (lsqdMatrix D).IsLeastSquaresSol (WithLp.toLp 2 (lsqdRhs D)) (WithLp.toLp 2 α) := by
  refine Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ?_
  rw [← (WithLp.ofLp_injective 2).eq_iff]
  exact hexact

/-- Exact recovery under full column rank: if `α_exact` solves the rectangular LSQD system
`A *ᵥ α_exact = b` exactly and `A` has full column rank, then every least-squares solution `α`
equals `α_exact`. -/
theorem eq_of_isLeastSquaresSol_of_exact_of_mulVec_injective {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) {α α_exact : Fin N × Fin Q → ℝ}
    (hsol : (lsqdMatrix D).IsLeastSquaresSol (WithLp.toLp 2 (lsqdRhs D)) (WithLp.toLp 2 α))
    (hexact : lsqdMatrix D *ᵥ α_exact = lsqdRhs D)
    (hinj : Function.Injective (lsqdMatrix D).mulVec) : α = α_exact := by
  obtain ⟨_, _, huniq⟩ := existsUnique_lsqdSolution_of_mulVec_injective D hinj
  exact (huniq α hsol).trans (huniq α_exact (isLeastSquaresSol_lsqd_of_exact D hexact)).symm

end NormalEquations

/-! ### 5. Exact Consistency for Classical Solutions -/

section ClassicalConsistency

/-- Exact consistency of the LSQD linear system for classical solutions: if `u` is a classical
`C²` solution to the elliptic boundary value problem on `Ω` with boundary `∂Ω`, collocation points
lie in `Ω` and `∂Ω`, and each local expansion `localApprox D α i` agrees with `u` on a
neighborhood of its evaluation points, then `lsqdMatrix D *ᵥ α = lsqdRhs D`. -/
theorem mulVec_lsqdMatrix_eq_lsqdRhs_of_classicalSolution {d N Q : ℕ}
    (D : LsqdDiscretization d N Q)
    (Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : Fin N × Fin Q → ℝ)
    (hbasis : ∀ i q, ContDiff ℝ 2 (D.basis i q))
    (hxPDE : ∀ i j, j ∈ D.neighbors i → D.xPDE i j ∈ Ω)
    (hxBC : ∀ m, D.xBC m ∈ «∂Ω»)
    (hu : IsClassicalEllipticSolution D.a D.μ D.β D.γ Ω «∂Ω» D.normal D.f D.g u)
    (hlocPDE : ∀ i j, j ∈ D.neighbors i → localApprox D α i =ᶠ[𝓝 (D.xPDE i j)] u)
    (hlocC₁ : ∀ i j, j ∈ D.neighbors i → i ≠ j → localApprox D α i =ᶠ[𝓝 (D.xC i j)] u)
    (hlocC₂ : ∀ i j, j ∈ D.neighbors i → i ≠ j → localApprox D α j =ᶠ[𝓝 (D.xC i j)] u)
    (hlocBC : ∀ m, localApprox D α (D.bcNode m) =ᶠ[𝓝 (D.xBC m)] u) :
    lsqdMatrix D *ᵥ α = lsqdRhs D := by
  rw [mulVec_lsqdMatrix_eq_lsqdRhs_iff D α hbasis]
  rw [isClassicalEllipticSolution_iff] at hu
  obtain ⟨_, hpde_sol, hbc_sol⟩ := hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hj
    have hnhds := hlocPDE i j hj
    rw [ellipticOperator_def, hnhds.eq_of_nhds, (laplacian_congr_nhds hnhds).eq_of_nhds,
      ← ellipticOperator_def]
    exact hpde_sol (D.xPDE i j) (hxPDE i j hj)
  · intro i j hj hne
    exact (hlocC₁ i j hj hne).eq_of_nhds.trans (hlocC₂ i j hj hne).eq_of_nhds.symm
  · intro i j hj hne k
    rw [(hlocC₁ i j hj hne).fderiv_eq, (hlocC₂ i j hj hne).fderiv_eq]
  · intro m
    have hnhds := hlocBC m
    have hgrad : gradient (localApprox D α (D.bcNode m)) (D.xBC m) = gradient u (D.xBC m) := by
      simp only [gradient, hnhds.fderiv_eq]
    rw [robinBoundaryOperator_def, hnhds.eq_of_nhds, hgrad, ← robinBoundaryOperator_def]
    exact hbc_sol (D.xBC m) (hxBC m)

/-- Global-agreement specialization of `mulVec_lsqdMatrix_eq_lsqdRhs_of_classicalSolution`,
applicable when every local patch expansion reproduces a global classical solution `u`. -/
theorem mulVec_lsqdMatrix_eq_lsqdRhs_of_classicalSolution_eq {d N Q : ℕ}
    (D : LsqdDiscretization d N Q)
    (Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : Fin N × Fin Q → ℝ)
    (hbasis : ∀ i q, ContDiff ℝ 2 (D.basis i q))
    (hxPDE : ∀ i j, j ∈ D.neighbors i → D.xPDE i j ∈ Ω)
    (hxBC : ∀ m, D.xBC m ∈ «∂Ω»)
    (hu : IsClassicalEllipticSolution D.a D.μ D.β D.γ Ω «∂Ω» D.normal D.f D.g u)
    (hglobal : ∀ i x, localApprox D α i x = u x) :
    lsqdMatrix D *ᵥ α = lsqdRhs D :=
  mulVec_lsqdMatrix_eq_lsqdRhs_of_classicalSolution D Ω «∂Ω» u α hbasis hxPDE hxBC hu
    (fun i _ _ ↦ Filter.Eventually.of_forall (hglobal i))
    (fun i _ _ _ ↦ Filter.Eventually.of_forall (hglobal i))
    (fun _ j _ _ ↦ Filter.Eventually.of_forall (hglobal j))
    (fun m ↦ Filter.Eventually.of_forall (hglobal (D.bcNode m)))

end ClassicalConsistency

/-! ### 6. Pure Neumann Constant-Shift Nullspace -/

section PureNeumannNullspace

/-- Shifting the constant-basis coefficient `α (i, q₀)` by `c` at every node `i` shifts every
local expansion `localApprox D α i` uniformly by the constant `c`. -/
theorem localApprox_shift_const {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (q₀ : Fin Q) (hq₀ : ∀ i, D.basis i q₀ = Function.const (EuclideanSpace ℝ (Fin d)) (1 : ℝ))
    (α : Fin N × Fin Q → ℝ) (c : ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    localApprox D (fun iq ↦ if iq.2 = q₀ then α iq + c else α iq) i x =
      localApprox D α i x + c := by
  rw [localApprox_def, localApprox_def]
  have hsplit : ∀ q : Fin Q,
      (if q = q₀ then α (i, q) + c else α (i, q)) * D.basis i q x =
        α (i, q) * D.basis i q x + (if q = q₀ then c * D.basis i q x else 0) := by
    intro q
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp [hq₀ i]

/-- Pure Neumann constant-shift invariance: when `D.a = 0`, `D.β = 0`, and `D.basis i q₀ = 1` at
every node `i`, shifting `α (i, q₀) ↦ α (i, q₀) + c` leaves `lsqdMatrix D *ᵥ α` unchanged. -/
theorem mulVec_lsqdMatrix_pureNeumann_shift {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (ha : D.a = 0) (hβ : D.β = 0)
    (q₀ : Fin Q) (hq₀ : ∀ i, D.basis i q₀ = Function.const (EuclideanSpace ℝ (Fin d)) (1 : ℝ))
    (α : Fin N × Fin Q → ℝ) (c : ℝ) :
    lsqdMatrix D *ᵥ (fun iq ↦ if iq.2 = q₀ then α iq + c else α iq) = lsqdMatrix D *ᵥ α := by
  let α' : Fin N × Fin Q → ℝ := fun iq ↦ if iq.2 = q₀ then α iq + c else α iq
  change lsqdMatrix D *ᵥ α' = lsqdMatrix D *ᵥ α
  have hlap_const : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)), Δ (D.basis i q₀) x = 0 := by
    intro i x
    have hconst : (Function.const (EuclideanSpace ℝ (Fin d)) (1 : ℝ)) = fun _ ↦ (1 : ℝ) := rfl
    rw [hq₀ i, hconst, laplacian_const, Pi.zero_apply]
  have hfderiv_const : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (D.basis i q₀) x = 0 := by
    intro i x
    rw [hq₀ i, fderiv_const, Pi.zero_apply]
  have hgrad_const : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      gradient (D.basis i q₀) x = 0 := by
    intro i x
    simp only [gradient, hfderiv_const i x, map_zero]
  ext r
  cases r with
  | pde p =>
      rw [mulVec_lsqdMatrix_pde, mulVec_lsqdMatrix_pde]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [α']
      split_ifs with hq
      · subst hq
        rw [ha, hlap_const p.1.1 (D.xPDE p.1.1 p.1.2)]
        ring
      · rfl
  | contVal p =>
      rw [mulVec_lsqdMatrix_contVal, mulVec_lsqdMatrix_contVal,
        localApprox_shift_const D q₀ hq₀ α c p.1.1 (D.xC p.1.1 p.1.2),
        localApprox_shift_const D q₀ hq₀ α c p.1.2 (D.xC p.1.1 p.1.2)]
      ring
  | contDeriv p k =>
      rw [mulVec_lsqdMatrix_contDeriv, mulVec_lsqdMatrix_contDeriv]
      have hterm : ∀ (i : Fin N) (q : Fin Q),
          α' (i, q) *
            fderiv ℝ (D.basis i q) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1) =
          α (i, q) *
            fderiv ℝ (D.basis i q) (D.xC p.1.1 p.1.2) (EuclideanSpace.single k 1) := by
        intro i q
        dsimp [α']
        split_ifs with hq
        · subst hq
          rw [hfderiv_const i (D.xC p.1.1 p.1.2), zero_apply, mul_zero, mul_zero]
        · rfl
      congr 1
      · exact Finset.sum_congr rfl fun q _ ↦ hterm p.1.1 q
      · exact Finset.sum_congr rfl fun q _ ↦ hterm p.1.2 q
  | bc m =>
      rw [mulVec_lsqdMatrix_bc, mulVec_lsqdMatrix_bc]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [α']
      split_ifs with hq
      · subst hq
        rw [hβ, hgrad_const (D.bcNode m) (D.xBC m), inner_zero_left]
        ring
      · rfl

/-- Under pure Neumann boundary conditions (`D.a = 0`, `D.β = 0`) with a constant basis function
at every node and `0 < N`, the assembled LSQD matrix fails to be column-injective. -/
theorem not_injective_mulVec_lsqdMatrix_pureNeumann {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (ha : D.a = 0) (hβ : D.β = 0)
    (q₀ : Fin Q) (hq₀ : ∀ i, D.basis i q₀ = Function.const (EuclideanSpace ℝ (Fin d)) (1 : ℝ))
    (hN : 0 < N) : ¬ Function.Injective (lsqdMatrix D).mulVec := by
  intro hinj
  let α₁ : Fin N × Fin Q → ℝ := fun iq ↦ if iq.2 = q₀ then 1 else 0
  have hmul : lsqdMatrix D *ᵥ α₁ = lsqdMatrix D *ᵥ 0 := by
    simpa [α₁] using mulVec_lsqdMatrix_pureNeumann_shift D ha hβ q₀ hq₀ 0 1
  have heq : α₁ = 0 := hinj hmul
  have hval := congrFun heq (⟨0, hN⟩, q₀)
  simp [α₁] at hval

/-- Under pure Neumann boundary conditions (`D.a = 0`, `D.β = 0`) with a constant basis function
at every node and `0 < N`, the unstabilized normal matrix `Aᵀ * A` is singular (`¬ IsUnit`). -/
theorem not_isUnit_normalMatrix_pureNeumann {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (ha : D.a = 0) (hβ : D.β = 0)
    (q₀ : Fin Q) (hq₀ : ∀ i, D.basis i q₀ = Function.const (EuclideanSpace ℝ (Fin d)) (1 : ℝ))
    (hN : 0 < N) : ¬ IsUnit (normalMatrix D) := by
  intro hu
  have hinj : Function.Injective (lsqdMatrix D).mulVec := by
    intro α₁ α₂ hmul
    have hnorm : normalMatrix D *ᵥ α₁ = normalMatrix D *ᵥ α₂ := by
      rw [normalMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul]
    have hdet : IsUnit (normalMatrix D).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    calc
      α₁ = (1 : Matrix (Fin N × Fin Q) (Fin N × Fin Q) ℝ) *ᵥ α₁ := (Matrix.one_mulVec α₁).symm
      _ = ((normalMatrix D)⁻¹ * normalMatrix D) *ᵥ α₁ := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (normalMatrix D)⁻¹ *ᵥ (normalMatrix D *ᵥ α₁) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (normalMatrix D)⁻¹ *ᵥ (normalMatrix D *ᵥ α₂) := by rw [hnorm]
      _ = ((normalMatrix D)⁻¹ * normalMatrix D) *ᵥ α₂ := Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin N × Fin Q) (Fin N × Fin Q) ℝ) *ᵥ α₂ := by
            rw [Matrix.nonsing_inv_mul _ hdet]
      _ = α₂ := Matrix.one_mulVec α₂
  exact not_injective_mulVec_lsqdMatrix_pureNeumann D ha hβ q₀ hq₀ hN hinj

end PureNeumannNullspace

/-! ### 7. Nodal Error Metrics and Built-in *A Posteriori* Jump Error Estimator -/

section ErrorEstimator

/-- Local nodal `L¹` error `|uExact(x_i) - u_i(x_i)|` at node `i`. -/
def localErrorL1 {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ) (i : Fin N) : ℝ :=
  |uExact (D.nodes i) - localApprox D α i (D.nodes i)|

/-- Definitional formula for `localErrorL1`. -/
theorem localErrorL1_def {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ) (i : Fin N) :
    localErrorL1 D uExact α i = |uExact (D.nodes i) - localApprox D α i (D.nodes i)| := rfl

/-- Nonnegativity of `localErrorL1`. -/
theorem localErrorL1_nonneg {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ) (i : Fin N) :
    0 ≤ localErrorL1 D uExact α i := abs_nonneg _

/-- Global nodal `L^∞` error `max_{i} |uExact(x_i) - u_i(x_i)|` across all discretization nodes
(`0` when `N = 0`). -/
def globalErrorLInf {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' h (fun i ↦ localErrorL1 D uExact α i)
  else 0

/-- Definitional formula for `globalErrorLInf`. -/
theorem globalErrorLInf_def {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ) :
    globalErrorLInf D uExact α =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then
        Finset.univ.sup' h (fun i ↦ localErrorL1 D uExact α i)
      else 0 := rfl

/-- Nonnegativity of `globalErrorLInf`. -/
theorem globalErrorLInf_nonneg {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ) :
    0 ≤ globalErrorLInf D uExact α := by
  rw [globalErrorLInf_def]
  split_ifs with h
  · obtain ⟨i, _⟩ := h
    exact (localErrorL1_nonneg D uExact α i).trans
      (Finset.le_sup' (fun j ↦ localErrorL1 D uExact α j) (Finset.mem_univ i))
  · exact le_rfl

/-- Every local nodal error is bounded above by the global `L^∞` nodal error. -/
theorem localErrorL1_le_globalErrorLInf {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ) (i : Fin N) :
    localErrorL1 D uExact α i ≤ globalErrorLInf D uExact α := by
  rw [globalErrorLInf_def]
  split_ifs with h
  · exact Finset.le_sup' (fun j ↦ localErrorL1 D uExact α j) (Finset.mem_univ i)
  · exact absurd ⟨i, Finset.mem_univ i⟩ h

/-- Upper bound for `globalErrorLInf` when `0 < N`. -/
theorem globalErrorLInf_le {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ)
    (hN : 0 < N) {M : ℝ} (hM : ∀ i, localErrorL1 D uExact α i ≤ M) :
    globalErrorLInf D uExact α ≤ M := by
  rw [globalErrorLInf_def]
  split_ifs with h
  · exact Finset.sup'_le _ _ fun i _ ↦ hM i
  · exact absurd ⟨⟨0, hN⟩, Finset.mem_univ _⟩ h

/-- Upper bound for `globalErrorLInf` by any nonnegative constant `M` bounding all nodal errors. -/
theorem globalErrorLInf_le_of_nonneg {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (uExact : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin N × Fin Q → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, localErrorL1 D uExact α i ≤ M) :
    globalErrorLInf D uExact α ≤ M := by
  rw [globalErrorLInf_def]
  split_ifs with h
  · exact Finset.sup'_le _ _ fun i _ ↦ hM i
  · exact hM0

/-- Built-in *a posteriori* jump error estimator `max_{l₁, l₂ ∈ L} |u_{l₁}(x) - u_{l₂}(x)|`
measuring the maximum inter-patch discrepancy at `x` across neighboring patches `L` (`0` when `L` is
empty). -/
def errorEstimator {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (L : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (L ×ˢ L).Nonempty then
    (L ×ˢ L).sup' h fun p ↦ |localApprox D α p.1 x - localApprox D α p.2 x|
  else 0

/-- Definitional formula for `errorEstimator`. -/
theorem errorEstimator_def {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (L : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    errorEstimator D α L x =
      if h : (L ×ˢ L).Nonempty then
        (L ×ˢ L).sup' h fun p ↦ |localApprox D α p.1 x - localApprox D α p.2 x|
      else 0 := rfl

/-- Nonnegativity of `errorEstimator`. -/
theorem errorEstimator_nonneg {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (L : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ errorEstimator D α L x := by
  rw [errorEstimator_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun q : Fin N × Fin N ↦ |localApprox D α q.1 x - localApprox D α q.2 x|)
        hp)
  · exact le_rfl

/-- Pairwise jump bound: for any two patches `l₁, l₂ ∈ L`, the jump `|u_{l₁}(x) - u_{l₂}(x)|` is
bounded above by `errorEstimator D α L x`. -/
theorem abs_sub_le_errorEstimator {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) {L : Finset (Fin N)} {l₁ l₂ : Fin N}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (x : EuclideanSpace ℝ (Fin d)) :
    |localApprox D α l₁ x - localApprox D α l₂ x| ≤ errorEstimator D α L x := by
  rw [errorEstimator_def]
  have hp : (l₁, l₂) ∈ L ×ˢ L := Finset.mem_product.mpr ⟨hl₁, hl₂⟩
  split_ifs with h
  · exact Finset.le_sup'
      (fun q : Fin N × Fin N ↦ |localApprox D α q.1 x - localApprox D α q.2 x|) hp
  · exact absurd ⟨(l₁, l₂), hp⟩ h

/-- Zero-jump characterization: `errorEstimator D α L x = 0` if and only if all patches in `L`
agree at `x`. -/
theorem errorEstimator_eq_zero_iff {d N Q : ℕ} (D : LsqdDiscretization d N Q)
    (α : Fin N × Fin Q → ℝ) (L : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    errorEstimator D α L x = 0 ↔
      ∀ l₁ ∈ L, ∀ l₂ ∈ L, localApprox D α l₁ x = localApprox D α l₂ x := by
  constructor
  · intro hest l₁ hl₁ l₂ hl₂
    have hle : |localApprox D α l₁ x - localApprox D α l₂ x| ≤ 0 :=
      (abs_sub_le_errorEstimator D α hl₁ hl₂ x).trans_eq hest
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · intro heq
    refine le_antisymm ?_ (errorEstimator_nonneg D α L x)
    rw [errorEstimator_def]
    split_ifs with h
    · refine Finset.sup'_le _ _ fun p hp ↦ ?_
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
      rw [heq p.1 hp₁ p.2 hp₂, sub_self, abs_zero]
    · exact le_rfl

/-- If every patch in `L` has pointwise error at most `M` (`0 ≤ M`) relative to `uExact` at `x`,
then `errorEstimator D α L x ≤ 2 * M`. -/
theorem errorEstimator_le_two_mul_of_le {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (uExact : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : Fin N × Fin Q → ℝ) (L : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM : 0 ≤ M) (herr : ∀ l ∈ L, |uExact x - localApprox D α l x| ≤ M) :
    errorEstimator D α L x ≤ 2 * M := by
  rw [errorEstimator_def]
  split_ifs with h
  · refine Finset.sup'_le _ _ fun p hp ↦ ?_
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have htri : |localApprox D α p.1 x - localApprox D α p.2 x| ≤
        |uExact x - localApprox D α p.2 x| + |uExact x - localApprox D α p.1 x| := by
      have hid : localApprox D α p.1 x - localApprox D α p.2 x =
          (uExact x - localApprox D α p.2 x) - (uExact x - localApprox D α p.1 x) := by ring
      rw [hid]
      exact abs_sub _ _
    linarith [herr p.1 hp₁, herr p.2 hp₂]
  · linarith

/-- Two-sided triangle-inequality upper bound: for any nonempty patch set `L`, the jump estimator
at `x` is bounded above by twice the maximum pointwise error across patches in `L`. -/
theorem errorEstimator_le_two_mul_max_error {d N Q : ℕ}
    (D : LsqdDiscretization d N Q) (uExact : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : Fin N × Fin Q → ℝ) {L : Finset (Fin N)} (hL : L.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    errorEstimator D α L x ≤ 2 * L.sup' hL (fun l ↦ |uExact x - localApprox D α l x|) := by
  let M : ℝ := L.sup' hL (fun l ↦ |uExact x - localApprox D α l x|)
  obtain ⟨l₀, hl₀⟩ := hL
  have hM0 : 0 ≤ M :=
    (abs_nonneg (uExact x - localApprox D α l₀ x)).trans
      (Finset.le_sup' (fun l ↦ |uExact x - localApprox D α l x|) hl₀)
  exact errorEstimator_le_two_mul_of_le D uExact α L x hM0 fun l hl ↦
    Finset.le_sup' (fun j ↦ |uExact x - localApprox D α j x|) hl

private noncomputable def coordProj1D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)

private lemma coordProj1D_apply (x : EuclideanSpace ℝ (Fin 1)) : coordProj1D x = x 0 :=
  EuclideanSpace.basisFun_inner (Fin 1) ℝ x 0

private lemma hasFDerivAt_comp_coord0 {φ φ' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) (φ' (x 0) • coordProj1D) x := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) = φ ∘ coordProj1D := by
    ext y
    simp [coordProj1D_apply]
  rw [hfn]
  convert (h1 (coordProj1D x)).comp_hasFDerivAt x coordProj1D.hasFDerivAt using 1
  simp [coordProj1D_apply]

private lemma fderiv_comp_coord0_single {φ φ' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x
      (EuclideanSpace.single 0 (1 : ℝ)) = φ' (x 0) := by
  rw [(hasFDerivAt_comp_coord0 h1 x).fderiv]
  simp [coordProj1D_apply]

private lemma laplacian_comp_coord0 {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : ∀ t, HasDerivAt φ' (φ'' t) t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x = φ'' (x 0) := by
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
      fun y ↦ φ' (coordProj1D y) • coordProj1D := by
    ext y v
    rw [(hasFDerivAt_comp_coord0 h1 y).fderiv]
    simp [coordProj1D_apply]
  have h2f : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)))
      ((φ'' (coordProj1D x) • coordProj1D).smulRight coordProj1D) x := by
    rw [hfderiv]
    exact ((h2 (coordProj1D x)).comp_hasFDerivAt x coordProj1D.hasFDerivAt).smul_const coordProj1D
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, h2f.fderiv]
  simp [coordProj1D_apply]

/-- Explicit 1D full-column-rank LSQD witness demonstrating that the *a posteriori* jump error
estimator is not a lower bound for the actual discretization error: there exist a valid 2-node,
degree-1 (`Q = 2`) 1D LSQD discretization `D`, a classical `C²` solution `uExact` to the Dirichlet
Poisson problem on `(0, 1)`, and the unique least-squares solution `α` to `lsqdMatrix D *ᵥ α =
lsqdRhs D` such that `errorEstimator D α Finset.univ x = 0` at the interface midpoint `x = 1/2`
while `0 < globalErrorLInf D uExact α` (specifically `globalErrorLInf D uExact α = 2 / 27`). -/
theorem exists_errorEstimator_lt_actualError :
    ∃ (N Q : ℕ) (D : LsqdDiscretization 1 N Q)
      (Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin 1)))
      (uExact : EuclideanSpace ℝ (Fin 1) → ℝ)
      (α : Fin N × Fin Q → ℝ)
      (L : Finset (Fin N))
      (x : EuclideanSpace ℝ (Fin 1)),
      HasVicinityCollocation D «∂Ω» ∧
      Function.Injective (lsqdMatrix D).mulVec ∧
      IsClassicalEllipticSolution D.a D.μ D.β D.γ Ω «∂Ω» D.normal D.f D.g uExact ∧
      lsqdMatrix D *ᵥ α = lsqdRhs D ∧
      errorEstimator D α L x = 0 ∧
      0 < globalErrorLInf D uExact α ∧
      errorEstimator D α L x < globalErrorLInf D uExact α := by
  let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t]
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 < y 0 ∧ y 0 < 1}
  let «∂Ω» : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 = 0 ∨ y 0 = 1}
  let uExact : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0 * (1 - y 0) * (2 * y 0 - 1)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 12 * y 0 - 6
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt (1 / 3), pt (2 / 3)]
  let basis : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i q y ↦ basis1D (nodes i 0) (1 / 3) q.1 (y 0)
  let D : LsqdDiscretization 1 2 2 :=
    { a := 0, μ := 1, β := 1, γ := 0, f := f, g := g, normal := fun _ ↦ pt 1, nodes := nodes,
      basis := basis, neighbors := fun _ ↦ Finset.univ, xPDE := fun _ _ ↦ pt (1 / 2),
      xC := fun _ _ ↦ pt (1 / 2), bcCount := 2, bcNode := ![0, 1], xBC := ![pt 0, pt 1] }
  have h0_mem : ∀ i : Fin 2, pt (1 / 3) ∈ Finset.image D.nodes (D.neighbors i) :=
    fun _ ↦ Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have h1_mem : ∀ i : Fin 2, pt (2 / 3) ∈ Finset.image D.nodes (D.neighbors i) :=
    fun _ ↦ Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
  have hmid_vic : ∀ i : Fin 2, pt (1 / 2) ∈ vicinity (Finset.image D.nodes (D.neighbors i)) := by
    intro i
    have hcomb : (1 / 2 : ℝ) • pt (1 / 3) + (1 / 2 : ℝ) • pt (2 / 3) = pt (1 / 2) := by
      ext k
      fin_cases k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt]
      norm_num
    rw [← hcomb]
    exact convex_vicinity _ (mem_vicinity_of_mem (h0_mem i)) (mem_vicinity_of_mem (h1_mem i))
      (by norm_num) (by norm_num) (by norm_num)
  have hbasis_smooth : ∀ i q : Fin 2, ContDiff ℝ 2 (D.basis i q) := by
    intro i q
    have hcomp : D.basis i q = basis1D (nodes i 0) (1 / 3) q.1 ∘ coordProj1D := by
      ext y
      simp [D, basis, coordProj1D_apply]
    rw [hcomp]
    exact ((contDiff_basis1D (nodes i 0) (1 / 3) q.1).comp coordProj1D.contDiff).of_le (by decide)
  have hcolloc : HasVicinityCollocation D «∂Ω» := by
    rw [hasVicinityCollocation_iff]
    refine ⟨fun i ↦ Finset.mem_univ i, fun i _ _ ↦ hmid_vic i, fun i _ _ ↦ hmid_vic i,
      fun m ↦ ?_, hbasis_smooth⟩
    fin_cases m <;> simp [D, «∂Ω», pt]
  have hbasis_deriv : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 1)),
      fderiv ℝ (D.basis i 1) y (EuclideanSpace.single 0 (1 : ℝ)) = 3 := by
    intro i y
    have hfn : D.basis i 1 = fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 - nodes i 0) / (1 / 3) := by
      ext z
      simp [D, basis, basis1D_def]
    have hd : ∀ t : ℝ, HasDerivAt (fun t ↦ (t - nodes i 0) / (1 / 3 : ℝ)) 3 t := by
      intro t
      have h := ((hasDerivAt_id t).sub_const (nodes i 0)).div_const (1 / 3 : ℝ)
      rw [show (1 : ℝ) / (1 / 3 : ℝ) = 3 by norm_num] at h
      exact h
    rw [hfn]
    exact fderiv_comp_coord0_single hd y
  have hinj : Function.Injective (lsqdMatrix D).mulVec := by
    intro β₁ β₂ hβeq
    let β : Fin 2 × Fin 2 → ℝ := β₁ - β₂
    have hβ : lsqdMatrix D *ᵥ β = 0 := by
      change (lsqdMatrix D).mulVec (β₁ - β₂) = 0
      rw [Matrix.mulVec_sub, hβeq, sub_self]
    have hcval := congrFun hβ
      (LsqdRow.contVal ⟨(0, 1), (mem_offDiagNeighborPairs D _).mpr ⟨Finset.mem_univ _, by decide⟩⟩)
    have hcder := congrFun hβ
      (LsqdRow.contDeriv ⟨(0, 1), (mem_offDiagNeighborPairs D _).mpr ⟨Finset.mem_univ _, by decide⟩⟩
        0)
    have hbc0 := congrFun hβ (LsqdRow.bc 0)
    have hbc1 := congrFun hβ (LsqdRow.bc 1)
    simp only [Pi.zero_apply, mulVec_lsqdMatrix_contVal, localApprox_def, Fin.sum_univ_two]
      at hcval
    simp only [Pi.zero_apply, mulVec_lsqdMatrix_contDeriv, Fin.sum_univ_two, hbasis_deriv]
      at hcder
    simp only [Pi.zero_apply, mulVec_lsqdMatrix_bc, Fin.sum_univ_two] at hbc0 hbc1
    have h00 : basis 0 0 (pt (1 / 2)) = 1 := by simp [basis]
    have h10 : basis 1 0 (pt (1 / 2)) = 1 := by simp [basis]
    have h01 : basis 0 1 (pt (1 / 2)) = 1 / 2 := by
      simp [basis, nodes, basis1D_def, pt]; norm_num
    have h11 : basis 1 1 (pt (1 / 2)) = -(1 / 2) := by
      simp [basis, nodes, basis1D_def, pt]; norm_num
    have hb00 : basis 0 0 (pt 0) = 1 := by simp [basis]
    have hb01 : basis 0 1 (pt 0) = -1 := by
      simp [basis, nodes, basis1D_def, pt]
    have hb10 : basis 1 0 (pt 1) = 1 := by simp [basis]
    have hb11 : basis 1 1 (pt 1) = 1 := by
      simp [basis, nodes, basis1D_def, pt]; norm_num
    have hder0 : fderiv ℝ (basis 0 0) (pt (1 / 2)) (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
      have hfn : basis 0 0 = fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) := by
        ext y; simp [basis]
      rw [hfn, (hasFDerivAt_const (1 : ℝ) (pt (1 / 2))).fderiv, zero_apply]
    have hder1 : fderiv ℝ (basis 1 0) (pt (1 / 2)) (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
      have hfn : basis 1 0 = fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) := by
        ext y; simp [basis]
      rw [hfn, (hasFDerivAt_const (1 : ℝ) (pt (1 / 2))).fderiv, zero_apply]
    change _ = 0 at hcval hcder hbc0 hbc1
    dsimp only [D] at hcval hcder hbc0 hbc1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hbc0 hbc1
    rw [h00, h01, h10, h11] at hcval
    rw [hder0, hder1] at hcder
    rw [hb00, hb01] at hbc0
    rw [hb10, hb11] at hbc1
    simp only [zero_mul, add_zero, one_mul] at hbc0 hbc1
    have hβ01 : β (0, 1) = 0 := by linarith
    have hβ11 : β (1, 1) = 0 := by linarith
    have hβ00 : β (0, 0) = 0 := by linarith
    have hβ10 : β (1, 0) = 0 := by linarith
    have hdiff0 : β = 0 := by
      ext ⟨i, q⟩
      fin_cases i <;> fin_cases q <;> simp [hβ00, hβ01, hβ10, hβ11]
    exact sub_eq_zero.mp hdiff0
  have hu : IsClassicalEllipticSolution D.a D.μ D.β D.γ Ω «∂Ω» D.normal D.f D.g uExact := by
    have hcont : ContDiff ℝ 2 uExact := by
      have hu_eq : uExact =
          fun y ↦ coordProj1D y * (1 - coordProj1D y) * (2 * coordProj1D y - 1) := by
        ext y; simp [uExact, coordProj1D_apply]
      rw [hu_eq]
      exact (((coordProj1D.contDiff.mul (contDiff_const.sub coordProj1D.contDiff)).mul
        ((contDiff_const.mul coordProj1D.contDiff).sub contDiff_const)) :
        ContDiff ℝ ⊤ _).of_le (by decide)
    refine ⟨hcont.contDiffOn, ?_, ?_⟩
    · intro y _
      have hd1 : ∀ t : ℝ, HasDerivAt (fun t ↦ t * (1 - t) * (2 * t - 1))
          (-6 * t ^ 2 + 6 * t - 1) t := by
        intro t
        have h :=
          ((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).mul
            (((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)).sub
              (hasDerivAt_const t (1 : ℝ)))
        have hval : (1 * (1 - t) + t * (0 - 1)) * (2 * t - 1) +
            t * (1 - t) * (0 * t + 2 * 1 - 0) = -6 * t ^ 2 + 6 * t - 1 := by ring
        exact hval ▸ h
      have hd2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ -6 * t ^ 2 + 6 * t - 1) (-12 * t + 6) t := by
        intro t
        have h := (((hasDerivAt_const t (-6 : ℝ)).mul ((hasDerivAt_id t).pow 2)).add
          ((hasDerivAt_const t (6 : ℝ)).mul (hasDerivAt_id t))).sub (hasDerivAt_const t (1 : ℝ))
        have hval : 0 * t ^ 2 + -6 * (↑2 * t ^ (2 - 1) * 1) + (0 * t + 6 * 1) - 0 =
            -12 * t + 6 := by ring
        exact hval ▸ h
      have hlap : Δ uExact y = -12 * y 0 + 6 := laplacian_comp_coord0 hd1 hd2 y
      rw [ellipticOperator_def, hlap]
      dsimp only [D, f]
      ring
    · intro y hy
      rw [robinBoundaryOperator_def]
      dsimp only [D, g]
      simp only [zero_mul, add_zero, one_mul]
      rcases hy with hy0 | hy1
      · simp [uExact, hy0]
      · simp [uExact, hy1]
  have hexact : lsqdMatrix D *ᵥ (0 : Fin 2 × Fin 2 → ℝ) = lsqdRhs D := by
    rw [Matrix.mulVec_zero]
    ext r
    cases r with
    | pde p =>
        change (0 : ℝ) = 12 * (1 / 2 : ℝ) - 6
        norm_num
    | contVal p => rfl
    | contDeriv p k => rfl
    | bc m => rfl
  have hest : errorEstimator D (0 : Fin 2 × Fin 2 → ℝ) Finset.univ (pt (1 / 2)) = 0 := by
    rw [errorEstimator_eq_zero_iff]
    intro l₁ _ l₂ _
    simp
  have herr0 : localErrorL1 D uExact (0 : Fin 2 × Fin 2 → ℝ) 0 = 2 / 27 := by
    rw [localErrorL1_def, localApprox_zero, sub_zero]
    change |(1 / 3 : ℝ) * (1 - 1 / 3) * (2 * (1 / 3) - 1)| = 2 / 27
    norm_num
  have hgl_pos : 0 < globalErrorLInf D uExact (0 : Fin 2 × Fin 2 → ℝ) := by
    have hle : (2 / 27 : ℝ) ≤ globalErrorLInf D uExact 0 :=
      herr0 ▸ localErrorL1_le_globalErrorLInf D uExact 0 0
    linarith
  exact ⟨2, 2, D, Ω, «∂Ω», uExact, 0, Finset.univ, pt (1 / 2),
    hcolloc, hinj, hu, hexact, hest, hgl_pos, hest ▸ hgl_pos⟩

end ErrorEstimator

end Papers.arxiv_2406_13872
