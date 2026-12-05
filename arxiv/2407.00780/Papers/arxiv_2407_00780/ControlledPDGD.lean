module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Revati Gunjal, Syed Shadab Nayyer, Sushama
   Wagh, Navdeep Singh, "Unified Control Framework: A Novel Perspective on Constrained
   Optimization, Optimization-based Control, and Parameter Estimation", arXiv:2407.00780,
   https://arxiv.org/abs/2407.00780. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.PosDef

/-!
# Controlled and Projected Primal-Dual Gradient Dynamics

Formalization of the constrained-optimization framework from Section 2.1–2.3 of Gunjal, Nayyer,
Wagh, and Singh (`arXiv:2407.00780`, `2024-06-30`) under standard Lean axioms:

1. **Constrained optimization, strong monotonicity, and Hessian coercivity**:
   `feasibleSet`, `dualOrthant`, `lagrangian` (with primal/dual gradients and `IsSaddlePoint`),
   `IsStronglyMonotoneGrad`, `HasStrongConvexHessian`, and both directions of the equivalence
   between `μ • 1 ≤ hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x` and
   `StrongConvexOn Set.univ μ f` for `C²` functions.
2. **Controlled PDGD and invariant manifold**:
   `pdgdManifold`, `pdgdPrimalField`, `pdgdTargetField`, `pdgdStorage`, and `pdgdControl`, proving
   tangent annihilation, storage dissipation `S' = -α * S`, exponential attractivity, and exact
   forward invariance of the implicit manifold.
3. **Repaired target stability and counterexamples**:
   for affine constraints `g(x) = L x - b` (including matrix constraints `A *ᵥ x - b` with
   `Aᵀ * A ≤ q₂ • 1`), Krasovskii Lyapunov velocity decay, strong monotonicity of the negative
   target field with unique equilibrium `xEq`, state convergence `‖x t - xEq‖`, and two
   `EuclideanSpace ℝ (Fin 1)` counterexamples showing why `0 < μ - k * q₂` cannot be omitted or
   replaced by `k < q₂`.
4. **Projected primal-dual dynamics**:
   Euclidean projection `projConvex`, variational inequality and `1`-Lipschitz non-expansiveness,
   differentiability of `(1 / 2) * ‖x - projConvex ... x‖ ^ 2`, Lipschitz continuity and
   interior-step reduction of `projectedPrimalField`, exponential distance decay and forward
   invariance of `X` for `0 ≤ β`, and triviality at `α_x = 0, β = 0`.

## Main declarations

* `feasibleSet`, `dualOrthant`, `lagrangian`, `IsSaddlePoint`, `IsStronglyMonotoneGrad`,
  `HasStrongConvexHessian`, `strongConvexOn_of_hessianMatrix_le`,
  `hessianMatrix_le_of_strongConvexOn`, `hasStrongConvexHessian_iff_isStronglyMonotoneGrad`.
* `pdgdManifold`, `pdgdPrimalField`, `pdgdTargetField`, `pdgdStorage`, `pdgdControl`,
  `tangent_annihilation_pdgdManifold`, `hasDerivAt_pdgdStorage`, `pdgdStorage_le_exp`,
  `mem_pdgdManifold_of_mem`.
* `toEuclideanCLM`, `adjoint_toEuclideanCLM`, `transpose_mul_self_le_iff`,
  `hasDerivAt_krasovskiiLyapunov`, `norm_deriv_target_le_exp`, `targetField_dissipative`,
  `existsUnique_eq_targetField`, `target_exp_stable`, `target_exp_stable_matrix`,
  `counterexample_without_pos_gap`, `counterexample_k_lt_q2_insufficient`.
* `projConvex`, `inner_sub_projConvex_le_zero`, `eq_projConvex_iff`, `projConvex_eq_self`,
  `lipschitzWith_one_projConvex`, `hasGradientAt_half_dist_sq_projConvex`,
  `projectedPrimalField`, `lipschitzWith_projectedPrimalField`,
  `projectedPrimalField_eq_of_sub_mem`, `norm_sub_projConvex_le_exp_projectedPrimalField`,
  `forward_invariant_projectedPrimalField`, `projectedPrimalField_zero_zero`,
  `const_of_projectedPrimalField_zero_zero`.

## Source correspondence

* `main.tex`, Section 2.1 (`\label{Control in PD}`, lines 117–278),
  Section 2.2 (lines 279–324), and Section 2.3 (lines 325–341).

## Formalization Notes

* Section 2.2 (Lemma 2): the source states `k ≪ q₂` after `μ - k * q₂ > 0` and writes a matrix
  `γ = ∇²f(x) - k ∇ᵀg(x)∇g(x)` in `V̇ ≤ -γ V`. The sharp scalar Krasovskii rate is
  `2 * (μ - k * q₂)` and `k < q₂` does not imply `0 < μ - k * q₂`
  (`counterexample_without_pos_gap`, `counterexample_k_lt_q2_insufficient`).
* Section 2.3: setting `α_x = β = 0` annihilates `projectedPrimalField` identically
  (`projectedPrimalField_zero_zero`, `const_of_projectedPrimalField_zero_zero`).
-/

@[expose] public section

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00780

/-! ### Section 2.1: Constrained Optimization, Assumption 1, and Definition 1 -/

section ConstrainedOptimization

/-- Inequality-constrained feasible set `{x | ∀ i, g x i ≤ 0}` in `EuclideanSpace ℝ (Fin n)`. -/
def feasibleSet {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, g x i ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    feasibleSet g = {x | ∀ i, g x i ≤ 0} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ feasibleSet g ↔ ∀ i, g x i ≤ 0 := Iff.rfl

/-- The feasible set is closed when each constraint coordinate is continuous. -/
theorem isClosed_feasibleSet {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ i, Continuous fun x ↦ g x i) : IsClosed (feasibleSet g) := by
  have heq : feasibleSet g = ⋂ i, {x | g x i ≤ 0} := by ext x; simp
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_le (hg i) continuous_const

/-- The feasible set is convex when each constraint coordinate is convex on `Set.univ`. -/
theorem convex_feasibleSet {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ i, ConvexOn ℝ Set.univ fun x ↦ g x i) : Convex ℝ (feasibleSet g) := by
  intro x hx y hy a b ha hb hab i
  have hle := (hg i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle
  exact hle.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy i)))

/-- Nonnegative dual orthant `{λ | ∀ i, 0 ≤ λ i}` in `EuclideanSpace ℝ (Fin m)`. -/
def dualOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {lam | ∀ i, 0 ≤ lam i}

/-- Definitional unfolding of `dualOrthant`. -/
theorem dualOrthant_def (m : ℕ) : dualOrthant m = {lam | ∀ i, 0 ≤ lam i} := rfl

/-- Membership characterization for `dualOrthant`. -/
@[simp, grind =]
theorem mem_dualOrthant_iff (m : ℕ) (lam : EuclideanSpace ℝ (Fin m)) :
    lam ∈ dualOrthant m ↔ ∀ i, 0 ≤ lam i := Iff.rfl

/-- Zero belongs to `dualOrthant m`. -/
theorem zero_mem_dualOrthant (m : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ dualOrthant m :=
  fun _ ↦ le_rfl

/-- Lagrangian `L(x, λ) = f x + ⟪λ, g x⟫_ℝ` associated with objective `f` and constraints `g`. -/
noncomputable def lagrangian {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + ⟪lam, g x⟫_ℝ

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    lagrangian f g x lam = f x + ⟪lam, g x⟫_ℝ := rfl

/-- Coordinate-sum expansion of `lagrangian`. -/
theorem lagrangian_eq_sum {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    lagrangian f g x lam = f x + ∑ i, lam i * g x i := by
  simp only [lagrangian, PiLp.inner_apply, Real.inner_apply]

/-- Primal Fréchet gradient of `lagrangian f g · lam` at a differentiable point `(f, g)`. -/
theorem hasGradientAt_lagrangian_primal {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasGradientAt (fun y ↦ lagrangian f g y lam)
      (gradient f x + (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinner : HasFDerivAt (fun y ↦ ⟪lam, g y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam)) x := by
    have hcomp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) lam).hasFDerivAt.comp x
      hg.hasFDerivAt
    have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam)) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) lam).comp (fderiv ℝ g x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.adjoint_inner_left]
    rw [heq]; exact hcomp
  have hadd := hf.hasGradientAt.hasFDerivAt.fun_add hinner
  rwa [← map_add] at hadd

/-- Exact formula for the primal gradient of `lagrangian`. -/
theorem gradient_lagrangian_primal {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ lagrangian f g y lam) x =
      gradient f x + (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam :=
  (hasGradientAt_lagrangian_primal hf hg).gradient

/-- Dual gradient of `lagrangian f g x ·` is `g x`. -/
theorem hasGradientAt_lagrangian_dual {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun l ↦ lagrangian f g x l) (g x) lam := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : (fun l : EuclideanSpace ℝ (Fin m) ↦ lagrangian f g x l) =
      fun l ↦ f x + InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (g x) l := by
    ext l; rw [lagrangian_def, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hdual]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (g x)).hasFDerivAt.const_add (f x)

/-- Exact formula for the dual gradient of `lagrangian`. -/
theorem gradient_lagrangian_dual {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    gradient (fun l ↦ lagrangian f g x l) lam = g x :=
  (hasGradientAt_lagrangian_dual f g x lam).gradient

/-- Saddle point `(x^*, λ^*) ∈ X × Λ` of `lagrangian f g`. -/
def IsSaddlePoint {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  xStar ∈ X ∧ lamStar ∈ Λ ∧ ∀ x ∈ X, ∀ lam ∈ Λ,
    lagrangian f g xStar lam ≤ lagrangian f g xStar lamStar ∧
      lagrangian f g xStar lamStar ≤ lagrangian f g x lamStar

/-- Definitional unfolding of `IsSaddlePoint`. -/
theorem isSaddlePoint_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint f g X Λ xStar lamStar ↔
      xStar ∈ X ∧ lamStar ∈ Λ ∧ ∀ x ∈ X, ∀ lam ∈ Λ,
        lagrangian f g xStar lam ≤ lagrangian f g xStar lamStar ∧
          lagrangian f g xStar lamStar ≤ lagrangian f g x lamStar := Iff.rfl

/-- Characterization of `IsSaddlePoint`. -/
@[simp, grind =]
theorem isSaddlePoint_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint f g X Λ xStar lamStar ↔
      xStar ∈ X ∧ lamStar ∈ Λ ∧ ∀ x ∈ X, ∀ lam ∈ Λ,
        lagrangian f g xStar lam ≤ lagrangian f g xStar lamStar ∧
          lagrangian f g xStar lamStar ≤ lagrangian f g x lamStar := Iff.rfl

private lemma inner_nonpos_of_dualOrthant_of_feasible {m : ℕ}
    {lam y : EuclideanSpace ℝ (Fin m)} (hlam : ∀ i, 0 ≤ lam i) (hy : ∀ i, y i ≤ 0) :
    ⟪lam, y⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [Real.inner_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (hy i)

/-- A saddle point on `feasibleSet g × dualOrthant m` satisfies complementary slackness and
globally minimizes `f` over `feasibleSet g`. -/
theorem IsSaddlePoint.isMinOn_of_mem_feasibleSet {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hs : IsSaddlePoint f g (feasibleSet g) (dualOrthant m) xStar lamStar) :
    ⟪lamStar, g xStar⟫_ℝ = 0 ∧ IsMinOn f (feasibleSet g) xStar := by
  obtain ⟨hxStar, hlamStar, hineq⟩ := hs
  have hzero := (hineq xStar hxStar 0 (zero_mem_dualOrthant m)).1
  simp only [lagrangian_def, inner_zero_left, add_zero] at hzero
  have hcomp : ⟪lamStar, g xStar⟫_ℝ = 0 :=
    le_antisymm (inner_nonpos_of_dualOrthant_of_feasible hlamStar hxStar) (by linarith)
  refine ⟨hcomp, fun x hx ↦ ?_⟩
  have hright := (hineq x hx lamStar hlamStar).2
  simp only [lagrangian_def, hcomp, add_zero] at hright
  exact hright.trans (add_le_of_nonpos_right (inner_nonpos_of_dualOrthant_of_feasible hlamStar hx))

/-- A global saddle point on `Set.univ × dualOrthant m` satisfies feasibility, complementary
slackness, and constrained optimality on `feasibleSet g`. -/
theorem IsSaddlePoint.kkt_of_univ {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hs : IsSaddlePoint f g Set.univ (dualOrthant m) xStar lamStar) :
    xStar ∈ feasibleSet g ∧ (∀ i, lamStar i * g xStar i = 0) ∧
      IsMinOn f (feasibleSet g) xStar := by
  obtain ⟨_, hlamStar, hineq⟩ := hs
  have hfeas : xStar ∈ feasibleSet g := fun i ↦ by
    let l : EuclideanSpace ℝ (Fin m) := lamStar + EuclideanSpace.single i 1
    have hl : l ∈ dualOrthant m := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [l] using add_nonneg (hlamStar j) zero_le_one
      · simp [l, PiLp.add_apply, hj, hlamStar j]
    have hle := (hineq xStar (Set.mem_univ _) l hl).1
    simp only [lagrangian_def, l, inner_add_left, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_one, one_mul] at hle
    linarith
  have hzero := (hineq xStar (Set.mem_univ _) 0 (zero_mem_dualOrthant m)).1
  simp only [lagrangian_def, inner_zero_left, add_zero] at hzero
  have hterm_nonpos : ∀ i : Fin m, lamStar i * g xStar i ≤ 0 :=
    fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hlamStar i) (hfeas i)
  have hsum_nonneg : 0 ≤ ∑ i, lamStar i * g xStar i := by
    have hin : ⟪lamStar, g xStar⟫_ℝ = ∑ i, lamStar i * g xStar i := by
      simp [PiLp.inner_apply, mul_comm]
    linarith
  have hcs : ∀ i, lamStar i * g xStar i = 0 := fun i ↦ by
    have hsum_zero : ∑ j, lamStar j * g xStar j = 0 :=
      le_antisymm (Finset.sum_nonpos fun j _ ↦ hterm_nonpos j) hsum_nonneg
    have hneg_zero : ∑ j, -(lamStar j * g xStar j) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hterm_nonpos j)).mp
      hneg_zero i (Finset.mem_univ i)
    linarith
  have hmin : IsMinOn f (feasibleSet g) xStar := fun x hx ↦ by
    have hright := (hineq x (Set.mem_univ _) lamStar hlamStar).2
    have hin : ⟪lamStar, g xStar⟫_ℝ = 0 := by simp [PiLp.inner_apply, mul_comm, hcs]
    simp only [lagrangian_def, hin, add_zero] at hright
    exact hright.trans
      (add_le_of_nonpos_right (inner_nonpos_of_dualOrthant_of_feasible hlamStar hx))
  exact ⟨hfeas, hcs, hmin⟩

/-- Strong monotonicity of `∇f` with modulus `μ > 0`:
`μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ` for all `x₁, x₂`. -/
def IsStronglyMonotoneGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x₁ x₂, μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ

/-- Definitional unfolding of `IsStronglyMonotoneGrad`. -/
theorem isStronglyMonotoneGrad_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) :
    IsStronglyMonotoneGrad f μ ↔
      0 < μ ∧ ∀ x₁ x₂, μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ := Iff.rfl

/-- Characterization of `IsStronglyMonotoneGrad`. -/
@[simp, grind =]
theorem isStronglyMonotoneGrad_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) :
    IsStronglyMonotoneGrad f μ ↔
      0 < μ ∧ ∀ x₁ x₂, μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ := Iff.rfl

/-- Second-order strong convexity condition: `0 < μ` and `μ • 1 ≤ ∇²f(x)` in `MatrixOrder`. -/
def HasStrongConvexHessian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x, μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x

/-- Definitional unfolding of `HasStrongConvexHessian`. -/
theorem hasStrongConvexHessian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) :
    HasStrongConvexHessian f μ ↔
      0 < μ ∧ ∀ x, μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x := Iff.rfl

/-- Characterization of `HasStrongConvexHessian`. -/
@[simp, grind =]
theorem hasStrongConvexHessian_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) :
    HasStrongConvexHessian f μ ↔
      0 < μ ∧ ∀ x, μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x := Iff.rfl

private lemma dotProduct_hessianMatrix_eq_inner {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    star (WithLp.ofLp v) ⬝ᵥ
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x *ᵥ WithLp.ofLp v) =
      ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : ∑ i, v i • b i = v := by
    convert b.sum_repr v using 2; simp [b, EuclideanSpace.basisFun_repr]
  have hentry : ∀ i j, TauCeti.hessianMatrix b f x i j =
      ⟪TauCeti.hessianOperator f x (b j), b i⟫_ℝ := fun i j ↦ by
    rw [TauCeti.hessianMatrix_apply, TauCeti.inner_hessianOperator_left]
  calc star (WithLp.ofLp v) ⬝ᵥ (TauCeti.hessianMatrix b f x *ᵥ WithLp.ofLp v)
      = ∑ i, v i * ∑ j, TauCeti.hessianMatrix b f x i j * v j := by
        simp [dotProduct, Matrix.mulVec]
    _ = ∑ i, ∑ j, (v j * v i) * ⟪TauCeti.hessianOperator f x (b j), b i⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hentry]; ring
    _ = ⟪TauCeti.hessianOperator f x (∑ j, v j • b j), ∑ i, v i • b i⟫_ℝ := by
        rw [map_sum, sum_inner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
    _ = ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by rw [hv]

private lemma dotProduct_smul_one_eq_mul_norm_sq {n : ℕ} (μ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    star (WithLp.ofLp v) ⬝ᵥ ((μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ WithLp.ofLp v) =
      μ * ‖v‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
  have hdot : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdot]

/-- Equivalence between `μ • 1 ≤ hessianMatrix ... f x` and quadratic coercivity
`μ * ‖v‖ ^ 2 ≤ ⟪hessianOperator f x v, v⟫_ℝ` at a `C²` point `x`. -/
theorem hessianMatrix_le_iff_inner_hessianOperator_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (μ : ℝ) :
    μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x ↔
      ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let M := TauCeti.hessianMatrix b f x
  have hHerm : (M - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (M - μ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = M - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      TauCeti.hessianMatrix_transpose b hf]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hnonneg⟩ v
    have h := hnonneg (WithLp.ofLp v)
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_hessianMatrix_eq_inner,
      dotProduct_smul_one_eq_mul_norm_sq] at h
    linarith
  · intro hquad
    refine ⟨hHerm, fun v ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hw : μ * ‖w‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x w, w⟫_ℝ := hquad w
    rw [Matrix.sub_mulVec, dotProduct_sub, show v = WithLp.ofLp w from rfl,
      dotProduct_hessianMatrix_eq_inner, dotProduct_smul_one_eq_mul_norm_sq]
    linarith

/-- If `f` is `C²` and `μ • 1 ≤ ∇²f(x)` everywhere, then `f` is `μ`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_of_hessianMatrix_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hle : ∀ x, μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x) :
    StrongConvexOn Set.univ μ f := by
  have hdiff : ∀ x, DifferentiableAt ℝ f x := fun x ↦ hf.differentiable (by norm_num) x
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hdiff x).hasGradientAt)]
  intro x _ y _
  have hquad : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) z v v := by
    intro z _ v
    have hz := (hessianMatrix_le_iff_inner_hessianOperator_le (hf.contDiffAt (x := z)) μ).mp
      (hle z) v
    rwa [TauCeti.inner_hessianOperator_left] at hz
  have htay := Convex.quadratic_le_taylorRemainder_of_convex isOpen_univ hf.contDiffOn convex_univ
    Set.Subset.rfl hquad (Set.mem_univ y) (Set.mem_univ x)
  rw [Convex.taylorRemainder_def, (hdiff x).hasGradientAt.hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply] at htay
  linarith

/-- If `f` is `C²`, `0 < μ`, and `μ • 1 ≤ ∇²f(x)` everywhere, then `∇f` is `μ`-strongly
monotone. -/
theorem isStronglyMonotoneGrad_of_hessianMatrix_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hf : ContDiff ℝ 2 f)
    (hle : ∀ x, μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x) :
    IsStronglyMonotoneGrad f μ := by
  have hsc := strongConvexOn_of_hessianMatrix_le hf hle
  have hdiff : ∀ x, DifferentiableAt ℝ f x := fun x ↦ hf.differentiable (by norm_num) x
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hdiff x).hasGradientAt)).mp hsc
  exact ⟨hμ, fun x₁ x₂ ↦ hmono x₂ (Set.mem_univ _) x₁ (Set.mem_univ _)⟩

/-- `HasStrongConvexHessian f μ` implies `StrongConvexOn Set.univ μ f` for `C²` `f`. -/
theorem HasStrongConvexHessian.strongConvexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hf : ContDiff ℝ 2 f) (h : HasStrongConvexHessian f μ) :
    StrongConvexOn Set.univ μ f :=
  strongConvexOn_of_hessianMatrix_le hf h.2

/-- `HasStrongConvexHessian f μ` implies `IsStronglyMonotoneGrad f μ` for `C²` `f`. -/
theorem HasStrongConvexHessian.isStronglyMonotoneGrad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hf : ContDiff ℝ 2 f) (h : HasStrongConvexHessian f μ) : IsStronglyMonotoneGrad f μ :=
  isStronglyMonotoneGrad_of_hessianMatrix_le h.1 hf h.2

/-- Converse of `strongConvexOn_of_hessianMatrix_le`: if `f` is `C²` and `μ`-strongly convex on
`Set.univ`, then `μ • 1 ≤ ∇²f(x)` at every `x`. -/
theorem hessianMatrix_le_of_strongConvexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : StrongConvexOn Set.univ μ f) :
    ∀ x, μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f x := by
  intro x
  rw [hessianMatrix_le_iff_inner_hessianOperator_le (hf.contDiffAt (x := x)) μ]
  have hdiff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ hf.differentiable (by norm_num) y
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun y _ ↦ (hdiff y).hasGradientAt)).mp hconv
  intro v
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hgrad_comp : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • v))
      (TauCeti.hessianOperator f x v) 0 := by
    simpa using (hf.contDiffAt (x := x + (0 : ℝ) • v)).hasDerivAt_gradient_comp hline
  have hφ : HasDerivAt (fun t : ℝ ↦ ⟪gradient f (x + t • v), v⟫_ℝ)
      ⟪TauCeti.hessianOperator f x v, v⟫_ℝ 0 := by
    have hcomp :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).hasFDerivAt.comp_hasDerivAt
        0 hgrad_comp
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      hcomp
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0,
      μ * ‖v‖ ^ 2 ≤ t⁻¹ • (⟪gradient f (x + (0 + t) • v), v⟫_ℝ -
        ⟪gradient f (x + (0 : ℝ) • v), v⟫_ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hm := hmono x (Set.mem_univ _) (x + t • v) (Set.mem_univ _)
    rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hm
    have hdiv : μ * t * ‖v‖ ^ 2 ≤ ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ := by nlinarith
    rw [smul_eq_mul, zero_add, zero_smul, add_zero, ← div_eq_inv_mul, le_div_iff₀ ht]
    rw [inner_sub_left] at hdiv
    linarith
  exact ge_of_tendsto hφ.tendsto_slope_zero_right hslope

/-- For `C²` `f` and `0 < μ`, `HasStrongConvexHessian f μ` is equivalent to `StrongConvexOn`. -/
theorem hasStrongConvexHessian_iff_strongConvexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hf : ContDiff ℝ 2 f) :
    HasStrongConvexHessian f μ ↔ StrongConvexOn Set.univ μ f :=
  ⟨fun h ↦ h.strongConvexOn hf, fun h ↦ ⟨hμ, hessianMatrix_le_of_strongConvexOn hf h⟩⟩

/-- For `C²` `f`, `HasStrongConvexHessian f μ` is equivalent to `IsStronglyMonotoneGrad f μ`. -/
theorem hasStrongConvexHessian_iff_isStronglyMonotoneGrad {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hf : ContDiff ℝ 2 f) :
    HasStrongConvexHessian f μ ↔ IsStronglyMonotoneGrad f μ := by
  have hdiff : ∀ x, DifferentiableAt ℝ f x := fun x ↦ hf.differentiable (by norm_num) x
  constructor
  · exact HasStrongConvexHessian.isStronglyMonotoneGrad hf
  · rintro ⟨hμ, hmono⟩
    refine ⟨hμ, hessianMatrix_le_of_strongConvexOn hf ?_⟩
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun x _ ↦ (hdiff x).hasGradientAt)]
    exact fun x _ y _ ↦ hmono y x

end ConstrainedOptimization

/-! ### Section 2.1 (cont.): Controlled PDGD and Manifold Invariance -/

section ControlledPDGD

/-- Implicit manifold `{(x, λ) | λ + k • g x = 0}` for controlled PDGD. -/
def pdgdManifold {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := {p | p.2 + k • g p.1 = 0}

/-- Definitional unfolding of `pdgdManifold`. -/
theorem pdgdManifold_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ) :
    pdgdManifold g k = {p | p.2 + k • g p.1 = 0} := rfl

/-- Membership characterization for `pdgdManifold`. -/
@[simp, grind =]
theorem mem_pdgdManifold_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ pdgdManifold g k ↔ p.2 + k • g p.1 = 0 := Iff.rfl

/-- Primal vector field `-∇f(x) - (Dg(x))† λ` of the primal-dual gradient dynamics. -/
noncomputable def pdgdPrimalField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  -gradient f x - (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam

/-- Definitional unfolding of `pdgdPrimalField`. -/
theorem pdgdPrimalField_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdgdPrimalField f g x lam =
      -gradient f x - (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam := rfl

/-- Where `f` and `g` are differentiable, `pdgdPrimalField f g x lam` equals `-∇_x L(x, λ)`. -/
theorem pdgdPrimalField_eq_neg_gradient_lagrangian {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdgdPrimalField f g x lam = -gradient (fun y ↦ lagrangian f g y lam) x := by
  rw [pdgdPrimalField_def, gradient_lagrangian_primal lam hf hg, neg_add, sub_eq_add_neg]

/-- Target primal vector field `-∇f(x) + k • (Dg(x))† (g x)` on the implicit manifold. -/
noncomputable def pdgdTargetField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -gradient f x + k • (ContinuousLinearMap.adjoint (fderiv ℝ g x)) (g x)

/-- Definitional unfolding of `pdgdTargetField`. -/
theorem pdgdTargetField_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pdgdTargetField f g k x =
      -gradient f x + k • (ContinuousLinearMap.adjoint (fderiv ℝ g x)) (g x) := rfl

/-- On `pdgdManifold g k`, the primal field reduces to `pdgdTargetField`. -/
theorem pdgdPrimalField_eq_pdgdTargetField_of_mem_pdgdManifold {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hmem : (x, lam) ∈ pdgdManifold g k) :
    pdgdPrimalField f g x lam = pdgdTargetField f g k x := by
  rw [mem_pdgdManifold_iff] at hmem
  have hlam : lam = -(k • g x) := eq_neg_of_add_eq_zero_left hmem
  rw [pdgdPrimalField_def, pdgdTargetField_def, hlam, map_neg, map_smul, sub_neg_eq_add]

/-- Manifold Lyapunov storage function `(1 / 2) * ‖λ + k • g x‖ ^ 2`. -/
noncomputable def pdgdStorage {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖lam + k • g x‖ ^ 2

/-- Definitional unfolding of `pdgdStorage`. -/
theorem pdgdStorage_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdgdStorage g k x lam = (1 / 2 : ℝ) * ‖lam + k • g x‖ ^ 2 := rfl

/-- Nonnegativity of `pdgdStorage`. -/
theorem pdgdStorage_nonneg {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    0 ≤ pdgdStorage g k x lam := by
  rw [pdgdStorage_def]; positivity

/-- `pdgdStorage` vanishes precisely on `pdgdManifold`. -/
@[simp, grind =]
theorem pdgdStorage_eq_zero_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdgdStorage g k x lam = 0 ↔ (x, lam) ∈ pdgdManifold g k := by
  simp [pdgdStorage_def, mem_pdgdManifold_iff]

/-- Feedback control input `u = -g(x) - k Dg(x) ẋ - (α / 2)(λ + k g(x))` injected into the dual
dynamics `λ̇ = g(x) + u`. -/
noncomputable def pdgdControl {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  -g x - k • (fderiv ℝ g x) (pdgdPrimalField f g x lam) - (α / 2) • (lam + k • g x)

/-- Definitional unfolding of `pdgdControl`. -/
theorem pdgdControl_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdgdControl f g k α x lam =
      -g x - k • (fderiv ℝ g x) (pdgdPrimalField f g x lam) - (α / 2) • (lam + k • g x) := rfl

/-- Simplified closed-loop dual drift `g x + pdgdControl f g k α x lam`. -/
theorem add_pdgdControl_eq {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    g x + pdgdControl f g k α x lam =
      -(k • (fderiv ℝ g x) (pdgdPrimalField f g x lam)) - (α / 2) • (lam + k • g x) := by
  rw [pdgdControl_def]; abel

/-- Algebraic tangent-annihilation identity for the implicit manifold normal `[k Dg(x), I]`:
`k • Dg(x) v + (-k • Dg(x) v) = 0`. -/
theorem tangent_annihilation_pdgdManifold {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    k • (fderiv ℝ g x) v + (-k • (fderiv ℝ g x) v) = 0 := by
  rw [neg_smul, add_neg_cancel]

/-- Geometric tangent-annihilation identity: the Fréchet derivative of `p ↦ p.2 + k • g p.1` at
`(x, λ)` annihilates `(v, -k • Dg(x) v)`. -/
theorem hasFDerivAt_pdgdManifoldMap_tangent_annihilation {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (k : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hg : DifferentiableAt ℝ g x) (v : EuclideanSpace ℝ (Fin n)) :
    let π₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    let π₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    let DΨ := π₂ + k • ((fderiv ℝ g x).comp π₁)
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ p.2 + k • g p.1)
      DΨ (x, lam) ∧ DΨ (v, -k • (fderiv ℝ g x) v) = 0 := by
  intro π₁ π₂ DΨ
  have h1 : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ g p.1)
      ((fderiv ℝ g x).comp π₁) (x, lam) :=
    hg.hasFDerivAt.comp (x, lam) π₁.hasFDerivAt
  refine ⟨π₂.hasFDerivAt.add (h1.const_smul k), ?_⟩
  simp only [DΨ, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  change (-k • (fderiv ℝ g x) v) + k • (fderiv ℝ g x) v = 0
  rw [add_comm]
  exact tangent_annihilation_pdgdManifold g k x v

/-- Storage derivative along controlled PDGD trajectories:
`d/dt S(x(t), λ(t)) = -α * S(x(t), λ(t))`. -/
theorem hasDerivAt_pdgdStorage {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t)
    (hlam : HasDerivAt lam (g (x t) + pdgdControl f g k α (x t) (lam t)) t)
    (hg : DifferentiableAt ℝ g (x t)) :
    HasDerivAt (fun s ↦ pdgdStorage g k (x s) (lam s)) (-α * pdgdStorage g k (x t) (lam t)) t := by
  have hgx : HasDerivAt (fun s ↦ k • g (x s))
      (k • (fderiv ℝ g (x t)) (pdgdPrimalField f g (x t) (lam t))) t :=
    (hg.hasFDerivAt.comp_hasDerivAt t hx).const_smul k
  have hz : HasDerivAt (fun s ↦ lam s + k • g (x s)) (-(α / 2) • (lam t + k • g (x t))) t := by
    refine (hlam.add hgx).congr_deriv ?_
    rw [add_pdgdControl_eq, neg_smul]; abel
  refine ((hz.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [pdgdStorage_def, inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- Exponential manifold attractivity along controlled PDGD trajectories: for `t₀ ≤ t`,
`pdgdStorage g k (x t) (lam t) ≤ pdgdStorage g k (x t₀) (lam t₀) * Real.exp (-α * (t - t₀))`. -/
theorem pdgdStorage_le_exp {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (g (x s) + pdgdControl f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s)) :
    pdgdStorage g k (x t) (lam t) ≤ pdgdStorage g k (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) := by
  let V : ℝ → ℝ := fun s ↦ pdgdStorage g k (x s) (lam s)
  have hVd : ∀ s ∈ Ici t₀, HasDerivAt V (-α * V s) s :=
    fun s hs ↦ hasDerivAt_pdgdStorage (hx s hs) (hlam s hs) (hg s hs)
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).hasDerivWithinAt) (fun _ _ ↦ le_rfl) ht

/-- Norm-level exponential decay of the manifold residual `‖λ(t) + k • g(x(t))‖` along
controlled PDGD trajectories. -/
theorem norm_add_smul_le_exp {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (g (x s) + pdgdControl f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s)) :
    ‖lam t + k • g (x t)‖ ≤
      ‖lam t₀ + k • g (x t₀)‖ * Real.exp (-(α / 2) * (t - t₀)) := by
  have hS := pdgdStorage_le_exp ht hx hlam hg
  simp only [pdgdStorage_def] at hS
  have hsq : ‖lam t + k • g (x t)‖ ^ 2 ≤
      (‖lam t₀ + k • g (x t₀)‖ * Real.exp (-(α / 2) * (t - t₀))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-(α / 2) * (t - t₀)) = -α * (t - t₀) by push_cast; ring]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact forward invariance of `pdgdManifold g k` along controlled PDGD trajectories: if
`(x t₀, lam t₀) ∈ pdgdManifold g k`, then `(x t, lam t) ∈ pdgdManifold g k` and `x` follows
`pdgdTargetField` for all `t ≥ t₀`. -/
theorem mem_pdgdManifold_of_mem {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (ht : t₀ ≤ t) (hinit : (x t₀, lam t₀) ∈ pdgdManifold g k)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (g (x s) + pdgdControl f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s)) :
    (x t, lam t) ∈ pdgdManifold g k ∧ HasDerivAt x (pdgdTargetField f g k (x t)) t := by
  have hS := pdgdStorage_le_exp ht hx hlam hg
  rw [(pdgdStorage_eq_zero_iff g k (x t₀) (lam t₀)).mpr hinit, zero_mul] at hS
  have hzero : pdgdStorage g k (x t) (lam t) = 0 :=
    le_antisymm hS (pdgdStorage_nonneg g k (x t) (lam t))
  have hmem : (x t, lam t) ∈ pdgdManifold g k :=
    (pdgdStorage_eq_zero_iff g k (x t) (lam t)).mp hzero
  refine ⟨hmem, ?_⟩
  rw [← pdgdPrimalField_eq_pdgdTargetField_of_mem_pdgdManifold f g k hmem]
  exact hx t ht

end ControlledPDGD

/-! ### Section 2.2: Target Dynamics Stability (Repaired Lemma 2) and Counterexamples -/

section TargetStability

/-- Continuous linear map on Euclidean spaces induced by an `m × n` real matrix. -/
noncomputable def toEuclideanCLM {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Definitional evaluation of `toEuclideanCLM`. -/
@[simp, grind =]
theorem toEuclideanCLM_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : toEuclideanCLM A v = Matrix.toEuclideanLin A v := rfl

/-- The Hilbert-space adjoint of `toEuclideanCLM A` is `toEuclideanCLM Aᵀ`. -/
@[simp]
theorem adjoint_toEuclideanCLM {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ContinuousLinearMap.adjoint (toEuclideanCLM A) = toEuclideanCLM Aᵀ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro w v
  simp only [toEuclideanCLM_apply, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix inequality `Aᵀ * A ≤ q₂ • 1` is equivalent to
`⟪toEuclideanCLM A v, toEuclideanCLM A v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2` for all `v`. -/
theorem transpose_mul_self_le_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (q₂ : ℝ) :
    Aᵀ * A ≤ q₂ • (1 : Matrix (Fin n) (Fin n) ℝ) ↔
      ∀ v : EuclideanSpace ℝ (Fin n),
        ⟪toEuclideanCLM A v, toEuclideanCLM A v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2 := by
  have hHerm : (q₂ • (1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (q₂ • (1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * A)ᵀ =
      q₂ • (1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * A
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hquad : ∀ v : EuclideanSpace ℝ (Fin n),
      star (WithLp.ofLp v) ⬝ᵥ ((Aᵀ * A) *ᵥ WithLp.ofLp v) =
        ⟪toEuclideanCLM A v, toEuclideanCLM A v⟫_ℝ := by
    intro v
    have hadj : ⟪toEuclideanCLM Aᵀ (toEuclideanCLM A v), v⟫_ℝ =
        ⟪toEuclideanCLM A v, toEuclideanCLM A v⟫_ℝ := by
      rw [← adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left]
    rw [← hadj, real_inner_comm]
    simp only [toEuclideanCLM_apply, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.mulVec_mulVec]
    exact dotProduct_comm _ _
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hnn⟩ v
    have h := hnn (WithLp.ofLp v)
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad, dotProduct_smul_one_eq_mul_norm_sq] at h
    linarith
  · intro hle
    refine ⟨hHerm, fun v ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hw := hle w
    rw [Matrix.sub_mulVec, dotProduct_sub, show v = WithLp.ofLp w from rfl, hquad,
      dotProduct_smul_one_eq_mul_norm_sq]
    linarith

/-- Evaluation of `pdgdTargetField` for affine constraints `g(x) = L x - b`. -/
theorem pdgdTargetField_affine {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (k : ℝ) :
    pdgdTargetField f (fun z ↦ L z - b) k y = -gradient f y + k • L.adjoint (L y - b) := by
  rw [pdgdTargetField_def, (L.hasFDerivAt.sub_const b).fderiv]

/-- Derivative of the target velocity `t ↦ -∇f(x(t)) + k • L†(L x(t) - b)` along a solution
curve `x`. -/
theorem hasDerivAt_targetField_comp {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (k : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hx : HasDerivAt x (-gradient f (x t) + k • L.adjoint (L (x t) - b)) t) :
    HasDerivAt (fun s ↦ -gradient f (x s) + k • L.adjoint (L (x s) - b))
      (-TauCeti.hessianOperator f (x t) (-gradient f (x t) + k • L.adjoint (L (x t) - b)) +
        k • L.adjoint (L (-gradient f (x t) + k • L.adjoint (L (x t) - b)))) t := by
  have hgrad := ((hf.contDiffAt (x := x t)).hasDerivAt_gradient_comp hx).neg
  have hlin : HasFDerivAt (fun z ↦ k • L.adjoint (L z - b))
      (k • (L.adjoint.comp L)) (x t) :=
    (L.adjoint.hasFDerivAt.comp (x t) (L.hasFDerivAt.sub_const b)).const_smul k
  exact hgrad.add (hlin.comp_hasDerivAt t hx)

/-- Krasovskii Lyapunov derivative bound along target-dynamics trajectories for affine constraints
`g(x) = L x - b`: `d/dt (1/2 ‖x'(t)‖²) ≤ -2 * (μ - k * q₂) * (1/2 ‖x'(t)‖²)`. -/
theorem hasDerivAt_krasovskiiLyapunov {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {k μ q₂ t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hk : 0 ≤ k) (hf : ContDiff ℝ 2 f) (hconv : StrongConvexOn Set.univ μ f)
    (hL : ∀ v, ⟪L v, L v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2)
    (hx : HasDerivAt x (-gradient f (x t) + k • L.adjoint (L (x t) - b)) t) :
    let vel := fun s ↦ -gradient f (x s) + k • L.adjoint (L (x s) - b)
    let V := fun s ↦ (1 / 2 : ℝ) * ‖vel s‖ ^ 2
    HasDerivAt V ⟪vel t, -TauCeti.hessianOperator f (x t) (vel t) + k • L.adjoint (L (vel t))⟫_ℝ t ∧
      ⟪vel t, -TauCeti.hessianOperator f (x t) (vel t) + k • L.adjoint (L (vel t))⟫_ℝ ≤
        -(2 * (μ - k * q₂)) * V t := by
  intro vel V
  have hvel := hasDerivAt_targetField_comp L b k hf hx
  have hV' : HasDerivAt V
      ⟪vel t, -TauCeti.hessianOperator f (x t) (vel t) + k • L.adjoint (L (vel t))⟫_ℝ t := by
    refine (hvel.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
  refine ⟨hV', ?_⟩
  have hHess : μ * ‖vel t‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f (x t) (vel t), vel t⟫_ℝ :=
    (hessianMatrix_le_iff_inner_hessianOperator_le (hf.contDiffAt (x := x t)) μ).mp
      (hessianMatrix_le_of_strongConvexOn hf hconv (x t)) (vel t)
  have hcomm : ⟪vel t, TauCeti.hessianOperator f (x t) (vel t)⟫_ℝ =
      ⟪TauCeti.hessianOperator f (x t) (vel t), vel t⟫_ℝ := real_inner_comm _ _
  have hLin : ⟪vel t, L.adjoint (L (vel t))⟫_ℝ ≤ q₂ * ‖vel t‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right]; exact hL (vel t)
  rw [inner_add_right, inner_neg_right, real_inner_smul_right, hcomm]
  have h2 : k * ⟪vel t, L.adjoint (L (vel t))⟫_ℝ ≤ k * (q₂ * ‖vel t‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hLin hk
  have hVeq : -(2 * (μ - k * q₂)) * V t = -(μ - k * q₂) * ‖vel t‖ ^ 2 := by dsimp [V]; ring
  linarith

/-- Exponential decay of the velocity norm `‖x'(t)‖ ≤ ‖x'(t₀)‖ * exp (-(μ - k * q₂) * (t - t₀))`
along target-dynamics trajectories. -/
theorem norm_deriv_target_le_exp {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {k μ q₂ t₀ t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hk : 0 ≤ k) (hf : ContDiff ℝ 2 f) (hconv : StrongConvexOn Set.univ μ f)
    (hL : ∀ v, ⟪L v, L v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2) (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (-gradient f (x s) + k • L.adjoint (L (x s) - b)) s) :
    let vel := fun s ↦ -gradient f (x s) + k • L.adjoint (L (x s) - b)
    ‖vel t‖ ≤ ‖vel t₀‖ * Real.exp (-(μ - k * q₂) * (t - t₀)) := by
  intro vel
  let V : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖vel s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦
    ⟪vel s, -TauCeti.hessianOperator f (x s) (vel s) + k • L.adjoint (L (vel s))⟫_ℝ
  have hall : ∀ s ∈ Ici t₀, HasDerivAt V (V' s) s ∧ V' s ≤ -(2 * (μ - k * q₂)) * V s :=
    fun s hs ↦ hasDerivAt_krasovskiiLyapunov hk hf hconv hL (hx s hs)
  have hVle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hall s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hall s hs).1.hasDerivWithinAt) (fun s hs ↦ (hall s hs).2) ht
  have hsq : ‖vel t‖ ^ 2 ≤ (‖vel t₀‖ * Real.exp (-(μ - k * q₂) * (t - t₀))) ^ 2 := by
    dsimp [V] at hVle
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-(μ - k * q₂) * (t - t₀)) = -(2 * (μ - k * q₂)) * (t - t₀) by
        push_cast; ring]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma hasGradientAt_targetPotential {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (k : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f y) :
    HasGradientAt (fun z ↦ f z - (k / 2) * ‖L z - b‖ ^ 2)
      (gradient f y - k • L.adjoint (L y - b)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm : HasFDerivAt (fun z ↦ (k / 2) * ‖L z - b‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (k • L.adjoint (L y - b))) y := by
    have hsq := ((L.hasFDerivAt (x := y)).sub_const b).norm_sq.const_mul (k / 2)
    convert hsq using 1
    ext v
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hsub := hf.hasGradientAt.hasFDerivAt.fun_sub hnorm
  rwa [← map_sub] at hsub

/-- The negative target vector field `y ↦ ∇f(y) - k • L†(L y - b)` is `(μ - k * q₂)`-strongly
monotone, and the target vector field is `-(μ - k * q₂)`-dissipative; equivalently the potential
`Φ(y) = f y - (k / 2) * ‖L y - b‖²` is `(μ - k * q₂)`-strongly convex on `Set.univ`. -/
theorem targetField_dissipative {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {k μ q₂ : ℝ} (hk : 0 ≤ k)
    (hf : Differentiable ℝ f) (hconv : StrongConvexOn Set.univ μ f)
    (hL : ∀ v, ⟪L v, L v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2) :
    let F := fun y ↦ -gradient f y + k • L.adjoint (L y - b)
    let Φ := fun y ↦ f y - (k / 2) * ‖L y - b‖ ^ 2
    (∀ y, HasGradientAt Φ (-F y) y) ∧
      StrongConvexOn Set.univ (μ - k * q₂) Φ ∧
      (∀ y₁ y₂, ⟪F y₁ - F y₂, y₁ - y₂⟫_ℝ ≤ -(μ - k * q₂) * ‖y₁ - y₂‖ ^ 2) := by
  intro F Φ
  have hgrad : ∀ y, HasGradientAt Φ (-F y) y := fun y ↦ by
    have heq : -F y = gradient f y - k • L.adjoint (L y - b) := by dsimp [F]; abel
    rw [heq]; exact hasGradientAt_targetPotential L b k (hf y)
  have hf_mono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun y _ ↦ (hf y).hasGradientAt)).mp hconv
  have hF_diss : ∀ y₁ y₂, ⟪F y₁ - F y₂, y₁ - y₂⟫_ℝ ≤ -(μ - k * q₂) * ‖y₁ - y₂‖ ^ 2 := by
    intro y₁ y₂
    have hsplit : F y₁ - F y₂ =
        -(gradient f y₁ - gradient f y₂) + k • L.adjoint (L (y₁ - y₂)) := by
      dsimp [F]; simp only [map_sub, smul_sub]; abel
    rw [hsplit, inner_add_left, inner_neg_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    have hm := hf_mono y₂ (Set.mem_univ _) y₁ (Set.mem_univ _)
    have hq := hL (y₁ - y₂)
    nlinarith
  have hΦ_conv : StrongConvexOn Set.univ (μ - k * q₂) Φ := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun y _ ↦ hgrad y)]
    intro y₁ _ y₂ _
    have hd := hF_diss y₂ y₁
    have hneg : (-F y₂) - (-F y₁) = -(F y₂ - F y₁) := by abel
    rw [hneg, inner_neg_left]
    linarith
  exact ⟨hgrad, hΦ_conv, hF_diss⟩

/-- When `0 < μ - k * q₂`, the target vector field admits a unique equilibrium `xEq`. -/
theorem existsUnique_eq_targetField {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {k μ q₂ : ℝ} (hk : 0 ≤ k) (hgap : 0 < μ - k * q₂)
    (hf : Differentiable ℝ f) (hconv : StrongConvexOn Set.univ μ f)
    (hL : ∀ v, ⟪L v, L v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2) :
    ∃! xEq : EuclideanSpace ℝ (Fin n), -gradient f xEq + k • L.adjoint (L xEq - b) = 0 := by
  obtain ⟨hgrad, hΦ_conv, -⟩ := targetField_dissipative L b hk hf hconv hL
  obtain ⟨xEq, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hgap hΦ_conv
  have hΦ_c : ConvexOn ℝ Set.univ fun y ↦ f y - (k / 2) * ‖L y - b‖ ^ 2 :=
    hΦ_conv.convexOn fun _ ↦ mul_nonneg (div_nonneg hgap.le (by norm_num)) (sq_nonneg _)
  have hzero : -gradient f xEq + k • L.adjoint (L xEq - b) = 0 :=
    neg_eq_zero.mp ((isMinOn_iff_gradient_eq_zero_of_convexOn hΦ_c hgrad xEq).mp hmin)
  refine ⟨xEq, hzero, fun y hy ↦ huniq y ?_⟩
  refine (isMinOn_iff_gradient_eq_zero_of_convexOn hΦ_c hgrad y).mpr ?_
  dsimp only; rw [hy, neg_zero]

/-- **Repaired stability theorem**: if `0 ≤ k`, `0 < μ - k * q₂`, `f` is `C²` and `μ`-strongly
convex on `Set.univ`, and `⟪L v, L v⟫ ≤ q₂ * ‖v‖²`, then the target dynamics has a unique
equilibrium `xEq` and every solution `x` on `Ici t₀` satisfies exponential decay of both
velocity `‖x'(t)‖` and state error `‖x(t) - xEq‖`. -/
theorem target_exp_stable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {k μ q₂ : ℝ} (hk : 0 ≤ k) (hgap : 0 < μ - k * q₂)
    (hf : ContDiff ℝ 2 f) (hconv : StrongConvexOn Set.univ μ f)
    (hL : ∀ v, ⟪L v, L v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2) :
    ∃ xEq : EuclideanSpace ℝ (Fin n),
      (-gradient f xEq + k • L.adjoint (L xEq - b) = 0) ∧
      (∀ y, -gradient f y + k • L.adjoint (L y - b) = 0 → y = xEq) ∧
      (∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ t : ℝ), t₀ ≤ t →
        (∀ s ∈ Ici t₀, HasDerivAt x (-gradient f (x s) + k • L.adjoint (L (x s) - b)) s) →
        ‖-gradient f (x t) + k • L.adjoint (L (x t) - b)‖ ≤
          ‖-gradient f (x t₀) + k • L.adjoint (L (x t₀) - b)‖ *
            Real.exp (-(μ - k * q₂) * (t - t₀)) ∧
        ‖x t - xEq‖ ≤
          (μ - k * q₂)⁻¹ * ‖-gradient f (x t₀) + k • L.adjoint (L (x t₀) - b)‖ *
            Real.exp (-(μ - k * q₂) * (t - t₀))) := by
  have hfdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨hgrad, hΦ_conv, -⟩ := targetField_dissipative L b hk hfdiff hconv hL
  obtain ⟨xEq, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hgap hΦ_conv
  have hΦ_c : ConvexOn ℝ Set.univ fun y ↦ f y - (k / 2) * ‖L y - b‖ ^ 2 :=
    hΦ_conv.convexOn fun _ ↦ mul_nonneg (div_nonneg hgap.le (by norm_num)) (sq_nonneg _)
  have hxEq_zero : -gradient f xEq + k • L.adjoint (L xEq - b) = 0 :=
    neg_eq_zero.mp ((isMinOn_iff_gradient_eq_zero_of_convexOn hΦ_c hgrad xEq).mp hmin)
  refine ⟨xEq, hxEq_zero, fun y hy ↦ huniq y ?_, fun x t₀ t ht hx ↦ ?_⟩
  · refine (isMinOn_iff_gradient_eq_zero_of_convexOn hΦ_c hgrad y).mpr ?_
    dsimp only; rw [hy, neg_zero]
  · have hvel := norm_deriv_target_le_exp hk hf hconv hL ht hx
    have herr := norm_sub_le_div_of_strongConvexOn_of_isMinOn hgap hΦ_conv hgrad hmin (x t)
    rw [norm_neg, div_eq_inv_mul] at herr
    refine ⟨hvel, herr.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hvel (inv_nonneg.mpr hgap.le)

/-- Matrix form of `target_exp_stable` for affine constraints `g(x) = toEuclideanCLM A x - b`
under `Aᵀ * A ≤ q₂ • 1`. -/
theorem target_exp_stable_matrix {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {k μ q₂ : ℝ} (hk : 0 ≤ k) (hgap : 0 < μ - k * q₂)
    (hf : ContDiff ℝ 2 f) (hconv : StrongConvexOn Set.univ μ f)
    (hA : Aᵀ * A ≤ q₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ xEq : EuclideanSpace ℝ (Fin n),
      pdgdTargetField f (fun z ↦ toEuclideanCLM A z - b) k xEq = 0 ∧
      (∀ y, pdgdTargetField f (fun z ↦ toEuclideanCLM A z - b) k y = 0 → y = xEq) ∧
      (∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ t : ℝ), t₀ ≤ t →
        (∀ s ∈ Ici t₀,
          HasDerivAt x (pdgdTargetField f (fun z ↦ toEuclideanCLM A z - b) k (x s)) s) →
        ‖pdgdTargetField f (fun z ↦ toEuclideanCLM A z - b) k (x t)‖ ≤
          ‖pdgdTargetField f (fun z ↦ toEuclideanCLM A z - b) k (x t₀)‖ *
            Real.exp (-(μ - k * q₂) * (t - t₀)) ∧
        ‖x t - xEq‖ ≤
          (μ - k * q₂)⁻¹ * ‖pdgdTargetField f (fun z ↦ toEuclideanCLM A z - b) k (x t₀)‖ *
            Real.exp (-(μ - k * q₂) * (t - t₀))) := by
  have hL := (transpose_mul_self_le_iff A q₂).mp hA
  have hcongr : ∀ z : EuclideanSpace ℝ (Fin n),
      pdgdTargetField f (fun w ↦ toEuclideanCLM A w - b) k z =
        -gradient f z + k • (toEuclideanCLM A).adjoint (toEuclideanCLM A z - b) :=
    fun z ↦ pdgdTargetField_affine f (toEuclideanCLM A) b z k
  simp_rw [hcongr]
  exact target_exp_stable (toEuclideanCLM A) b hk hgap hf hconv hL

private lemma hasGradientAt_half_norm_sq_euc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  convert h using 1
  ext v; simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]

private lemma half_norm_sq_euc_props (n : ℕ) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    ContDiff ℝ 2 f ∧ (∀ z, gradient f z = z) ∧
      IsStronglyMonotoneGrad f 1 ∧ HasStrongConvexHessian f 1 := by
  intro f
  have hf_sm : ContDiff ℝ 2 f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hgrad : ∀ z, gradient f z = z := fun z ↦ (hasGradientAt_half_norm_sq_euc z).gradient
  have hsc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hasGradientAt_half_norm_sq_euc z)]
    intro x _ y _
    simp only [real_inner_self_eq_norm_sq, one_mul, le_rfl]
  exact ⟨hf_sm, hgrad, ⟨one_pos, fun x₁ x₂ ↦ by simp [hgrad]⟩,
    ⟨one_pos, hessianMatrix_le_of_strongConvexOn hf_sm hsc⟩⟩

/-- Counterexample (a) to unguarded stability: on `EuclideanSpace ℝ (Fin 1)`, `f x = (1/2) ‖x‖²`
satisfies `μ = 1` strong monotonicity/convexity, `g x = x` satisfies `q₂ = 1`, and for `k = 2`
(where `μ - k * q₂ = -1 ≤ 0`), the trajectory `x t = exp t • x₀` solves the target dynamics and
grows exponentially in norm. -/
theorem counterexample_without_pos_gap :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let k : ℝ := 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp t • x₀
    ContDiff ℝ 2 f ∧ IsStronglyMonotoneGrad f 1 ∧ HasStrongConvexHessian f 1 ∧
      (∀ v, ⟪g v, g v⟫_ℝ ≤ 1 * ‖v‖ ^ 2) ∧ (0 ≤ k) ∧
      (∀ t, HasDerivAt x (pdgdTargetField f g k (x t)) t) ∧
      Tendsto (fun t ↦ ‖x t‖) atTop atTop := by
  intro f g k x₀ x
  obtain ⟨hf_sm, hgrad, hmono, hhess⟩ := half_norm_sq_euc_props 1
  have hg_fderiv : ∀ z, fderiv ℝ g z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fun z ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.fderiv
  have htarget : ∀ z, pdgdTargetField f g k z = z := fun z ↦ by
    rw [pdgdTargetField_def, hg_fderiv, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, hgrad]
    change -z + (2 : ℝ) • z = z; rw [two_smul, neg_add_cancel_left]
  have hsol : ∀ t, HasDerivAt x (pdgdTargetField f g k (x t)) t := fun t ↦ by
    rw [htarget]; simpa [x] using (Real.hasDerivAt_exp t).smul_const x₀
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have htend : Tendsto (fun t ↦ ‖x t‖) atTop atTop := by
    have hnorm : (fun t ↦ ‖x t‖) = Real.exp := by
      ext t; simp [x, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, hx₀_norm]
    rw [hnorm]; exact Real.tendsto_exp_atTop
  exact ⟨hf_sm, hmono, hhess, fun v ↦ by simp [g], by norm_num, hsol, htend⟩

/-- Counterexample (b) to the condition `k < q₂` (`k ≪ q₂`): on `EuclideanSpace ℝ (Fin 1)`,
`f x = (1/2) ‖x‖²` (`μ = 1`), `g x = 10 • x` (`q₂ = 100`), and `k = 1` satisfy `0 < k < q₂`, yet
`μ - k * q₂ = -99 < 0` and `x t = exp (99 * t) • x₀` diverges exponentially. -/
theorem counterexample_k_lt_q2_insufficient :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (10 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let k : ℝ := 1
    let q₂ : ℝ := 100
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (99 * t) • x₀
    ContDiff ℝ 2 f ∧ IsStronglyMonotoneGrad f 1 ∧ HasStrongConvexHessian f 1 ∧
      (∀ v, ⟪L v, L v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2) ∧ (0 < k) ∧ (k < q₂) ∧
      (∀ t, HasDerivAt x (pdgdTargetField f L k (x t)) t) ∧
      Tendsto (fun t ↦ ‖x t‖) atTop atTop := by
  intro f L k q₂ x₀ x
  obtain ⟨hf_sm, hgrad, hmono, hhess⟩ := half_norm_sq_euc_props 1
  have hL_bound : ∀ v : EuclideanSpace ℝ (Fin 1), ⟪L v, L v⟫_ℝ ≤ q₂ * ‖v‖ ^ 2 := fun v ↦ by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, q₂]
    linarith [sq_nonneg ‖v‖]
  have hL_adj : L.adjoint = L := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u v
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
  have htarget : ∀ z, pdgdTargetField f L k z = (99 : ℝ) • z := fun z ↦ by
    rw [pdgdTargetField_def, L.hasFDerivAt.fderiv, hL_adj, hgrad]
    simp only [L, k, smul_apply, ContinuousLinearMap.id_apply, smul_smul]; norm_num
    rw [← neg_one_smul ℝ z, ← add_smul]; norm_num
  have hsol : ∀ t, HasDerivAt x (pdgdTargetField f L k (x t)) t := fun t ↦ by
    rw [htarget]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (99 * s)) (99 * Real.exp (99 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (99 : ℝ)).exp
    simpa [x, mul_smul] using hexp.smul_const x₀
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have htend : Tendsto (fun t ↦ ‖x t‖) atTop atTop := by
    have hnorm : (fun t ↦ ‖x t‖) = fun t ↦ Real.exp (99 * t) := by
      ext t; simp [x, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hx₀_norm]
    rw [hnorm]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  exact ⟨hf_sm, hmono, hhess, hL_bound, by norm_num, by norm_num, hsol, htend⟩

end TargetStability

/-! ### Section 2.3: Projected Primal-Dual Dynamics -/

section ProjectedPDGD

section HilbertProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Euclidean metric projection `P_X(x)` onto a closed, nonempty, convex subset `X` of a real
Hilbert space, selecting the unique element of `X` minimizing `‖x - y‖`. -/
noncomputable def projConvex (X : Set E) (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x : E) : E :=
  (exists_norm_eq_iInf_of_complete_convex hX_ne hX_closed.isComplete hX_conv x).choose

/-- Definitional unfolding of `projConvex`. -/
theorem projConvex_def (X : Set E) (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x : E) :
    projConvex X hX_closed hX_ne hX_conv x =
      (exists_norm_eq_iInf_of_complete_convex hX_ne hX_closed.isComplete hX_conv x).choose := rfl

/-- `projConvex X ... x` always belongs to `X`. -/
theorem projConvex_mem (X : Set E) (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x : E) : projConvex X hX_closed hX_ne hX_conv x ∈ X :=
  (exists_norm_eq_iInf_of_complete_convex hX_ne hX_closed.isComplete hX_conv x).choose_spec.1

/-- `projConvex X ... x` attains the infimum distance from `x` to `X`. -/
theorem norm_sub_projConvex_eq_iInf (X : Set E) (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x : E) :
    ‖x - projConvex X hX_closed hX_ne hX_conv x‖ = ⨅ w : X, ‖x - w‖ :=
  (exists_norm_eq_iInf_of_complete_convex hX_ne hX_closed.isComplete hX_conv x).choose_spec.2

/-- Distance-minimizing property `‖x - P_X x‖ ≤ ‖x - y‖` for all `y ∈ X`. -/
theorem norm_sub_projConvex_le {X : Set E} (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x : E) {y : E} (hy : y ∈ X) :
    ‖x - projConvex X hX_closed hX_ne hX_conv x‖ ≤ ‖x - y‖ := by
  let : Nonempty X := hX_ne.to_subtype
  rw [norm_sub_projConvex_eq_iInf]
  exact ciInf_le (f := fun w : X ↦ ‖x - w‖)
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨y, hy⟩

/-- Variational inequality characterization of `projConvex`: `⟪x - P_X x, y - P_X x⟫_ℝ ≤ 0` for
every `y ∈ X`. -/
theorem inner_sub_projConvex_le_zero {X : Set E} (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x : E) {y : E} (hy : y ∈ X) :
    ⟪x - projConvex X hX_closed hX_ne hX_conv x,
      y - projConvex X hX_closed hX_ne hX_conv x⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hX_conv (projConvex_mem X hX_closed hX_ne hX_conv x)).mp
    (norm_sub_projConvex_eq_iInf X hX_closed hX_ne hX_conv x) y hy

/-- Unique characterization of `projConvex`: `p = P_X x` iff `p ∈ X` and `⟪x - p, y - p⟫_ℝ ≤ 0`
for every `y ∈ X`. -/
theorem eq_projConvex_iff {X : Set E} (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) {x p : E} :
    p = projConvex X hX_closed hX_ne hX_conv x ↔ p ∈ X ∧ ∀ y ∈ X, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
  refine ⟨?_, fun ⟨hp, hle⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨projConvex_mem X hX_closed hX_ne hX_conv x,
      fun y hy ↦ inner_sub_projConvex_le_zero hX_closed hX_ne hX_conv x hy⟩
  · let q := projConvex X hX_closed hX_ne hX_conv x
    have h₁ : ⟪x - p, q - p⟫_ℝ ≤ 0 := hle q (projConvex_mem X hX_closed hX_ne hX_conv x)
    have h₂ : ⟪x - q, p - q⟫_ℝ ≤ 0 := inner_sub_projConvex_le_zero hX_closed hX_ne hX_conv x hp
    rw [show q - p = -(p - q) by abel, inner_neg_right] at h₁
    have heq : ⟪p - q, p - q⟫_ℝ = ⟪x - q, p - q⟫_ℝ - ⟪x - p, p - q⟫_ℝ := by
      rw [← inner_sub_left]; congr 1; abel
    have hself : ⟪p - q, p - q⟫_ℝ ≤ 0 := by linarith
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)

/-- Uniqueness of the distance minimizer onto a closed convex set `X`. -/
theorem projConvex_eq_of_mem_of_norm_le {X : Set E} (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) {x p : E} (hp : p ∈ X) (hmin : ∀ y ∈ X, ‖x - p‖ ≤ ‖x - y‖) :
    p = projConvex X hX_closed hX_ne hX_conv x := by
  let : Nonempty X := hX_ne.to_subtype
  have heq : ‖x - p‖ = ⨅ w : X, ‖x - w‖ :=
    le_antisymm (le_ciInf fun w ↦ hmin w.1 w.2)
      (ciInf_le (f := fun w : X ↦ ‖x - w‖)
        ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨p, hp⟩)
  exact (eq_projConvex_iff hX_closed hX_ne hX_conv).mpr
    ⟨hp, (norm_eq_iInf_iff_real_inner_le_zero hX_conv hp).mp heq⟩

/-- Points in `X` are fixed by `projConvex`. -/
@[simp]
theorem projConvex_eq_self {X : Set E} (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) {x : E} (hx : x ∈ X) :
    projConvex X hX_closed hX_ne hX_conv x = x :=
  eq_comm.mp ((eq_projConvex_iff hX_closed hX_ne hX_conv).mpr ⟨hx, fun _ _ ↦ by simp⟩)

/-- Idempotence of `projConvex`. -/
@[simp]
theorem projConvex_idem (X : Set E) (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x : E) :
    projConvex X hX_closed hX_ne hX_conv (projConvex X hX_closed hX_ne hX_conv x) =
      projConvex X hX_closed hX_ne hX_conv x :=
  projConvex_eq_self hX_closed hX_ne hX_conv (projConvex_mem X hX_closed hX_ne hX_conv x)

/-- Firm non-expansiveness of `projConvex`. -/
theorem norm_projConvex_sub_sq_le_inner {X : Set E} (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x y : E) :
    ‖projConvex X hX_closed hX_ne hX_conv x - projConvex X hX_closed hX_ne hX_conv y‖ ^ 2 ≤
      ⟪x - y, projConvex X hX_closed hX_ne hX_conv x -
        projConvex X hX_closed hX_ne hX_conv y⟫_ℝ := by
  let px := projConvex X hX_closed hX_ne hX_conv x
  let py := projConvex X hX_closed hX_ne hX_conv y
  have h₁ := inner_sub_projConvex_le_zero hX_closed hX_ne hX_conv x
    (projConvex_mem X hX_closed hX_ne hX_conv y)
  have h₂ := inner_sub_projConvex_le_zero hX_closed hX_ne hX_conv y
    (projConvex_mem X hX_closed hX_ne hX_conv x)
  rw [show py - px = -(px - py) by abel, inner_neg_right] at h₁
  have hdiff : 0 ≤ ⟪(x - px) - (y - py), px - py⟫_ℝ := by rw [inner_sub_left]; linarith
  rw [show (x - px) - (y - py) = (x - y) - (px - py) by abel, inner_sub_left,
    real_inner_self_eq_norm_sq] at hdiff
  linarith

/-- Non-expansiveness (`1`-Lipschitz continuity) of `projConvex`. -/
theorem lipschitzWith_one_projConvex (X : Set E) (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) : LipschitzWith 1 (projConvex X hX_closed hX_ne hX_conv) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let px := projConvex X hX_closed hX_ne hX_conv x
  let py := projConvex X hX_closed hX_ne hX_conv y
  rcases eq_or_ne px py with heq | hne
  · change ‖px - py‖ ≤ ‖x - y‖; rw [heq, sub_self, norm_zero]; exact norm_nonneg _
  · have hfirm := norm_projConvex_sub_sq_le_inner hX_closed hX_ne hX_conv x y
    have hpos : 0 < ‖px - py‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcs : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ :=
      hfirm.trans (real_inner_le_norm (x - y) (px - py))
    nlinarith

/-- Non-expansiveness norm inequality `‖P_X x - P_X y‖ ≤ ‖x - y‖`. -/
theorem norm_projConvex_sub_le {X : Set E} (hX_closed : IsClosed X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (x y : E) :
    ‖projConvex X hX_closed hX_ne hX_conv x - projConvex X hX_closed hX_ne hX_conv y‖ ≤
      ‖x - y‖ := by
  simpa [dist_eq_norm] using
    (lipschitzWith_one_projConvex X hX_closed hX_ne hX_conv).dist_le_mul x y

/-- The squared distance function `z ↦ (1 / 2) * ‖z - P_X z‖ ^ 2` is everywhere Fréchet
differentiable with gradient `z - P_X z`. -/
theorem hasGradientAt_half_dist_sq_projConvex (X : Set E) (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (z : E) :
    HasGradientAt (fun w ↦ (1 / 2 : ℝ) * ‖w - projConvex X hX_closed hX_ne hX_conv w‖ ^ 2)
      (z - projConvex X hX_closed hX_ne hX_conv z) z := by
  let P := projConvex X hX_closed hX_ne hX_conv
  let φ : E → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w - P w‖ ^ 2
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < 2 * c)] with h hh
  have hh_norm : ‖h‖ < 2 * c := by simpa [Metric.mem_ball, dist_zero_right] using hh
  let w : E := z + h
  have hw_upper : φ w - φ z - ⟪z - P z, h⟫_ℝ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    have hsq : ‖w - P w‖ ^ 2 ≤ ‖w - P z‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_sub_projConvex_le hX_closed hX_ne hX_conv w
        (projConvex_mem X hX_closed hX_ne hX_conv z))
    have hexp : ‖w - P z‖ ^ 2 = ‖z - P z‖ ^ 2 + 2 * ⟪z - P z, h⟫_ℝ + ‖h‖ ^ 2 := by
      rw [show w - P z = (z - P z) + h by simp [w]; abel, norm_add_sq_real]
    dsimp [φ]; linarith
  have hw_lower : 0 ≤ φ w - φ z - ⟪z - P z, h⟫_ℝ := by
    let a : E := w - P w; let b : E := z - P z
    have hsq_id : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 2 * ⟪b, a - b⟫_ℝ + ‖a - b‖ ^ 2 := by
      have ha : a = b + (a - b) := by abel
      nth_rw 1 [ha]; rw [norm_add_sq_real]; ring
    have hvi : ⟪z - P z, P w - P z⟫_ℝ ≤ 0 :=
      inner_sub_projConvex_le_zero hX_closed hX_ne hX_conv z
        (projConvex_mem X hX_closed hX_ne hX_conv w)
    have hinner : ⟪b, a - b⟫_ℝ = ⟪z - P z, h⟫_ℝ - ⟪z - P z, P w - P z⟫_ℝ := by
      rw [show a - b = h - (P w - P z) by dsimp [a, b, w]; abel, inner_sub_right]
    dsimp [φ]; linarith [sq_nonneg ‖a - b‖]
  have habs : |φ (z + h) - φ z -
      (InnerProductSpace.toDual ℝ E (z - P z)) h| ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs]; exact habs.trans (by nlinarith [norm_nonneg h])

end HilbertProjection

/-- Projected primal vector field `β • (P_X (x - α_x • (∇f(x) + (Dg(x))† λ)) - x)`. -/
noncomputable def projectedPrimalField {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (α_x β : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  β • (projConvex X hX_closed hX_ne hX_conv
    (x - α_x • (gradient f x + (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam)) - x)

/-- Definitional unfolding of `projectedPrimalField`. -/
theorem projectedPrimalField_def {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (α_x β : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    projectedPrimalField X hX_closed hX_ne hX_conv α_x β f g x lam =
      β • (projConvex X hX_closed hX_ne hX_conv
        (x - α_x • (gradient f x + (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam)) - x) :=
  rfl

/-- Global Lipschitz continuity of `x ↦ projectedPrimalField ... x lam` whenever the primal
Lagrangian gradient `x ↦ ∇f(x) + (Dg(x))† λ` is Lipschitz. -/
theorem lipschitzWith_projectedPrimalField {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (α_x β : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)) {L_grad : ℝ≥0}
    (hgrad : LipschitzWith L_grad fun x ↦
      gradient f x + (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam) :
    LipschitzWith (‖β‖₊ * (2 + ‖α_x‖₊ * L_grad))
      (fun x ↦ projectedPrimalField X hX_closed hX_ne hX_conv α_x β f g x lam) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [dist_eq_norm, dist_eq_norm, projectedPrimalField_def, projectedPrimalField_def, ← smul_sub,
    norm_smul, Real.norm_eq_abs]
  let P := projConvex X hX_closed hX_ne hX_conv
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ gradient f z + (ContinuousLinearMap.adjoint (fderiv ℝ g z)) lam
  have hP := norm_projConvex_sub_le hX_closed hX_ne hX_conv (x - α_x • G x) (y - α_x • G y)
  have hG : ‖G x - G y‖ ≤ (L_grad : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hgrad.dist_le_mul x y
  have hstep : ‖(x - α_x • G x) - (y - α_x • G y)‖ ≤ (1 + |α_x| * L_grad) * ‖x - y‖ := by
    rw [show (x - α_x • G x) - (y - α_x • G y) = (x - y) - α_x • (G x - G y) by
      rw [smul_sub]; abel]
    calc ‖(x - y) - α_x • (G x - G y)‖ ≤ ‖x - y‖ + |α_x| * ‖G x - G y‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le (x - y) (α_x • (G x - G y))
      _ ≤ ‖x - y‖ + |α_x| * ((L_grad : ℝ) * ‖x - y‖) := by gcongr
      _ = (1 + |α_x| * L_grad) * ‖x - y‖ := by ring
  have hdiff : ‖(P (x - α_x • G x) - x) - (P (y - α_x • G y) - y)‖ ≤
      (2 + |α_x| * L_grad) * ‖x - y‖ := by
    rw [show (P (x - α_x • G x) - x) - (P (y - α_x • G y) - y) =
        (P (x - α_x • G x) - P (y - α_x • G y)) - (x - y) by abel]
    linarith [norm_sub_le (P (x - α_x • G x) - P (y - α_x • G y)) (x - y)]
  change |β| * ‖(P (x - α_x • G x) - x) - (P (y - α_x • G y) - y)‖ ≤
    ((‖β‖₊ * (2 + ‖α_x‖₊ * L_grad) : ℝ≥0) : ℝ) * ‖x - y‖
  rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg β)

/-- When `x - α_x • ∇_x L(x, λ)` lies in `X`, `projectedPrimalField` reduces to
`-(β * α_x) • ∇_x L(x, λ)`. -/
theorem projectedPrimalField_eq_of_sub_mem {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (α_x β : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hmem :
      x - α_x • (gradient f x + (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam) ∈ X) :
    projectedPrimalField X hX_closed hX_ne hX_conv α_x β f g x lam =
      -(β * α_x) • (gradient f x + (ContinuousLinearMap.adjoint (fderiv ℝ g x)) lam) := by
  rw [projectedPrimalField_def, projConvex_eq_self hX_closed hX_ne hX_conv hmem,
    sub_sub_cancel_left, smul_neg, neg_smul, smul_smul]

/-- Lagrangian-gradient specialization of `projectedPrimalField_eq_of_sub_mem` when `f` and `g` are
differentiable at `x`. -/
theorem projectedPrimalField_eq_neg_smul_gradient_lagrangian_of_sub_mem {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (α_x β : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hmem : x - α_x • gradient (fun y ↦ lagrangian f g y lam) x ∈ X) :
    projectedPrimalField X hX_closed hX_ne hX_conv α_x β f g x lam =
      -(β * α_x) • gradient (fun y ↦ lagrangian f g y lam) x := by
  rw [gradient_lagrangian_primal lam hf hg] at hmem ⊢
  exact projectedPrimalField_eq_of_sub_mem hX_closed hX_ne hX_conv α_x β hmem

/-- Exponential decay of `‖x(t) - P_X(x(t))‖` along any trajectory of `projectedPrimalField`
with `0 ≤ β`. -/
theorem norm_sub_projConvex_le_exp_projectedPrimalField {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) {α_x β t₀ t : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hβ : 0 ≤ β) (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x
      (projectedPrimalField X hX_closed hX_ne hX_conv α_x β f g (x s) (lam s)) s) :
    ‖x t - projConvex X hX_closed hX_ne hX_conv (x t)‖ ≤
      ‖x t₀ - projConvex X hX_closed hX_ne hX_conv (x t₀)‖ * Real.exp (-β * (t - t₀)) := by
  let P := projConvex X hX_closed hX_ne hX_conv
  let V : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖x s - P (x s)‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦
    ⟪x s - P (x s), projectedPrimalField X hX_closed hX_ne hX_conv α_x β f g (x s) (lam s)⟫_ℝ
  have hVd : ∀ s ∈ Ici t₀, HasDerivAt V (V' s) s := fun s hs ↦ by
    have hgrad :=
      (hasGradientAt_half_dist_sq_projConvex X hX_closed hX_ne hX_conv (x s)).hasFDerivAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad.comp_hasDerivAt s (hx s hs)
  have hVle : ∀ s ∈ Ici t₀, V' s ≤ -(2 * β) * V s := fun s _ ↦ by
    dsimp [V', V]; rw [projectedPrimalField_def, real_inner_smul_right]
    let z := x s - α_x • (gradient f (x s) +
      (ContinuousLinearMap.adjoint (fderiv ℝ g (x s))) (lam s))
    let q := P z
    have hq_mem : q ∈ X := projConvex_mem X hX_closed hX_ne hX_conv z
    have hvi : ⟪x s - P (x s), q - P (x s)⟫_ℝ ≤ 0 :=
      inner_sub_projConvex_le_zero hX_closed hX_ne hX_conv (x s) hq_mem
    change β * ⟪x s - P (x s), q - x s⟫_ℝ ≤ -(2 * β) * ((1 / 2 : ℝ) * ‖x s - P (x s)‖ ^ 2)
    have hinner : ⟪x s - P (x s), q - x s⟫_ℝ ≤ -‖x s - P (x s)‖ ^ 2 := by
      rw [show q - x s = (q - P (x s)) - (x s - P (x s)) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq]
      linarith
    linarith [mul_le_mul_of_nonneg_left hinner hβ]
  have hVexp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).hasDerivWithinAt) hVle ht
  have hsq : ‖x t - P (x t)‖ ^ 2 ≤ (‖x t₀ - P (x t₀)‖ * Real.exp (-β * (t - t₀))) ^ 2 := by
    dsimp [V] at hVexp
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-β * (t - t₀)) = -(2 * β) * (t - t₀) by push_cast; ring]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Forward invariance of a closed convex set `X` under `projectedPrimalField` with `0 ≤ β`:
if `x t₀ ∈ X`, then `x t ∈ X` for all `t ≥ t₀`. -/
theorem forward_invariant_projectedPrimalField {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) {α_x β t₀ t : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hβ : 0 ≤ β) (ht : t₀ ≤ t) (hinit : x t₀ ∈ X)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x
      (projectedPrimalField X hX_closed hX_ne hX_conv α_x β f g (x s) (lam s)) s) :
    x t ∈ X := by
  have hdec := norm_sub_projConvex_le_exp_projectedPrimalField hX_closed hX_ne hX_conv hβ ht hx
  rw [projConvex_eq_self hX_closed hX_ne hX_conv hinit, sub_self, norm_zero, zero_mul] at hdec
  rw [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdec (norm_nonneg _)))]
  exact projConvex_mem X hX_closed hX_ne hX_conv (x t)

/-- With `α_x = 0, β = 0`, `projectedPrimalField` vanishes identically. -/
@[simp]
theorem projectedPrimalField_zero_zero {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    projectedPrimalField X hX_closed hX_ne hX_conv 0 0 f g x lam = 0 := by
  simp [projectedPrimalField_def]

/-- With `α_x = 0, β = 0`, any trajectory solving `x' = projectedPrimalField` remains constant at
its initial state and therefore never reaches any `xStar ≠ x t₀`. -/
theorem const_of_projectedPrimalField_zero_zero {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ t : ℝ}
    (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x
      (projectedPrimalField X hX_closed hX_ne hX_conv 0 0 f g (x s) (lam s)) s) :
    x t = x t₀ := by
  let V : ℝ → ℝ := fun s ↦ ‖x s - x t₀‖ ^ 2
  have hVd : ∀ s ∈ Ici t₀, HasDerivAt V 0 s := fun s hs ↦ by
    have hs' := hx s hs; rw [projectedPrimalField_zero_zero] at hs'
    simpa [V] using (hs'.sub_const (x t₀)).norm_sq
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).hasDerivWithinAt) (fun s _ ↦ by simp) ht
  have h0 : V t₀ = 0 := by simp [V]
  rw [h0, zero_mul] at hle
  simpa [V, sub_eq_zero] using le_antisymm hle (sq_nonneg _)

end ProjectedPDGD

end Papers.arxiv_2407_00780
