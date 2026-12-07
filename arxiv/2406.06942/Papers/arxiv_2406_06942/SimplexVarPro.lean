module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v1,
   https://arxiv.org/abs/2406.06942v1, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Algebra
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Variable Projection with Unit Simplex Constraints and Tensorized Index Tracking

Formalizes the constrained variable-projection KKT and parameter-sensitivity analysis on the unit
simplex (`\label{app:varproConstrained}`) together with the matrix and tensorized financial
index-tracking formulations (`\label{sec:portfolio}`).

## Main declarations

* **Unit-Simplex Nonlinear Program, LICQ, and KKT Conditions**:
  `simplexOnes`, `simplexNLP`, `simplexNLP_isFeasible_iff_mem_stdSimplex`,
  `simplexNLP_isFeasible_iff_mem_range_weights`, `simplexNLP_hasLICQ`,
  `simplexNLP_lagrangian_const`, `simplexNLP_lagrangian_beck`, `simplexNLP_isKKTPoint_iff`,
  `exists_simplex_global_min`, `existsUnique_simplex_kkt_of_isLocalMinOn`,
  `simplex_isMinOn_of_convexOn_isKKTPoint`.
* **Parameter Sensitivity: Case 1 (Inactive) vs Case 2 (Active Constraints)**:
  `hasDerivAt_comp_simplex_curve`, `simplex_kkt_case1_inactive`,
  `hasDerivAt_simplex_envelope_of_inactive`, `inactiveSubsampleMatrix`,
  `simplex_kkt_case2_inactive_coord`, `simplex_kkt_case2_subsample`,
  `exists_simplex_boundary_kkt_not_normal_fin_two`.
* **Matrix & Tensorized Index Tracking**:
  `matrixIndexTrackingObj`, `exists_matrixIndexTracking_min`, `tensorSimplex`,
  `tensorIndexTrackingObj`, `convex_tensorSimplex`, `convexOn_tensorIndexTrackingObj`,
  `coercive_tensorIndexTrackingObj`, `exists_tensorIndexTracking_min`,
  `existsUnique_tensorIndexTracking_min`.

## Source correspondence

* `sections/S_05_varpro_unit_simplex.tex` (Appendix J,
  `arXiv:2406.06942`): `\label{app:varproConstrained}`, `\label{eq:varproSimplex}` (`(J.1)`),
  `\label{eq:kktStationary}`–`\label{eq:kktSlack}` (`(J.2a)`–`(J.2d)`),
  `\label{eq:varproSimplexGradient}` (`(J.3)`), and Case 1 / Case 2 sensitivity analysis.
* `Newman_OptimalTensorAlgebras_ArXiv.tex`:
  Section 4.2 (`\label{sec:portfolio}`, `\label{eq:indexTrackingObjective}`,
  `\label{eq:tensorIndexTracking}`).

-/

@[expose] public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix Optimization Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

/-! ### 1. Unit-Simplex Nonlinear Program, Feasibility, LICQ, and KKT Conditions -/

section SimplexKKT
variable {n : ℕ}

/-- All-ones vector `e ∈ EuclideanSpace ℝ (Fin n)` with `simplexOnes n i = 1`. -/
def simplexOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

theorem simplexOnes_def (n : ℕ) : simplexOnes n = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =] theorem simplexOnes_apply (n : ℕ) (i : Fin n) : simplexOnes n i = 1 := rfl

@[simp] theorem inner_simplexOnes_left (x : EuclideanSpace ℝ (Fin n)) :
    ⟪simplexOnes n, x⟫_ℝ = ∑ i : Fin n, x i := by simp [PiLp.inner_apply, simplexOnes]

@[simp] theorem inner_simplexOnes_right (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, simplexOnes n⟫_ℝ = ∑ i : Fin n, x i := by rw [real_inner_comm, inner_simplexOnes_left]

/-- Parametric unit-simplex nonlinear program minimizing `x ↦ f x p` on `EuclideanSpace ℝ (Fin n)`
subject to `(∑ i, x i) - 1 = 0` and `0 ≤ x i` (`i : Fin n`). -/
def simplexNLP (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) Unit (Fin n) where
  obj x := f x p
  eqCon _ x := (∑ i : Fin n, x i) - 1
  ineqCon i x := x i

theorem simplexNLP_def (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ) :
    simplexNLP f p = ⟨fun x ↦ f x p, fun _ x ↦ (∑ i : Fin n, x i) - 1, fun i x ↦ x i⟩ := rfl

@[simp, grind =] theorem simplexNLP_obj (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (simplexNLP f p).obj x = f x p := rfl

@[simp, grind =] theorem simplexNLP_eqCon (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (u : Unit) (x : EuclideanSpace ℝ (Fin n)) :
    (simplexNLP f p).eqCon u x = (∑ i : Fin n, x i) - 1 := rfl

@[simp, grind =] theorem simplexNLP_ineqCon (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (simplexNLP f p).ineqCon i x = x i := rfl

/-- Feasibility in `simplexNLP f p` coincides with `x ∈ Optimization.stdSimplex (Fin n)`. -/
theorem simplexNLP_isFeasible_iff_mem_stdSimplex (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (simplexNLP f p).IsFeasible x ↔ x ∈ Optimization.stdSimplex (Fin n) := by
  rw [NonlinearProgram.isFeasible_iff, Optimization.mem_stdSimplex_iff]
  simp only [Unique.forall_iff, simplexNLP_eqCon, simplexNLP_ineqCon, sub_eq_zero, and_comm]

/-- The feasible set of `simplexNLP f p` equals `Optimization.stdSimplex (Fin n)`. -/
@[simp] theorem simplexNLP_feasibleSet (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ) :
    (simplexNLP f p).feasibleSet = Optimization.stdSimplex (Fin n) := by
  ext x; exact simplexNLP_isFeasible_iff_mem_stdSimplex f p x

/-- Feasibility in `simplexNLP f p` is equivalent to `WithLp.ofLp x` belonging to the weight range
of Mathlib's `Convexity.StdSimplex ℝ (Fin n)`. -/
theorem simplexNLP_isFeasible_iff_mem_range_weights (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (simplexNLP f p).IsFeasible x ↔
      WithLp.ofLp x ∈
        Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ (t.weights : Fin n → ℝ)) := by
  rw [simplexNLP_isFeasible_iff_mem_stdSimplex, Optimization.mem_stdSimplex_iff,
    Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

private lemma hasFDerivAt_simplexNLP_ineqCon (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt ((simplexNLP f p).ineqCon i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_simplexNLP_eqCon (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (u : Unit) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt ((simplexNLP f p).eqCon u) (∑ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (HasFDerivAt.fun_sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).sub_const 1

private lemma hasGradientAt_simplexNLP_ineqCon (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt ((simplexNLP f p).ineqCon i) (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v; change ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i
    rw [EuclideanSpace.inner_single_left]; simp
  rw [hdual]; exact hasFDerivAt_simplexNLP_ineqCon f p i x

private lemma hasGradientAt_simplexNLP_eqCon (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (u : Unit) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt ((simplexNLP f p).eqCon u) (simplexOnes n) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (simplexOnes n) =
      ∑ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i := by ext v; simp
  rw [hdual]; exact hasFDerivAt_simplexNLP_eqCon f p u x

/-- Smoothness (`C^∞`) of the equality constraint of `simplexNLP f p`. -/
theorem contDiff_simplexNLP_eqCon (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ) (u : Unit) :
    ContDiff ℝ (⊤ : ℕ∞) ((simplexNLP f p).eqCon u) :=
  (ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const

/-- Smoothness (`C^∞`) of every inequality constraint of `simplexNLP f p`. -/
theorem contDiff_simplexNLP_ineqCon (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) ((simplexNLP f p).ineqCon i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- **LICQ on the unit simplex**: `(simplexNLP f p).HasLICQ x` holds at **every** feasible point
`x` of the unit simplex. -/
theorem simplexNLP_hasLICQ (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : (simplexNLP f p).IsFeasible x) :
    (simplexNLP f p).HasLICQ x := by
  have hxstd := (simplexNLP_isFeasible_iff_mem_stdSimplex f p x).mp hx
  have hexists_pos : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
    by_contra! hall
    have hsum : ∑ i : Fin n, x i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    linarith [hxstd.2]
  obtain ⟨i₀, hi₀⟩ := hexists_pos
  have hi₀_not_act : i₀ ∉ (simplexNLP f p).activeSet x := by
    simpa [NonlinearProgram.mem_activeSet_iff] using hi₀
  rw [(simplexNLP f p).hasLICQ_iff_forall_sum_eq_zero x]
  intro μ lam hzero hsum
  have hcoord : ∀ k : Fin n, μ () + lam k = 0 := fun k ↦ by
    let ek : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = k then 1 else 0
    have hk := congrArg (fun L ↦ L ek) hsum
    have heq_f : ∀ u : Unit, fderiv ℝ ((simplexNLP f p).eqCon u) x =
        ∑ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i :=
      fun u ↦ (hasFDerivAt_simplexNLP_eqCon f p u x).fderiv
    have hineq_f : ∀ j : Fin n, fderiv ℝ ((simplexNLP f p).ineqCon j) x =
        EuclideanSpace.proj (𝕜 := ℝ) j :=
      fun j ↦ (hasFDerivAt_simplexNLP_ineqCon f p j x).fderiv
    simp only [Fintype.sum_unique, heq_f, hineq_f, _root_.add_apply, _root_.smul_apply,
      sum_apply, _root_.zero_apply] at hk
    change μ () * (∑ i : Fin n, if i = k then (1 : ℝ) else 0) +
      (∑ j : Fin n, lam j * if j = k then (1 : ℝ) else 0) = 0 at hk
    simpa using hk
  have hlam_i₀ : lam i₀ = 0 := hzero i₀ hi₀_not_act
  have hμ0 : μ () = 0 := by linarith [hcoord i₀]
  exact ⟨funext fun u ↦ by cases u; exact hμ0,
    funext fun k ↦ by change lam k = 0; linarith [hcoord k]⟩

/-- Standard Lagrangian evaluation `L(x, μ, λ) = f(x, p) - μ (∑ i, x i - 1) - ∑ i, λ i * x i`. -/
theorem simplexNLP_lagrangian_const (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (lam : Fin n → ℝ) :
    (simplexNLP f p).lagrangian x (fun _ ↦ μ) lam =
      f x p - μ * ((∑ i : Fin n, x i) - 1) - ∑ i : Fin n, lam i * x i := by
  simp [NonlinearProgram.lagrangian_apply]

/-- Beck-convention Lagrangian evaluation (`μ ↔ -μ`):
`L(x, -μ, λ) = f(x, p) - ∑ i, λ i * x i + μ (∑ i, x i - 1)`. -/
theorem simplexNLP_lagrangian_beck (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (lam : Fin n → ℝ) :
    (simplexNLP f p).lagrangian x (fun _ ↦ -μ) lam =
      f x p - (∑ i : Fin n, lam i * x i) + μ * ((∑ i : Fin n, x i) - 1) := by
  rw [simplexNLP_lagrangian_const]; ring

/-- **Explicit unit-simplex KKT characterization**: `(simplexNLP f p).IsKKTPoint x (fun _ ↦ -μ) lam`
is equivalent to stationarity `∇_x f(x, p) - λ + μ • e = 0`, primal feasibility `∑ i, x i = 1` &
`x ≥ 0`, dual feasibility `λ ≥ 0`, and complementary slackness `∀ i, λ i * x i = 0`. -/
theorem simplexNLP_isKKTPoint_iff (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (lam : Fin n → ℝ) :
    (simplexNLP f p).IsKKTPoint x (fun _ ↦ -μ) lam ↔
      ∇ (fun y ↦ f y p) x - WithLp.toLp 2 lam + μ • simplexOnes n = 0 ∧
        ((∑ i : Fin n, x i = 1) ∧ ∀ i : Fin n, 0 ≤ x i) ∧
        (∀ i : Fin n, 0 ≤ lam i) ∧
        (∀ i : Fin n, lam i * x i = 0) := by
  rw [(simplexNLP f p).isKKTPoint_iff_gradient, simplexNLP_isFeasible_iff_mem_stdSimplex,
    Optimization.mem_stdSimplex_iff]
  have heq_grad : ∀ u : Unit, ∇ ((simplexNLP f p).eqCon u) x = simplexOnes n :=
    fun u ↦ (hasGradientAt_simplexNLP_eqCon f p u x).gradient
  have hineq_grad : ∀ i : Fin n, ∇ ((simplexNLP f p).ineqCon i) x =
      EuclideanSpace.single i (1 : ℝ) :=
    fun i ↦ (hasGradientAt_simplexNLP_ineqCon f p i x).gradient
  have hsum_lam : (∑ i : Fin n, lam i • EuclideanSpace.single i (1 : ℝ)) =
      WithLp.toLp 2 lam := by
    refine ext_inner_right ℝ fun v ↦ ?_
    simp [sum_inner, inner_smul_left, PiLp.inner_apply, mul_comm]
  have hstat : (∇ ((simplexNLP f p).obj) x -
      (∑ u : Unit, (-μ) • ∇ ((simplexNLP f p).eqCon u) x) -
      (∑ i : Fin n, lam i • ∇ ((simplexNLP f p).ineqCon i) x) = 0) ↔
      ∇ (fun y ↦ f y p) x - WithLp.toLp 2 lam + μ • simplexOnes n = 0 := by
    change (∇ (fun y ↦ f y p) x - (∑ u : Unit, (-μ) • ∇ ((simplexNLP f p).eqCon u) x) -
        (∑ i : Fin n, lam i • ∇ ((simplexNLP f p).ineqCon i) x) = 0) ↔ _
    simp only [Fintype.sum_unique, heq_grad, hineq_grad, hsum_lam, neg_smul, sub_neg_eq_add]
    exact ⟨fun h ↦ by abel_nf at h ⊢; exact h, fun h ↦ by abel_nf at h ⊢; exact h⟩
  rw [hstat]; tauto

/-- Global minimizer existence on `Optimization.stdSimplex (Fin (n + 1))` for continuous
`x ↦ f x p`. -/
theorem exists_simplex_global_min (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ) (p : ℝ)
    (hcont : ContinuousOn (fun x ↦ f x p) (Optimization.stdSimplex (Fin (n + 1)))) :
    ∃ xStar ∈ Optimization.stdSimplex (Fin (n + 1)),
      ∀ y ∈ Optimization.stdSimplex (Fin (n + 1)), f xStar p ≤ f y p :=
  Optimization.isCompact_stdSimplex.exists_isMinOn Optimization.stdSimplex_nonempty hcont

/-- Every local minimizer `x` of differentiable `y ↦ f y p` on `Optimization.stdSimplex (Fin n)`
admits **unique** KKT multipliers `(μ, lam)`. -/
theorem existsUnique_simplex_kkt_of_isLocalMinOn (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Optimization.stdSimplex (Fin n))
    (hmin : IsLocalMinOn (fun y ↦ f y p) (Optimization.stdSimplex (Fin n)) x)
    (hdiff : DifferentiableAt ℝ (fun y ↦ f y p) x) :
    ∃! q : (Unit → ℝ) × (Fin n → ℝ), (simplexNLP f p).IsKKTPoint x q.1 q.2 := by
  have hxfeas : (simplexNLP f p).IsFeasible x :=
    (simplexNLP_isFeasible_iff_mem_stdSimplex f p x).mpr hx
  have hmin' : IsLocalMinOn (simplexNLP f p).obj (simplexNLP f p).feasibleSet x := by
    rwa [simplexNLP_feasibleSet]
  exact (simplexNLP f p).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hxfeas hmin'
    hdiff (fun u ↦ (contDiff_simplexNLP_eqCon f p u).contDiffAt.of_le (by decide))
    (fun i ↦ (contDiff_simplexNLP_ineqCon f p i).contDiffAt.of_le (by decide))
    (simplexNLP_hasLICQ f p hxfeas)

/-- **KKT global optimality under convexity**: if `y ↦ f y p` is convex on
`Optimization.stdSimplex (Fin n)` and differentiable at a KKT point `x`, then `x` globally minimizes
`y ↦ f y p` on `Optimization.stdSimplex (Fin n)`. -/
theorem simplex_isMinOn_of_convexOn_isKKTPoint (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} {lam : Fin n → ℝ}
    (hconv : ConvexOn ℝ (Optimization.stdSimplex (Fin n)) (fun y ↦ f y p))
    (hdiff : DifferentiableAt ℝ (fun y ↦ f y p) x)
    (hkkt : (simplexNLP f p).IsKKTPoint x (fun _ ↦ -μ) lam) :
    x ∈ Optimization.stdSimplex (Fin n) ∧
      ∀ y ∈ Optimization.stdSimplex (Fin n), f x p ≤ f y p := by
  obtain ⟨hstat, ⟨hxsum, hxnn⟩, hlamnn, hslack⟩ :=
    (simplexNLP_isKKTPoint_iff f p x μ lam).mp hkkt
  have hxmem : x ∈ Optimization.stdSimplex (Fin n) := ⟨hxnn, hxsum⟩
  refine ⟨hxmem, fun y hy ↦ ?_⟩
  have hgrad_eq : ∇ (fun z ↦ f z p) x = WithLp.toLp 2 lam - μ • simplexOnes n := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hstat
    change (∇ (fun z ↦ f z p) x) i - lam i + μ * 1 = 0 at hi
    change (∇ (fun z ↦ f z p) x) i = lam i - μ * 1
    linarith
  have hinner_nonneg : 0 ≤ ⟪∇ (fun z ↦ f z p) x, y - x⟫_ℝ := by
    rw [hgrad_eq, inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
      inner_sub_right, inner_simplexOnes_left, inner_simplexOnes_left, hy.2, hxsum, sub_self,
      mul_zero, sub_zero]
    have hly : 0 ≤ ⟪WithLp.toLp 2 lam, y⟫_ℝ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy.1 i) (hlamnn i)
    have hlx : ⟪WithLp.toLp 2 lam, x⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by simpa [mul_comm] using hslack i
    linarith
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) (0 : ℝ) := by
    have hc := ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    rwa [one_smul] at hc
  have hf' : HasFDerivAt (fun z ↦ f z p)
      (InnerProductSpace.toDual ℝ _ (∇ (fun z ↦ f z p) x)) (x + (0 : ℝ) • (y - x)) := by
    simpa only [zero_smul, add_zero] using
      hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x)) p)
      ⟪∇ (fun z ↦ f z p) x, y - x⟫_ℝ (0 : ℝ) :=
    HasFDerivAt.comp_hasDerivAt (l := fun z ↦ f z p)
      (f := fun t : ℝ ↦ x + t • (y - x)) (0 : ℝ) hf' hcurve
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (f (x + t • (y - x)) p - f x p) ≤ f y p - f x p := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by module
    have hineq := hconv.2 hxmem hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    rw [inv_mul_le_iff₀ ht0]; linarith
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) p - f x p)) (𝓝[>] 0)
      (𝓝 ⟪∇ (fun z ↦ f z p) x, y - x⟫_ℝ) := by
    simpa [smul_eq_mul] using hline.tendsto_slope_zero_right
  linarith [le_of_tendsto hlim hslope]

end SimplexKKT

/-! ### 2. Parameter Sensitivity: Case 1 (Inactive) and Case 2 (Active Constraints) -/

section Sensitivity
variable {n : ℕ}

/-- General chain-rule sensitivity expansion along `xStar : ℝ → EuclideanSpace ℝ (Fin n)`:
`d/dq f(x*(q), q)|_{q=p} = ⟪∇_x f(x*(p), p), dx⟫_ℝ + ∂_q f(x*(p), q)|_{q=p}`. -/
theorem hasDerivAt_comp_simplex_curve {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {xStar : ℝ → EuclideanSpace ℝ (Fin n)} {dx : EuclideanSpace ℝ (Fin n)} {p : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xStar p, p))
    (hx : HasDerivAt xStar dx p) :
    HasDerivAt (fun q ↦ f (xStar q) q)
      (⟪∇ (fun y ↦ f y p) (xStar p), dx⟫_ℝ + deriv (fun q ↦ f (xStar p) q) p) p := by
  let F := Function.uncurry f
  have hF : HasFDerivAt F (fderiv ℝ F (xStar p, p)) (xStar p, p) := hf.hasFDerivAt
  have hg : HasDerivAt (fun q : ℝ ↦ (xStar q, q)) (dx, (1 : ℝ)) p :=
    hx.prodMk (hasDerivAt_id p)
  have htotal : HasDerivAt (fun q ↦ f (xStar q) q) (fderiv ℝ F (xStar p, p) (dx, 1)) p :=
    HasFDerivAt.comp_hasDerivAt (l := F) (f := fun q : ℝ ↦ (xStar q, q)) p hF hg
  have hin₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, p))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) (xStar p) :=
    (hasFDerivAt_id (xStar p)).prodMk (hasFDerivAt_const p (xStar p))
  have hx_part := HasFDerivAt.comp (g := F) (f := fun y ↦ (y, p)) (xStar p) hF hin₁
  have hin₂ : HasDerivAt (fun q : ℝ ↦ (xStar p, q))
      ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) p :=
    (hasDerivAt_const p (xStar p)).prodMk (hasDerivAt_id p)
  have hq_part : HasDerivAt (fun q ↦ f (xStar p) q) (fderiv ℝ F (xStar p, p) (0, 1)) p :=
    HasFDerivAt.comp_hasDerivAt (l := F) (f := fun q : ℝ ↦ (xStar p, q)) p hF hin₂
  have hgrad_dx : ⟪∇ (fun y ↦ f y p) (xStar p), dx⟫_ℝ = fderiv ℝ F (xStar p, p) (dx, 0) := by
    have hg' := hasGradientAt_iff_hasFDerivAt.mp
      (show HasFDerivAt (fun y ↦ f y p) _ (xStar p) from hx_part).differentiableAt.hasGradientAt
    change (InnerProductSpace.toDual ℝ _ (∇ (fun y ↦ f y p) (xStar p))) dx = _
    rw [hg'.unique hx_part]; rfl
  have hsplit : fderiv ℝ F (xStar p, p) (dx, 1) =
      fderiv ℝ F (xStar p, p) (dx, 0) + fderiv ℝ F (xStar p, p) (0, 1) := by
    rw [← map_add]; congr 1; ext <;> simp
  rw [hgrad_dx, hq_part.deriv, ← hsplit]; exact htotal

/-- **Case 1 (`∀ i, 0 < x i`)**: complementary slackness forces `lam = 0` and stationarity reduces
to `∇_x f(x, p) = -μ • simplexOnes n`. -/
theorem simplex_kkt_case1_inactive {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} {lam : Fin n → ℝ}
    (hkkt : (simplexNLP f p).IsKKTPoint x (fun _ ↦ -μ) lam)
    (hpos : ∀ i : Fin n, 0 < x i) :
    (simplexNLP f p).activeSet x = ∅ ∧ lam = 0 ∧ ∇ (fun y ↦ f y p) x = -μ • simplexOnes n := by
  obtain ⟨hstat, _, _, hslack⟩ := (simplexNLP_isKKTPoint_iff f p x μ lam).mp hkkt
  have hact : (simplexNLP f p).activeSet x = ∅ := by ext i; simp [(hpos i).ne']
  have hlam : lam = 0 := funext fun i ↦ (mul_eq_zero.mp (hslack i)).resolve_right (hpos i).ne'
  have htoLp : WithLp.toLp 2 lam = 0 := by ext i; simp [hlam]
  rw [htoLp, sub_zero] at hstat
  exact ⟨hact, hlam, by simpa [neg_smul] using eq_neg_of_add_eq_zero_left hstat⟩

/-- **Envelope / Variable-Projection Gradient Theorem on the Simplex Interior (Case 1)**: along any
differentiable curve `xStar` with `∀ q, ∑ i, xStar q i = 1` and `HasDerivAt xStar dx p`, if
`xStar p` is an interior (`∀ i, 0 < xStar p i`) KKT point, then `∑ i, dx i = 0`,
`⟪∇_x f(x*(p), p), dx⟫_ℝ = 0`, and
`HasDerivAt (fun q ↦ f (xStar q) q) (deriv (fun q ↦ f (xStar p) q) p) p`. -/
theorem hasDerivAt_simplex_envelope_of_inactive {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {xStar : ℝ → EuclideanSpace ℝ (Fin n)} {dx : EuclideanSpace ℝ (Fin n)} {p μ : ℝ}
    {lam : Fin n → ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) (xStar p, p))
    (hsum : ∀ q : ℝ, ∑ i : Fin n, xStar q i = 1) (hx : HasDerivAt xStar dx p)
    (hkkt : (simplexNLP f p).IsKKTPoint (xStar p) (fun _ ↦ -μ) lam)
    (hpos : ∀ i : Fin n, 0 < xStar p i) :
    (∑ i : Fin n, dx i = 0) ∧
      ⟪∇ (fun y ↦ f y p) (xStar p), dx⟫_ℝ = 0 ∧
      HasDerivAt (fun q ↦ f (xStar q) q) (deriv (fun q ↦ f (xStar p) q) p) p := by
  have hsum_deriv : HasDerivAt (fun q : ℝ ↦ ∑ i : Fin n, xStar q i) (∑ i : Fin n, dx i) p :=
    HasDerivAt.fun_sum fun i _ ↦
      HasFDerivAt.comp_hasDerivAt (f := xStar) p
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt hx
  have hdx_zero : ∑ i : Fin n, dx i = 0 :=
    hsum_deriv.unique (by simpa only [funext hsum] using hasDerivAt_const p (1 : ℝ))
  obtain ⟨_, _, hgrad⟩ := simplex_kkt_case1_inactive hkkt hpos
  have horth : ⟪∇ (fun y ↦ f y p) (xStar p), dx⟫_ℝ = 0 := by
    rw [hgrad, inner_smul_left, RCLike.conj_to_real, inner_simplexOnes_left, hdx_zero, mul_zero]
  have henv := hasDerivAt_comp_simplex_curve hf hx
  rw [horth, zero_add] at henv
  exact ⟨hdx_zero, horth, henv⟩

/-- Subsampling matrix `S ∈ ℝ^{n × |Aᶜ|}` selecting inactive coordinates. -/
def inactiveSubsampleMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) {i : Fin n // i ∉ (simplexNLP f p).activeSet x} ℝ :=
  Matrix.of fun i j ↦ if i = j.1 then 1 else 0

theorem inactiveSubsampleMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inactiveSubsampleMatrix f p x = Matrix.of fun i j ↦ if i = j.1 then 1 else 0 := rfl

@[simp, grind =] theorem inactiveSubsampleMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (j : {i : Fin n // i ∉ (simplexNLP f p).activeSet x}) :
    inactiveSubsampleMatrix f p x i j = if i = j.1 then 1 else 0 := rfl

/-- **Case 2 (Inactive coordinates)**: for any KKT point `(x, -μ, lam)` and `i ∉ activeSet x`,
`0 < x i`, `lam i = 0`, and `(∇ (fun y ↦ f y p) x) i = -μ`. -/
theorem simplex_kkt_case2_inactive_coord {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} {lam : Fin n → ℝ}
    (hkkt : (simplexNLP f p).IsKKTPoint x (fun _ ↦ -μ) lam)
    {i : Fin n} (hi : i ∉ (simplexNLP f p).activeSet x) :
    0 < x i ∧ lam i = 0 ∧ (∇ (fun y ↦ f y p) x) i = -μ := by
  have hpos : 0 < x i := hkkt.1.ineqCon_pos_of_not_mem_activeSet hi
  have hlam0 : lam i = 0 := hkkt.lam_eq_zero_of_not_mem_activeSet hi
  obtain ⟨hstat, _, _, _⟩ := (simplexNLP_isKKTPoint_iff f p x μ lam).mp hkkt
  have hi_stat := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hstat
  change (∇ (fun y ↦ f y p) x) i - lam i + μ * 1 = 0 at hi_stat
  exact ⟨hpos, hlam0, by linarith⟩

/-- **Case 2 subsampling identity (`Sᵀ ∇_x f(x, p) = -μ Sᵀ e`)**. -/
theorem simplex_kkt_case2_subsample {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {p : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {μ : ℝ} {lam : Fin n → ℝ}
    (hkkt : (simplexNLP f p).IsKKTPoint x (fun _ ↦ -μ) lam) :
    (inactiveSubsampleMatrix f p x)ᵀ *ᵥ WithLp.ofLp (∇ (fun y ↦ f y p) x) =
      -μ • ((inactiveSubsampleMatrix f p x)ᵀ *ᵥ WithLp.ofLp (simplexOnes n)) := by
  ext j
  have hj := simplex_kkt_case2_inactive_coord hkkt j.2
  simp [Matrix.mulVec, dotProduct, inactiveSubsampleMatrix, hj.2.2]

/-- **Case 2 boundary KKT witness on `Fin 2`**: at `p = -1` and `x* = ![0, 1]`,
`f(x, p) = (1 / 2) ((x 0 - p)^2 + (x 1 - (1 - p))^2)` attains its global simplex minimum with
`0 ∈ activeSet x*`, `lam 0 = 2 > 0`, and `∇_x f(x*, -1) = ![1, -1]` **not** normal to
`{x | ∑ i, x i = 1}`. -/
theorem exists_simplex_boundary_kkt_not_normal_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (p : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) (lam : Fin 2 → ℝ),
      (∀ y ∈ Optimization.stdSimplex (Fin 2), f xStar p ≤ f y p) ∧
        (simplexNLP f p).IsKKTPoint xStar (fun _ ↦ -μ) lam ∧
        (0 : Fin 2) ∈ (simplexNLP f p).activeSet xStar ∧
        0 < lam 0 ∧
        ¬ ∃ c : ℝ, ∇ (fun y ↦ f y p) xStar = c • simplexOnes 2 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun x q ↦ (1 / 2 : ℝ) * ((x 0 - q) * (x 0 - q) + (x 1 - (1 - q)) * (x 1 - (1 - q)))
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx0 : xStar 0 = 0 := rfl
  have hx1 : xStar 1 = 1 := rfl
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y (-1))
      (WithLp.toLp 2 ![1, -1]) xStar := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have u0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := xStar)
      |>.sub_const (-1 : ℝ)
    have u1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := xStar)
      |>.sub_const (1 - (-1 : ℝ))
    have hd : HasFDerivAt (fun y ↦ f y (-1)) _ xStar :=
      ((u0.mul u0).add (u1.mul u1)).const_mul (1 / 2 : ℝ)
    refine hd.congr_fderiv ?_
    ext v; change _ = ⟪WithLp.toLp 2 ![1, -1], v⟫_ℝ
    simp only [_root_.smul_apply, _root_.add_apply, PiLp.inner_apply, Fin.sum_univ_two]
    change (1 / 2 : ℝ) * (((xStar 0 - -1) * v 0 + (xStar 0 - -1) * v 0) +
        ((xStar 1 - (1 - -1)) * v 1 + (xStar 1 - (1 - -1)) * v 1)) =
      v 0 * 1 + v 1 * (-1)
    rw [hx0, hx1]; ring
  have hgrad_eq : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y (-1)) xStar =
      WithLp.toLp 2 ![1, -1] := hgrad.gradient
  refine ⟨f, -1, xStar, 1, ![2, 0], ?_, ?_, ?_, by norm_num, ?_⟩
  · intro y hy
    have hy0 : 0 ≤ y 0 := hy.1 0
    have hysum : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
    change (1 / 2 : ℝ) * ((xStar 0 - (-1)) * (xStar 0 - (-1)) +
        (xStar 1 - (1 - (-1))) * (xStar 1 - (1 - (-1)))) ≤
      (1 / 2 : ℝ) * ((y 0 - (-1)) * (y 0 - (-1)) + (y 1 - (1 - (-1))) * (y 1 - (1 - (-1))))
    rw [hx0, hx1]; nlinarith [sq_nonneg (y 0)]
  · rw [simplexNLP_isKKTPoint_iff, hgrad_eq]
    refine ⟨?_, ⟨by simp [Fin.sum_univ_two, hx0, hx1],
        fun i ↦ by fin_cases i <;> simp [hx0, hx1]⟩,
      fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [hx0, hx1]⟩
    ext i; fin_cases i <;> norm_num [simplexOnes]
  · simp [NonlinearProgram.mem_activeSet_iff, hx0]
  · rintro ⟨c, hc⟩; rw [hgrad_eq] at hc
    have hc0 : (1 : ℝ) = c := by
      simpa [simplexOnes] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have hc1 : (-1 : ℝ) = c := by
      simpa [simplexOnes] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    linarith

end Sensitivity

/-! ### 3. Section 4.2: Matrix and Tensorized Portfolio Index Tracking -/

noncomputable section IndexTracking

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have h : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert i s hi ih =>
      have hadd : Continuous fun x ↦ f i x + ∑ j ∈ s, f j x :=
        continuous_add.comp ((hf i).prodMk ih)
      simpa only [Finset.sum_insert hi] using hadd
  exact h Finset.univ

private lemma norm_sq_convex_comb {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  calc a ^ 2 * ‖u‖ ^ 2 + 2 * (a * (b * ⟪u, v⟫_ℝ)) + b ^ 2 * ‖v‖ ^ 2
      = a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 -
          a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by ring
    _ = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by
        rw [hab, mul_one, mul_one]

/-- Matrix portfolio index-tracking objective `(1 / 2) ‖A x - b‖_2^2` on
`EuclideanSpace ℝ (Fin m)`. -/
def matrixIndexTrackingObj {n₁ m : ℕ} (A : Matrix (Fin n₁) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n₁)) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) - b‖ ^ 2

theorem matrixIndexTrackingObj_def {n₁ m : ℕ} (A : Matrix (Fin n₁) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n₁)) (x : EuclideanSpace ℝ (Fin m)) :
    matrixIndexTrackingObj A b x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) - b‖ ^ 2 := rfl

/-- Convexity and global minimizer existence for matrix index tracking on
`Optimization.stdSimplex (Fin (m + 1))`. -/
theorem exists_matrixIndexTracking_min {n₁ m : ℕ} (A : Matrix (Fin n₁) (Fin (m + 1)) ℝ)
    (b : EuclideanSpace ℝ (Fin n₁)) :
    ConvexOn ℝ (Optimization.stdSimplex (Fin (m + 1))) (matrixIndexTrackingObj A b) ∧
      ∃ xStar ∈ Optimization.stdSimplex (Fin (m + 1)),
        ∀ y ∈ Optimization.stdSimplex (Fin (m + 1)),
          matrixIndexTrackingObj A b xStar ≤ matrixIndexTrackingObj A b y := by
  have hconv : ConvexOn ℝ (Optimization.stdSimplex (Fin (m + 1))) (matrixIndexTrackingObj A b) := by
    refine ⟨Optimization.convex_stdSimplex, fun x _ y _ s t hs ht hst ↦ ?_⟩
    let u := WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) - b
    let v := WithLp.toLp 2 (A *ᵥ WithLp.ofLp y) - b
    have hlin_comb : WithLp.toLp 2 (A *ᵥ WithLp.ofLp (s • x + t • y)) =
        s • WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) + t • WithLp.toLp 2 (A *ᵥ WithLp.ofLp y) := by
      ext i; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hcomb : WithLp.toLp 2 (A *ᵥ WithLp.ofLp (s • x + t • y)) - b = s • u + t • v := by
      calc WithLp.toLp 2 (A *ᵥ WithLp.ofLp (s • x + t • y)) - b
          = s • WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) +
              t • WithLp.toLp 2 (A *ᵥ WithLp.ofLp y) - (s + t) • b := by
              rw [hlin_comb, hst, one_smul]
        _ = s • u + t • v := by dsimp only [u, v]; module
    rw [matrixIndexTrackingObj_def, hcomb, norm_sq_convex_comb u v hst, matrixIndexTrackingObj_def,
      matrixIndexTrackingObj_def]
    simp only [smul_eq_mul]
    linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg ‖u - v‖)]
  have hcont : Continuous (matrixIndexTrackingObj A b) := by
    have hlin : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_sum_univ fun j ↦
          continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous))
    exact continuous_const.mul (((hlin.sub continuous_const).norm).pow 2)
  exact ⟨hconv, Optimization.isCompact_stdSimplex.exists_isMinOn
    Optimization.stdSimplex_nonempty hcont.continuousOn⟩

/-- Tensor unit simplex `{X : TubalArray n₁ (Fin 1) n₃ ℝ | X ≥ 0 ∧ ∑ k, ∑ i, X i 0 k = 1}`. -/
def tensorSimplex (n₁ n₃ : Type*) [Fintype n₁] [Fintype n₃] :
    Set (TubalArray n₁ (Fin 1) n₃ ℝ) :=
  {X | (∀ i k, 0 ≤ X i 0 k) ∧ ∑ k : n₃, ∑ i : n₁, X i 0 k = 1}

theorem tensorSimplex_def (n₁ n₃ : Type*) [Fintype n₁] [Fintype n₃] :
    tensorSimplex n₁ n₃ = {X | (∀ i k, 0 ≤ X i 0 k) ∧ ∑ k : n₃, ∑ i : n₁, X i 0 k = 1} := rfl

@[simp, grind =] theorem mem_tensorSimplex_iff {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    {X : TubalArray n₁ (Fin 1) n₃ ℝ} :
    X ∈ tensorSimplex n₁ n₃ ↔ (∀ i k, 0 ≤ X i 0 k) ∧ ∑ k : n₃, ∑ i : n₁, X i 0 k = 1 := Iff.rfl

/-- Regularized tensor index-tracking objective
`Φ_ind(M, X) = (1 / 2) ‖A ⋆_M X - B‖_F^2 + (lam / 2) ‖X‖_F^2`. -/
def tensorIndexTrackingObj {m p n₃ : Type*} [Fintype m] [Fintype p] [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray m p n₃ ℝ) (B : TubalArray m (Fin 1) n₃ ℝ)
    (lam : ℝ) (M : Matrix n₃ n₃ ℝ) (X : TubalArray p (Fin 1) n₃ ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖A.starM X M - B‖ ^ 2 + (lam / 2) * ‖X‖ ^ 2

theorem tensorIndexTrackingObj_def {m p n₃ : Type*} [Fintype m] [Fintype p] [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray m p n₃ ℝ) (B : TubalArray m (Fin 1) n₃ ℝ)
    (lam : ℝ) (M : Matrix n₃ n₃ ℝ) (X : TubalArray p (Fin 1) n₃ ℝ) :
    tensorIndexTrackingObj A B lam M X =
      (1 / 2 : ℝ) * ‖A.starM X M - B‖ ^ 2 + (lam / 2) * ‖X‖ ^ 2 := rfl

/-- Convexity of `tensorSimplex p n₃`. -/
theorem convex_tensorSimplex (p n₃ : Type*) [Fintype p] [Fintype n₃] :
    Convex ℝ (tensorSimplex p n₃) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨fun i k ↦ add_nonneg (mul_nonneg ha (hX.1 i k)) (mul_nonneg hb (hY.1 i k)), ?_⟩
  simp only [TubalArray.add_apply, TubalArray.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hX.2, hY.2, mul_one, mul_one, hab]

private lemma isCompact_tensorSimplex (p n₃ : Type*) [Fintype p] [Fintype n₃] :
    IsCompact (tensorSimplex p n₃) := by
  let φ : EuclideanSpace ℝ (n₃ × p) → TubalArray p (Fin 1) n₃ ℝ :=
    fun v ↦ TubalArray.of fun i _ k ↦ v (k, i)
  have hcont : Continuous φ :=
    continuous_pi fun i ↦ continuous_pi fun _ ↦ continuous_pi fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (k, i)).continuous
  have himg : φ '' Optimization.stdSimplex (n₃ × p) = tensorSimplex p n₃ := by
    ext X
    refine ⟨?_, fun hX ↦ ?_⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hvnn, hvsum⟩ := Optimization.mem_stdSimplex_iff.mp hv
      exact ⟨fun i k ↦ hvnn (k, i),
        (Fintype.sum_prod_type' (fun k i ↦ v (k, i))).symm.trans hvsum⟩
    · obtain ⟨hnn, hsum⟩ := mem_tensorSimplex_iff.mp hX
      refine ⟨WithLp.toLp 2 (fun q : n₃ × p ↦ X q.2 0 q.1),
        Optimization.mem_stdSimplex_iff.mpr ⟨fun q ↦ hnn q.2 q.1,
          (Fintype.sum_prod_type' (fun k i ↦ X i 0 k)).trans hsum⟩, ?_⟩
      ext i c k; rw [Fin.eq_zero c]; rfl
  rw [← himg]; exact Optimization.isCompact_stdSimplex.image hcont

private lemma tensorSimplex_nonempty (p n₃ : Type*) [Fintype p] [Fintype n₃]
    [Nonempty p] [Nonempty n₃] : (tensorSimplex p n₃).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty p›; obtain ⟨k₀⟩ := ‹Nonempty n₃›
  refine ⟨TubalArray.of fun i _ k ↦ if i = i₀ ∧ k = k₀ then 1 else 0, fun i k ↦ ?_, ?_⟩
  · simp only [TubalArray.of_apply]; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        exact ite_eq_right (fun h : i = i₀ ∧ k₀ = k₀ ↦ hi h.1)
      · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
    · intro k _ hk; exact Finset.sum_eq_zero fun i _ ↦
        ite_eq_right (fun h : i = i₀ ∧ k = k₀ ↦ hk h.2)
    · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))

/-- **Convexity of `tensorIndexTrackingObj`** for `0 ≤ lam`. -/
theorem convexOn_tensorIndexTrackingObj {m p n₃ : Type*} [Fintype m] [Fintype p] [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray m p n₃ ℝ) (B : TubalArray m (Fin 1) n₃ ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (M : Matrix n₃ n₃ ℝ) :
    ConvexOn ℝ Set.univ (tensorIndexTrackingObj A B lam M) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  let U := A.starM X M - B
  let V := A.starM Y M - B
  have hcomb : A.starM (a • X + b • Y) M - B = a • U + b • V := by
    calc A.starM (a • X + b • Y) M - B
        = a • A.starM X M + b • A.starM Y M - (a + b) • B := by
            rw [starM_add, starM_smul, starM_smul, hab, one_smul]
      _ = a • U + b • V := by dsimp only [U, V]; module
  rw [tensorIndexTrackingObj_def, hcomb, norm_sq_convex_comb U V hab,
    norm_sq_convex_comb X Y hab, tensorIndexTrackingObj_def, tensorIndexTrackingObj_def]
  simp only [smul_eq_mul]
  have h₁ : 0 ≤ a * b * ‖U - V‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h₂ : 0 ≤ lam * (a * b * ‖X - Y‖ ^ 2) :=
    mul_nonneg hlam (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  linarith

/-- **Strict convexity and coercivity of `tensorIndexTrackingObj`** for `0 < lam`. -/
theorem coercive_tensorIndexTrackingObj {m p n₃ : Type*} [Fintype m] [Fintype p] [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray m p n₃ ℝ) (B : TubalArray m (Fin 1) n₃ ℝ)
    {lam : ℝ} (hlam : 0 < lam) (M : Matrix n₃ n₃ ℝ) :
    StrictConvexOn ℝ Set.univ (tensorIndexTrackingObj A B lam M) ∧
      (∀ X, (lam / 2) * ‖X‖ ^ 2 ≤ tensorIndexTrackingObj A B lam M X) ∧
      Tendsto (tensorIndexTrackingObj A B lam M) (Bornology.cobounded _) atTop := by
  refine ⟨⟨convex_univ, fun X _ Y _ hXY a b ha hb hab ↦ ?_⟩, fun X ↦ ?_, ?_⟩
  · let U := A.starM X M - B
    let V := A.starM Y M - B
    have hcomb : A.starM (a • X + b • Y) M - B = a • U + b • V := by
      calc A.starM (a • X + b • Y) M - B
          = a • A.starM X M + b • A.starM Y M - (a + b) • B := by
              rw [starM_add, starM_smul, starM_smul, hab, one_smul]
        _ = a • U + b • V := by dsimp only [U, V]; module
    rw [tensorIndexTrackingObj_def, hcomb, norm_sq_convex_comb U V hab,
      norm_sq_convex_comb X Y hab, tensorIndexTrackingObj_def, tensorIndexTrackingObj_def]
    simp only [smul_eq_mul]
    have h₁ : 0 ≤ a * b * ‖U - V‖ ^ 2 := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
    have hXYpos : 0 < ‖X - Y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hXY))
    have h₂ : 0 < lam * (a * b * ‖X - Y‖ ^ 2) := mul_pos hlam (mul_pos (mul_pos ha hb) hXYpos)
    linarith
  · rw [tensorIndexTrackingObj_def]; linarith [sq_nonneg ‖A.starM X M - B‖]
  · refine tendsto_atTop_mono (fun X ↦ ?_)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop
        |>.const_mul_atTop (half_pos hlam))
    dsimp only [Function.comp_apply]; rw [tensorIndexTrackingObj_def]
    linarith [sq_nonneg ‖A.starM X M - B‖]

private lemma continuous_tensorIndexTrackingObj {m p n₃ : Type*} [Fintype m] [Fintype p]
    [Fintype n₃] [DecidableEq n₃] (A : TubalArray m p n₃ ℝ)
    (B : TubalArray m (Fin 1) n₃ ℝ) (lam : ℝ) (M : Matrix n₃ n₃ ℝ) :
    Continuous (tensorIndexTrackingObj A B lam M) := by
  have hcoord : ∀ (j : p) (c : Fin 1) (l : n₃),
      Continuous (fun X : TubalArray p (Fin 1) n₃ ℝ ↦ X j c l) :=
    fun j c l ↦ (continuous_apply l).comp ((continuous_apply c).comp (continuous_apply j))
  have hstar_entry : ∀ (i : m) (c : Fin 1) (k : n₃),
      Continuous (fun X : TubalArray p (Fin 1) n₃ ℝ ↦ (A.starM X M) i c k) := fun i c k ↦ by
    have heq : (fun X : TubalArray p (Fin 1) n₃ ℝ ↦ (A.starM X M) i c k) =
        fun X ↦ ∑ r : p, ∑ a : n₃, M⁻¹ k a *
          ((M *ᵥ A.tube i r) a * ∑ b : n₃, M a b * X r c b) := by
      ext X; change (A.starM X M).tube i c k = _
      rw [tube_starM]
      simp only [Finset.sum_apply, tubalMul_def, Matrix.mulVec, dotProduct, Pi.mul_apply,
        TubalArray.tube_apply]
    rw [heq]
    refine continuous_sum_univ fun r ↦ continuous_sum_univ fun a ↦
      continuous_const.mul (continuous_const.mul (continuous_sum_univ fun b ↦
        continuous_const.mul (hcoord r c b)))
  have hobj : tensorIndexTrackingObj A B lam M = fun X ↦
      (1 / 2 : ℝ) * (∑ i : m, ∑ c : Fin 1, ∑ k : n₃, ((A.starM X M) i c k - B i c k) ^ 2) +
        (lam / 2) * (∑ j : p, ∑ c : Fin 1, ∑ l : n₃, (X j c l) ^ 2) := by
    ext X; rw [tensorIndexTrackingObj_def, norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]; rfl
  rw [hobj]
  exact (continuous_const.mul (continuous_sum_univ fun i ↦
    continuous_sum_univ fun c ↦ continuous_sum_univ fun k ↦
      ((hstar_entry i c k).sub continuous_const).pow 2)).add
    (continuous_const.mul (continuous_sum_univ fun j ↦
      continuous_sum_univ fun c ↦ continuous_sum_univ fun l ↦ (hcoord j c l).pow 2))

/-- **Existence of a global inner minimizer for tensorized index tracking** on
`tensorSimplex (Fin (n₁ + 1)) (Fin (n₃ + 1))` whenever `0 ≤ lam`. -/
theorem exists_tensorIndexTracking_min {m : Type*} [Fintype m] {n₁ n₃ : ℕ}
    (A : TubalArray m (Fin (n₁ + 1)) (Fin (n₃ + 1)) ℝ)
    (B : TubalArray m (Fin 1) (Fin (n₃ + 1)) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (M : Matrix (Fin (n₃ + 1)) (Fin (n₃ + 1)) ℝ) :
    ConvexOn ℝ (tensorSimplex (Fin (n₁ + 1)) (Fin (n₃ + 1)))
        (tensorIndexTrackingObj A B lam M) ∧
      ∃ XStar ∈ tensorSimplex (Fin (n₁ + 1)) (Fin (n₃ + 1)),
        ∀ Y ∈ tensorSimplex (Fin (n₁ + 1)) (Fin (n₃ + 1)),
          tensorIndexTrackingObj A B lam M XStar ≤ tensorIndexTrackingObj A B lam M Y :=
  ⟨(convexOn_tensorIndexTrackingObj A B hlam M).subset (Set.subset_univ _)
      (convex_tensorSimplex _ _),
    (isCompact_tensorSimplex _ _).exists_isMinOn (tensorSimplex_nonempty _ _)
      (continuous_tensorIndexTrackingObj A B lam M).continuousOn⟩

/-- **Unique global inner minimizer for strictly regularized tensorized index tracking** (`0 < lam`)
on `tensorSimplex (Fin (n₁ + 1)) (Fin (n₃ + 1))`. -/
theorem existsUnique_tensorIndexTracking_min {m : Type*} [Fintype m] {n₁ n₃ : ℕ}
    (A : TubalArray m (Fin (n₁ + 1)) (Fin (n₃ + 1)) ℝ)
    (B : TubalArray m (Fin 1) (Fin (n₃ + 1)) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : Matrix (Fin (n₃ + 1)) (Fin (n₃ + 1)) ℝ) :
    ∃! XStar : TubalArray (Fin (n₁ + 1)) (Fin 1) (Fin (n₃ + 1)) ℝ,
      XStar ∈ tensorSimplex (Fin (n₁ + 1)) (Fin (n₃ + 1)) ∧
        ∀ Y ∈ tensorSimplex (Fin (n₁ + 1)) (Fin (n₃ + 1)),
          tensorIndexTrackingObj A B lam M XStar ≤ tensorIndexTrackingObj A B lam M Y := by
  obtain ⟨_, XStar, hXmem, hXmin⟩ := exists_tensorIndexTracking_min A B hlam.le M
  have hstrict := (coercive_tensorIndexTrackingObj A B hlam M).1
  refine ⟨XStar, ⟨hXmem, hXmin⟩, fun Y ⟨hYmem, hYmin⟩ ↦ ?_⟩
  by_contra hne
  have hEq : tensorIndexTrackingObj A B lam M Y = tensorIndexTrackingObj A B lam M XStar :=
    le_antisymm (hYmin XStar hXmem) (hXmin Y hYmem)
  let Mmid := (1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • XStar
  have hmid_mem : Mmid ∈ tensorSimplex (Fin (n₁ + 1)) (Fin (n₃ + 1)) :=
    convex_tensorSimplex _ _ hYmem hXmem (by norm_num) (by norm_num) (by norm_num)
  have hlt := hstrict.2 (Set.mem_univ Y) (Set.mem_univ XStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hge : tensorIndexTrackingObj A B lam M XStar ≤ tensorIndexTrackingObj A B lam M Mmid :=
    hXmin Mmid hmid_mem
  dsimp only [Mmid] at hge; simp only [smul_eq_mul] at hlt; linarith

end IndexTracking

end Papers.arxiv_2406_06942
