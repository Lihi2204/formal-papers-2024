module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14895.CuttingSpheres
public import Papers.arxiv_2409_14895.HiddenConvexity
public import Papers.arxiv_2409_14895.HiddenConvexityDual
public import Papers.arxiv_2409_14895.OuterApproximation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Nth

/-!
# Inexact Cutting Sphere Algorithm

Formalization of the inexact cutting sphere outer approximation algorithm for weakly convex
constrained optimization problems, its outer-solver subroutine, level-set assumption, outer
approximation guarantees, finite termination, and `ε`-optimality properties.

## Main declarations

* `Papers.arxiv_2409_14895.epsSolutionSet`, `Papers.arxiv_2409_14895.normSqObj`,
  `Papers.arxiv_2409_14895.normSqOptVal`: `ε`-solution set and squared-norm objective `‖x‖^2`
  with exact bridges to `quadObj 0`, `optVal f 0`, and `sqcqpObj 1 0 0`.
* `Papers.arxiv_2409_14895.inexactRestartSet`, `Papers.arxiv_2409_14895.candOuterSet`,
  `Papers.arxiv_2409_14895.inexactConstraintCount`,
  `Papers.arxiv_2409_14895.IsInexactCanonicalCost`,
  `Papers.arxiv_2409_14895.IsInexactCuttingSpheresRun`: Algorithm 3 and Subroutine 1 execution
  traces, cumulative candidate sets, constraint counts, and algebraic equivalence on `sphereAt α`
  to `polyhedronAt`.
* `Papers.arxiv_2409_14895.HasLevelSetCondition`,
  `Papers.arxiv_2409_14895.exists_mem_feasibleSet_inter_sphereAt_add_eps`: level-set condition
  and compactness closure at the endpoint `J^* + ε`.
* `Papers.arxiv_2409_14895.inexact_subroutine1_part1`,
  `Papers.arxiv_2409_14895.inexact_subroutine1_part2`: Subroutine 1 outcome characterization.
* `Papers.arxiv_2409_14895.counterexample_rem_polytope_inside_ball`,
  `Papers.arxiv_2409_14895.polyhedronAt_subset_ball_or_outside_of_disjoint_sphere`,
  `Papers.arxiv_2409_14895.sphereAt_subset_iUnion_sqcqpConstr_pos_of_disjoint`: counterexample
  to the open-ball inclusion remark, sharp dichotomy repair, and sphere covering.
* `Papers.arxiv_2409_14895.inexact_outerApprox_of_not_last_restart`: outer approximation and
  lower-bound guarantee at every non-final restart iteration.
* `Papers.arxiv_2409_14895.inexact_epsSolution_of_violatedSet_eq_empty`: `ε`-optimality at
  feasible iterates.
* `Papers.arxiv_2409_14895.inexact_outerSet_antitone_since_restart`,
  `Papers.arxiv_2409_14895.inexact_obj_monotone_and_bdd`,
  `Papers.arxiv_2409_14895.inexact_feasible_diff_sublevel_subset_outerSet`,
  `Papers.arxiv_2409_14895.inexact_violatedSet_eq_empty_iff`,
  `Papers.arxiv_2409_14895.inexact_numConstr_le_mBar`,
  `Papers.arxiv_2409_14895.inexact_finite_restarts_and_termination`,
  `Papers.arxiv_2409_14895.inexact_stopping_outcome`: all seven parts of the main convergence
  and termination proposition.
* `Papers.arxiv_2409_14895.exists_inexactCuttingSpheresRun_nonvacuous`: concrete non-vacuity
  witness on a weakly convex problem with a restart and finite termination.

## Source correspondence

Formalizes Section 8 of `CopyWeakConv.tex` (`arXiv:2409.14895v1`):
* Definition  and equation  (`CopyWeakConv.tex:1747-1763`).
* Subroutine  and Algorithm
  (`CopyWeakConv.tex:1787-1860`).
* Assumption  (`CopyWeakConv.tex:1863-1866`).
* Lemma  (`CopyWeakConv.tex:1873-1901`).
* Geometrical Remark (`CopyWeakConv.tex:1905-1913`).
* Corollary  (`CopyWeakConv.tex:1917-1967`).
* Proposition  (`CopyWeakConv.tex:2040-2078`).
* Proposition  (`CopyWeakConv.tex:2080-2197`).

## Formalization notes

See `Papers/arxiv_2409_14895/README.md` (`## Formalization Notes`):
* In the Remark at `CopyWeakConv.tex:1906`, the claim that emptiness of the sphere-polyhedron
  intersection implies `O_k^α ⊆ B(0, √α)` is false because a nonempty convex polyhedron disjoint
  from the sphere `S_α` can instead lie strictly outside the closed ball
  (`counterexample_rem_polytope_inside_ball`); the sharp dichotomy is proved in
  `polyhedronAt_subset_ball_or_outside_of_disjoint_sphere`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_14895

/-! ### Part 1: `ε`-Solutions and Squared-Norm Objective -/

section EpsSolution

variable {E : Type*}

/-- Set of `ε`-solutions `{x ∈ C | J x ≤ sInf (J '' C) + ε}` to minimizing `J` over `C`
(Definition , equation ). -/
def epsSolutionSet (C : Set E) (J : E → ℝ) (ε : ℝ) : Set E :=
  {x ∈ C | J x ≤ sInf (J '' C) + ε}

theorem epsSolutionSet_def (C : Set E) (J : E → ℝ) (ε : ℝ) :
    epsSolutionSet C J ε = {x ∈ C | J x ≤ sInf (J '' C) + ε} := by rfl

@[simp]
theorem mem_epsSolutionSet_iff {C : Set E} {J : E → ℝ} {ε : ℝ} {x : E} :
    x ∈ epsSolutionSet C J ε ↔ x ∈ C ∧ J x ≤ sInf (J '' C) + ε := Iff.rfl

theorem epsSolutionSet_mono {C : Set E} {J : E → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    epsSolutionSet C J ε₁ ⊆ epsSolutionSet C J ε₂ := fun _ hx ↦
  ⟨hx.1, le_trans hx.2 (by linarith)⟩

/-- Any global minimizer of `J` on `C` is an `ε`-solution whenever `0 ≤ ε`. -/
theorem mem_epsSolutionSet_of_isMinOn {C : Set E} {J : E → ℝ} {ε : ℝ} {x : E}
    (hε : 0 ≤ ε) (hx : x ∈ C) (hmin : IsMinOn J C x) : x ∈ epsSolutionSet C J ε :=
  ⟨hx, by
    have hle : J x ≤ sInf (J '' C) :=
      le_csInf ⟨J x, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)
    linarith⟩

end EpsSolution

section NormSqObj

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared-norm objective `J(x) = ‖x‖^2` used in the inexact cutting sphere scheme. -/
def normSqObj (x : E) : ℝ := ‖x‖ ^ 2

theorem normSqObj_def : (normSqObj (E := E)) = fun x ↦ ‖x‖ ^ 2 := by rfl

@[simp]
theorem normSqObj_apply (x : E) : normSqObj x = ‖x‖ ^ 2 := by rfl

theorem normSqObj_zero : normSqObj (0 : E) = 0 := by simp [normSqObj_apply]

theorem normSqObj_nonneg (x : E) : 0 ≤ normSqObj x := by rw [normSqObj_apply]; positivity

theorem continuous_normSqObj : Continuous (normSqObj (E := E)) := by
  rw [normSqObj_def]; exact continuous_norm.pow 2

/-- Exact bridge `normSqObj x = 2 * quadObj 0 x`. -/
theorem normSqObj_eq_two_mul_quadObj (x : E) : normSqObj x = 2 * quadObj 0 x := by
  rw [normSqObj_apply, quadObj_apply, sub_zero]; ring

/-- Exact bridge `normSqObj x = sqcqpObj 1 0 0 x` in an inner product space. -/
theorem normSqObj_eq_sqcqpObj [InnerProductSpace ℝ E] (x : E) :
    normSqObj x = sqcqpObj 1 (0 : E) 0 x := by
  rw [normSqObj_apply, sqcqpObj_one_zero_zero]

theorem bddBelow_normSqObj_image (S : Set E) : BddBelow (normSqObj '' S) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact normSqObj_nonneg x⟩

theorem isMinOn_normSqObj_iff_quadObj {S : Set E} {x₀ : E} :
    IsMinOn normSqObj S x₀ ↔ IsMinOn (quadObj 0) S x₀ := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hle : normSqObj x₀ ≤ normSqObj y := h hy
    change quadObj 0 x₀ ≤ quadObj 0 y
    rw [normSqObj_eq_two_mul_quadObj, normSqObj_eq_two_mul_quadObj] at hle; linarith
  · have hle : quadObj 0 x₀ ≤ quadObj 0 y := h hy
    change normSqObj x₀ ≤ normSqObj y
    rw [normSqObj_eq_two_mul_quadObj, normSqObj_eq_two_mul_quadObj]; linarith

theorem exists_isMinOn_normSqObj_of_isClosed [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ x₀ ∈ S, IsMinOn normSqObj S x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_isMinOn_quadObj_of_isClosed (0 : E) hS hne
  exact ⟨x₀, hx₀, isMinOn_normSqObj_iff_quadObj.mpr hmin⟩

/-- Optimal value `J^* = inf_{x ∈ A} ‖x‖^2` for the squared-norm objective on `feasibleSet f`. -/
def normSqOptVal {ι : Type*} (f : ι → E → EReal) : ℝ :=
  sInf (normSqObj '' feasibleSet f)

theorem normSqOptVal_def {ι : Type*} (f : ι → E → EReal) :
    normSqOptVal f = sInf (normSqObj '' feasibleSet f) := by rfl

theorem normSqOptVal_nonneg {ι : Type*} (f : ι → E → EReal) : 0 ≤ normSqOptVal f := by
  by_cases hne : (feasibleSet f).Nonempty
  · exact le_csInf (hne.image _) (by rintro _ ⟨x, _, rfl⟩; exact normSqObj_nonneg x)
  · rw [normSqOptVal_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]

theorem normSqOptVal_le_of_mem_feasibleSet {ι : Type*} {f : ι → E → EReal} {x : E}
    (hx : x ∈ feasibleSet f) : normSqOptVal f ≤ normSqObj x :=
  csInf_le (bddBelow_normSqObj_image (feasibleSet f)) ⟨x, hx, rfl⟩

/-- Exact bridge `normSqOptVal f = 2 * optVal f 0`. -/
theorem normSqOptVal_eq_two_mul_optVal {ι : Type*} (f : ι → E → EReal) :
    normSqOptVal f = 2 * optVal f 0 := by
  by_cases hne : (feasibleSet f).Nonempty
  · rw [normSqOptVal_def, optVal_def]
    apply le_antisymm
    · have h2 : sInf (normSqObj '' feasibleSet f) / 2 ≤ sInf (quadObj 0 '' feasibleSet f) :=
        le_csInf (hne.image (quadObj 0)) (by
          rintro _ ⟨x, hx, rfl⟩
          have h1 : sInf (normSqObj '' feasibleSet f) ≤ normSqObj x :=
            csInf_le (bddBelow_normSqObj_image _) ⟨x, hx, rfl⟩
          rw [normSqObj_eq_two_mul_quadObj] at h1; linarith)
      linarith
    · refine le_csInf (hne.image normSqObj) (by
        rintro _ ⟨x, hx, rfl⟩
        rw [normSqObj_eq_two_mul_quadObj]
        have h1 : sInf (quadObj 0 '' feasibleSet f) ≤ quadObj 0 x :=
          csInf_le (bddBelow_quadObj_image 0 _) ⟨x, hx, rfl⟩
        linarith)
  · rw [normSqOptVal_def, optVal_def, Set.not_nonempty_iff_eq_empty.mp hne,
      Set.image_empty, Set.image_empty, Real.sInf_empty, mul_zero]

theorem mem_epsSolutionSet_normSqObj_iff {ι : Type*} {f : ι → E → EReal} {ε : ℝ} {x : E} :
    x ∈ epsSolutionSet (feasibleSet f) normSqObj ε ↔
      x ∈ feasibleSet f ∧ normSqObj x ≤ normSqOptVal f + ε := by
  rw [mem_epsSolutionSet_iff, normSqOptVal_def]

end NormSqObj

/-! ### Part 2: Subroutine 1 and Algorithm 3 Execution Traces -/

section InexactAlgorithmDefs

variable {E : Type*}

/-- Restart iteration set `K = {k ∈ L \ {0} | r k ≠ r (k - 1)}`. -/
def inexactRestartSet (L : Set ℕ) (r : ℕ → ℕ) : Set ℕ :=
  {k ∈ L | k ≠ 0 ∧ r k ≠ r (k - 1)}

theorem inexactRestartSet_def (L : Set ℕ) (r : ℕ → ℕ) :
    inexactRestartSet L r = {k ∈ L | k ≠ 0 ∧ r k ≠ r (k - 1)} := by rfl

@[simp]
theorem mem_inexactRestartSet_iff {L : Set ℕ} {r : ℕ → ℕ} {k : ℕ} :
    k ∈ inexactRestartSet L r ↔ k ∈ L ∧ k ≠ 0 ∧ r k ≠ r (k - 1) := Iff.rfl

/-- Pre-restart cumulative outer approximation candidate set `O_k` built in line 2 of
Algorithm 3, where `O k` denotes the shifted set `O_{k-1}`. -/
def candOuterSet {ι : Type*} (f : ι → E → EReal) (x : ℕ → E) (φ : ℕ → ι → E → ℝ)
    (O : ℕ → Set E) (k : ℕ) : Set E :=
  O k ∩ {y : E | ∀ i ∈ violatedSet f (x k), quadTangent (φ k i) (f i) (x k) y ≤ 0}

theorem candOuterSet_def {ι : Type*} (f : ι → E → EReal) (x : ℕ → E) (φ : ℕ → ι → E → ℝ)
    (O : ℕ → Set E) (k : ℕ) :
    candOuterSet f x φ O k =
      O k ∩ {y : E | ∀ i ∈ violatedSet f (x k), quadTangent (φ k i) (f i) (x k) y ≤ 0} := by rfl

@[simp]
theorem mem_candOuterSet_iff {ι : Type*} {f : ι → E → EReal} {x : ℕ → E}
    {φ : ℕ → ι → E → ℝ} {O : ℕ → Set E} {k : ℕ} {y : E} :
    y ∈ candOuterSet f x φ O k ↔
      y ∈ O k ∧ ∀ i ∈ violatedSet f (x k), quadTangent (φ k i) (f i) (x k) y ≤ 0 := Iff.rfl

/-- Number of quadratic constraints in the shifted outer approximation set `O k` (`O_{k-1}`):
`0` at `k = 0`, `1` after an inexact restart (`O_k = {y | ‖y‖ ≥ ‖x_{k+1}‖}`), and cumulative
addition of `|I(x_k)|` on cumulative iterations. -/
def inexactConstraintCount {ι : Type*} (f : ι → E → EReal) (x : ℕ → E) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if r (k + 1) = k + 1 then 1
      else inexactConstraintCount f x r k + (violatedSet f (x k)).ncard

theorem inexactConstraintCount_def {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (r : ℕ → ℕ) (k : ℕ) :
    inexactConstraintCount f x r k = match k with
      | 0 => 0
      | j + 1 => if r (j + 1) = j + 1 then 1
          else inexactConstraintCount f x r j + (violatedSet f (x j)).ncard := by
  cases k <;> rfl

@[simp]
theorem inexactConstraintCount_zero {ι : Type*} (f : ι → E → EReal) (x : ℕ → E) (r : ℕ → ℕ) :
    inexactConstraintCount f x r 0 = 0 := by rw [inexactConstraintCount_def]

@[simp]
theorem inexactConstraintCount_succ {ι : Type*} (f : ι → E → EReal) (x : ℕ → E)
    (r : ℕ → ℕ) (k : ℕ) :
    inexactConstraintCount f x r (k + 1) =
      if r (k + 1) = k + 1 then 1
      else inexactConstraintCount f x r k + (violatedSet f (x k)).ncard := by
  rw [inexactConstraintCount_def]

/-- Canonical constraint-count cost model for Algorithm 3: before running Subroutine 1 at an active
infeasible iterate `k ∈ L`, `m k` equals the number of quadratic constraints in the candidate
outer approximation set `candOuterSet f x φ O k`. -/
def IsInexactCanonicalCost {ι : Type*} (f : ι → E → EReal) (x : ℕ → E) (r : ℕ → ℕ)
    (L : Set ℕ) (m : ℕ → ℝ) : Prop :=
  ∀ k ∈ L, (violatedSet f (x k)).Nonempty →
    m k = ((inexactConstraintCount f x r k + (violatedSet f (x k)).ncard : ℕ) : ℝ)

theorem isInexactCanonicalCost_def {ι : Type*} (f : ι → E → EReal) (x : ℕ → E) (r : ℕ → ℕ)
    (L : Set ℕ) (m : ℕ → ℝ) :
    IsInexactCanonicalCost f x r L m =
      (∀ k ∈ L, (violatedSet f (x k)).Nonempty →
        m k = ((inexactConstraintCount f x r k + (violatedSet f (x k)).ncard : ℕ) : ℝ)) := by rfl

@[simp]
theorem isInexactCanonicalCost_iff {ι : Type*} {f : ι → E → EReal} {x : ℕ → E} {r : ℕ → ℕ}
    {L : Set ℕ} {m : ℕ → ℝ} :
    IsInexactCanonicalCost f x r L m ↔
      ∀ k ∈ L, (violatedSet f (x k)).Nonempty →
        m k = ((inexactConstraintCount f x r k + (violatedSet f (x k)).ncard : ℕ) : ℝ) := Iff.rfl

/-- Execution trace of the Inexact Cutting Spheres algorithm (Algorithm 3
paired with Subroutine 1 ). The outer approximation sequence `O : ℕ → Set E`
is 1-shifted (`O 0 = Set.univ` represents `O_{-1} = ℝ^n` and `O (k + 1)` represents `O_k`), `L` is
the downward-closed set of active iterations, `r k` is the index of the latest restart up to `k`,
and `m k` is the complexity cost set before running Subroutine 1. -/
def IsInexactCuttingSpheresRun [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    (ρ : ι → ℝ) (f : ι → E → EReal) (ε mBar : ℝ) (x : ℕ → E) (φ : ℕ → ι → E → ℝ)
    (O : ℕ → Set E) (r : ℕ → ℕ) (m : ℕ → ℝ) (L : Set ℕ) : Prop :=
  x 0 = 0 ∧ r 0 = 0 ∧ O 0 = Set.univ ∧ 0 < ε ∧ 0 < mBar ∧
  0 ∈ L ∧ (∀ j k : ℕ, k ∈ L → j ≤ k → j ∈ L) ∧ (∀ k ∈ L, 0 ≤ m k) ∧
  (∀ k ∈ L, k + 1 ∈ L ↔ (violatedSet f (x k)).Nonempty ∧ m k ≤ mBar) ∧
  (∀ k ∈ L, k + 1 ∈ L →
    (∀ i ∈ violatedSet f (x k), φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)) ∧
    ((sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k).Nonempty →
      x (k + 1) ∈ sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k ∧
      r (k + 1) = r k ∧ O (k + 1) = candOuterSet f x φ O k ∧
      ((violatedSet f (x (k + 1))).Nonempty → m k + 1 ≤ m (k + 1))) ∧
    (sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k = ∅ →
      normSqObj (x (k + 1)) = normSqObj (x k) + ε ∧ r (k + 1) = k + 1 ∧
      O (k + 1) = {y : E | normSqObj (x (k + 1)) ≤ normSqObj y}))

theorem isInexactCuttingSpheresRun_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    (ρ : ι → ℝ) (f : ι → E → EReal) (ε mBar : ℝ) (x : ℕ → E) (φ : ℕ → ι → E → ℝ)
    (O : ℕ → Set E) (r : ℕ → ℕ) (m : ℕ → ℝ) (L : Set ℕ) :
    IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L =
      (x 0 = 0 ∧ r 0 = 0 ∧ O 0 = Set.univ ∧ 0 < ε ∧ 0 < mBar ∧
      0 ∈ L ∧ (∀ j k : ℕ, k ∈ L → j ≤ k → j ∈ L) ∧ (∀ k ∈ L, 0 ≤ m k) ∧
      (∀ k ∈ L, k + 1 ∈ L ↔ (violatedSet f (x k)).Nonempty ∧ m k ≤ mBar) ∧
      (∀ k ∈ L, k + 1 ∈ L →
        (∀ i ∈ violatedSet f (x k), φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)) ∧
        ((sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k).Nonempty →
          x (k + 1) ∈ sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k ∧
          r (k + 1) = r k ∧ O (k + 1) = candOuterSet f x φ O k ∧
          ((violatedSet f (x (k + 1))).Nonempty → m k + 1 ≤ m (k + 1))) ∧
        (sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k = ∅ →
          normSqObj (x (k + 1)) = normSqObj (x k) + ε ∧ r (k + 1) = k + 1 ∧
          O (k + 1) = {y : E | normSqObj (x (k + 1)) ≤ normSqObj y}))) := by rfl

@[simp]
theorem isInexactCuttingSpheresRun_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    {ρ : ι → ℝ} {f : ι → E → EReal} {ε mBar : ℝ} {x : ℕ → E} {φ : ℕ → ι → E → ℝ}
    {O : ℕ → Set E} {r : ℕ → ℕ} {m : ℕ → ℝ} {L : Set ℕ} :
    IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L ↔
      x 0 = 0 ∧ r 0 = 0 ∧ O 0 = Set.univ ∧ 0 < ε ∧ 0 < mBar ∧
      0 ∈ L ∧ (∀ j k : ℕ, k ∈ L → j ≤ k → j ∈ L) ∧ (∀ k ∈ L, 0 ≤ m k) ∧
      (∀ k ∈ L, k + 1 ∈ L ↔ (violatedSet f (x k)).Nonempty ∧ m k ≤ mBar) ∧
      (∀ k ∈ L, k + 1 ∈ L →
        (∀ i ∈ violatedSet f (x k), φ k i ∈ abstractSubdiff (ρ i) (f i) (x k)) ∧
        ((sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k).Nonempty →
          x (k + 1) ∈ sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k ∧
          r (k + 1) = r k ∧ O (k + 1) = candOuterSet f x φ O k ∧
          ((violatedSet f (x (k + 1))).Nonempty → m k + 1 ≤ m (k + 1))) ∧
        (sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k = ∅ →
          normSqObj (x (k + 1)) = normSqObj (x k) + ε ∧ r (k + 1) = k + 1 ∧
          O (k + 1) = {y : E | normSqObj (x (k + 1)) ≤ normSqObj y})) := Iff.rfl

end InexactAlgorithmDefs

/-! ### Structural Invariants and Sphere-Polyhedron Equivalence -/

section InexactInvariants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal} {ε mBar : ℝ}
variable {x : ℕ → E} {φ : ℕ → ι → E → ℝ} {O : ℕ → Set E} {r : ℕ → ℕ} {m : ℕ → ℝ} {L : Set ℕ}

private lemma run_L_downward (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L)
    {j k : ℕ} (hk : k ∈ L) (hjk : j ≤ k) : j ∈ L := hrun.2.2.2.2.2.2.1 j k hk hjk

private lemma run_subdiff (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L)
    {k : ℕ} (hk1 : k + 1 ∈ L) {i : ι} (hi : i ∈ violatedSet f (x k)) :
    φ k i ∈ abstractSubdiff (ρ i) (f i) (x k) :=
  (hrun.2.2.2.2.2.2.2.2.2 k (run_L_downward hrun hk1 (Nat.le_succ k)) hk1).1 i hi

/-- Case split on an active continuation step `k + 1 ∈ L`: either Subroutine 1.1 (cumulative)
or Subroutine 1.2 (restart) was executed at iteration `k`. -/
theorem IsInexactCuttingSpheresRun.step_cases
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk1 : k + 1 ∈ L) :
    ((sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k).Nonempty ∧
      x (k + 1) ∈ sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k ∧
      r (k + 1) = r k ∧ O (k + 1) = candOuterSet f x φ O k ∧
      ((violatedSet f (x (k + 1))).Nonempty → m k + 1 ≤ m (k + 1))) ∨
    (sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k = ∅ ∧
      normSqObj (x (k + 1)) = normSqObj (x k) + ε ∧ r (k + 1) = k + 1 ∧
      O (k + 1) = {y : E | normSqObj (x (k + 1)) ≤ normSqObj y}) := by
  have hstep := hrun.2.2.2.2.2.2.2.2.2 k (run_L_downward hrun hk1 (Nat.le_succ k)) hk1
  by_cases hne : (sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k).Nonempty
  · exact Or.inl ⟨hne, hstep.2.1 hne⟩
  · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
    exact Or.inr ⟨hemp, hstep.2.2 hemp⟩

theorem IsInexactCuttingSpheresRun.restartIdx_le
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    ∀ {k : ℕ}, k ∈ L → r k ≤ k := by
  intro k; induction k with
  | zero => intro _; rw [hrun.2.1]
  | succ j ih =>
    intro hj1
    rcases hrun.step_cases hj1 with ⟨_, _, hr, _, _⟩ | ⟨_, _, hr, _⟩
    · rw [hr]; exact Nat.le_succ_of_le (ih (run_L_downward hrun hj1 (Nat.le_succ j)))
    · rw [hr]

theorem IsInexactCuttingSpheresRun.restartIdx_mono
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    ∀ {j k : ℕ}, k ∈ L → j ≤ k → r j ≤ r k := by
  intro j k hk hjk; induction k with
  | zero => rw [Nat.le_zero.mp hjk]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hn : n ∈ L := run_L_downward hrun hk (Nat.le_succ n)
      have hih : r j ≤ r n := ih hn (Nat.lt_succ_iff.mp hlt)
      rcases hrun.step_cases hk with ⟨_, _, hr, _, _⟩ | ⟨_, _, hr, _⟩
      · rw [hr]; exact hih
      · rw [hr]; exact le_trans hih (Nat.le_succ_of_le (hrun.restartIdx_le hn))

theorem IsInexactCuttingSpheresRun.restartIdx_idem
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    ∀ {k : ℕ}, k ∈ L → r (r k) = r k := by
  intro k; induction k with
  | zero => intro _; rw [hrun.2.1, hrun.2.1]
  | succ j ih =>
    intro hj1
    rcases hrun.step_cases hj1 with ⟨_, _, hr, _, _⟩ | ⟨_, _, hr, _⟩
    · rw [hr]; exact ih (run_L_downward hrun hj1 (Nat.le_succ j))
    · rw [hr, hr]

theorem IsInexactCuttingSpheresRun.mem_inexactRestartSet_succ_iff
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk1 : k + 1 ∈ L) :
    k + 1 ∈ inexactRestartSet L r ↔ r (k + 1) = k + 1 := by
  rw [mem_inexactRestartSet_iff, Nat.add_sub_cancel]
  have hk : k ∈ L := run_L_downward hrun hk1 (Nat.le_succ k)
  refine ⟨fun ⟨_, _, hne⟩ ↦ ?_, fun hr ↦ ⟨hk1, Nat.succ_ne_zero k, ?_⟩⟩
  · rcases hrun.step_cases hk1 with ⟨_, _, hr, _, _⟩ | ⟨_, _, hr, _⟩
    · exact False.elim (hne hr)
    · exact hr
  · rw [hr]; exact ne_of_gt (Nat.lt_succ_of_le (hrun.restartIdx_le hk))

theorem IsInexactCuttingSpheresRun.restartIdx_eq_self_of_mem_inexactRestartSet
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ}
    (hk : k ∈ inexactRestartSet L r) : r k = k := by
  rcases Nat.exists_eq_add_one_of_ne_zero hk.2.1 with ⟨j, rfl⟩
  exact (hrun.mem_inexactRestartSet_succ_iff hk.1).mp hk

theorem IsInexactCuttingSpheresRun.restartIdx_eq_zero_or_mem_inexactRestartSet
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    ∀ {k : ℕ}, k ∈ L → r k = 0 ∨ r k ∈ inexactRestartSet L r := by
  intro k; induction k with
  | zero => intro _; exact Or.inl hrun.2.1
  | succ j ih =>
    intro hj1
    rcases hrun.step_cases hj1 with ⟨_, _, hr, _, _⟩ | ⟨_, _, hr, _⟩
    · rw [hr]; exact ih (run_L_downward hrun hj1 (Nat.le_succ j))
    · rw [hr]; exact Or.inr ((hrun.mem_inexactRestartSet_succ_iff hj1).mpr hr)

/-- Objective invariance between restarts: `normSqObj (x k) = normSqObj (x (r k))` for `k ∈ L`. -/
theorem IsInexactCuttingSpheresRun.normSqObj_eq_restart
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    ∀ {k : ℕ}, k ∈ L → normSqObj (x k) = normSqObj (x (r k)) := by
  intro k; induction k with
  | zero => intro _; rw [hrun.2.1]
  | succ j ih =>
    intro hj1
    rcases hrun.step_cases hj1 with ⟨_, hx1, hr, _, _⟩ | ⟨_, _, hr, _⟩
    · rw [hr, ← ih (run_L_downward hrun hj1 (Nat.le_succ j))]
      exact mem_sphereAt_iff.mp hx1.1
    · rw [hr]

/-- Lower bound on the outer approximation set (equation ):
for every `k ∈ L` and `y ∈ O k`, `normSqObj (x k) ≤ normSqObj y`. -/
theorem IsInexactCuttingSpheresRun.normSqObj_le_of_mem_outerSet
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    ∀ {k : ℕ}, k ∈ L → ∀ {y : E}, y ∈ O k → normSqObj (x k) ≤ normSqObj y := by
  intro k; induction k with
  | zero => intro _ y _; rw [hrun.1, normSqObj_zero]; exact normSqObj_nonneg y
  | succ j ih =>
    intro hj1 y hy
    rcases hrun.step_cases hj1 with ⟨_, hx1, _, hO, _⟩ | ⟨_, _, _, hO⟩
    · rw [hO] at hy
      rw [show normSqObj (x (j + 1)) = normSqObj (x j) from mem_sphereAt_iff.mp hx1.1]
      exact ih (run_L_downward hrun hj1 (Nat.le_succ j)) hy.1
    · rw [hO] at hy; exact hy

theorem IsInexactCuttingSpheresRun.normSqObj_le_of_mem_candOuterSet
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk : k ∈ L)
    {y : E} (hy : y ∈ candOuterSet f x φ O k) : normSqObj (x k) ≤ normSqObj y :=
  hrun.normSqObj_le_of_mem_outerSet hk hy.1

/-- Explicit characterization of `O k` (`O_{k-1}`) since the latest restart `r k`
(equation ): `‖y‖^2 ≥ ‖x (r k)‖^2` and all cuts from `p ∈ [r k, k)`. -/
theorem IsInexactCuttingSpheresRun.outerSet_eq_inter_since_restart
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    ∀ {k : ℕ}, k ∈ L →
      O k = {y : E | normSqObj (x (r k)) ≤ normSqObj y} ∩
        {y : E | ∀ p : ℕ, r k ≤ p → p < k →
          ∀ i ∈ violatedSet f (x p), quadTangent (φ p i) (f i) (x p) y ≤ 0} := by
  intro k; induction k with
  | zero =>
    intro _; rw [hrun.2.2.1, hrun.2.1, hrun.1, normSqObj_zero]
    ext y; simp only [Set.mem_univ, Set.mem_inter_iff, Set.mem_ofPred_eq, true_iff]
    exact ⟨normSqObj_nonneg y, fun p _ hp ↦ False.elim (Nat.not_lt_zero p hp)⟩
  | succ j ih =>
    intro hj1
    have hj : j ∈ L := run_L_downward hrun hj1 (Nat.le_succ j)
    rcases hrun.step_cases hj1 with ⟨_, _, hr, hO, _⟩ | ⟨_, _, hr, hO⟩
    · rw [hO, candOuterSet_def, ih hj, hr]
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨hnorm, hprev⟩, hcur⟩ ↦ ⟨hnorm, fun p hlo hhi i hi ↦ ?_⟩,
        fun ⟨hnorm, hall⟩ ↦ ⟨⟨hnorm, fun p hlo hlt i hi ↦ hall p hlo (Nat.lt_succ_of_lt hlt) i hi⟩,
          fun i hi ↦ hall j (hrun.restartIdx_le hj) (Nat.lt_succ_self j) i hi⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hhi with hlt | rfl
      · exact hprev p hlo hlt i hi
      · exact hcur i hi
    · rw [hO, hr]; ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h, fun p hlo hhi ↦ by omega⟩, fun h ↦ h.1⟩

/-- Explicit characterization of `candOuterSet f x φ O k` (equation ):
`‖y‖^2 ≥ ‖x (r k)‖^2` and all cuts from `p ∈ [r k, k]`. -/
theorem IsInexactCuttingSpheresRun.candOuterSet_eq_inter_since_restart
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk : k ∈ L) :
    candOuterSet f x φ O k =
      {y : E | normSqObj (x (r k)) ≤ normSqObj y} ∩
        {y : E | ∀ p : ℕ, r k ≤ p → p ≤ k →
          ∀ i ∈ violatedSet f (x p), quadTangent (φ p i) (f i) (x p) y ≤ 0} := by
  rw [candOuterSet_def, hrun.outerSet_eq_inter_since_restart hk]
  ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hnorm, hprev⟩, hcur⟩ ↦ ⟨hnorm, fun p hlo hhi i hi ↦ ?_⟩,
    fun ⟨hnorm, hall⟩ ↦ ⟨⟨hnorm, fun p hlo hlt i hi ↦ hall p hlo (le_of_lt hlt) i hi⟩,
      fun i hi ↦ hall k (hrun.restartIdx_le hk) le_rfl i hi⟩⟩
  rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
  · exact hcur i hi
  · exact hprev p hlo hlt i hi

private lemma mem_phiLsc_of_subdiff {a : ℝ} {g : E → EReal} {y : E} {ψ : E → ℝ}
    (hψ : ψ ∈ abstractSubdiff a g y) : ψ ∈ PhiLsc a :=
  let ⟨a₀, b₀, ha₀, hEq⟩ := mem_phiLscZero_iff.mp (mem_abstractSubdiff_iff.mp hψ).1
  mem_phiLsc_iff.mpr ⟨a₀, b₀, 0, ha₀, hEq⟩

theorem IsInexactCuttingSpheresRun.isClosed_outerSet
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk : k ∈ L) :
    IsClosed (O k) := by
  rw [hrun.outerSet_eq_inter_since_restart hk]
  have hcuts : {y : E | ∀ p : ℕ, r k ≤ p → p < k →
        ∀ i ∈ violatedSet f (x p), quadTangent (φ p i) (f i) (x p) y ≤ 0} =
      ⋂ (p : ℕ) (_ : r k ≤ p) (_ : p < k) (i : ι) (_ : i ∈ violatedSet f (x p)),
        {y : E | quadTangent (φ p i) (f i) (x p) y ≤ 0} := by ext y; simp
  rw [hcuts]
  refine (isClosed_le continuous_const continuous_normSqObj).inter
    (isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun hp ↦
      isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ ?_)
  have hp1 : p + 1 ∈ L := run_L_downward hrun hk (Nat.succ_le_of_lt hp)
  exact isClosed_le (continuous_quadTangent_of_mem_phiLsc
    (mem_phiLsc_of_subdiff (run_subdiff hrun hp1 hi)) (f i) (x p)) continuous_const

theorem IsInexactCuttingSpheresRun.isClosed_candOuterSet
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk1 : k + 1 ∈ L) :
    IsClosed (candOuterSet f x φ O k) := by
  have hk : k ∈ L := run_L_downward hrun hk1 (Nat.le_succ k)
  rw [candOuterSet_def]
  have hcur : {y : E | ∀ i ∈ violatedSet f (x k), quadTangent (φ k i) (f i) (x k) y ≤ 0} =
      ⋂ (i : ι) (_ : i ∈ violatedSet f (x k)),
        {y : E | quadTangent (φ k i) (f i) (x k) y ≤ 0} := by ext y; simp
  rw [hcur]
  exact (hrun.isClosed_outerSet hk).inter (isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦
    isClosed_le (continuous_quadTangent_of_mem_phiLsc
      (mem_phiLsc_of_subdiff (run_subdiff hrun hk1 hi)) (f i) (x k)) continuous_const)

theorem IsInexactCuttingSpheresRun.normSqObj_succ_of_restart
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ}
    (hk1 : k + 1 ∈ inexactRestartSet L r) : normSqObj (x (k + 1)) = normSqObj (x k) + ε := by
  have hr_eq : r (k + 1) = k + 1 := (hrun.mem_inexactRestartSet_succ_iff hk1.1).mp hk1
  have hk : k ∈ L := run_L_downward hrun hk1.1 (Nat.le_succ k)
  rcases hrun.step_cases hk1.1 with ⟨_, _, hr, _, _⟩ | ⟨_, hval, _, _⟩
  · have : k + 1 ≤ k := by rw [← hr_eq, hr]; exact hrun.restartIdx_le hk
    omega
  · exact hval

theorem IsInexactCuttingSpheresRun.normSqObj_succ_of_not_restart
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ}
    (hk1 : k + 1 ∈ L) (hnot : k + 1 ∉ inexactRestartSet L r) :
    normSqObj (x (k + 1)) = normSqObj (x k) := by
  rcases hrun.step_cases hk1 with ⟨_, hx1, _, _, _⟩ | ⟨_, _, hr, _⟩
  · exact mem_sphereAt_iff.mp hx1.1
  · exact False.elim (hnot ((hrun.mem_inexactRestartSet_succ_iff hk1).mpr hr))

theorem IsInexactCuttingSpheresRun.normSqObj_mono_on_L
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    MonotoneOn (fun k : ℕ ↦ normSqObj (x k)) L := by
  intro j _ k hk hjk; induction k with
  | zero => rw [Nat.le_zero.mp hjk]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hih := ih (run_L_downward hrun hk (Nat.le_succ n)) (Nat.lt_succ_iff.mp hlt)
      rcases hrun.step_cases hk with ⟨_, hx1, _, _, _⟩ | ⟨_, hval, _, _⟩
      · have hsph : normSqObj (x (n + 1)) = normSqObj (x n) := mem_sphereAt_iff.mp hx1.1
        linarith
      · linarith [hrun.2.2.2.1]

/-- Algebraic bridge on `sphereAt α` between a lower-bounded quadratic-tangent outer approximation
set and the linearized polyhedron `polyhedronAt` from `HiddenConvexityDual`, via
`sphereAt_inter_sqcqpFeasible_eq`. -/
theorem sphereAt_inter_lowerBound_quadTangents_eq_polyhedronAt {κ : Type*}
    (a : κ → ℝ) (b : κ → E) (g : κ → E → EReal) (x₀ : κ → E) (α : ℝ) :
    let c : κ → ℝ := fun j ↦ a j * ‖x₀ j‖ ^ 2 - ⟪b j, x₀ j⟫ + (g j (x₀ j)).toReal
    sphereAt α ∩ ({y : E | α ≤ normSqObj y} ∩
        {y : E | ∀ j : κ, quadTangent (quadMinorantFun (a j) (b j) 0) (g j) (x₀ j) y ≤ 0}) =
      sphereAt α ∩ polyhedronAt a b c α := by
  intro c
  rw [← sphereAt_inter_sqcqpFeasible_eq a b c α]
  ext y
  simp only [Set.mem_inter_iff, mem_sphereAt_iff, Set.mem_ofPred_eq, normSqObj_apply,
    mem_sqcqpFeasible_iff, sqcqpConstr_apply]
  refine ⟨fun ⟨hy, _, hcuts⟩ ↦ ⟨hy, fun j ↦ by
      have hj := hcuts j; rw [quadTangent_quadMinorantFun] at hj; exact hj⟩,
    fun ⟨hy, hcuts⟩ ↦ ⟨hy, le_of_eq hy.symm, fun j ↦ by
      rw [quadTangent_quadMinorantFun]; exact hcuts j⟩⟩

/-- For any active continuation step `k + 1 ∈ L` of Algorithm 3, `sphereAt (normSqObj (x k)) ∩
candOuterSet f x φ O k` coincides with `sphereAt (normSqObj (x k)) ∩ polyhedronAt a b c
(normSqObj (x k))` for the linearized polyhedron induced by the cuts accumulated since `r k`. -/
theorem IsInexactCuttingSpheresRun.exists_polyhedronAt_eq_sphereAt_inter_candOuterSet
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk1 : k + 1 ∈ L) :
    let κ := {q : ℕ × ι // r k ≤ q.1 ∧ q.1 ≤ k ∧ q.2 ∈ violatedSet f (x q.1)}
    ∃ (a : κ → ℝ) (b : κ → E) (c : κ → ℝ),
      sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k =
        sphereAt (normSqObj (x k)) ∩ polyhedronAt a b c (normSqObj (x k)) := by
  intro κ
  have hk : k ∈ L := run_L_downward hrun hk1 (Nat.le_succ k)
  have hrep : ∀ q : κ, ∃ (a₀ : ℝ) (b₀ : E), φ q.1.1 q.1.2 = quadMinorantFun a₀ b₀ 0 := fun q ↦ by
    have hq1 : q.1.1 + 1 ∈ L := run_L_downward hrun hk1 (Nat.succ_le_succ q.2.2.1)
    rcases mem_phiLscZero_iff.mp (mem_abstractSubdiff_iff.mp
      (run_subdiff hrun hq1 q.2.2.2)).1 with ⟨a₀, b₀, _, hφ⟩
    exact ⟨a₀, b₀, hφ⟩
  choose a b hab using hrep
  let c : κ → ℝ := fun q ↦
    a q * ‖x q.1.1‖ ^ 2 - ⟪b q, x q.1.1⟫ + (f q.1.2 (x q.1.1)).toReal
  refine ⟨a, b, c, ?_⟩
  have hcand : sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k =
      sphereAt (normSqObj (x k)) ∩ ({y : E | normSqObj (x k) ≤ normSqObj y} ∩
        {y : E | ∀ q : κ,
          quadTangent (quadMinorantFun (a q) (b q) 0) (f q.1.2) (x q.1.1) y ≤ 0}) := by
    rw [hrun.candOuterSet_eq_inter_since_restart hk, ← hrun.normSqObj_eq_restart hk]
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hsph, hlb, hcuts⟩ ↦ ⟨hsph, hlb, fun q ↦ by
      rw [← hab q]; exact hcuts q.1.1 q.2.1 q.2.2.1 q.1.2 q.2.2.2⟩,
      fun ⟨hsph, hlb, hcuts⟩ ↦ ⟨hsph, hlb, fun p hlo hhi i hi ↦ by
        have hq := hcuts ⟨(p, i), hlo, hhi, hi⟩
        rwa [← hab ⟨(p, i), hlo, hhi, hi⟩] at hq⟩⟩
  rw [hcand]
  exact sphereAt_inter_lowerBound_quadTangents_eq_polyhedronAt
    a b (fun q ↦ f q.1.2) (fun q ↦ x q.1.1) (normSqObj (x k))

end InexactInvariants

/-! ### Part 3: Level-Set Assumption and Compactness Closure -/

section LevelSetCondition

variable {E : Type*} [NormedAddCommGroup E]

/-- Assumption : `0 < ε` and every level sphere
`sphereAt (normSqOptVal f + ε₁)` for `ε₁ ∈ (0, ε)` intersects `feasibleSet f`. -/
def HasLevelSetCondition {ι : Type*} (f : ι → E → EReal) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ ε₁ ∈ Set.Ioo (0 : ℝ) ε, (feasibleSet f ∩ sphereAt (normSqOptVal f + ε₁)).Nonempty

theorem hasLevelSetCondition_def {ι : Type*} (f : ι → E → EReal) (ε : ℝ) :
    HasLevelSetCondition f ε =
      (0 < ε ∧ ∀ ε₁ ∈ Set.Ioo (0 : ℝ) ε,
        (feasibleSet f ∩ sphereAt (normSqOptVal f + ε₁)).Nonempty) := by rfl

@[simp]
theorem hasLevelSetCondition_iff {ι : Type*} {f : ι → E → EReal} {ε : ℝ} :
    HasLevelSetCondition f ε ↔
      0 < ε ∧ ∀ ε₁ ∈ Set.Ioo (0 : ℝ) ε,
        (feasibleSet f ∩ sphereAt (normSqOptVal f + ε₁)).Nonempty := Iff.rfl

theorem HasLevelSetCondition.nonempty_feasibleSet {ι : Type*} {f : ι → E → EReal} {ε : ℝ}
    (hcond : HasLevelSetCondition f ε) : (feasibleSet f).Nonempty := by
  obtain ⟨x, hx, _⟩ := hcond.2 (ε / 2) ⟨by linarith [hcond.1], by linarith [hcond.1]⟩
  exact ⟨x, hx⟩

/-- Compactness closure of Assumption  at the upper endpoint `ε`:
in finite dimensions, if all constraint functions are lower semicontinuous and
`HasLevelSetCondition f ε` holds, then `feasibleSet f ∩ sphereAt (normSqOptVal f + ε)` is also
nonempty. -/
theorem exists_mem_feasibleSet_inter_sphereAt_add_eps [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} {f : ι → E → EReal} {ε : ℝ}
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε) :
    (feasibleSet f ∩ sphereAt (normSqOptVal f + ε)).Nonempty := by
  let δ : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * ε
  have hδ_mem : ∀ n : ℕ, δ n ∈ Set.Ioo (0 : ℝ) ε := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < (n : ℝ) + 2 := by linarith
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hpos
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    exact ⟨mul_pos (by linarith) hcond.1, by dsimp only [δ]; nlinarith [hcond.1]⟩
  choose u hu using fun n ↦ hcond.2 (δ n) (hδ_mem n)
  let R : ℝ := Real.sqrt (normSqOptVal f + ε)
  have hR_nonneg : 0 ≤ normSqOptVal f + ε := by linarith [normSqOptVal_nonneg f, hcond.1]
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : E) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖u n‖ ^ 2 = normSqOptVal f + δ n := mem_sphereAt_iff.mp (hu n).2
    exact (Real.le_sqrt (norm_nonneg _) hR_nonneg).mpr (by linarith [(hδ_mem n).2])
  obtain ⟨xBar, _, ψ, hψ_mono, hψ_tendsto⟩ :=
    (isCompact_closedBall (0 : E) R).tendsto_subseq hu_ball
  have hxBar_feas : xBar ∈ feasibleSet f :=
    (isClosed_feasibleSet hlsc).mem_of_tendsto hψ_tendsto
      (Filter.Eventually.of_forall fun n ↦ (hu (ψ n)).1)
  have hnorm_lim : Tendsto (fun n ↦ normSqObj (u (ψ n))) atTop (𝓝 (normSqObj xBar)) :=
    (continuous_normSqObj.tendsto xBar).comp hψ_tendsto
  have hδ_lim : Tendsto (fun n ↦ normSqOptVal f + δ (ψ n)) atTop (𝓝 (normSqOptVal f + ε)) := by
    have hcast : Tendsto (fun n : ℕ ↦ ((ψ n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((ψ n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcast
    have hsub : Tendsto (fun n : ℕ ↦ (1 - 1 / ((ψ n : ℝ) + 2)) * ε) atTop (𝓝 ((1 - 0) * ε)) :=
      (tendsto_const_nhds.sub hinv).mul tendsto_const_nhds
    have hadd := (tendsto_const_nhds (x := normSqOptVal f)).add hsub
    simpa [δ] using hadd
  have hnorm_eq : (fun n ↦ normSqObj (u (ψ n))) = (fun n ↦ normSqOptVal f + δ (ψ n)) := by
    ext n; exact mem_sphereAt_iff.mp (hu (ψ n)).2
  rw [hnorm_eq] at hnorm_lim
  exact ⟨xBar, hxBar_feas, mem_sphereAt_iff.mpr (tendsto_nhds_unique hnorm_lim hδ_lim)⟩

/-- Combined level-set intersection on the half-open interval `(0, ε]`. -/
theorem exists_mem_feasibleSet_inter_sphereAt_of_mem_Ioc [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {f : ι → E → EReal} {ε ε₁ : ℝ}
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hε₁ : ε₁ ∈ Set.Ioc (0 : ℝ) ε) :
    (feasibleSet f ∩ sphereAt (normSqOptVal f + ε₁)).Nonempty := by
  rcases eq_or_lt_of_le hε₁.2 with rfl | hlt
  · exact exists_mem_feasibleSet_inter_sphereAt_add_eps hlsc hcond
  · exact hcond.2 ε₁ ⟨hε₁.1, hlt⟩

end LevelSetCondition

/-! ### Part 4: Lemma  and Geometrical Remark -/

section SubroutineOutcomeAndRemark

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal} {ε mBar : ℝ}
variable {x : ℕ → E} {φ : ℕ → ι → E → ℝ} {O : ℕ → Set E} {r : ℕ → ℕ} {m : ℕ → ℝ} {L : Set ℕ}

/-- Lemma  (Part 1, Subroutine 1.1): when
`sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k` is nonempty at `k + 1 ∈ L`, the iterate
`x (k + 1)` minimizes `normSqObj` on `candOuterSet f x φ O k` with optimal value
`normSqObj (x k)`. -/
theorem inexact_subroutine1_part1
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk1 : k + 1 ∈ L)
    (hne : (sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k).Nonempty) :
    x (k + 1) ∈ candOuterSet f x φ O k ∧
      IsMinOn normSqObj (candOuterSet f x φ O k) (x (k + 1)) ∧
      sInf (normSqObj '' candOuterSet f x φ O k) = normSqObj (x k) := by
  have hk : k ∈ L := run_L_downward hrun hk1 (Nat.le_succ k)
  rcases hrun.step_cases hk1 with ⟨_, hx1, _, _, _⟩ | ⟨hemp, _, _, _⟩
  · have hsph : normSqObj (x (k + 1)) = normSqObj (x k) := mem_sphereAt_iff.mp hx1.1
    refine ⟨hx1.2, fun y hy ↦ by
      change normSqObj (x (k + 1)) ≤ normSqObj y
      rw [hsph]; exact hrun.normSqObj_le_of_mem_candOuterSet hk hy, le_antisymm ?_ ?_⟩
    · rw [← hsph]; exact csInf_le (bddBelow_normSqObj_image _) ⟨x (k + 1), hx1.2, rfl⟩
    · refine le_csInf ⟨normSqObj (x (k + 1)), x (k + 1), hx1.2, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩; exact hrun.normSqObj_le_of_mem_candOuterSet hk hy
  · rw [hemp] at hne; exact False.elim (Set.not_nonempty_empty hne)

/-- Lemma  (Part 2, pointwise strict bound): when
`sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k = ∅`, every point of `candOuterSet f x φ O k`
has objective value strictly greater than `normSqObj (x k)`. -/
theorem inexact_subroutine1_part2_strict
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk : k ∈ L)
    (hemp : sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k = ∅) :
    ∀ y ∈ candOuterSet f x φ O k, normSqObj (x k) < normSqObj y := fun y hy ↦
  lt_of_le_of_ne (hrun.normSqObj_le_of_mem_candOuterSet hk hy) fun heq ↦ by
    have hmem : y ∈ sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k :=
      ⟨mem_sphereAt_iff.mpr heq.symm, hy⟩
    rw [hemp] at hmem; exact hmem

/-- Lemma  (Part 2, optimal value strict inequality): in finite
dimensions, when `sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k = ∅` and
`candOuterSet f x φ O k` is closed and nonempty, `normSqObj (x k) < sInf (normSqObj '' C_k)`. -/
theorem inexact_subroutine1_part2 [FiniteDimensional ℝ E]
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk : k ∈ L)
    (hemp : sphereAt (normSqObj (x k)) ∩ candOuterSet f x φ O k = ∅)
    (hclosed : IsClosed (candOuterSet f x φ O k))
    (hne : (candOuterSet f x φ O k).Nonempty) :
    normSqObj (x k) < sInf (normSqObj '' candOuterSet f x φ O k) := by
  obtain ⟨xHat, hxHat, hmin⟩ := exists_isMinOn_normSqObj_of_isClosed hclosed hne
  have hsInf : sInf (normSqObj '' candOuterSet f x φ O k) = normSqObj xHat := le_antisymm
    (csInf_le (bddBelow_normSqObj_image _) ⟨xHat, hxHat, rfl⟩)
    (le_csInf ⟨normSqObj xHat, xHat, hxHat, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
  rw [hsInf]
  exact inexact_subroutine1_part2_strict hrun hk hemp xHat hxHat

/-- Counterexample to the open-ball inclusion remark: on `ℝ` with
`α = 1`, `a = 1`, `b = -2`, `c = 4` (constraint `-x^2 - 2 x + 4 ≤ 0`), the sphere-polyhedron
intersection `sphereAt 1 ∩ polyhedronAt a b c 1` is empty, `polyhedronAt a b c 1` and
`sqcqpFeasible a b c` both contain `2`, yet every `x ∈ polyhedronAt a b c 1` satisfies
`Real.sqrt 1 < ‖x‖`, so `polyhedronAt a b c 1` is not contained in
`Metric.ball (0 : ℝ) (Real.sqrt 1)`. -/
theorem counterexample_rem_polytope_inside_ball :
    let a : Unit → ℝ := fun _ ↦ 1
    let b : Unit → ℝ := fun _ ↦ -2
    let c : Unit → ℝ := fun _ ↦ 4
    sphereAt (1 : ℝ) ∩ polyhedronAt a b c 1 = ∅ ∧
    (2 : ℝ) ∈ polyhedronAt a b c 1 ∧
    (2 : ℝ) ∈ sqcqpFeasible a b c ∧
    (∀ x ∈ polyhedronAt a b c 1, Real.sqrt 1 < ‖x‖) ∧
    ¬ (polyhedronAt a b c 1 ⊆ Metric.ball (0 : ℝ) (Real.sqrt 1)) := by
  dsimp only
  let a : Unit → ℝ := fun _ ↦ 1
  let b : Unit → ℝ := fun _ ↦ (-2 : ℝ)
  let c : Unit → ℝ := fun _ ↦ (4 : ℝ)
  have hmem2 : (2 : ℝ) ∈ polyhedronAt a b c 1 := mem_polyhedronAt_iff.mpr fun _ ↦ by
    simp only [a, b, c, RCLike.inner_apply, conj_trivial]; norm_num
  have hfeas2 : (2 : ℝ) ∈ sqcqpFeasible a b c := mem_sqcqpFeasible_iff.mpr fun _ ↦ by
    simp only [a, b, c, sqcqpConstr_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
      conj_trivial]
    norm_num
  have hout : ∀ x ∈ polyhedronAt a b c 1, Real.sqrt 1 < ‖x‖ := fun x hx ↦ by
    have h1 := mem_polyhedronAt_iff.mp hx ()
    simp only [a, b, c, RCLike.inner_apply, conj_trivial] at h1
    rw [Real.sqrt_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hemp : sphereAt (1 : ℝ) ∩ polyhedronAt a b c 1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, mem_sphereAt_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hsph hpoly
    have hgt := hout x hpoly
    rw [Real.sqrt_one] at hgt
    nlinarith
  refine ⟨hemp, hmem2, hfeas2, hout, fun hsub ↦ ?_⟩
  have hball := hsub hmem2
  rw [Metric.mem_ball, dist_zero_right] at hball
  linarith [hout 2 hmem2]

/-- Sharp dichotomy repair for the geometrical remark: for any `0 ≤ α`,
if `sphereAt α ∩ polyhedronAt a b c α = ∅`, then the convex polyhedron `polyhedronAt a b c α`
lies either wholly inside `Metric.ball 0 (Real.sqrt α)` or wholly outside the closed ball
`{x | Real.sqrt α < ‖x‖}`. -/
theorem polyhedronAt_subset_ball_or_outside_of_disjoint_sphere
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hemp : sphereAt α ∩ polyhedronAt a b c α = ∅) :
    polyhedronAt a b c α ⊆ Metric.ball (0 : E) (Real.sqrt α) ∨
      polyhedronAt a b c α ⊆ {x : E | Real.sqrt α < ‖x‖} := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  rw [Set.not_subset] at hnot1 hnot2
  obtain ⟨x₂, hx₂, hx₂_not⟩ := hnot1
  obtain ⟨x₁, hx₁, hx₁_not⟩ := hnot2
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hx₂_not
  simp only [Set.mem_ofPred_eq, not_lt] at hx₁_not
  have h1 : ‖x₁‖ ^ 2 ≤ α := (Real.le_sqrt (norm_nonneg x₁) hα).mp hx₁_not
  have h2 : α ≤ ‖x₂‖ ^ 2 := by
    have hsq : Real.sqrt α ^ 2 ≤ ‖x₂‖ ^ 2 := by nlinarith [Real.sqrt_nonneg α, norm_nonneg x₂]
    rwa [Real.sq_sqrt hα] at hsq
  obtain ⟨x₃, hx₃, hnorm₃⟩ := exists_mem_sphere_inter_convex_of_le_of_ge
    (convex_polyhedronAt a b c α) hx₁ hx₂ h1 h2
  have hmem : x₃ ∈ sphereAt α ∩ polyhedronAt a b c α := ⟨mem_sphereAt_iff.mpr hnorm₃, hx₃⟩
  rw [hemp] at hmem; exact hmem

/-- Sphere covering property: when `sphereAt α ∩ sqcqpFeasible a b c = ∅`, the open constraint
violation regions `{x | 0 < sqcqpConstr a b c i x}` cover `sphereAt α`, and any
`A ⊆ sqcqpFeasible a b c` is disjoint from `sphereAt α`. -/
theorem sphereAt_subset_iUnion_sqcqpConstr_pos_of_disjoint
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {α : ℝ}
    (hemp : sphereAt α ∩ sqcqpFeasible a b c = ∅) :
    sphereAt α ⊆ (⋃ i : ι, {x : E | 0 < sqcqpConstr a b c i x}) ∧
      ∀ A : Set E, A ⊆ sqcqpFeasible a b c → A ∩ sphereAt α = ∅ := by
  refine ⟨fun y hy ↦ ?_, fun A hA ↦ ?_⟩
  · have hnot : y ∉ sqcqpFeasible a b c := fun hfeas ↦ by
      have hmem : y ∈ sphereAt α ∩ sqcqpFeasible a b c := ⟨hy, hfeas⟩
      rw [hemp] at hmem; exact hmem
    rw [mem_sqcqpFeasible_iff] at hnot; push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyA hysph
    have hmem : y ∈ sphereAt α ∩ sqcqpFeasible a b c := ⟨hysph, hA hyA⟩
    rw [hemp] at hmem; exact hmem

end SubroutineOutcomeAndRemark

/-! ### Part 5: Corollary  -/

section CorollaryToLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal} {ε mBar : ℝ}
variable {x : ℕ → E} {φ : ℕ → ι → E → ℝ} {O : ℕ → Set E} {r : ℕ → ℕ} {m : ℕ → ℝ} {L : Set ℕ}

/-- Corollary : under Assumption  and lower
semicontinuity of the constraints, at any iteration `k ∈ L` whose previous restart `r k` is not the
last restart (`∃ ℓ ∈ inexactRestartSet L r, r k < ℓ`), we have
`normSqObj (x (r k)) ≤ normSqOptVal f` and `feasibleSet f ⊆ O (r k)`. -/
theorem inexact_outerApprox_of_not_last_restart [FiniteDimensional ℝ E]
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L)
    {k : ℕ} (hk : k ∈ L) (hnotLast : ∃ ℓ ∈ inexactRestartSet L r, r k < ℓ) :
    normSqObj (x (r k)) ≤ normSqOptVal f ∧ feasibleSet f ⊆ O (r k) := by
  classical
  have hrk_L : r k ∈ L := run_L_downward hrun hk (hrun.restartIdx_le hk)
  have hval : normSqObj (x (r k)) ≤ normSqOptVal f := by
    by_contra hlt; push Not at hlt
    have hex_q : ∃ j : ℕ, j ∈ L ∧ j ≤ r k ∧ normSqOptVal f < normSqObj (x j) :=
      ⟨r k, hrk_L, le_rfl, hlt⟩
    let q : ℕ := Nat.find hex_q
    have hq_spec : q ∈ L ∧ q ≤ r k ∧ normSqOptVal f < normSqObj (x q) := Nat.find_spec hex_q
    have hq_ne0 : q ≠ 0 := fun h0 ↦ by
      have hgt0 : normSqOptVal f < normSqObj (x 0) := h0 ▸ hq_spec.2.2
      rw [hrun.1, normSqObj_zero] at hgt0; linarith [normSqOptVal_nonneg f]
    obtain ⟨m₀, hm₀_eq⟩ := Nat.exists_eq_add_one_of_ne_zero hq_ne0
    have hm₀_lt : m₀ < q := by omega
    have hm₀_L : m₀ ∈ L := run_L_downward hrun hq_spec.1 (by omega)
    have hm₀_le_opt : normSqObj (x m₀) ≤ normSqOptVal f := by
      by_contra hgt; push Not at hgt
      exact Nat.find_min hex_q hm₀_lt ⟨hm₀_L, le_trans (le_of_lt hm₀_lt) hq_spec.2.1, hgt⟩
    have hm₀1_L : m₀ + 1 ∈ L := hm₀_eq ▸ hq_spec.1
    have hq_K : q ∈ inexactRestartSet L r := by
      rw [hm₀_eq]; by_contra hnotK
      have heq := hrun.normSqObj_succ_of_not_restart hm₀1_L hnotK
      rw [← hm₀_eq] at heq; linarith [hq_spec.2.2]
    have hq_jump : normSqObj (x q) = normSqObj (x m₀) + ε := by
      have h := hrun.normSqObj_succ_of_restart (hm₀_eq ▸ hq_K)
      rwa [← hm₀_eq] at h
    have hrq : r q = q := hrun.restartIdx_eq_self_of_mem_inexactRestartSet hq_K
    have hε₁_mem : normSqObj (x q) - normSqOptVal f ∈ Set.Ioc (0 : ℝ) ε :=
      ⟨by linarith [hq_spec.2.2], by linarith [hm₀_le_opt, hq_jump]⟩
    obtain ⟨xBar, hxBar_feas, hxBar_sph⟩ :=
      exists_mem_feasibleSet_inter_sphereAt_of_mem_Ioc hlsc hcond hε₁_mem
    have hxBar_norm : normSqObj xBar = normSqObj (x q) := by
      have h1 : ‖xBar‖ ^ 2 = normSqOptVal f + (normSqObj (x q) - normSqOptVal f) :=
        mem_sphereAt_iff.mp hxBar_sph
      rw [normSqObj_apply]; linarith
    obtain ⟨ℓ₀, hℓ₀K, hℓ₀_gt⟩ := hnotLast
    have hex_ell : ∃ ℓ : ℕ, ℓ ∈ inexactRestartSet L r ∧ q < ℓ :=
      ⟨ℓ₀, hℓ₀K, lt_of_le_of_lt hq_spec.2.1 hℓ₀_gt⟩
    let ℓ : ℕ := Nat.find hex_ell
    have hℓ_spec : ℓ ∈ inexactRestartSet L r ∧ q < ℓ := Nat.find_spec hex_ell
    obtain ⟨t, ht_eq⟩ := Nat.exists_eq_add_one_of_ne_zero hℓ_spec.1.2.1
    have hqt : q ≤ t := by omega
    have ht1_L : t + 1 ∈ L := ht_eq ▸ hℓ_spec.1.1
    have ht_L : t ∈ L := run_L_downward hrun ht1_L (Nat.le_succ t)
    have hrt_eq : r t = q := by
      have hge : q ≤ r t := by rw [← hrq]; exact hrun.restartIdx_mono ht_L hqt
      have hlt_ell : r t < ℓ := by have := hrun.restartIdx_le ht_L; omega
      by_contra hne
      have hrt_K : r t ∈ inexactRestartSet L r := by
        rcases hrun.restartIdx_eq_zero_or_mem_inexactRestartSet ht_L with h0 | hK
        · omega
        · exact hK
      exact Nat.find_min hex_ell hlt_ell ⟨hrt_K, lt_of_le_of_ne hge (Ne.symm hne)⟩
    have ht_sph_eq : normSqObj (x t) = normSqObj (x q) := by
      rw [hrun.normSqObj_eq_restart ht_L, hrt_eq]
    have hxBar_cand : xBar ∈ candOuterSet f x φ O t := by
      rw [hrun.candOuterSet_eq_inter_since_restart ht_L]
      refine ⟨by change normSqObj (x (r t)) ≤ normSqObj xBar; rw [hrt_eq, hxBar_norm],
        fun p _ hp i hi ↦ ?_⟩
      have hp1_L : p + 1 ∈ L := run_L_downward hrun ht1_L (Nat.succ_le_succ hp)
      have hsub := quadTangent_le_of_mem_abstractSubdiff (run_subdiff hrun hp1_L hi) xBar
      have hle0 : (quadTangent (φ p i) (f i) (x p) xBar : EReal) ≤ (0 : EReal) :=
        le_trans hsub (mem_feasibleSet_iff.mp hxBar_feas i)
      exact EReal.coe_le_coe_iff.mp (by simpa using hle0)
    have hxBar_inter : xBar ∈ sphereAt (normSqObj (x t)) ∩ candOuterSet f x φ O t :=
      ⟨mem_sphereAt_iff.mpr (by rw [← normSqObj_apply, hxBar_norm, ht_sph_eq]), hxBar_cand⟩
    have hrt1 : r (t + 1) = t + 1 :=
      (hrun.mem_inexactRestartSet_succ_iff ht1_L).mp (ht_eq ▸ hℓ_spec.1)
    rcases hrun.step_cases ht1_L with ⟨_, _, hr_eq, _, _⟩ | ⟨hemp, _, _, _⟩
    · have : t + 1 ≤ t := by rw [← hrt1, hr_eq]; exact hrun.restartIdx_le ht_L
      omega
    · rw [hemp] at hxBar_inter; exact hxBar_inter
  refine ⟨hval, fun y hy ↦ ?_⟩
  rw [hrun.outerSet_eq_inter_since_restart hrk_L, hrun.restartIdx_idem hk]
  exact ⟨le_trans hval (normSqOptVal_le_of_mem_feasibleSet hy), fun p hlo hhi ↦ by omega⟩

end CorollaryToLemma

/-! ### Part 6: Propositions  and  -/

section MainPropositions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {ρ : ι → ℝ} {f : ι → E → EReal} {ε mBar : ℝ}
variable {x : ℕ → E} {φ : ℕ → ι → E → ℝ} {O : ℕ → Set E} {r : ℕ → ℕ} {m : ℕ → ℝ} {L : Set ℕ}

/-- Uniform upper bound `normSqObj (x k) ≤ normSqOptVal f + ε` for every active iteration `k ∈ L`
(equation ). -/
theorem inexact_normSqObj_le_optVal_add_eps [FiniteDimensional ℝ E]
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk : k ∈ L) :
    normSqObj (x k) ≤ normSqOptVal f + ε := by
  rw [hrun.normSqObj_eq_restart hk]
  rcases hrun.restartIdx_eq_zero_or_mem_inexactRestartSet hk with h0 | hrK
  · rw [h0, hrun.1, normSqObj_zero]; linarith [normSqOptVal_nonneg f, hrun.2.2.2.1]
  · obtain ⟨j, hj_eq⟩ := Nat.exists_eq_add_one_of_ne_zero hrK.2.1
    have hj1_L : j + 1 ∈ L := hj_eq ▸ hrK.1
    have hj_L : j ∈ L := run_L_downward hrun hj1_L (Nat.le_succ j)
    have hnotLast : ∃ ℓ ∈ inexactRestartSet L r, r j < ℓ :=
      ⟨r k, hrK, by rw [hj_eq]; exact Nat.lt_succ_of_le (hrun.restartIdx_le hj_L)⟩
    have hcor := (inexact_outerApprox_of_not_last_restart hlsc hcond hrun hj_L hnotLast).1
    have hjump : normSqObj (x (r k)) = normSqObj (x j) + ε := by
      have h := hrun.normSqObj_succ_of_restart (hj_eq ▸ hrK)
      rwa [← hj_eq] at h
    rw [hjump, hrun.normSqObj_eq_restart hj_L]; linarith

/-- Proposition : if an active iterate `kBar ∈ L` satisfies
`violatedSet f (x kBar) = ∅`, then `x kBar` is an `ε`-solution to Problem `(P)` for
`J = normSqObj`. -/
theorem inexact_epsSolution_of_violatedSet_eq_empty [FiniteDimensional ℝ E]
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L)
    {kBar : ℕ} (hkBar : kBar ∈ L) (hempty : violatedSet f (x kBar) = ∅) :
    x kBar ∈ epsSolutionSet (feasibleSet f) normSqObj ε :=
  mem_epsSolutionSet_normSqObj_iff.mpr ⟨violatedSet_eq_empty_iff_mem_feasibleSet.mp hempty,
    inexact_normSqObj_le_optVal_add_eps hlsc hcond hrun hkBar⟩

/-- Proposition (i): between the latest restart
`r k` and `k ∈ L`, the outer approximation sets are nested (`O j₂ ⊆ O j₁` for
`r k ≤ j₁ ≤ j₂ ≤ k`). -/
theorem inexact_outerSet_antitone_since_restart
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L)
    {k j₁ j₂ : ℕ} (hk : k ∈ L) (h1 : r k ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ k) : O j₂ ⊆ O j₁ := by
  have hj₁ : j₁ ∈ L := run_L_downward hrun hk (le_trans h12 h2)
  have hj₂ : j₂ ∈ L := run_L_downward hrun hk h2
  have hrj₁ : r j₁ = r k := le_antisymm (hrun.restartIdx_mono hk (le_trans h12 h2))
    (by rw [← hrun.restartIdx_idem hk]; exact hrun.restartIdx_mono hj₁ h1)
  have hrj₂ : r j₂ = r k := le_antisymm (hrun.restartIdx_mono hk h2)
    (by rw [← hrun.restartIdx_idem hk]; exact hrun.restartIdx_mono hj₂ (le_trans h1 h12))
  rw [hrun.outerSet_eq_inter_since_restart hj₁, hrun.outerSet_eq_inter_since_restart hj₂,
    hrj₁, hrj₂]
  rintro y ⟨hnorm, hcuts⟩
  exact ⟨hnorm, fun p hlo hhi ↦ hcuts p hlo (lt_of_lt_of_le hhi h12)⟩

/-- Proposition (ii): `k ↦ normSqObj (x k)` is
nondecreasing on `L`, bounded above by `normSqOptVal f + ε`, and strictly increasing with step at
least `ε` on `inexactRestartSet L r`. -/
theorem inexact_obj_monotone_and_bdd [FiniteDimensional ℝ E]
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    MonotoneOn (fun k : ℕ ↦ normSqObj (x k)) L ∧
      (∀ k ∈ L, normSqObj (x k) ≤ normSqOptVal f + ε) ∧
      (∀ k₁ ∈ inexactRestartSet L r, ∀ k₂ ∈ inexactRestartSet L r, k₁ < k₂ →
        normSqObj (x k₁) + ε ≤ normSqObj (x k₂)) ∧
      StrictMonoOn (fun k : ℕ ↦ normSqObj (x k)) (inexactRestartSet L r) := by
  have hjump : ∀ k₁ ∈ inexactRestartSet L r, ∀ k₂ ∈ inexactRestartSet L r, k₁ < k₂ →
      normSqObj (x k₁) + ε ≤ normSqObj (x k₂) := fun k₁ hk₁ k₂ hk₂ hlt ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk₂.2.1
    have hj_L : j ∈ L := run_L_downward hrun hk₂.1 (Nat.le_succ j)
    have hle := hrun.normSqObj_mono_on_L hk₁.1 hj_L (Nat.lt_succ_iff.mp hlt)
    have hstep := hrun.normSqObj_succ_of_restart hk₂
    linarith
  exact ⟨hrun.normSqObj_mono_on_L,
    fun k hk ↦ inexact_normSqObj_le_optVal_add_eps hlsc hcond hrun hk, hjump,
    fun k₁ hk₁ k₂ hk₂ hlt ↦ by linarith [hjump k₁ hk₁ k₂ hk₂ hlt, hrun.2.2.2.1]⟩

/-- Proposition (iii): for every `k ∈ L`, all
feasible points outside the `(J^* + ε)`-sublevel set remain contained in `O k` (`O_{k-1}`). -/
theorem inexact_feasible_diff_sublevel_subset_outerSet [FiniteDimensional ℝ E]
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk : k ∈ L) :
    feasibleSet f \ {y : E | normSqObj y ≤ normSqOptVal f + ε} ⊆ O k := by
  rintro y ⟨hy_feas, hy_not⟩
  simp only [Set.mem_ofPred_eq, not_le] at hy_not
  rw [hrun.outerSet_eq_inter_since_restart hk]
  have hbd : normSqObj (x (r k)) ≤ normSqOptVal f + ε := by
    rw [← hrun.normSqObj_eq_restart hk]
    exact inexact_normSqObj_le_optVal_add_eps hlsc hcond hrun hk
  refine ⟨le_of_lt (lt_of_le_of_lt hbd hy_not), fun p _ hp i hi ↦ ?_⟩
  have hp1_L : p + 1 ∈ L := run_L_downward hrun hk (Nat.succ_le_of_lt hp)
  have hsub := quadTangent_le_of_mem_abstractSubdiff (run_subdiff hrun hp1_L hi) y
  have hle0 : (quadTangent (φ p i) (f i) (x p) y : EReal) ≤ (0 : EReal) :=
    le_trans hsub (mem_feasibleSet_iff.mp hy_feas i)
  exact EReal.coe_le_coe_iff.mp (by simpa using hle0)

/-- Proposition (iv): for every `k ∈ L`,
`violatedSet f (x k) = ∅` if and only if `x k` is an `ε`-solution to Problem `(P)`. -/
theorem inexact_violatedSet_eq_empty_iff [FiniteDimensional ℝ E]
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {k : ℕ} (hk : k ∈ L) :
    violatedSet f (x k) = ∅ ↔ x k ∈ epsSolutionSet (feasibleSet f) normSqObj ε :=
  ⟨inexact_epsSolution_of_violatedSet_eq_empty hlsc hcond hrun hk,
    fun hsol ↦ violatedSet_eq_empty_iff_mem_feasibleSet.mpr hsol.1⟩

/-- Proposition (v): under canonical constraint-count cost and finitely
many constraints, the number of constraints in `O k` (`O_{k-1}`) never exceeds `mBar` for any
`k ∈ L`. -/
theorem inexact_numConstr_le_mBar [Finite ι]
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L)
    (hcost : IsInexactCanonicalCost f x r L m) {k : ℕ} (hk : k ∈ L) :
    (inexactConstraintCount f x r k : ℝ) ≤ mBar := by
  cases k with
  | zero => rw [inexactConstraintCount_zero, Nat.cast_zero]; exact le_of_lt hrun.2.2.2.2.1
  | succ j =>
    have hj : j ∈ L := run_L_downward hrun hk (Nat.le_succ j)
    obtain ⟨hne, hmj⟩ := (hrun.2.2.2.2.2.2.2.2.1 j hj).mp hk
    rw [inexactConstraintCount_succ]
    rcases hrun.step_cases hk with ⟨_, _, hr, _, _⟩ | ⟨_, _, hr, _⟩
    · have hne_r : r (j + 1) ≠ j + 1 := by
        rw [hr]; exact ne_of_lt (Nat.lt_succ_of_le (hrun.restartIdx_le hj))
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne_r h), ← hcost j hj hne]
      exact hmj
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr), Nat.cast_one]
      have hpos : 1 ≤ (violatedSet f (x j)).ncard :=
        (Set.ncard_pos (Set.toFinite (violatedSet f (x j)))).mpr hne
      have hle_real : (1 : ℝ) ≤
          ((inexactConstraintCount f x r j + (violatedSet f (x j)).ncard : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_trans hpos (Nat.le_add_left _ _)
      rw [← hcost j hj hne] at hle_real
      exact le_trans hle_real hmj

/-- Proposition (vi): under Assumption  and
lower semicontinuity of the constraints, Algorithm 3 performs only finitely many restarts and
terminates in finitely many iterations (`∃ kStar ∈ L, kStar + 1 ∉ L`). -/
theorem inexact_finite_restarts_and_termination [FiniteDimensional ℝ E]
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) :
    (inexactRestartSet L r).Finite ∧ ∃ kStar ∈ L, kStar + 1 ∉ L := by
  classical
  have hfin : (inexactRestartSet L r).Finite := by
    by_contra hinf
    have hinf' : (inexactRestartSet L r).Infinite := hinf
    let kSeq : ℕ → ℕ := Nat.nth (· ∈ inexactRestartSet L r)
    have hkSeq_mem : ∀ j : ℕ, kSeq j ∈ inexactRestartSet L r :=
      fun j ↦ Nat.nth_mem_of_infinite hinf' j
    have hkSeq_strict : StrictMono kSeq := Nat.nth_strictMono hinf'
    have hjump := (inexact_obj_monotone_and_bdd hlsc hcond hrun).2.2.1
    have hgrow : ∀ j : ℕ,
        normSqObj (x (kSeq 0)) + (j : ℝ) * ε ≤ normSqObj (x (kSeq j)) := fun j ↦ by
      induction j with
      | zero => simp
      | succ u ih =>
        have hstep := hjump (kSeq u) (hkSeq_mem u) (kSeq (u + 1)) (hkSeq_mem (u + 1))
          (hkSeq_strict (Nat.lt_add_one u))
        push_cast; linarith
    let N : ℕ := Nat.floor ((normSqOptVal f + ε) / ε) + 1
    have hle : normSqObj (x (kSeq 0)) + (N : ℝ) * ε ≤ normSqOptVal f + ε :=
      le_trans (hgrow N) (inexact_normSqObj_le_optVal_add_eps hlsc hcond hrun (hkSeq_mem N).1)
    have hgt : normSqOptVal f + ε < (N : ℝ) * ε :=
      (div_lt_iff₀ hrun.2.2.2.1).mp (by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _)
    linarith [normSqObj_nonneg (x (kSeq 0))]
  refine ⟨hfin, ?_⟩
  by_contra hno; push Not at hno
  have hall_L : ∀ k : ℕ, k ∈ L := fun k ↦ by
    induction k with
    | zero => exact hrun.2.2.2.2.2.1
    | succ j ih => exact hno j ih
  obtain ⟨kBar, hkBar⟩ : ∃ kBar : ℕ, ∀ k ∈ inexactRestartSet L r, k ≤ kBar := by
    by_cases hne : (inexactRestartSet L r).Nonempty
    · exact ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne),
        fun k hk ↦ Finset.le_max' _ _ (hfin.mem_toFinset.mpr hk)⟩
    · exact ⟨0, fun k hk ↦ False.elim (hne ⟨k, hk⟩)⟩
  have hcum : ∀ t : ℕ, m (kBar + t) ≤ mBar ∧ m (kBar + t) + 1 ≤ m (kBar + t + 1) := fun t ↦ by
    have hnotK : kBar + t + 1 ∉ inexactRestartSet L r := fun hmem ↦ by
      have := hkBar (kBar + t + 1) hmem; omega
    have hmle := ((hrun.2.2.2.2.2.2.2.2.1 (kBar + t) (hall_L _)).mp (hall_L _)).2
    have hne_next := ((hrun.2.2.2.2.2.2.2.2.1 (kBar + t + 1) (hall_L _)).mp (hall_L _)).1
    rcases hrun.step_cases (hall_L (kBar + t + 1)) with ⟨_, _, _, _, hinc⟩ | ⟨_, _, hr, _⟩
    · exact ⟨hmle, hinc hne_next⟩
    · exact False.elim (hnotK ((hrun.mem_inexactRestartSet_succ_iff (hall_L _)).mpr hr))
  have hgrow_m : ∀ t : ℕ, m kBar + (t : ℝ) ≤ m (kBar + t) := fun t ↦ by
    induction t with
    | zero => simp
    | succ u ih => have h1 := (hcum u).2; rw [← add_assoc]; push_cast; linarith
  let N : ℕ := Nat.ceil mBar + 1
  have hN_gt : mBar < (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.le_ceil mBar]
  linarith [hrun.2.2.2.2.2.2.2.1 kBar (hall_L kBar), hgrow_m N, (hcum N).1]

/-- Proposition (vii): at a stopping iterate `kStar ∈ L`, either
`x kStar` is an `ε`-solution to Problem `(P)` or `x kStar` is infeasible with lower bound
`normSqObj (x kStar) ≤ normSqOptVal f + ε`. -/
theorem inexact_stopping_outcome [FiniteDimensional ℝ E]
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hcond : HasLevelSetCondition f ε)
    (hrun : IsInexactCuttingSpheresRun ρ f ε mBar x φ O r m L) {kStar : ℕ} (hkStar : kStar ∈ L) :
    x kStar ∈ epsSolutionSet (feasibleSet f) normSqObj ε ∨
      (x kStar ∉ feasibleSet f ∧ normSqObj (x kStar) ≤ normSqOptVal f + ε) := by
  have hbd := inexact_normSqObj_le_optVal_add_eps hlsc hcond hrun hkStar
  by_cases hfeas : x kStar ∈ feasibleSet f
  · exact Or.inl (mem_epsSolutionSet_normSqObj_iff.mpr ⟨hfeas, hbd⟩)
  · exact Or.inr ⟨hfeas, hbd⟩

end MainPropositions

/-! ### Part 7: Non-Vacuity Witness for Algorithm 3 -/

section NonVacuity

/-- Concrete non-vacuity witness: on `ℝ` with the proper, lower semicontinuous, `2`-weakly convex
constraint `f () x = 1 - x^2` (`feasibleSet f = {x | 1 ≤ x^2}`), `ε = 1`, and `mBar = 2`,
Assumption  holds and there exists an execution trace of Algorithm 3
satisfying both `IsInexactCuttingSpheresRun` and `IsInexactCanonicalCost`, performing a genuine
restart at `k = 1` and terminating at the `ε`-solution `x 1 = 1`. -/
theorem exists_inexactCuttingSpheresRun_nonvacuous :
    let ρ : Unit → ℝ := fun _ ↦ 2
    let f : Unit → ℝ → EReal := fun _ x ↦ ((1 - x ^ 2 : ℝ) : EReal)
    (∀ i, IsProperEReal (f i)) ∧ (∀ i, LowerSemicontinuous (f i)) ∧
    (∀ i, IsWeaklyConvexEReal (ρ i) (f i)) ∧ HasLevelSetCondition f 1 ∧
    ∃ (x : ℕ → ℝ) (φ : ℕ → Unit → ℝ → ℝ) (O : ℕ → Set ℝ) (r : ℕ → ℕ) (m : ℕ → ℝ) (L : Set ℕ),
      IsInexactCuttingSpheresRun ρ f 1 2 x φ O r m L ∧
      IsInexactCanonicalCost f x r L m ∧
      1 ∈ inexactRestartSet L r ∧ 1 ∈ L ∧ 2 ∉ L ∧
      x 1 ∈ epsSolutionSet (feasibleSet f) normSqObj 1 := by
  let ρ : Unit → ℝ := fun _ ↦ 2
  let f : Unit → ℝ → EReal := fun _ x ↦ ((1 - x ^ 2 : ℝ) : EReal)
  have hprop : ∀ i, IsProperEReal (f i) := fun _ ↦
    isProperEReal_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hlsc : ∀ i, LowerSemicontinuous (f i) := fun _ ↦
    (continuous_coe_real_ereal.comp
      (continuous_const.sub (continuous_id.pow 2))).lowerSemicontinuous
  have hwc : ∀ i, IsWeaklyConvexEReal (ρ i) (f i) := fun _ ↦ by
    rw [isWeaklyConvexEReal_coe_iff, NonsmoothOptimization.isWeaklyConvex_iff]
    have hconst : (fun x : ℝ ↦ (1 - x ^ 2) + (2 / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext x; simp [Real.norm_eq_abs]
    rw [hconst]; exact convexOn_const 1 convex_univ
  have hfeas_eq : feasibleSet f = {y : ℝ | 1 ≤ y ^ 2} := by
    ext y; simp only [f, mem_feasibleSet_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
    · have h0 := h (); rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0; linarith
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith
  have hopt : normSqOptVal f = 1 := by
    rw [normSqOptVal_def, hfeas_eq]
    refine le_antisymm ?_ (le_csInf ⟨normSqObj (1 : ℝ), 1, by norm_num, rfl⟩ ?_)
    · simpa [normSqObj_apply] using
        csInf_le (bddBelow_normSqObj_image _) ⟨(1 : ℝ), by norm_num, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩; simpa [normSqObj_apply, Real.norm_eq_abs] using hy
  have hcond : HasLevelSetCondition f 1 := ⟨zero_lt_one, fun ε₁ hε₁ ↦
    ⟨Real.sqrt (1 + ε₁),
      by rw [hfeas_eq, Set.mem_ofPred_eq, Real.sq_sqrt (by linarith [hε₁.1])]; linarith [hε₁.1],
      by rw [mem_sphereAt_iff, hopt, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith [hε₁.1])]⟩⟩
  let x : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  let φ : ℕ → Unit → ℝ → ℝ := fun _ _ ↦ quadMinorantFun 1 (0 : ℝ) 0
  let O : ℕ → Set ℝ := fun k ↦ if k = 0 then Set.univ else {y : ℝ | 1 ≤ normSqObj y}
  let r : ℕ → ℕ := fun k ↦ if k = 0 then 0 else 1
  let m : ℕ → ℝ := fun _ ↦ 1
  let L : Set ℕ := {0, 1}
  have hviol0 : violatedSet f (x 0) = Set.univ := by
    ext i; cases i
    simp only [x, f, ↓reduceIte, mem_violatedSet_iff, Set.mem_univ, iff_true]
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num
  have hviol1 : violatedSet f (x 1) = ∅ := by
    ext i; cases i
    simp only [x, f, one_ne_zero, ↓reduceIte, mem_violatedSet_iff, Set.mem_empty_iff_false,
      iff_false, not_lt]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
  have hsub0 : ∀ i ∈ violatedSet f (x 0), φ 0 i ∈ abstractSubdiff (ρ i) (f i) (x 0) := fun i _ ↦ by
    rw [mem_abstractSubdiff_iff]
    refine ⟨mem_phiLscZero_iff.mpr ⟨1, 0, by norm_num [ρ], rfl⟩,
      EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    dsimp only [x, f, φ]
    simp only [↓reduceIte, quadMinorantFun_apply, Real.norm_eq_abs, sq_abs, inner_zero_left,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      one_mul, neg_mul]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  have hcand0_empty : sphereAt (normSqObj (x 0)) ∩ candOuterSet f x φ O 0 = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, mem_sphereAt_iff, mem_candOuterSet_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨hsph, _, hcuts⟩
    have h0 := hcuts () (by rw [hviol0]; trivial)
    simp only [x, f, φ, ↓reduceIte, normSqObj_zero, sq_eq_zero_iff, norm_eq_zero] at hsph h0
    rw [hsph, quadTangent_self, EReal.toReal_coe] at h0; norm_num at h0
  have hrun : IsInexactCuttingSpheresRun ρ f 1 2 x φ O r m L := by
    refine ⟨rfl, rfl, rfl, zero_lt_one, by norm_num, Or.inl rfl, ?_, fun _ _ ↦ by norm_num [m],
      ?_, ?_⟩
    · intro j k hk hjk
      rcases hk with rfl | rfl
      · exact Or.inl (Nat.le_zero.mp hjk)
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hjk with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · intro k hk
      rcases hk with rfl | rfl
      · simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff, or_true, true_iff, hviol0,
          Set.univ_nonempty, true_and, m]
        norm_num
      · simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff, Nat.reduceEqDiff, or_self,
          hviol1, Set.not_nonempty_empty, false_and]
    · intro k hk hk1
      have hk0 : k = 0 := by
        rcases hk with rfl | rfl
        · rfl
        · simp [L] at hk1
      subst hk0
      refine ⟨hsub0, fun hne ↦ False.elim (by rw [hcand0_empty] at hne; exact hne.ne_empty rfl),
        fun _ ↦ ⟨by simp [x, normSqObj_apply], rfl, by ext y; simp [O, x, normSqObj_apply]⟩⟩
  have hcost : IsInexactCanonicalCost f x r L m := fun k hk hne ↦ by
    rcases hk with rfl | rfl
    · rw [inexactConstraintCount_zero, hviol0]; simp [m]
    · rw [hviol1] at hne; exact False.elim (Set.not_nonempty_empty hne)
  exact ⟨hprop, hlsc, hwc, hcond, x, φ, O, r, m, L, hrun, hcost,
    ⟨Or.inr rfl, one_ne_zero, by simp [r]⟩, Or.inr rfl, by simp [L],
    inexact_epsSolution_of_violatedSet_eq_empty hlsc hcond hrun (Or.inr rfl) hviol1⟩

end NonVacuity

end Papers.arxiv_2409_14895
