module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Poursanidis, Patrick Link, Jochen
   Schmid, Uwe Teicher, "Incorporating Shape Knowledge into Regression Models",
   arXiv:2409.17084 (v1), https://arxiv.org/abs/2409.17084v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17084.ShapeConstrainedSIP
public import Papers.arxiv_2409_17084.AnisotropicPolynomials

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-Dimensional Artificial Benchmark, Parameter-Box Analysis, and Generalization Separation

This module formalizes, under standard Lean axioms, the five-dimensional artificial benchmark
regression problem from *Incorporating Shape Knowledge into Regression Models*
(`arXiv:2409.17084v1`):

1. **Multivariate shape properties, non-convexity, and non-polynomiality of `toyFunc`**: global
   range bounds `[87 / 1000, 4 / 5]`, coordinatewise monotonicity and convexity along coordinates
   `0`, `1`, and `4`, five-dimensional `49 / 324` rebound inequalities along coordinates `2` and
   `3`, failure of coordinate convexity along coordinates `2` and `3`, and non-membership of
   `toyFunc` in any multivariate polynomial hypothesis space on `[0, 1]^5`.
2. **Infeasibility of the printed positive parameter box `[10⁻⁵, 10⁵]^{136}`**: strict positive
   lower bound `1 / 100000 ≤ ∂_{x_j} ŷ_w(x)` on `[0, 1]^5` for every `w` in `[10⁻⁵, 10⁵]^{136}`,
   impossibility of coordinate decreasingness along any axis, and emptiness of the feasible set
   whenever a coordinate-decreasing constraint is imposed.
3. **Repaired symmetric parameter box `[-10⁵, 10⁵]^{136}` SIASCOR formulation**: concrete Slater
   strictly feasible polynomial witness `artificialStrictWitness`, unique optimal solution and
   global shape compliance of `artificialSIP`, `δ`-optimal globally feasible finite discretization
   at `δ = 10⁻⁵`, affine-in-parameters coordinate rebound constraints, and existence, uniqueness,
   strict `ε`-relaxed feasibility, and vanishing-relaxation convergence for general finite
   affine-in-parameters shape constraint families.
4. **Unconstrained ridge comparison and cross-validation vs. generalization separation**:
   objective comparison and equality characterization between unconstrained ridge regression and
   SIASCOR, an explicit dataset in `[0, 1]^5` where the unconstrained ridge minimizer violates
   coordinate decreasingness while SIASCOR is globally shape-compliant, and a `10`-fold
   cross-validation construction on `30` points in `[0, 1]^5` separating cross-validated test RMSE
   from out-of-sample generalization RMSE against `toyFunc`.

## Main declarations

- `Papers.arxiv_2409_17084.artificialDeg`, `Papers.arxiv_2409_17084.artificialFeatureMap`,
  `Papers.arxiv_2409_17084.artificialPrintedParamBox`,
  `Papers.arxiv_2409_17084.artificialParamBox`, `Papers.arxiv_2409_17084.artificialLam`,
  `Papers.arxiv_2409_17084.artificialSiamorLam`, `Papers.arxiv_2409_17084.artificialDelta`:
  degree vector `(1, 5, 2, 2, 2)`, `136`-dimensional feature map, parameter boxes, and benchmark
  hyperparameters.
- `Papers.arxiv_2409_17084.isLowerBoundedOn_toyFunc`,
  `Papers.arxiv_2409_17084.isUpperBoundedOn_toyFunc`,
  `Papers.arxiv_2409_17084.isCoordMonoIncOn_toyFunc_coord0`,
  `Papers.arxiv_2409_17084.isCoordMonoDecOn_toyFunc_coord1`,
  `Papers.arxiv_2409_17084.isCoordConvexOn_toyFunc_coord1`,
  `Papers.arxiv_2409_17084.isCoordMonoDecOn_toyFunc_coord4`,
  `Papers.arxiv_2409_17084.isCoordConvexOn_toyFunc_coord4`,
  `Papers.arxiv_2409_17084.toyFunc_rebound_coord2`,
  `Papers.arxiv_2409_17084.toyFunc_rebound_coord3`,
  `Papers.arxiv_2409_17084.not_isCoordConvexOn_toyFunc_coord2`,
  `Papers.arxiv_2409_17084.not_isCoordConvexOn_toyFunc_coord3`,
  `Papers.arxiv_2409_17084.not_toyFunc_mem_hypothesisSpace`: multivariate shape analysis and
  non-polynomiality of `toyFunc` on `unitCube 5`.
- `Papers.arxiv_2409_17084.partialDeriv_linearModel_ge_printedBox`,
  `Papers.arxiv_2409_17084.not_isCoordMonoDecOn_of_mem_artificialPrintedParamBox`,
  `Papers.arxiv_2409_17084.feasibleSet_artificialPrintedParamBox_eq_empty_of_monoDec`:
  infeasibility of decreasing shape constraints on `[10⁻⁵, 10⁵]^{136}`.
- `Papers.arxiv_2409_17084.artificialLocalConstraints`,
  `Papers.arxiv_2409_17084.artificialSIP`,
  `Papers.arxiv_2409_17084.artificialStrictWitness`,
  `Papers.arxiv_2409_17084.isStrictlyFeasible_artificialStrictWitness`,
  `Papers.arxiv_2409_17084.existsUnique_isOptimal_artificialSIP`,
  `Papers.arxiv_2409_17084.artificial_approx_optimal_discretization`,
  `Papers.arxiv_2409_17084.coordReboundConstraint`,
  `Papers.arxiv_2409_17084.existsUnique_isOptimal_artificialGeneralSIP`,
  `Papers.arxiv_2409_17084.artificialGeneralSIP_relaxConstraint_strictlyFeasible_and_tendsto`:
  repaired symmetric-box SIASCOR problem, Slater witness, finite discretization, and general
  affine-in-parameters shape SIP stability.
- `Papers.arxiv_2409_17084.artificialRidgeSIP`,
  `Papers.arxiv_2409_17084.artificial_unconstrainedRidge_obj_le`,
  `Papers.arxiv_2409_17084.exists_unconstrainedRidge_violates_shape_witness`,
  `Papers.arxiv_2409_17084.exists_cvMeanRMSE_vs_generalizationRMSE_separation`: unconstrained
  ridge comparison, explicit shape-violation witness, and `10`-fold CV vs. generalization RMSE
  separation.

## Source correspondence

Anchored to `author.tex` (`arXiv:2409.17084v1`):

- `\label{sec:artificialexample}` (ground-truth benchmark `f^{\mathrm{toy}}` on `[0, 1]^5`,
  anisotropic degrees `(1, 5, 2, 2, 2)`, regularization `λ = 0.01` and `λ = 0.05`, precision
  `δ = 10^{-5}`): `artificialDeg`, `artificialFeatureMap`, `artificialParamBox`, `artificialLam`,
  `artificialSiamorLam`, `artificialDelta`, `isLowerBoundedOn_toyFunc`..`toyFunc_rebound_coord3`,
  `not_toyFunc_mem_hypothesisSpace`, `artificialSIP`, `existsUnique_isOptimal_artificialSIP`,
  `artificial_approx_optimal_discretization`, `existsUnique_isOptimal_artificialGeneralSIP`.
- `\label{tab:artificial}` (`10`-fold cross-validation on `30` points vs. noiseless ground-truth
  generalization RMSE and unconstrained ridge comparison): `artificial_unconstrainedRidge_obj_le`,
  `exists_unconstrainedRidge_violates_shape_witness`,
  `exists_cvMeanRMSE_vs_generalizationRMSE_separation`.

## Formalization Notes

In `author.tex`, `\label{sec:artificialexample}` (line 394), the parameter box for the artificial
example is written as `W = [10^{-5}, 10^5]^{136}` rather than the symmetric box
`W = [-10^5, 10^5]^{136}` used in the brushing example (`\label{sec:brushing}`, line 250). When
every polynomial coefficient satisfies `w_α ≥ 10^{-5} > 0`, every monomial derivative on
`[0, 1]^5` is nonnegative and the linear monomial `x_j` contributes at least `10^{-5}`, forcing
`∂_{x_j} ŷ_w(x) ≥ 10^{-5} > 0` throughout `[0, 1]^5`
(`partialDeriv_linearModel_ge_printedBox`). Consequently, no parameter in `[10^{-5}, 10^5]^{136}`
can be monotonically decreasing along coordinate `1` or `4`
(`not_isCoordMonoDecOn_of_mem_artificialPrintedParamBox`), rendering the SIP infeasible
(`feasibleSet_artificialPrintedParamBox_eq_empty_of_monoDec`). On the symmetric parameter box
`artificialParamBox = [-10^5, 10^5]^{136}`, the problem is strictly feasible
(`isStrictlyFeasible_artificialStrictWitness`) and admits a unique optimal solution
(`existsUnique_isOptimal_artificialSIP`).
-/

@[expose] public section

open Filter Set ProbabilityTheory
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2409_17084

/-! ### 1. Artificial Benchmark Hyperparameters, Feature Map, and Multivariate Shape Analysis -/

section BenchmarkParametersAndToyShapes

/-- Anisotropic per-axis polynomial degree bounds `(1, 5, 2, 2, 2)` for the five-dimensional
artificial benchmark problem. -/
def artificialDeg : Fin 5 → ℕ := ![1, 5, 2, 2, 2]

theorem artificialDeg_def : artificialDeg = ![1, 5, 2, 2, 2] := rfl

@[simp, grind =]
theorem artificialDeg_apply (j : Fin 5) :
    artificialDeg j = (![1, 5, 2, 2, 2] : Fin 5 → ℕ) j := rfl

/-- The artificial benchmark anisotropic polynomial basis has exact dimension `136`. -/
theorem card_artificialMonomials : (anisotropicMonomials artificialDeg).card = 136 :=
  card_brushingMonomials

/-- The `136`-dimensional anisotropic polynomial feature map for `artificialDeg`. -/
noncomputable def artificialFeatureMap (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg) :=
  anisotropicFeatureMap artificialDeg x

theorem artificialFeatureMap_def :
    artificialFeatureMap = anisotropicFeatureMap artificialDeg := rfl

@[simp, grind =]
theorem artificialFeatureMap_apply (x : EuclideanSpace ℝ (Fin 5))
    (α : ↥(anisotropicMonomials artificialDeg)) :
    artificialFeatureMap x α = evalMonomial α.1 x :=
  anisotropicFeatureMap_apply artificialDeg x α

/-- Smoothness (`C^∞`) of `artificialFeatureMap`. -/
theorem contDiff_artificialFeatureMap : ContDiff ℝ ⊤ artificialFeatureMap :=
  contDiff_anisotropicFeatureMap artificialDeg

@[simp]
theorem fderiv_artificialFeatureMap_apply (x v : EuclideanSpace ℝ (Fin 5))
    (α : ↥(anisotropicMonomials artificialDeg)) :
    fderiv ℝ artificialFeatureMap x v α = fderiv ℝ (evalMonomial α.1) x v :=
  fderiv_anisotropicFeatureMap_apply artificialDeg x v α

@[simp]
theorem second_fderiv_artificialFeatureMap_apply (x v w : EuclideanSpace ℝ (Fin 5))
    (α : ↥(anisotropicMonomials artificialDeg)) :
    fderiv ℝ (fun y ↦ fderiv ℝ artificialFeatureMap y v) x w α =
      fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial α.1) y v) x w :=
  second_fderiv_anisotropicFeatureMap_apply artificialDeg x v w α

/-- The literally printed strictly positive parameter box `[10⁻⁵, 10⁵]^{136}`. -/
noncomputable def artificialPrintedParamBox :
    Set (EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)) :=
  paramBox ↥(anisotropicMonomials artificialDeg) (1 / 100000) (10 ^ 5)

theorem artificialPrintedParamBox_def :
    artificialPrintedParamBox =
      paramBox ↥(anisotropicMonomials artificialDeg) (1 / 100000) (10 ^ 5) := rfl

@[simp, grind =]
theorem mem_artificialPrintedParamBox_iff
    {w : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)} :
    w ∈ artificialPrintedParamBox ↔
      ∀ α : ↥(anisotropicMonomials artificialDeg), w α ∈ Set.Icc (1 / 100000 : ℝ) (10 ^ 5) :=
  mem_paramBox_iff

/-- The repaired symmetric parameter box `[-10⁵, 10⁵]^{136}`. -/
def artificialParamBox :
    Set (EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)) :=
  symmParamBox ↥(anisotropicMonomials artificialDeg) (10 ^ 5)

theorem artificialParamBox_def :
    artificialParamBox = symmParamBox ↥(anisotropicMonomials artificialDeg) (10 ^ 5) := rfl

@[simp, grind =]
theorem mem_artificialParamBox_iff
    {w : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)} :
    w ∈ artificialParamBox ↔
      ∀ α : ↥(anisotropicMonomials artificialDeg), w α ∈ Set.Icc (-(10 ^ 5 : ℝ)) (10 ^ 5) :=
  mem_symmParamBox_iff

theorem isCompact_artificialParamBox : IsCompact artificialParamBox :=
  isCompact_symmParamBox ↥(anisotropicMonomials artificialDeg) (10 ^ 5)

theorem convex_artificialParamBox : Convex ℝ artificialParamBox :=
  convex_symmParamBox ↥(anisotropicMonomials artificialDeg) (10 ^ 5)

theorem nonempty_artificialParamBox : artificialParamBox.Nonempty :=
  nonempty_symmParamBox ↥(anisotropicMonomials artificialDeg) (by norm_num)

/-- Ridge regularization parameter `λ = 1 / 100` (`0.01`) for SIASCOR and ridge regression. -/
noncomputable def artificialLam : ℝ := 1 / 100

theorem artificialLam_def : artificialLam = 1 / 100 := rfl

/-- Ridge regularization parameter `λ = 5 / 100` (`0.05`) for SIAMOR. -/
noncomputable def artificialSiamorLam : ℝ := 5 / 100

theorem artificialSiamorLam_def : artificialSiamorLam = 5 / 100 := rfl

/-- Target optimality tolerance `δ = 1 / 100000` (`10⁻⁵`) for SIASCOR. -/
noncomputable def artificialDelta : ℝ := 1 / 100000

theorem artificialDelta_def : artificialDelta = 1 / 100000 := rfl

theorem artificialLam_pos : 0 < artificialLam := by rw [artificialLam_def]; norm_num

theorem artificialSiamorLam_pos : 0 < artificialSiamorLam := by
  rw [artificialSiamorLam_def]; norm_num

theorem artificialDelta_pos : 0 < artificialDelta := by rw [artificialDelta_def]; norm_num

private lemma combo_apply_of_eq {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {k : Fin d}
    (hk : x k = y k) {a b : ℝ} (hab : a + b = 1) : (a • x + b • y) k = x k := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← hk]
  calc a * x k + b * x k = (a + b) * x k := by ring
    _ = x k := by rw [hab, one_mul]

private lemma toLp_vec5_mem_unitCube {a0 a1 a2 a3 a4 : ℝ}
    (h0 : a0 ∈ Set.Icc (0 : ℝ) 1) (h1 : a1 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : a2 ∈ Set.Icc (0 : ℝ) 1) (h3 : a3 ∈ Set.Icc (0 : ℝ) 1)
    (h4 : a4 ∈ Set.Icc (0 : ℝ) 1) :
    WithLp.toLp 2 ![a0, a1, a2, a3, a4] ∈ unitCube 5 := by
  rw [mem_unitCube_iff]; intro j; fin_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4

private lemma toyFunc_toLp_vec5 (a0 a1 a2 a3 a4 : ℝ) :
    toyFunc (WithLp.toLp 2 ![a0, a1, a2, a3, a4]) =
      toyComp1 a0 + toyComp2 a1 + toyComp3 a2 + toyComp4 a3 + toyComp5 a4 + 1 / 10 := by
  rw [toyFunc_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

/-- Global lower bound `87 / 1000 ≤ toyFunc x` on `[0, 1]^5`. -/
theorem isLowerBoundedOn_toyFunc : IsLowerBoundedOn (87 / 1000) toyFunc (unitCube 5) := by
  rw [isLowerBoundedOn_def]; exact fun _ hx ↦ (toyFunc_bounds_of_mem_unitCube hx).1

/-- Global upper bound `toyFunc x ≤ 4 / 5` on `[0, 1]^5`. -/
theorem isUpperBoundedOn_toyFunc : IsUpperBoundedOn (4 / 5) toyFunc (unitCube 5) := by
  rw [isUpperBoundedOn_def]; exact fun _ hx ↦ (toyFunc_bounds_of_mem_unitCube hx).2

/-- `toyFunc` is coordinatewise monotonically increasing along coordinate `0` on `[0, 1]^5`. -/
theorem isCoordMonoIncOn_toyFunc_coord0 : IsCoordMonoIncOn 0 toyFunc (unitCube 5) := by
  rw [isCoordMonoIncOn_def]; intro x y hx hy hcoord hxy
  have hm := monotoneOn_toyComp1 (mem_unitCube_iff.mp hx 0) (mem_unitCube_iff.mp hy 0) hxy
  rw [toyFunc_def, toyFunc_def, hcoord 1 (by decide), hcoord 2 (by decide),
    hcoord 3 (by decide), hcoord 4 (by decide)]; linarith

/-- `toyFunc` is coordinatewise monotonically decreasing along coordinate `1` on `[0, 1]^5`. -/
theorem isCoordMonoDecOn_toyFunc_coord1 : IsCoordMonoDecOn 1 toyFunc (unitCube 5) := by
  rw [isCoordMonoDecOn_def]; intro x y hx hy hcoord hxy
  have hm :=
    strictAntiOn_toyComp2.antitoneOn (mem_unitCube_iff.mp hx 1) (mem_unitCube_iff.mp hy 1) hxy
  rw [toyFunc_def, toyFunc_def, hcoord 0 (by decide), hcoord 2 (by decide),
    hcoord 3 (by decide), hcoord 4 (by decide)]; linarith

/-- `toyFunc` is coordinatewise convex along coordinate `1` on `[0, 1]^5`. -/
theorem isCoordConvexOn_toyFunc_coord1 : IsCoordConvexOn 1 toyFunc (unitCube 5) := by
  rw [isCoordConvexOn_def]; intro x y hx hy hcoord a b ha hb hab
  have h0 := hcoord 0 (by decide); have h2 := hcoord 2 (by decide)
  have h3 := hcoord 3 (by decide); have h4 := hcoord 4 (by decide)
  have hc := strictConvexOn_toyComp2.convexOn.2
    (mem_unitCube_iff.mp hx 1) (mem_unitCube_iff.mp hy 1) ha hb hab
  simp only [smul_eq_mul] at hc
  have h1_apply : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let rest : ℝ := toyComp1 (x 0) + toyComp3 (x 2) + toyComp4 (x 3) + toyComp5 (x 4) + 1 / 10
  have hrest : (a + b) * rest = rest := by rw [hab, one_mul]
  rw [toyFunc_def (a • x + b • y), toyFunc_def x, toyFunc_def y,
    combo_apply_of_eq h0 hab, combo_apply_of_eq h2 hab,
    combo_apply_of_eq h3 hab, combo_apply_of_eq h4 hab, h1_apply, ← h0, ← h2, ← h3, ← h4]
  dsimp only [rest] at hrest; linarith

/-- `toyFunc` is coordinatewise monotonically decreasing along coordinate `4` on `[0, 1]^5`. -/
theorem isCoordMonoDecOn_toyFunc_coord4 : IsCoordMonoDecOn 4 toyFunc (unitCube 5) := by
  rw [isCoordMonoDecOn_def]; intro x y hx hy hcoord hxy
  have hm :=
    strictAntiOn_toyComp5.antitoneOn (mem_unitCube_iff.mp hx 4) (mem_unitCube_iff.mp hy 4) hxy
  rw [toyFunc_def, toyFunc_def, hcoord 0 (by decide), hcoord 1 (by decide),
    hcoord 2 (by decide), hcoord 3 (by decide)]; linarith

/-- `toyFunc` is coordinatewise convex along coordinate `4` on `[0, 1]^5`. -/
theorem isCoordConvexOn_toyFunc_coord4 : IsCoordConvexOn 4 toyFunc (unitCube 5) := by
  rw [isCoordConvexOn_def]; intro x y hx hy hcoord a b ha hb hab
  have h0 := hcoord 0 (by decide); have h1 := hcoord 1 (by decide)
  have h2 := hcoord 2 (by decide); have h3 := hcoord 3 (by decide)
  have hc := strictConvexOn_toyComp5.convexOn.2
    (mem_unitCube_iff.mp hx 4) (mem_unitCube_iff.mp hy 4) ha hb hab
  simp only [smul_eq_mul] at hc
  have h4_apply : (a • x + b • y) 4 = a * x 4 + b * y 4 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let rest : ℝ := toyComp1 (x 0) + toyComp2 (x 1) + toyComp3 (x 2) + toyComp4 (x 3) + 1 / 10
  have hrest : (a + b) * rest = rest := by rw [hab, one_mul]
  rw [toyFunc_def (a • x + b • y), toyFunc_def x, toyFunc_def y,
    combo_apply_of_eq h0 hab, combo_apply_of_eq h1 hab,
    combo_apply_of_eq h2 hab, combo_apply_of_eq h3 hab, h4_apply, ← h0, ← h1, ← h2, ← h3]
  dsimp only [rest] at hrest; linarith

/-- Five-dimensional `49 / 324` rebound inequality for `toyFunc` along coordinate `2` on
`[0, 1]^5`. -/
theorem toyFunc_rebound_coord2 {x₀ x y : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ unitCube 5) (hy : y ∈ unitCube 5)
    (hx₀_coord : ∀ k : Fin 5, k ≠ 2 → x₀ k = x k)
    (hxy_coord : ∀ k : Fin 5, k ≠ 2 → x k = y k)
    (hx₀2 : x₀ 2 = 0) (hxy2 : x 2 ≤ y 2) :
    toyFunc y - toyFunc x ≤ (49 / 324) * (toyFunc x₀ - toyFunc x) := by
  have hreb := toyComp3_rebound (mem_unitCube_iff.mp hx 2) (mem_unitCube_iff.mp hy 2) hxy2
  rw [toyFunc_def y, toyFunc_def x, toyFunc_def x₀,
    hx₀_coord 0 (by decide), hx₀_coord 1 (by decide), hx₀2,
    hx₀_coord 3 (by decide), hx₀_coord 4 (by decide),
    ← hxy_coord 0 (by decide), ← hxy_coord 1 (by decide),
    ← hxy_coord 3 (by decide), ← hxy_coord 4 (by decide)]; linarith

/-- Five-dimensional `49 / 324` rebound inequality for `toyFunc` along coordinate `3` on
`[0, 1]^5`. -/
theorem toyFunc_rebound_coord3 {x₀ x y : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ unitCube 5) (hy : y ∈ unitCube 5)
    (hx₀_coord : ∀ k : Fin 5, k ≠ 3 → x₀ k = x k)
    (hxy_coord : ∀ k : Fin 5, k ≠ 3 → x k = y k)
    (hx₀3 : x₀ 3 = 0) (hxy3 : x 3 ≤ y 3) :
    toyFunc y - toyFunc x ≤ (49 / 324) * (toyFunc x₀ - toyFunc x) := by
  have hreb := toyComp4_rebound (mem_unitCube_iff.mp hx 3) (mem_unitCube_iff.mp hy 3) hxy3
  rw [toyFunc_def y, toyFunc_def x, toyFunc_def x₀,
    hx₀_coord 0 (by decide), hx₀_coord 1 (by decide), hx₀_coord 2 (by decide),
    hx₀3, hx₀_coord 4 (by decide),
    ← hxy_coord 0 (by decide), ← hxy_coord 1 (by decide),
    ← hxy_coord 2 (by decide), ← hxy_coord 4 (by decide)]; linarith

/-- `toyFunc` is not coordinatewise convex along coordinate `2` on `[0, 1]^5`, witnessed at the
midpoint `199 / 200` of `99 / 100` and `1`. -/
theorem not_isCoordConvexOn_toyFunc_coord2 : ¬ IsCoordConvexOn 2 toyFunc (unitCube 5) := by
  rw [isCoordConvexOn_def]; intro hconv
  let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 99 / 100, 0, 0]
  let y : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 1, 0, 0]
  have hx : x ∈ unitCube 5 :=
    toLp_vec5_mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy : y ∈ unitCube 5 :=
    toLp_vec5_mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcoord : ∀ k : Fin 5, k ≠ 2 → x k = y k := fun k hk ↦ by
    fin_cases k <;> first | rfl | exact False.elim (hk rfl)
  have hmid := hconv hx hy hcoord (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hm_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 ![0, 0, 199 / 200, 0, 0] := by
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases k <;> norm_num [x, y]
  rw [hm_eq, toyFunc_toLp_vec5, toyFunc_toLp_vec5, toyFunc_toLp_vec5] at hmid
  simp only [toyComp1_def, toyComp2_def, toyComp3_def, toyComp4_def, toyComp5_def] at hmid
  norm_num at hmid

/-- `toyFunc` is not coordinatewise convex along coordinate `3` on `[0, 1]^5`, witnessed at the
midpoint `199 / 200` of `99 / 100` and `1`. -/
theorem not_isCoordConvexOn_toyFunc_coord3 : ¬ IsCoordConvexOn 3 toyFunc (unitCube 5) := by
  rw [isCoordConvexOn_def]; intro hconv
  let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 0, 99 / 100, 0]
  let y : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 0, 1, 0]
  have hx : x ∈ unitCube 5 :=
    toLp_vec5_mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy : y ∈ unitCube 5 :=
    toLp_vec5_mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcoord : ∀ k : Fin 5, k ≠ 3 → x k = y k := fun k hk ↦ by
    fin_cases k <;> first | rfl | exact False.elim (hk rfl)
  have hmid := hconv hx hy hcoord (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hm_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 ![0, 0, 0, 199 / 200, 0] := by
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases k <;> norm_num [x, y]
  rw [hm_eq, toyFunc_toLp_vec5, toyFunc_toLp_vec5, toyFunc_toLp_vec5] at hmid
  simp only [toyComp1_def, toyComp2_def, toyComp3_def, toyComp4_def, toyComp5_def] at hmid
  norm_num at hmid

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

/-- No multivariate polynomial model `linearModel w (monomialFeatureMap S)` agrees with `toyFunc`
on the unit cube `[0, 1]^5`, for any finite multi-index set `S`. -/
theorem not_exists_monomialLinearModel_eqOn_toyFunc (S : Finset (Fin 5 → ℕ)) :
    ¬ ∃ w : EuclideanSpace ℝ ↥S,
      Set.EqOn (linearModel w (monomialFeatureMap S)) toyFunc (unitCube 5) := by
  rintro ⟨w, hw⟩
  let slice : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ WithLp.toLp 2 ![0, t, 0, 0, 0]
  let coeffRest : (Fin 5 → ℕ) → ℝ :=
    fun α ↦ (0 : ℝ) ^ (α 0) * (0 : ℝ) ^ (α 2) * (0 : ℝ) ^ (α 3) * (0 : ℝ) ^ (α 4)
  let baseConst : ℝ := toyComp1 0 + toyComp3 0 + toyComp4 0 + toyComp5 0 + 1 / 10
  let P : Polynomial ℝ :=
    (∑ α : ↥S, Polynomial.C (w α * coeffRest α.1) * Polynomial.X ^ (α.1 1)) -
      Polynomial.C baseConst
  refine not_exists_polynomial_eqOn_toyComp2 ⟨P, fun t ht ↦ ?_⟩
  have hslice_mem : slice t ∈ unitCube 5 :=
    toLp_vec5_mem_unitCube (by norm_num) ht (by norm_num) (by norm_num) (by norm_num)
  have heq := hw hslice_mem
  rw [linearModel_apply, PiLp.inner_apply, toyFunc_toLp_vec5] at heq
  have hsum :
      (∑ α : ↥S, inner ℝ (w α) (monomialFeatureMap S (slice t) α)) =
        ∑ α : ↥S, (w α * coeffRest α.1) * t ^ (α.1 1) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [monomialFeatureMap_apply, evalMonomial_def, Fin.prod_univ_five]
    simp only [slice, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, coeffRest]
    ring
  rw [hsum] at heq
  have hPeval : P.eval t =
      (∑ α : ↥S, (w α * coeffRest α.1) * t ^ (α.1 1)) - baseConst := by
    dsimp only [P]
    rw [Polynomial.eval_sub, eval_finset_sum_poly, Polynomial.eval_C]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hPeval]; dsimp only [baseConst]; linarith

/-- The ground-truth benchmark `toyFunc` does not belong to the unconstrained polynomial
hypothesis space `hypothesisSpace Set.univ (anisotropicFeatureMap artificialDeg)`. -/
theorem not_toyFunc_mem_hypothesisSpace :
    toyFunc ∉ hypothesisSpace Set.univ (anisotropicFeatureMap artificialDeg) := by
  rw [mem_hypothesisSpace_iff]; rintro ⟨w, -, hw⟩
  refine not_exists_monomialLinearModel_eqOn_toyFunc (anisotropicMonomials artificialDeg) ⟨w, ?_⟩
  intro x _
  have hwx := congrFun hw x
  rw [linearModel_apply, anisotropicFeatureMap_def, ← linearModel_apply] at hwx
  exact hwx

end BenchmarkParametersAndToyShapes

/-! ### 2. Infeasibility of the Printed Positive Parameter Box `[10⁻⁵, 10⁵]^{136}` -/

section PrintedPositiveBoxInfeasibility

private lemma one_le_artificialDeg (j : Fin 5) : 1 ≤ artificialDeg j := by
  fin_cases j <;> decide

/-- For every parameter vector `w ∈ artificialPrintedParamBox = [10⁻⁵, 10⁵]^{136}`, every
coordinate axis `j : Fin 5`, and every input `x ∈ unitCube 5`, the first partial derivative of
`linearModel w artificialFeatureMap` satisfies `(1 / 100000 : ℝ) ≤ ∂_{x_j} ŷ_w(x)`. -/
theorem partialDeriv_linearModel_ge_printedBox
    {w : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)}
    (hw : w ∈ artificialPrintedParamBox) (j : Fin 5)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ unitCube 5) :
    (1 / 100000 : ℝ) ≤ partialDeriv j (linearModel w artificialFeatureMap) x := by
  have hdiff : DifferentiableAt ℝ artificialFeatureMap x :=
    contDiff_artificialFeatureMap.differentiable (by simp) x
  rw [partialDeriv_linearModel j w hdiff, PiLp.inner_apply]
  let ej : ↥(anisotropicMonomials artificialDeg) :=
    ⟨Pi.single j 1, single_mem_anisotropicMonomials (one_le_artificialDeg j)⟩
  have hterm_nn : ∀ α : ↥(anisotropicMonomials artificialDeg),
      0 ≤ inner ℝ (w α) (partialDeriv j artificialFeatureMap x α) := fun α ↦ by
    have hw_lo : (1 / 100000 : ℝ) ≤ w α := (mem_artificialPrintedParamBox_iff.mp hw α).1
    have hdf_nn : 0 ≤ partialDeriv j artificialFeatureMap x α := by
      rw [partialDeriv_apply, coordBasis_def, fderiv_artificialFeatureMap_apply]
      exact fderiv_evalMonomial_single_nonneg_of_mem_unitCube α.1 j hx
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg hdf_nn (by linarith)
  have hsingle := Finset.single_le_sum (f := fun α ↦
      inner ℝ (w α) (partialDeriv j artificialFeatureMap x α))
    (fun α _ ↦ hterm_nn α) (Finset.mem_univ ej)
  have hej_val : inner ℝ (w ej) (partialDeriv j artificialFeatureMap x ej) = w ej := by
    rw [partialDeriv_apply, coordBasis_def, fderiv_artificialFeatureMap_apply]
    change inner ℝ (w ej)
      (fderiv ℝ (evalMonomial (Pi.single j 1)) x (EuclideanSpace.single j 1)) = w ej
    rw [fderiv_evalMonomial_single_one_single]
    simp only [↓reduceIte, RCLike.inner_apply, conj_trivial, one_mul]
  linarith [(mem_artificialPrintedParamBox_iff.mp hw ej).1]

/-- No parameter vector `w ∈ artificialPrintedParamBox = [10⁻⁵, 10⁵]^{136}` yields a model that
is coordinatewise monotonically decreasing along any axis `j : Fin 5` on `[0, 1]^5`. -/
theorem not_isCoordMonoDecOn_of_mem_artificialPrintedParamBox
    {w : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)}
    (hw : w ∈ artificialPrintedParamBox) (j : Fin 5) :
    ¬ IsCoordMonoDecOn j (linearModel w artificialFeatureMap) (unitCube 5) := by
  intro hdec
  have hle := (isCoordMonoDecOn_linearModel_iff j w (convex_unitCube 5)
    (interior_unitCube_nonempty 5) (contDiff_artificialFeatureMap.of_le le_top)).mp
    hdec 0 (zero_mem_unitCube 5)
  have hdiff0 : DifferentiableAt ℝ artificialFeatureMap 0 :=
    contDiff_artificialFeatureMap.differentiable (by simp) 0
  rw [monoDecConstraint_apply, ← partialDeriv_linearModel j w hdiff0] at hle
  linarith [partialDeriv_linearModel_ge_printedBox hw j (zero_mem_unitCube 5)]

/-- For every dataset `(xData, yData)`, every regularization parameter `lam`, and every constraint
family `g` containing `monoDecConstraint j artificialFeatureMap` at some index `i₀` (in particular
for `j = 1` or `j = 4`), the SIP over `artificialPrintedParamBox` has empty feasible set. -/
theorem feasibleSet_artificialPrintedParamBox_eq_empty_of_monoDec {n : ℕ} {I : Type*}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) (lam : ℝ)
    (g : I → EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg) →
      EuclideanSpace ℝ (Fin 5) → ℝ)
    (i₀ : I) (j : Fin 5) (hi₀ : g i₀ = monoDecConstraint j artificialFeatureMap) :
    (shapeConstrainedSIP artificialPrintedParamBox (unitCube 5) xData yData
      artificialFeatureMap lam g).feasibleSet = ∅ := by
  ext w; simp only [Set.mem_empty_iff_false, iff_false]; intro hw
  rw [mem_feasibleSet_shapeConstrainedSIP_iff] at hw
  have h0 := hw.2 i₀ 0 (zero_mem_unitCube 5)
  have hdiff0 : DifferentiableAt ℝ artificialFeatureMap 0 :=
    contDiff_artificialFeatureMap.differentiable (by simp) 0
  rw [hi₀, monoDecConstraint_apply, ← partialDeriv_linearModel j w hdiff0] at h0
  linarith [partialDeriv_linearModel_ge_printedBox hw.1 j (zero_mem_unitCube 5)]

end PrintedPositiveBoxInfeasibility

/-! ### 3. Repaired Symmetric Parameter Box `[-10⁵, 10⁵]^{136}` SIASCOR Problem -/

section RepairedSymmetricBoxSIP

/-- The seven local bound and coordinate-derivative shape constraints satisfied by `toyFunc` on
`unitCube 5`: lower bound `87 / 1000`, upper bound `4 / 5`, coordinate increasingness in `0`,
coordinate decreasingness and convexity in `1`, and coordinate decreasingness and convexity in
`4`. -/
noncomputable def artificialLocalConstraints (i : Fin 7)
    (w : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))
    (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  if i = 0 then lowerBoundConstraint (87 / 1000) artificialFeatureMap w x
  else if i = 1 then upperBoundConstraint (4 / 5) artificialFeatureMap w x
  else if i = 2 then monoIncConstraint 0 artificialFeatureMap w x
  else if i = 3 then monoDecConstraint 1 artificialFeatureMap w x
  else if i = 4 then coordConvexConstraint 1 artificialFeatureMap w x
  else if i = 5 then monoDecConstraint 4 artificialFeatureMap w x
  else coordConvexConstraint 4 artificialFeatureMap w x

theorem artificialLocalConstraints_def :
    artificialLocalConstraints = fun i w x ↦
      if i = 0 then lowerBoundConstraint (87 / 1000) artificialFeatureMap w x
      else if i = 1 then upperBoundConstraint (4 / 5) artificialFeatureMap w x
      else if i = 2 then monoIncConstraint 0 artificialFeatureMap w x
      else if i = 3 then monoDecConstraint 1 artificialFeatureMap w x
      else if i = 4 then coordConvexConstraint 1 artificialFeatureMap w x
      else if i = 5 then monoDecConstraint 4 artificialFeatureMap w x
      else coordConvexConstraint 4 artificialFeatureMap w x := rfl

@[simp, grind =]
theorem artificialLocalConstraints_apply (i : Fin 7)
    (w : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))
    (x : EuclideanSpace ℝ (Fin 5)) :
    artificialLocalConstraints i w x =
      if i = 0 then lowerBoundConstraint (87 / 1000) artificialFeatureMap w x
      else if i = 1 then upperBoundConstraint (4 / 5) artificialFeatureMap w x
      else if i = 2 then monoIncConstraint 0 artificialFeatureMap w x
      else if i = 3 then monoDecConstraint 1 artificialFeatureMap w x
      else if i = 4 then coordConvexConstraint 1 artificialFeatureMap w x
      else if i = 5 then monoDecConstraint 4 artificialFeatureMap w x
      else coordConvexConstraint 4 artificialFeatureMap w x := rfl

/-- On the literally printed positive box `artificialPrintedParamBox`, imposing
`artificialLocalConstraints` yields an empty feasible set for any dataset `(xData, yData)`. -/
theorem feasibleSet_artificialPrintedParamBox_localConstraints_eq_empty {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (shapeConstrainedSIP artificialPrintedParamBox (unitCube 5) xData yData
      artificialFeatureMap artificialLam artificialLocalConstraints).feasibleSet = ∅ :=
  feasibleSet_artificialPrintedParamBox_eq_empty_of_monoDec xData yData artificialLam
    artificialLocalConstraints 3 1 (by ext w x; simp only [artificialLocalConstraints_apply,
      Fin.reduceEq, ↓reduceIte])

/-- The repaired symmetric-box SIASCOR semi-infinite program on `artificialParamBox` and
`unitCube 5` with `artificialFeatureMap`, `artificialLam`, and `artificialLocalConstraints`. -/
noncomputable def artificialSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    Optimization.SemiInfiniteProgram
      (EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))
      (Fin 7 × EuclideanSpace ℝ (Fin 5)) :=
  shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
    artificialFeatureMap artificialLam artificialLocalConstraints

theorem artificialSIP_def {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    artificialSIP xData yData =
      shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
        artificialFeatureMap artificialLam artificialLocalConstraints := rfl

@[simp, grind =]
theorem artificialSIP_baseSet {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (artificialSIP xData yData).baseSet = artificialParamBox := rfl

@[simp, grind =]
theorem artificialSIP_indexSet {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (artificialSIP xData yData).indexSet = Set.univ ×ˢ unitCube 5 := rfl

@[simp, grind =]
theorem artificialSIP_obj {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (artificialSIP xData yData).obj =
      ridgeObj xData yData artificialFeatureMap artificialLam := rfl

@[simp, grind =]
theorem artificialSIP_constraint {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    (w : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))
    (p : Fin 7 × EuclideanSpace ℝ (Fin 5)) :
    (artificialSIP xData yData).constraint w p = artificialLocalConstraints p.1 w p.2 := rfl

private lemma inner_single_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι) (v : EuclideanSpace ℝ ι) :
    inner ℝ (EuclideanSpace.single α (1 : ℝ)) v = v α := by
  rw [PiLp.inner_apply]
  simp only [PiLp.single_apply, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma abs_single_one_apply_le {ι : Type*} [DecidableEq ι] (β α : ι) :
    |(EuclideanSpace.single β (1 : ℝ) : EuclideanSpace ℝ ι) α| ≤ 1 := by
  simp only [PiLp.single_apply]; split_ifs <;> norm_num

/-- Concrete Slater strictly feasible parameter vector representing the quadratic polynomial
`0.5 + 0.05 x_0 - 0.1 x_1 + 0.025 x_1^2 - 0.1 x_4 + 0.025 x_4^2` in `artificialParamBox`. -/
noncomputable def artificialStrictWitness :
    EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg) :=
  (1 / 2 : ℝ) • EuclideanSpace.single
      ⟨0, zero_mem_anisotropicMonomials artificialDeg⟩ 1 +
  (1 / 20 : ℝ) • EuclideanSpace.single
      ⟨Pi.single 0 1, single_mem_anisotropicMonomials (by decide)⟩ 1 +
  (-1 / 10 : ℝ) • EuclideanSpace.single
      ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩ 1 +
  (1 / 40 : ℝ) • EuclideanSpace.single
      ⟨Pi.single 1 2, two_single_mem_anisotropicMonomials (by decide)⟩ 1 +
  (-1 / 10 : ℝ) • EuclideanSpace.single
      ⟨Pi.single 4 1, single_mem_anisotropicMonomials (by decide)⟩ 1 +
  (1 / 40 : ℝ) • EuclideanSpace.single
      ⟨Pi.single 4 2, two_single_mem_anisotropicMonomials (by decide)⟩ 1

theorem artificialStrictWitness_def :
    artificialStrictWitness =
      (1 / 2 : ℝ) • EuclideanSpace.single
          ⟨0, zero_mem_anisotropicMonomials artificialDeg⟩ 1 +
      (1 / 20 : ℝ) • EuclideanSpace.single
          ⟨Pi.single 0 1, single_mem_anisotropicMonomials (by decide)⟩ 1 +
      (-1 / 10 : ℝ) • EuclideanSpace.single
          ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩ 1 +
      (1 / 40 : ℝ) • EuclideanSpace.single
          ⟨Pi.single 1 2, two_single_mem_anisotropicMonomials (by decide)⟩ 1 +
      (-1 / 10 : ℝ) • EuclideanSpace.single
          ⟨Pi.single 4 1, single_mem_anisotropicMonomials (by decide)⟩ 1 +
      (1 / 40 : ℝ) • EuclideanSpace.single
          ⟨Pi.single 4 2, two_single_mem_anisotropicMonomials (by decide)⟩ 1 := rfl

/-- Exact polynomial evaluation of `linearModel artificialStrictWitness artificialFeatureMap`. -/
@[grind =]
theorem linearModel_artificialStrictWitness (x : EuclideanSpace ℝ (Fin 5)) :
    linearModel artificialStrictWitness artificialFeatureMap x =
      1 / 2 + (1 / 20) * x 0 - (1 / 10) * x 1 + (1 / 40) * (x 1) ^ 2 -
        (1 / 10) * x 4 + (1 / 40) * (x 4) ^ 2 := by
  rw [linearModel_apply, artificialStrictWitness_def]
  simp only [inner_add_left, real_inner_smul_left, inner_single_one_left,
    artificialFeatureMap_apply, evalMonomial_zero, evalMonomial_single]; ring

/-- `artificialStrictWitness` lies in `artificialParamBox = [-10⁵, 10⁵]^{136}`. -/
theorem artificialStrictWitness_mem_artificialParamBox :
    artificialStrictWitness ∈ artificialParamBox := by
  rw [mem_artificialParamBox_iff]; intro α
  have hb0 := abs_single_one_apply_le ⟨0, zero_mem_anisotropicMonomials artificialDeg⟩ α
  have hb1 := abs_single_one_apply_le
    ⟨Pi.single 0 1, single_mem_anisotropicMonomials (d := 5) (deg := artificialDeg) (by decide)⟩ α
  have hb2 := abs_single_one_apply_le
    ⟨Pi.single 1 1, single_mem_anisotropicMonomials (d := 5) (deg := artificialDeg) (by decide)⟩ α
  have hb3 := abs_single_one_apply_le
    ⟨Pi.single 1 2,
      two_single_mem_anisotropicMonomials (d := 5) (deg := artificialDeg) (by decide)⟩ α
  have hb4 := abs_single_one_apply_le
    ⟨Pi.single 4 1, single_mem_anisotropicMonomials (d := 5) (deg := artificialDeg) (by decide)⟩ α
  have hb5 := abs_single_one_apply_le
    ⟨Pi.single 4 2,
      two_single_mem_anisotropicMonomials (d := 5) (deg := artificialDeg) (by decide)⟩ α
  rw [artificialStrictWitness_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [Set.mem_Icc]
  refine ⟨?_, ?_⟩ <;>
    linarith [abs_le.mp hb0, abs_le.mp hb1, abs_le.mp hb2,
      abs_le.mp hb3, abs_le.mp hb4, abs_le.mp hb5]

private lemma inner_artificialStrictWitness_partialDeriv (j : Fin 5)
    (x : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ artificialStrictWitness (partialDeriv j artificialFeatureMap x) =
      (1 / 20) * (if (0 : Fin 5) = j then 1 else 0) +
      (-1 / 10) * (if (1 : Fin 5) = j then 1 else 0) +
      (1 / 40) * (if (1 : Fin 5) = j then 2 * x j else 0) +
      (-1 / 10) * (if (4 : Fin 5) = j then 1 else 0) +
      (1 / 40) * (if (4 : Fin 5) = j then 2 * x j else 0) := by
  rw [artificialStrictWitness_def]
  simp only [inner_add_left, real_inner_smul_left, inner_single_one_left,
    partialDeriv_apply, coordBasis_def, fderiv_artificialFeatureMap_apply,
    fderiv_evalMonomial_zero_single, fderiv_evalMonomial_single_one_single,
    fderiv_evalMonomial_single_two_single]; ring

private lemma inner_artificialStrictWitness_partialDeriv2 (j : Fin 5)
    (x : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ artificialStrictWitness (partialDeriv2 j artificialFeatureMap x) =
      (1 / 40) * (if (1 : Fin 5) = j then 2 else 0) +
      (1 / 40) * (if (4 : Fin 5) = j then 2 else 0) := by
  rw [artificialStrictWitness_def, partialDeriv2_apply, partialDeriv_apply,
    partialDeriv_def j artificialFeatureMap, coordBasis_def]
  simp only [inner_add_left, real_inner_smul_left, inner_single_one_left,
    second_fderiv_artificialFeatureMap_apply,
    second_fderiv_evalMonomial_zero_single, second_fderiv_evalMonomial_single_one_single,
    second_fderiv_evalMonomial_single_two_single]; ring

/-- Pointwise bounds `3 / 10 ≤ ŷ_{artificialStrictWitness}(x) ≤ 11 / 20` on `unitCube 5`. -/
theorem linearModel_artificialStrictWitness_bounds {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ unitCube 5) :
    (3 / 10 : ℝ) ≤ linearModel artificialStrictWitness artificialFeatureMap x ∧
      linearModel artificialStrictWitness artificialFeatureMap x ≤ 11 / 20 := by
  have hx0 := mem_unitCube_iff.mp hx 0
  have hx1 := mem_unitCube_iff.mp hx 1
  have hx4 := mem_unitCube_iff.mp hx 4
  have hq1_le : -(1 / 10) * x 1 + (1 / 40) * (x 1) ^ 2 ≤ 0 := by
    have : -(1 / 10) * x 1 + (1 / 40) * (x 1) ^ 2 = (1 / 40) * x 1 * (x 1 - 4) := by ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx1.1]) (by linarith [hx1.2])
  have hq4_le : -(1 / 10) * x 4 + (1 / 40) * (x 4) ^ 2 ≤ 0 := by
    have : -(1 / 10) * x 4 + (1 / 40) * (x 4) ^ 2 = (1 / 40) * x 4 * (x 4 - 4) := by ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx4.1]) (by linarith [hx4.2])
  rw [linearModel_artificialStrictWitness]
  exact ⟨by linarith [hx0.1, hx1.2, hx4.2, sq_nonneg (x 1), sq_nonneg (x 4)], by linarith [hx0.2]⟩

/-- Slater strict feasibility of `artificialStrictWitness` for `artificialSIP xData yData` on
any dataset `(xData, yData)`. -/
theorem isStrictlyFeasible_artificialStrictWitness {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    IsStrictlyFeasible (artificialSIP xData yData) artificialStrictWitness := by
  rw [artificialSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff]
  refine ⟨artificialStrictWitness_mem_artificialParamBox, fun i x hx ↦ ?_⟩
  have hbounds := linearModel_artificialStrictWitness_bounds hx
  have hx1 := mem_unitCube_iff.mp hx 1
  have hx4 := mem_unitCube_iff.mp hx 4
  fin_cases i
  · change artificialLocalConstraints 0 artificialStrictWitness x < 0
    rw [artificialLocalConstraints_apply]; simp only [↓reduceIte, lowerBoundConstraint_apply]
    linarith [hbounds.1]
  · change artificialLocalConstraints 1 artificialStrictWitness x < 0
    rw [artificialLocalConstraints_apply]
    simp only [Fin.reduceEq, ↓reduceIte, upperBoundConstraint_apply]; linarith [hbounds.2]
  · change artificialLocalConstraints 2 artificialStrictWitness x < 0
    rw [artificialLocalConstraints_apply]
    simp only [Fin.reduceEq, ↓reduceIte, monoIncConstraint_apply,
      inner_artificialStrictWitness_partialDeriv]; norm_num
  · change artificialLocalConstraints 3 artificialStrictWitness x < 0
    rw [artificialLocalConstraints_apply]
    simp only [Fin.reduceEq, ↓reduceIte, monoDecConstraint_apply,
      inner_artificialStrictWitness_partialDeriv]; linarith [hx1.2]
  · change artificialLocalConstraints 4 artificialStrictWitness x < 0
    rw [artificialLocalConstraints_apply]
    simp only [Fin.reduceEq, ↓reduceIte, coordConvexConstraint_apply,
      inner_artificialStrictWitness_partialDeriv2]; norm_num
  · change artificialLocalConstraints 5 artificialStrictWitness x < 0
    rw [artificialLocalConstraints_apply]
    simp only [Fin.reduceEq, ↓reduceIte, monoDecConstraint_apply,
      inner_artificialStrictWitness_partialDeriv]; linarith [hx4.2]
  · change artificialLocalConstraints 6 artificialStrictWitness x < 0
    rw [artificialLocalConstraints_apply]
    simp only [Fin.reduceEq, ↓reduceIte, coordConvexConstraint_apply,
      inner_artificialStrictWitness_partialDeriv2]; norm_num

private noncomputable def artificialLocalPsi (i : Fin 7) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg) :=
  if i = 0 then -artificialFeatureMap x
  else if i = 1 then artificialFeatureMap x
  else if i = 2 then -partialDeriv 0 artificialFeatureMap x
  else if i = 3 then partialDeriv 1 artificialFeatureMap x
  else if i = 4 then -partialDeriv2 1 artificialFeatureMap x
  else if i = 5 then partialDeriv 4 artificialFeatureMap x
  else -partialDeriv2 4 artificialFeatureMap x

private noncomputable def artificialLocalOffset (i : Fin 7) : EuclideanSpace ℝ (Fin 5) → ℝ :=
  if i = 0 then fun _ ↦ 87 / 1000
  else if i = 1 then fun _ ↦ -(4 / 5)
  else 0

private lemma artificialLocalConstraints_eq_affine (i : Fin 7) :
    artificialLocalConstraints i =
      affineParamConstraint (artificialLocalPsi i) (artificialLocalOffset i) := by
  ext w x; fin_cases i
  · change artificialLocalConstraints 0 w x =
      affineParamConstraint (artificialLocalPsi 0) (artificialLocalOffset 0) w x
    simp only [artificialLocalConstraints_apply, artificialLocalPsi, artificialLocalOffset,
      ↓reduceIte, affineParamConstraint_apply, lowerBoundConstraint_apply, linearModel_apply,
      inner_neg_right, sub_eq_add_neg, add_comm]
  · change artificialLocalConstraints 1 w x =
      affineParamConstraint (artificialLocalPsi 1) (artificialLocalOffset 1) w x
    simp only [artificialLocalConstraints_apply, artificialLocalPsi, artificialLocalOffset,
      Fin.reduceEq, ↓reduceIte, affineParamConstraint_apply, upperBoundConstraint_apply,
      linearModel_apply, sub_eq_add_neg]
  · change artificialLocalConstraints 2 w x =
      affineParamConstraint (artificialLocalPsi 2) (artificialLocalOffset 2) w x
    simp only [artificialLocalConstraints_apply, artificialLocalPsi, artificialLocalOffset,
      Fin.reduceEq, ↓reduceIte, affineParamConstraint_apply, monoIncConstraint_apply,
      inner_neg_right, Pi.zero_apply, add_zero]
  · change artificialLocalConstraints 3 w x =
      affineParamConstraint (artificialLocalPsi 3) (artificialLocalOffset 3) w x
    simp only [artificialLocalConstraints_apply, artificialLocalPsi, artificialLocalOffset,
      Fin.reduceEq, ↓reduceIte, affineParamConstraint_apply, monoDecConstraint_apply,
      Pi.zero_apply, add_zero]
  · change artificialLocalConstraints 4 w x =
      affineParamConstraint (artificialLocalPsi 4) (artificialLocalOffset 4) w x
    simp only [artificialLocalConstraints_apply, artificialLocalPsi, artificialLocalOffset,
      Fin.reduceEq, ↓reduceIte, affineParamConstraint_apply, coordConvexConstraint_apply,
      inner_neg_right, Pi.zero_apply, add_zero]
  · change artificialLocalConstraints 5 w x =
      affineParamConstraint (artificialLocalPsi 5) (artificialLocalOffset 5) w x
    simp only [artificialLocalConstraints_apply, artificialLocalPsi, artificialLocalOffset,
      Fin.reduceEq, ↓reduceIte, affineParamConstraint_apply, monoDecConstraint_apply,
      Pi.zero_apply, add_zero]
  · change artificialLocalConstraints 6 w x =
      affineParamConstraint (artificialLocalPsi 6) (artificialLocalOffset 6) w x
    simp only [artificialLocalConstraints_apply, artificialLocalPsi, artificialLocalOffset,
      Fin.reduceEq, ↓reduceIte, affineParamConstraint_apply, coordConvexConstraint_apply,
      inner_neg_right, Pi.zero_apply, add_zero]

private lemma continuous_artificialLocalPsi (i : Fin 7) : Continuous (artificialLocalPsi i) := by
  have hc1 : ContDiff ℝ 1 artificialFeatureMap := contDiff_artificialFeatureMap.of_le le_top
  have hc2 : ContDiff ℝ 2 artificialFeatureMap := contDiff_artificialFeatureMap.of_le le_top
  fin_cases i
  · change Continuous (fun x ↦ -artificialFeatureMap x)
    exact contDiff_artificialFeatureMap.continuous.neg
  · change Continuous artificialFeatureMap; exact contDiff_artificialFeatureMap.continuous
  · change Continuous (fun x ↦ -partialDeriv 0 artificialFeatureMap x)
    exact (continuous_partialDeriv 0 hc1).neg
  · change Continuous (partialDeriv 1 artificialFeatureMap); exact continuous_partialDeriv 1 hc1
  · change Continuous (fun x ↦ -partialDeriv2 1 artificialFeatureMap x)
    exact (continuous_partialDeriv2 1 hc2).neg
  · change Continuous (partialDeriv 4 artificialFeatureMap); exact continuous_partialDeriv 4 hc1
  · change Continuous (fun x ↦ -partialDeriv2 4 artificialFeatureMap x)
    exact (continuous_partialDeriv2 4 hc2).neg

private lemma continuous_artificialLocalOffset (i : Fin 7) :
    Continuous (artificialLocalOffset i) := by fin_cases i <;> exact continuous_const

private lemma continuousOn_artificialLocalConstraints_prod {W : Set
    (EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))} (i : Fin 7) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg) ×
        EuclideanSpace ℝ (Fin 5) ↦ artificialLocalConstraints i p.1 p.2)
      (W ×ˢ unitCube 5) := by
  rw [artificialLocalConstraints_eq_affine i]
  exact continuousOn_affineParamConstraint_prod
    (continuous_artificialLocalPsi i).continuousOn
    (continuous_artificialLocalOffset i).continuousOn

private lemma convexOn_artificialLocalConstraints (i : Fin 7) (x : EuclideanSpace ℝ (Fin 5)) :
    ConvexOn ℝ artificialParamBox (fun w ↦ artificialLocalConstraints i w x) := by
  rw [artificialLocalConstraints_eq_affine i]
  exact convexOn_affineParamConstraint convex_artificialParamBox
    (artificialLocalPsi i) (artificialLocalOffset i) x

/-- Exact equivalence between SIP feasibility in `artificialSIP xData yData` and membership in
`artificialParamBox` together with all seven qualitative shape properties on `unitCube 5`. -/
theorem mem_feasibleSet_artificialSIP_iff_shapes {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    (w : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)) :
    w ∈ (artificialSIP xData yData).feasibleSet ↔
      w ∈ artificialParamBox ∧
      IsLowerBoundedOn (87 / 1000) (linearModel w artificialFeatureMap) (unitCube 5) ∧
      IsUpperBoundedOn (4 / 5) (linearModel w artificialFeatureMap) (unitCube 5) ∧
      IsCoordMonoIncOn 0 (linearModel w artificialFeatureMap) (unitCube 5) ∧
      IsCoordMonoDecOn 1 (linearModel w artificialFeatureMap) (unitCube 5) ∧
      IsCoordConvexOn 1 (linearModel w artificialFeatureMap) (unitCube 5) ∧
      IsCoordMonoDecOn 4 (linearModel w artificialFeatureMap) (unitCube 5) ∧
      IsCoordConvexOn 4 (linearModel w artificialFeatureMap) (unitCube 5) := by
  have hc1 : ContDiff ℝ 1 artificialFeatureMap := contDiff_artificialFeatureMap.of_le le_top
  have hc2 : ContDiff ℝ 2 artificialFeatureMap := contDiff_artificialFeatureMap.of_le le_top
  have hconvX := convex_unitCube 5; have hintX := interior_unitCube_nonempty 5
  rw [artificialSIP_def, mem_feasibleSet_shapeConstrainedSIP_iff,
    isLowerBoundedOn_linearModel_iff, isUpperBoundedOn_linearModel_iff,
    isCoordMonoIncOn_linearModel_iff 0 w hconvX hintX hc1,
    isCoordMonoDecOn_linearModel_iff 1 w hconvX hintX hc1,
    isCoordConvexOn_linearModel_iff 1 w hconvX hintX hc2,
    isCoordMonoDecOn_linearModel_iff 4 w hconvX hintX hc1,
    isCoordConvexOn_linearModel_iff 4 w hconvX hintX hc2]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun x hx ↦ h 0 x hx, fun x hx ↦ h 1 x hx,
      fun x hx ↦ h 2 x hx, fun x hx ↦ h 3 x hx, fun x hx ↦ h 4 x hx, fun x hx ↦ h 5 x hx,
      fun x hx ↦ h 6 x hx⟩, fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i x hx ↦ ?_⟩
  fin_cases i
  · exact h0 x hx
  · exact h1 x hx
  · exact h2 x hx
  · exact h3 x hx
  · exact h4 x hx
  · exact h5 x hx
  · exact h6 x hx

/-- Existence, uniqueness, and full seven-constraint shape compliance of the optimal SIASCOR
solution on the symmetric box `artificialParamBox` for every dataset `(xData, yData)`. -/
theorem existsUnique_isOptimal_artificialSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (∃! wStar, (artificialSIP xData yData).IsOptimal wStar) ∧
      ∀ wStar, (artificialSIP xData yData).IsOptimal wStar →
        wStar ∈ artificialParamBox ∧
        IsLowerBoundedOn (87 / 1000) (linearModel wStar artificialFeatureMap) (unitCube 5) ∧
        IsUpperBoundedOn (4 / 5) (linearModel wStar artificialFeatureMap) (unitCube 5) ∧
        IsCoordMonoIncOn 0 (linearModel wStar artificialFeatureMap) (unitCube 5) ∧
        IsCoordMonoDecOn 1 (linearModel wStar artificialFeatureMap) (unitCube 5) ∧
        IsCoordConvexOn 1 (linearModel wStar artificialFeatureMap) (unitCube 5) ∧
        IsCoordMonoDecOn 4 (linearModel wStar artificialFeatureMap) (unitCube 5) ∧
        IsCoordConvexOn 4 (linearModel wStar artificialFeatureMap) (unitCube 5) := by
  have hstrict := isStrictlyFeasible_artificialStrictWitness xData yData
  rw [artificialSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff] at hstrict
  have hex : ∃! wStar, (artificialSIP xData yData).IsOptimal wStar := by
    rw [artificialSIP_def]
    exact existsUnique_isOptimal_shapeConstrainedSIP xData yData artificialFeatureMap
      isCompact_artificialParamBox convex_artificialParamBox artificialLam_pos
      (fun i x _ ↦ by
        rw [artificialLocalConstraints_eq_affine i]
        exact (continuous_affineParamConstraint_param _ _ x).continuousOn)
      (fun i x _ ↦ convexOn_artificialLocalConstraints i x)
      ⟨artificialStrictWitness, hstrict.1, fun i x hx ↦ (hstrict.2 i x hx).le⟩
  exact ⟨hex, fun wStar hwStar ↦
    (mem_feasibleSet_artificialSIP_iff_shapes xData yData wStar).mp hwStar.1⟩

/-- Adaptive feasible-point finite-discretization theorem for `artificialSIP xData yData` at
precision `artificialDelta = 10⁻⁵`: there exist a tightening margin `0 < τ`, a finite subset
`S ⊆ unitCube 5`, and a unique optimal parameter `wHat` of the `τ`-tightened SIP on `S` such that
`wHat` is globally feasible on all of `unitCube 5` and `artificialDelta`-optimal. -/
theorem artificial_approx_optimal_discretization {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    ∃ (τ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 5)))
      (wHat : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)),
      0 < τ ∧ (↑S : Set (EuclideanSpace ℝ (Fin 5))) ⊆ unitCube 5 ∧
      (∀ w, (shapeConstrainedSIP artificialParamBox (↑S) xData yData artificialFeatureMap
        artificialLam (tightenShapeConstraint τ artificialLocalConstraints)).IsOptimal w ↔
          w = wHat) ∧
      wHat ∈ (artificialSIP xData yData).feasibleSet ∧
      ∀ w ∈ (artificialSIP xData yData).feasibleSet,
        ridgeObj xData yData artificialFeatureMap artificialLam wHat ≤
          ridgeObj xData yData artificialFeatureMap artificialLam w + artificialDelta := by
  have hstrict := isStrictlyFeasible_artificialStrictWitness xData yData
  rw [artificialSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff] at hstrict
  rw [artificialSIP_def]
  exact exists_finite_tightened_feasible_approx_optimal xData yData artificialFeatureMap
    isCompact_artificialParamBox convex_artificialParamBox (isCompact_unitCube 5)
    (nonempty_unitCube 5) artificialLam_pos
    (fun i ↦ continuousOn_artificialLocalConstraints_prod i)
    (fun i x _ ↦ convexOn_artificialLocalConstraints i x)
    ⟨artificialStrictWitness, hstrict.1, hstrict.2⟩ artificialDelta_pos

/-- Affine-in-parameters coordinate rebound constraint along axis `j` with rebound ratio `r` and
forward step fraction `s ∈ [0, 1]`, encoding
`ŷ_w(x + s(1 - x_j) e_j) - (1 - r) ŷ_w(x) - r ŷ_w(x - x_j e_j) ≤ 0`. -/
noncomputable def coordReboundConstraint {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (r s : ℝ) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  affineParamConstraint
    (fun z ↦ φ (z + (s * (1 - z j)) • coordBasis d j) - (1 - r) • φ z -
      r • φ (z - z j • coordBasis d j)) 0 w x

theorem coordReboundConstraint_def {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (r s : ℝ) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι) :
    coordReboundConstraint j r s φ =
      affineParamConstraint
        (fun z ↦ φ (z + (s * (1 - z j)) • coordBasis d j) - (1 - r) • φ z -
          r • φ (z - z j • coordBasis d j)) 0 := rfl

@[simp, grind =]
theorem coordReboundConstraint_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin d) (r s : ℝ) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin d)) :
    coordReboundConstraint j r s φ w x =
      linearModel w φ (x + (s * (1 - x j)) • coordBasis d j) -
        (1 - r) * linearModel w φ x -
        r * linearModel w φ (x - x j • coordBasis d j) := by
  simp only [coordReboundConstraint_def, affineParamConstraint_apply, Pi.zero_apply, add_zero,
    linearModel_apply, inner_sub_right, real_inner_smul_right]

/-- `artificialStrictWitness` satisfies `coordReboundConstraint` identically (`= 0`) along
coordinate `2` for every rebound ratio `r`, step `s`, and `x ∈ ℝ^5`. -/
theorem coordReboundConstraint_artificialStrictWitness_coord2 (r s : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    coordReboundConstraint 2 r s artificialFeatureMap artificialStrictWitness x = 0 := by
  rw [coordReboundConstraint_apply]
  simp only [linearModel_artificialStrictWitness, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, coordBasis_apply, Fin.reduceEq, ↓reduceIte, mul_zero,
    add_zero, sub_zero]; ring

/-- `artificialStrictWitness` satisfies `coordReboundConstraint` identically (`= 0`) along
coordinate `3` for every rebound ratio `r`, step `s`, and `x ∈ ℝ^5`. -/
theorem coordReboundConstraint_artificialStrictWitness_coord3 (r s : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    coordReboundConstraint 3 r s artificialFeatureMap artificialStrictWitness x = 0 := by
  rw [coordReboundConstraint_apply]
  simp only [linearModel_artificialStrictWitness, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, coordBasis_apply, Fin.reduceEq, ↓reduceIte, mul_zero,
    add_zero, sub_zero]; ring

/-- Existence and uniqueness of the optimal parameter vector on `artificialParamBox` and
`unitCube 5` for any feasible affine-in-parameters shape constraint family (covering both
`artificialLam` and `artificialSiamorLam`, and arbitrary combinations of local and rebound
constraints). -/
theorem existsUnique_isOptimal_artificialGeneralSIP {n : ℕ} {I : Type*}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ψ : I → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))
    (c : I → EuclideanSpace ℝ (Fin 5) → ℝ)
    (hfeas : ∃ w ∈ artificialParamBox, ∀ i : I, ∀ x ∈ unitCube 5,
      affineParamConstraint (ψ i) (c i) w x ≤ 0) :
    ∃! wStar, (shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
      artificialFeatureMap lam (fun i ↦ affineParamConstraint (ψ i) (c i))).IsOptimal wStar :=
  existsUnique_isOptimal_affineShapeSIP xData yData artificialFeatureMap ψ c
    isCompact_artificialParamBox convex_artificialParamBox hlam hfeas

/-- Uniform `ε`-relaxation stability for any feasible affine-in-parameters shape SIP on
`artificialParamBox` and `unitCube 5`: every feasible parameter becomes strictly feasible for
`ε > 0`, every `ε ≥ 0` admits a unique relaxed optimal solution, and as `εSeq k → 0`
(`εSeq k ≥ 0`) the relaxed optimal solutions and values converge to `wStar`. -/
theorem artificialGeneralSIP_relaxConstraint_strictlyFeasible_and_tendsto {n : ℕ} {I : Type*}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ψ : I → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))
    (c : I → EuclideanSpace ℝ (Fin 5) → ℝ)
    {w₀ wStar : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)}
    (hw₀ : w₀ ∈ (shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
      artificialFeatureMap lam (fun i ↦ affineParamConstraint (ψ i) (c i))).feasibleSet)
    (hwStar : (shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
      artificialFeatureMap lam (fun i ↦ affineParamConstraint (ψ i) (c i))).IsOptimal wStar) :
    (∀ {ε : ℝ}, 0 < ε →
      IsStrictlyFeasible (shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
        artificialFeatureMap lam
        (relaxConstraint ε (fun i ↦ affineParamConstraint (ψ i) (c i)))) w₀) ∧
    (∀ {ε : ℝ}, 0 ≤ ε →
      ∃! wEps, (shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
        artificialFeatureMap lam
        (relaxConstraint ε (fun i ↦ affineParamConstraint (ψ i) (c i)))).IsOptimal wEps) ∧
    (∀ {εSeq : ℕ → ℝ} {wSeq : ℕ → EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)},
      (∀ k, 0 ≤ εSeq k) → Tendsto εSeq atTop (𝓝 0) →
      (∀ k, (shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
        artificialFeatureMap lam
        (relaxConstraint (εSeq k) (fun i ↦ affineParamConstraint (ψ i) (c i)))).IsOptimal
          (wSeq k)) →
      Tendsto wSeq atTop (𝓝 wStar) ∧
        Tendsto (fun k ↦ ridgeObj xData yData artificialFeatureMap lam (wSeq k)) atTop
          (𝓝 (ridgeObj xData yData artificialFeatureMap lam wStar))) := by
  let g : I → EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg) →
      EuclideanSpace ℝ (Fin 5) → ℝ := fun i ↦ affineParamConstraint (ψ i) (c i)
  have hg_cont : ∀ i : I, ∀ x ∈ unitCube 5, ContinuousOn (fun w ↦ g i w x) artificialParamBox :=
    fun i x _ ↦ (continuous_affineParamConstraint_param (ψ i) (c i) x).continuousOn
  have hg_conv : ∀ i : I, ∀ x ∈ unitCube 5, ConvexOn ℝ artificialParamBox (fun w ↦ g i w x) :=
    fun i x _ ↦ convexOn_affineParamConstraint convex_artificialParamBox (ψ i) (c i) x
  have hfeas₀ := mem_feasibleSet_shapeConstrainedSIP_iff.mp hw₀
  refine ⟨fun hε ↦ isStrictlyFeasible_relaxConstraint_of_feasible hw₀ hε,
    fun hε ↦ existsUnique_isOptimal_relaxConstraint xData yData artificialFeatureMap
      isCompact_artificialParamBox convex_artificialParamBox hlam hε hg_cont hg_conv
      ⟨w₀, hfeas₀.1, hfeas₀.2⟩,
    fun hε_nn hε_lim hwSeq ↦
      tendsto_relaxConstraint_optimal isCompact_artificialParamBox convex_artificialParamBox
        hlam hg_cont hg_conv hwStar hε_nn hε_lim hwSeq⟩

end RepairedSymmetricBoxSIP

/-! ### 4. Unconstrained Ridge vs. SIASCOR and Cross-Validation vs. Generalization Separation -/

section RidgeComparisonAndCVSeparation

/-- Unconstrained ridge regression problem (`I = PEmpty`) on `artificialParamBox` with
`artificialFeatureMap` and `artificialLam`. -/
noncomputable def artificialRidgeSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    Optimization.SemiInfiniteProgram
      (EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))
      (PEmpty × EuclideanSpace ℝ (Fin 5)) :=
  shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
    artificialFeatureMap artificialLam (fun i : PEmpty ↦ PEmpty.elim i)

theorem artificialRidgeSIP_def {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    artificialRidgeSIP xData yData =
      shapeConstrainedSIP artificialParamBox (unitCube 5) xData yData
        artificialFeatureMap artificialLam (fun i : PEmpty ↦ PEmpty.elim i) := rfl

@[simp, grind =]
theorem artificialRidgeSIP_baseSet {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (artificialRidgeSIP xData yData).baseSet = artificialParamBox := rfl

@[simp, grind =]
theorem artificialRidgeSIP_obj {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (artificialRidgeSIP xData yData).obj =
      ridgeObj xData yData artificialFeatureMap artificialLam := rfl

@[simp, grind =]
theorem feasibleSet_artificialRidgeSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (artificialRidgeSIP xData yData).feasibleSet = artificialParamBox := by
  ext w; rw [artificialRidgeSIP_def, mem_feasibleSet_shapeConstrainedSIP_iff]
  exact ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, fun i ↦ PEmpty.elim i⟩⟩

/-- Existence and uniqueness of the unconstrained ridge optimal parameter on `artificialParamBox`
for every dataset `(xData, yData)`. -/
theorem existsUnique_isOptimal_artificialRidgeSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    ∃! wRidge, (artificialRidgeSIP xData yData).IsOptimal wRidge :=
  existsUnique_isOptimal_unconstrainedRidge xData yData artificialFeatureMap
    isCompact_artificialParamBox convex_artificialParamBox nonempty_artificialParamBox
    artificialLam_pos

/-- Comparison between unconstrained ridge (`wRidge`) and SIASCOR (`wSIASCOR`) for any dataset
`(xData, yData)`: `ridgeObj ... wRidge ≤ ridgeObj ... wSIASCOR`, with equality if and only if
`wRidge` is shape-feasible for `artificialSIP xData yData`, if and only if `wRidge = wSIASCOR`. -/
theorem artificial_unconstrainedRidge_obj_le {n : ℕ}
    {xData : Fin n → EuclideanSpace ℝ (Fin 5)} {yData : Fin n → ℝ}
    {wRidge wSIASCOR : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)}
    (hwRidge : (artificialRidgeSIP xData yData).IsOptimal wRidge)
    (hwSIASCOR : (artificialSIP xData yData).IsOptimal wSIASCOR) :
    ridgeObj xData yData artificialFeatureMap artificialLam wRidge ≤
        ridgeObj xData yData artificialFeatureMap artificialLam wSIASCOR ∧
      (ridgeObj xData yData artificialFeatureMap artificialLam wRidge =
          ridgeObj xData yData artificialFeatureMap artificialLam wSIASCOR ↔
        wRidge ∈ (artificialSIP xData yData).feasibleSet) ∧
      (wRidge ∈ (artificialSIP xData yData).feasibleSet ↔ wRidge = wSIASCOR) := by
  have hwRidge_on_empty : (artificialSIP xData yData).IsOptimalOn ∅ wRidge := by
    rw [Optimization.SemiInfiniteProgram.isOptimalOn_iff,
      Optimization.SemiInfiniteProgram.feasibleOn_empty, artificialSIP_baseSet, artificialSIP_obj]
    obtain ⟨hfeas, hmin⟩ := Optimization.SemiInfiniteProgram.isOptimal_iff.mp hwRidge
    rw [feasibleSet_artificialRidgeSIP] at hfeas hmin
    rw [artificialRidgeSIP_obj] at hmin; exact ⟨hfeas, hmin⟩
  have hwSIASCOR_on :
      (artificialSIP xData yData).IsOptimalOn (Set.univ ×ˢ unitCube 5) wSIASCOR := hwSIASCOR
  have hisi := isi_ridgeObj_le_and_eq_iff (Set.empty_subset (Set.univ ×ˢ unitCube 5))
    convex_artificialParamBox artificialLam_pos
    (fun p _ ↦ convexOn_artificialLocalConstraints p.1 p.2) hwRidge_on_empty hwSIASCOR_on
  exact ⟨hisi.2.1, hisi.2.2.1, hisi.2.2.2⟩

/-- Explicit small-data witness in `unitCube 5` (`n = 2` points with outputs in
`[87 / 1000, 4 / 5]`) where the unique unconstrained ridge minimizer `wRidge` in
`artificialParamBox` violates `IsCoordMonoDecOn 1 _ (unitCube 5)`, whereas the unique SIASCOR
minimizer `wSIASCOR` satisfies all seven shape constraints on `unitCube 5` with strictly larger
ridge objective (`wRidge ≠ wSIASCOR`). -/
theorem exists_unconstrainedRidge_violates_shape_witness :
    ∃ (xData : Fin 2 → EuclideanSpace ℝ (Fin 5)) (yData : Fin 2 → ℝ)
      (wRidge wSIASCOR : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg)),
      (∀ k : Fin 2, xData k ∈ unitCube 5) ∧
      (∀ k : Fin 2, yData k ∈ Set.Icc (87 / 1000 : ℝ) (4 / 5)) ∧
      (artificialRidgeSIP xData yData).IsOptimal wRidge ∧
      (artificialSIP xData yData).IsOptimal wSIASCOR ∧
      ¬ IsCoordMonoDecOn 1 (linearModel wRidge artificialFeatureMap) (unitCube 5) ∧
      IsCoordMonoDecOn 1 (linearModel wSIASCOR artificialFeatureMap) (unitCube 5) ∧
      wRidge ∈ (artificialSIP xData yData).baseSet \ (artificialSIP xData yData).feasibleSet ∧
      ridgeObj xData yData artificialFeatureMap artificialLam wRidge <
        ridgeObj xData yData artificialFeatureMap artificialLam wSIASCOR := by
  let xData : Fin 2 → EuclideanSpace ℝ (Fin 5) := ![0, WithLp.toLp 2 ![0, 1, 0, 0, 0]]
  let yData : Fin 2 → ℝ := ![1 / 5, 4 / 5]
  have hxData : ∀ k : Fin 2, xData k ∈ unitCube 5 := fun k ↦ by
    fin_cases k
    · exact zero_mem_unitCube 5
    · exact toLp_vec5_mem_unitCube (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hyData : ∀ k : Fin 2, yData k ∈ Set.Icc (87 / 1000 : ℝ) (4 / 5) := fun k ↦ by
    fin_cases k <;> norm_num [yData]
  obtain ⟨wRidge, hwRidge, _⟩ := existsUnique_isOptimal_artificialRidgeSIP xData yData
  obtain ⟨⟨wSIASCOR, hwSIASCOR, _⟩, hShapes⟩ := existsUnique_isOptimal_artificialSIP xData yData
  have hwSIASCOR_shapes := hShapes wSIASCOR hwSIASCOR
  have hnot_dec : ¬ IsCoordMonoDecOn 1 (linearModel wRidge artificialFeatureMap) (unitCube 5) := by
    intro hdec
    have hcoord01 : ∀ j : Fin 5, j ≠ 1 → xData 0 j = xData 1 j := fun j hj ↦ by
      fin_cases j <;> first | rfl | exact False.elim (hj rfl)
    have hle01 : xData 0 1 ≤ xData 1 1 := by norm_num [xData]
    have hf_anti :
        linearModel wRidge artificialFeatureMap (xData 1) ≤
          linearModel wRidge artificialFeatureMap (xData 0) :=
      (isCoordMonoDecOn_def 1 (linearModel wRidge artificialFeatureMap) (unitCube 5) ▸ hdec)
        (hxData 0) (hxData 1) hcoord01 hle01
    let u : ℝ := linearModel wRidge artificialFeatureMap (xData 0)
    let v : ℝ := linearModel wRidge artificialFeatureMap (xData 1)
    have hres_lb : (9 / 50 : ℝ) ≤ |1 / 5 - u| ^ 2 + |4 / 5 - v| ^ 2 := by
      rw [sq_abs, sq_abs]
      have huv : v ≤ u := hf_anti
      have hid : (1 / 5 - u) ^ 2 + (4 / 5 - v) ^ 2 - 9 / 50 =
          (1 / 2) * (u + v - 1) ^ 2 + (1 / 2) * (u - v) ^ 2 + (3 / 5) * (u - v) := by ring
      linarith [sq_nonneg (u + v - 1), sq_nonneg (u - v)]
    have hobj_lb :
        (9 / 50 : ℝ) ≤ ridgeObj xData yData artificialFeatureMap artificialLam wRidge := by
      rw [ridgeObj_apply, Fin.sum_univ_two]
      have hreg_nn : 0 ≤ artificialLam * ‖wRidge‖ ^ 2 :=
        mul_nonneg artificialLam_pos.le (sq_nonneg _)
      dsimp only [yData, u, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hres_lb ⊢; linarith
    let idx0 : ↥(anisotropicMonomials artificialDeg) :=
      ⟨0, zero_mem_anisotropicMonomials artificialDeg⟩
    let idx1 : ↥(anisotropicMonomials artificialDeg) :=
      ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩
    let wCand : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg) :=
      (1 / 5 : ℝ) • EuclideanSpace.single idx0 1 + (3 / 5 : ℝ) • EuclideanSpace.single idx1 1
    have hwCand_box : wCand ∈ artificialParamBox := by
      rw [mem_artificialParamBox_iff]; intro α
      have hb0 := abs_single_one_apply_le idx0 α
      have hb1 := abs_single_one_apply_le idx1 α
      simp only [wCand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [Set.mem_Icc]
      exact ⟨by linarith [abs_le.mp hb0, abs_le.mp hb1],
        by linarith [abs_le.mp hb0, abs_le.mp hb1]⟩
    have hwCand_norm : ‖wCand‖ ≤ 4 / 5 := by
      calc ‖wCand‖
          ≤ ‖(1 / 5 : ℝ) • EuclideanSpace.single idx0 (1 : ℝ)‖ +
              ‖(3 / 5 : ℝ) • EuclideanSpace.single idx1 (1 : ℝ)‖ := norm_add_le _ _
        _ = (1 / 5) * ‖(EuclideanSpace.single idx0 (1 : ℝ) :
              EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))‖ +
            (3 / 5) * ‖(EuclideanSpace.single idx1 (1 : ℝ) :
              EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg))‖ := by
              rw [norm_smul, norm_smul]; norm_num
        _ = 4 / 5 := by rw [PiLp.norm_single, PiLp.norm_single]; norm_num
    have hwCand_eval : ∀ z : EuclideanSpace ℝ (Fin 5),
        linearModel wCand artificialFeatureMap z = 1 / 5 + (3 / 5) * z 1 := fun z ↦ by
      rw [linearModel_apply]
      simp only [wCand, inner_add_left, real_inner_smul_left, inner_single_one_left,
        artificialFeatureMap_apply, idx0, idx1, evalMonomial_zero, evalMonomial_single, pow_one]
      ring
    have hwCand_x0 : linearModel wCand artificialFeatureMap (xData 0) = 1 / 5 := by
      rw [hwCand_eval]; norm_num [xData]
    have hwCand_x1 : linearModel wCand artificialFeatureMap (xData 1) = 4 / 5 := by
      rw [hwCand_eval]; norm_num [xData]
    have hwCand_obj :
        ridgeObj xData yData artificialFeatureMap artificialLam wCand ≤ 16 / 2500 := by
      rw [ridgeObj_apply, Fin.sum_univ_two, artificialLam_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, yData, hwCand_x0, hwCand_x1, sub_self,
        abs_zero]
      linarith [pow_le_pow_left₀ (norm_nonneg wCand) hwCand_norm 2]
    have hwRidge_le : ridgeObj xData yData artificialFeatureMap artificialLam wRidge ≤
        ridgeObj xData yData artificialFeatureMap artificialLam wCand := by
      have hwCand_feas : wCand ∈ (artificialRidgeSIP xData yData).feasibleSet := by
        rwa [feasibleSet_artificialRidgeSIP]
      exact (artificialRidgeSIP xData yData).obj_le_of_isOptimal hwRidge hwCand_feas
    linarith
  have hwRidge_not_feas : wRidge ∉ (artificialSIP xData yData).feasibleSet := fun hfeas ↦
    hnot_dec ((mem_feasibleSet_artificialSIP_iff_shapes xData yData wRidge).mp hfeas).2.2.2.2.1
  have hwRidge_base : wRidge ∈ (artificialSIP xData yData).baseSet := hwRidge.1.1
  have hcmp := artificial_unconstrainedRidge_obj_le hwRidge hwSIASCOR
  have hstrict_lt : ridgeObj xData yData artificialFeatureMap artificialLam wRidge <
      ridgeObj xData yData artificialFeatureMap artificialLam wSIASCOR :=
    lt_of_le_of_ne hcmp.1 (fun heq ↦ hwRidge_not_feas (hcmp.2.1.mp heq))
  exact ⟨xData, yData, wRidge, wSIASCOR, hxData, hyData, hwRidge, hwSIASCOR, hnot_dec,
    hwSIASCOR_shapes.2.2.2.2.1, ⟨hwRidge_base, hwRidge_not_feas⟩, hstrict_lt⟩

/-- Separation between `10`-fold cross-validated test RMSE and out-of-sample generalization RMSE on
`unitCube 5`: there exist `30` pairwise distinct sample points `xData` in `unitCube 5`, noisy
observations `yData` within `< 3408 / 100000` of `toyFunc (xData k)`, a genuine `10`-fold
partition `folds` of `Fin 30` into `3`-element folds, a candidate polynomial model `fBad` in
`hypothesisSpace artificialParamBox artificialFeatureMap`, a globally shape-compliant polynomial
model `fGood` (`linearModel artificialStrictWitness artificialFeatureMap`), and `5` out-of-sample
test points `xTest` in `unitCube 5` disjoint from `Set.range xData` such that:
1. `cvMeanRMSE` across the `10` folds vanishes (`= 0`) for `fBad` and is strictly smaller than that
   of `fGood`;
2. `fBad` violates coordinate decreasingness along coordinate `1` and the `4 / 5` upper bound,
   whereas `fGood` belongs to `hypothesisSpace (artificialSIP xData yData).feasibleSet _` and
   satisfies all seven shape constraints on `unitCube 5`; and
3. the out-of-sample generalization RMSE of `fGood` against `toyFunc` on `xTest` is strictly
   smaller than that of `fBad`. -/
theorem exists_cvMeanRMSE_vs_generalizationRMSE_separation :
    ∃ (xData : Fin 30 → EuclideanSpace ℝ (Fin 5)) (yData : Fin 30 → ℝ)
      (folds : Fin 10 → Finset (Fin 30))
      (fBad fGood : EuclideanSpace ℝ (Fin 5) → ℝ)
      (xTest : Fin 5 → EuclideanSpace ℝ (Fin 5)),
      Function.Injective xData ∧
      (∀ k : Fin 30, xData k ∈ unitCube 5) ∧
      (∀ k : Fin 30, |yData k - toyFunc (xData k)| < 3408 / 100000) ∧
      (∀ m : Fin 10, (folds m).Nonempty) ∧
      Pairwise (fun m₁ m₂ : Fin 10 ↦ Disjoint (folds m₁) (folds m₂)) ∧
      Finset.univ.biUnion folds = Finset.univ ∧
      fBad ∈ hypothesisSpace artificialParamBox artificialFeatureMap ∧
      fGood ∈ hypothesisSpace (artificialSIP xData yData).feasibleSet artificialFeatureMap ∧
      ¬ IsCoordMonoDecOn 1 fBad (unitCube 5) ∧
      ¬ IsUpperBoundedOn (4 / 5) fBad (unitCube 5) ∧
      cvMeanRMSE folds xData yData (fun _ ↦ fBad) = 0 ∧
      cvMeanRMSE folds xData yData (fun _ ↦ fBad) <
        cvMeanRMSE folds xData yData (fun _ ↦ fGood) ∧
      (∀ q : Fin 5, xTest q ∈ unitCube 5 ∧ xTest q ∉ Set.range xData) ∧
      sampleRMSE Finset.univ (fun q : Fin 5 ↦ fGood (xTest q) - toyFunc (xTest q)) <
        sampleRMSE Finset.univ (fun q : Fin 5 ↦ fBad (xTest q) - toyFunc (xTest q)) := by
  let xData : Fin 30 → EuclideanSpace ℝ (Fin 5) :=
    fun k ↦ WithLp.toLp 2 ![(k.1 : ℝ) / 30, 0, 3 / 5, 3 / 5, 1]
  let yData : Fin 30 → ℝ := fun k ↦ 57 / 200 + (3 / 100) * ((k.1 : ℝ) / 30)
  let folds : Fin 10 → Finset (Fin 30) :=
    fun m ↦ Finset.univ.filter (fun k : Fin 30 ↦ k.1 / 3 = m.1)
  let idx0 : ↥(anisotropicMonomials artificialDeg) :=
    ⟨0, zero_mem_anisotropicMonomials artificialDeg⟩
  let idxX0 : ↥(anisotropicMonomials artificialDeg) :=
    ⟨Pi.single 0 1, single_mem_anisotropicMonomials (by decide)⟩
  let idxX1Pow5 : ↥(anisotropicMonomials artificialDeg) :=
    ⟨Pi.single 1 5, single_mem_anisotropicMonomials_of_le (by decide)⟩
  let wBad : EuclideanSpace ℝ ↥(anisotropicMonomials artificialDeg) :=
    (57 / 200 : ℝ) • EuclideanSpace.single idx0 1 +
    (3 / 100 : ℝ) • EuclideanSpace.single idxX0 1 +
    (10 : ℝ) • EuclideanSpace.single idxX1Pow5 1
  let fBad : EuclideanSpace ℝ (Fin 5) → ℝ := linearModel wBad artificialFeatureMap
  let fGood : EuclideanSpace ℝ (Fin 5) → ℝ :=
    linearModel artificialStrictWitness artificialFeatureMap
  let xTest : Fin 5 → EuclideanSpace ℝ (Fin 5) :=
    fun q ↦ WithLp.toLp 2 ![(q.1 : ℝ) / 4, 1, 3 / 5, 3 / 5, 1]
  have hxData_inj : Function.Injective xData := by
    intro k₁ k₂ hk
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 0) hk
    simp only [xData, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective (by linarith : (k₁.1 : ℝ) = (k₂.1 : ℝ)))
  have hxData_mem : ∀ k : Fin 30, xData k ∈ unitCube 5 := fun k ↦
    toLp_vec5_mem_unitCube
      ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast k.2.le)⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hyData_noise : ∀ k : Fin 30, |yData k - toyFunc (xData k)| < 3408 / 100000 := fun k ↦ by
    have hk_lo : (0 : ℝ) ≤ (k.1 : ℝ) / 30 := by positivity
    have hk_hi : (k.1 : ℝ) / 30 ≤ 1 :=
      (div_le_one (by norm_num)).mpr (by exact_mod_cast k.2.le)
    have hcube_lo : -(1 / 8 : ℝ) ≤ ((k.1 : ℝ) / 30 - 1 / 2) ^ 3 := by
      have hpow := (Odd.strictMono_pow (by decide : Odd 3)).monotone
        (by linarith : -(1 / 2 : ℝ) ≤ (k.1 : ℝ) / 30 - 1 / 2)
      norm_num at hpow; exact hpow
    have hcube_hi : ((k.1 : ℝ) / 30 - 1 / 2) ^ 3 ≤ 1 / 8 := by
      have hpow := (Odd.strictMono_pow (by decide : Odd 3)).monotone
        (by linarith : (k.1 : ℝ) / 30 - 1 / 2 ≤ 1 / 2)
      norm_num at hpow; exact hpow
    dsimp only [xData, yData]; rw [toyFunc_toLp_vec5]
    simp only [toyComp1_def, toyComp2_def, toyComp3_def, toyComp4_def, toyComp5_def]
    rw [abs_lt]; constructor <;> linarith
  have hfolds_ne : ∀ m : Fin 10, (folds m).Nonempty := fun m ↦
    ⟨⟨3 * m.1, by omega⟩, by simp only [folds, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
  have hfolds_disj : Pairwise (fun m₁ m₂ : Fin 10 ↦ Disjoint (folds m₁) (folds m₂)) :=
    fun m₁ m₂ hm ↦ Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hm (Fin.ext (by
      simp only [folds, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂; omega))
  have hfolds_cov : Finset.univ.biUnion folds = Finset.univ := by
    ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, folds,
      Finset.mem_filter]; exact ⟨⟨k.1 / 3, by omega⟩, rfl⟩
  have hwBad_box : wBad ∈ artificialParamBox := by
    rw [mem_artificialParamBox_iff]; intro α
    have hb0 := abs_single_one_apply_le idx0 α
    have hb1 := abs_single_one_apply_le idxX0 α
    have hb5 := abs_single_one_apply_le idxX1Pow5 α
    simp only [wBad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [Set.mem_Icc]
    exact ⟨by linarith [abs_le.mp hb0, abs_le.mp hb1, abs_le.mp hb5],
      by linarith [abs_le.mp hb0, abs_le.mp hb1, abs_le.mp hb5]⟩
  have hfBad_eval : ∀ x : EuclideanSpace ℝ (Fin 5),
      fBad x = 57 / 200 + (3 / 100) * x 0 + 10 * (x 1) ^ 5 := fun x ↦ by
    dsimp only [fBad]; rw [linearModel_apply]
    simp only [wBad, inner_add_left, real_inner_smul_left, inner_single_one_left,
      artificialFeatureMap_apply, idx0, idxX0, idxX1Pow5, evalMonomial_zero,
      evalMonomial_single]; ring
  have hfBad_mem : fBad ∈ hypothesisSpace artificialParamBox artificialFeatureMap :=
    mem_hypothesisSpace_iff.mpr ⟨wBad, hwBad_box, rfl⟩
  have hfGood_mem :
      fGood ∈ hypothesisSpace (artificialSIP xData yData).feasibleSet artificialFeatureMap :=
    mem_hypothesisSpace_iff.mpr ⟨artificialStrictWitness,
      (isStrictlyFeasible_artificialStrictWitness xData yData).isFeasible, rfl⟩
  let e1Pt : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 0, 0, 0]
  have he1Pt_mem : e1Pt ∈ unitCube 5 :=
    toLp_vec5_mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfBad_not_dec : ¬ IsCoordMonoDecOn 1 fBad (unitCube 5) := by
    rw [isCoordMonoDecOn_def]; intro hdec
    have hcoord : ∀ j : Fin 5, j ≠ 1 → (0 : EuclideanSpace ℝ (Fin 5)) j = e1Pt j := fun j hj ↦ by
      fin_cases j <;> first | rfl | exact False.elim (hj rfl)
    have hle1 : (0 : EuclideanSpace ℝ (Fin 5)) 1 ≤ e1Pt 1 := by norm_num [e1Pt]
    have h01 := hdec (zero_mem_unitCube 5) he1Pt_mem hcoord hle1
    rw [hfBad_eval, hfBad_eval] at h01; norm_num [e1Pt] at h01
  have hfBad_not_ub : ¬ IsUpperBoundedOn (4 / 5) fBad (unitCube 5) := by
    rw [isUpperBoundedOn_def]; intro hub
    have h1 := hub e1Pt he1Pt_mem
    rw [hfBad_eval] at h1; norm_num [e1Pt] at h1
  have hfBad_cv0 : cvMeanRMSE folds xData yData (fun _ ↦ fBad) = 0 := by
    rw [cvMeanRMSE_eq_zero_iff hfolds_ne]; intro m k _
    rw [hfBad_eval]; simp only [xData, yData, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hfGood_cv_pos : 0 < cvMeanRMSE folds xData yData (fun _ ↦ fGood) := by
    by_contra hnot
    have h0 : cvMeanRMSE folds xData yData (fun _ ↦ fGood) = 0 :=
      le_antisymm (le_of_not_gt hnot) (cvMeanRMSE_nonneg _ _ _ _)
    have hk0_mem : (0 : Fin 30) ∈ folds 0 := by
      simp only [folds, Finset.mem_filter, Finset.mem_univ, true_and]; decide
    have heval0 := (cvMeanRMSE_eq_zero_iff hfolds_ne xData yData (fun _ ↦ fGood)).mp h0 0 0 hk0_mem
    dsimp only [fGood] at heval0; rw [linearModel_artificialStrictWitness] at heval0
    simp only [xData, yData, Fin.val_zero, Nat.cast_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at heval0
    norm_num at heval0
  have hxTest_prop : ∀ q : Fin 5, xTest q ∈ unitCube 5 ∧ xTest q ∉ Set.range xData := fun q ↦ by
    refine ⟨toLp_vec5_mem_unitCube
      ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast Nat.le_of_lt_succ q.2)⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rintro ⟨k, hk⟩
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 1) hk
    norm_num [xData, xTest] at h1
  have hgood_rmse_le :
      sampleRMSE (Finset.univ : Finset (Fin 5))
        (fun q : Fin 5 ↦ fGood (xTest q) - toyFunc (xTest q)) ≤ 1 := by
    have hsq : sampleRMSE (Finset.univ : Finset (Fin 5))
        (fun q : Fin 5 ↦ fGood (xTest q) - toyFunc (xTest q)) ^ 2 ≤ 1 ^ 2 := by
      rw [sampleRMSE_sq, Finset.card_univ, Fintype.card_fin]
      have hterm : ∀ q : Fin 5, (fGood (xTest q) - toyFunc (xTest q)) ^ 2 ≤ 1 := fun q ↦ by
        have hgb := linearModel_artificialStrictWitness_bounds (hxTest_prop q).1
        have htb := toyFunc_bounds_of_mem_unitCube (hxTest_prop q).1
        dsimp only [fGood]; nlinarith
      have hsum : ∑ q : Fin 5, (fGood (xTest q) - toyFunc (xTest q)) ^ 2 ≤ ∑ _q : Fin 5, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ hterm q
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      norm_num at hsum ⊢; linarith
    exact le_of_sq_le_sq hsq zero_le_one
  have hbad_rmse_gt :
      (9 : ℝ) < sampleRMSE (Finset.univ : Finset (Fin 5))
        (fun q : Fin 5 ↦ fBad (xTest q) - toyFunc (xTest q)) := by
    have hsq : (9 : ℝ) ^ 2 < sampleRMSE (Finset.univ : Finset (Fin 5))
        (fun q : Fin 5 ↦ fBad (xTest q) - toyFunc (xTest q)) ^ 2 := by
      rw [sampleRMSE_sq, Finset.card_univ, Fintype.card_fin]
      have hterm : ∀ q : Fin 5, (82 : ℝ) ≤ (fBad (xTest q) - toyFunc (xTest q)) ^ 2 := fun q ↦ by
        have htb := (toyFunc_bounds_of_mem_unitCube (hxTest_prop q).1).2
        have hfbad_q : (10 : ℝ) ≤ fBad (xTest q) := by
          rw [hfBad_eval]
          have hq_nn : (0 : ℝ) ≤ (q.1 : ℝ) / 4 := by positivity
          simp only [xTest, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
        have hdiff : (92 / 10 : ℝ) ≤ fBad (xTest q) - toyFunc (xTest q) := by linarith
        nlinarith
      have hsum : ∑ _q : Fin 5, (82 : ℝ) ≤ ∑ q : Fin 5, (fBad (xTest q) - toyFunc (xTest q)) ^ 2 :=
        Finset.sum_le_sum fun q _ ↦ hterm q
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      norm_num at hsum ⊢; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (sampleRMSE_nonneg _ _) hsq
  exact ⟨xData, yData, folds, fBad, fGood, xTest, hxData_inj, hxData_mem, hyData_noise,
    hfolds_ne, hfolds_disj, hfolds_cov, hfBad_mem, hfGood_mem, hfBad_not_dec, hfBad_not_ub,
    hfBad_cv0, hfBad_cv0 ▸ hfGood_cv_pos, hxTest_prop, lt_trans (lt_of_le_of_lt hgood_rmse_le
      (by norm_num : (1 : ℝ) < 9)) hbad_rmse_gt⟩

end RidgeComparisonAndCVSeparation

end Papers.arxiv_2409_17084
