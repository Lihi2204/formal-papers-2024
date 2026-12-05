module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vinit Ranjan, Jisun Park, Stefano Gualandi, Andrea Lodi, and Bartolomeo Stellato,
"Exact Verification of First-Order Methods via Mixed-Integer Linear Programming",
arXiv:2412.11330, https://arxiv.org/abs/2412.11330.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.PiecewiseLinear.BoxActivation
public import PaperLib.Optimization.PiecewiseLinear.ReLUBounds
public import PaperLib.Optimization.PiecewiseLinear.SatLinHull
public import PaperLib.Optimization.PiecewiseLinear.SoftThresholdHull
public import Papers.arxiv_2412_11330.Bounds
public import Papers.arxiv_2412_11330.Examples
public import Papers.arxiv_2412_11330.Formulation

import Mathlib.Tactic.Linarith

/-!
# Piecewise-Affine Step Formulations, Conic QP Instantiations, and OBBT Integration

End-to-end integration of Sections 1.1, 2.3, 3, and 4 of Ranjan, Park, Gualandi, Lodi, and
Stellato, *Exact Verification of First-Order Methods via Mixed-Integer Linear Programming*
(`arXiv:2412.11330`), connecting:

1. Coordinatewise piecewise-affine step operators (`eq:pwa_steps`, `eq:ncvx-step`,
   `eq:soft-thresh`, `eq:relustep`, `eq:sat-lin`, `eq:bigM`) and the concrete ISTA (`eq:istastep`),
   orthant PGD, and box PGD iterations (`Examples.lean`) to the polyhedral convex hulls,
   sorted-prefix separation theorems, and binary Big-$M$ MILP representations in
   `PaperLib.Optimization.PiecewiseLinear` (`thm:softthreshold_convhull`,
   `prop:separation_procedure`, `thm:relu_convhull`, `thm:satlin_hull`).
2. Concrete `ParametricQP` instantiations (`Formulation.lean`, `eq:prob`) for both the Lasso
   sparse coding QP (`ex:vanillamilp`, `prob:lasso`, `eq:lasso_qpprob`) and the minimum-cost
   network flow LP (`prob:mincostflow`), proving exact feasibility and optimality equivalence.
3. End-to-end soundness and tightening of convex-hull optimization-based bound tightening
   (`prob:optboundtightLP`, `Bounds.lean`) along true trajectories of ISTA, orthant PGD, and box
   PGD.
4. Explicit counterexample `erratum_softThreshold_case_split_zero_threshold` for the degenerate
   branch thresholds `\ell_J \ge 0` and `u_J \le 0` in `thm:softthreshold_convhull` (lines
   583–584).

## Main declarations

- **Activation and graph bridges (`eq:pwa_steps`, `eq:ncvx-step`)**:
  `softThresh_eq_softThreshold`, `istaStep_eq_softThreshold`, `istaStep_mem_graphOnBox`,
  `orthantPgdStep_eq_relu`, `orthantPgdStep_mem_graphOnBox`, `boxPgdStep_eq_satLin`,
  `boxPgdStep_mem_graphOnBox`.
- **Convex hull, separation, and Big-$M$ bridges (`thm:softthreshold_convhull`,
  `prop:separation_procedure`, `thm:relu_convhull`, `thm:satlin_hull`)**:
  `istaStep_mem_softThreshHullPolytope`, `istaStep_exists_bigM`, `orthantPgdStep_mem_reluHull`,
  `orthantPgdStep_exists_bigM`, `boxPgdStep_mem_satLinHull`, `boxPgdStep_exists_bigM`.
- **Conic `ParametricQP` instantiations (`prob:lasso`, `prob:mincostflow`)**:
  `lassoParametricQP`, `lassoParametricQP_isFeasible_iff`, `lassoParametricQP_isOptimal_iff`,
  `minCostFlowBlockDim`, `minCostFlowFlatEquiv`, `minCostFlowParametricQP`,
  `minCostFlowParametricQP_isFeasible_iff`,
  `minCostFlowParametricQP_isOptimal_of_pdhg_fixedPoint`.
- **End-to-end OBBT verification on piecewise-affine algorithms**:
  `ista_obbtConvexHull_sound_and_tighten`, `orthantPgd_obbtConvexHull_sound_and_tighten`,
  `boxPgd_obbtConvexHull_sound_and_tighten`.
- **Source erratum witness**: `erratum_softThreshold_case_split_zero_threshold`.

## Source correspondence

- `eq:pwa_steps`, `eq:ncvx-step`, `eq:soft-thresh`, `eq:bigM`, `thm:softthreshold_convhull`,
  `prop:separation_procedure`, `eq:istastep` (Section 2.3, lines 441–623):
  `softThresh_eq_softThreshold`, `istaStep_eq_softThreshold`, `istaStep_mem_graphOnBox`,
  `istaStep_mem_softThreshHullPolytope`, `istaStep_exists_bigM`,
  `erratum_softThreshold_case_split_zero_threshold`.
- `eq:relustep`, `thm:relu_convhull` (Section 2.3, lines 646–683): `orthantPgdStep_eq_relu`,
  `orthantPgdStep_mem_graphOnBox`, `orthantPgdStep_mem_reluHull`, `orthantPgdStep_exists_bigM`.
- `eq:sat-lin`, `thm:satlin_hull` (Section 2.3, lines 684–763): `boxPgdStep_eq_satLin`,
  `boxPgdStep_mem_graphOnBox`, `boxPgdStep_mem_satLinHull`, `boxPgdStep_exists_bigM`.
- `ex:vanillamilp`, `prob:lasso`, `eq:lasso_qpprob` (Section 2.3, lines 765–785):
  `lassoParametricQP`, `lassoParametricQP_isFeasible_iff`, `lassoParametricQP_isOptimal_iff`.
- `prob:mincostflow` (Section 4.2, lines 962–982): `minCostFlowParametricQP`,
  `minCostFlowParametricQP_isFeasible_iff`,
  `minCostFlowParametricQP_isOptimal_of_pdhg_fixedPoint`.
- `prob:optboundtightLP` (Section 3.1, lines 853–866):
  `ista_obbtConvexHull_sound_and_tighten`, `orthantPgd_obbtConvexHull_sound_and_tighten`,
  `boxPgd_obbtConvexHull_sound_and_tighten`.

## Formalization Notes

- **Section 2.3 (`thm:softthreshold_convhull`, lines 583–584)**: The degenerate single-piece
  branches write `w = aᵀ y - λ` for `ℓ_J ≥ 0` and `w = aᵀ y + λ` for `u_J ≤ 0` instead of
  `ℓ_J ≥ λ` and `u_J ≤ -λ`. For `d = 1, a = 1, y̲ = 0, ȳ = 2, λ = 1`, we have `ℓ_J = 0 ≥ 0` and
  `(0, 0) ∈ Φ ⊆ conv(Φ)`, yet `0 ≠ 1 · 0 - 1 = -1`
  (`erratum_softThreshold_case_split_zero_threshold`); the exact thresholds `ℓ_J ≥ λ` and
  `u_J ≤ -λ` are formalized in
  `Optimization.mem_convexHull_graphOnBox_softThreshold_iff_of_le_boxMin` and
  `Optimization.mem_convexHull_graphOnBox_softThreshold_iff_of_boxMax_le_neg`.
-/

namespace Papers.arxiv_2412_11330

public section

open scoped Matrix BigOperators

/-! ### Section 1: Activation and Graph Bridges for Piecewise-Affine Steps -/

section ActivationBridges

/-- The paper's scalar soft-thresholding operator `softThresh` coincides identically with
`Optimization.softThreshold` from `PaperLib.Optimization.PiecewiseLinear.BoxActivation`. -/
theorem softThresh_eq_softThreshold (lam t : ℝ) :
    softThresh lam t = Optimization.softThreshold lam t := rfl

/-- Coordinatewise representation of `istaStep` (`eq:istastep`) via `Optimization.softThreshold`
and the `i`-th row of `[I - η Dᵀ D | η Dᵀ]` acting on `y = (v, x)`. -/
theorem istaStep_eq_softThreshold {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (eta lam : ℝ)
    (v : Fin n → ℝ) (x : Fin p → ℝ) (i : Fin n) :
    istaStep D eta lam v x i =
      Optimization.softThreshold (lam * eta)
        (dotProduct
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i)
          (Sum.elim v x)) :=
  istaStep_eq_fromCols D eta lam v x i

/-- Whenever `y = Sum.elim v x` lies in `Optimization.box lb ub`, the coordinatewise ISTA pair
`(y, (istaStep D eta lam v x) i)` belongs to the canonical box graph `Optimization.graphOnBox`. -/
theorem istaStep_mem_graphOnBox {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (eta lam : ℝ)
    (lb ub : Fin n ⊕ Fin p → ℝ) {v : Fin n → ℝ} {x : Fin p → ℝ}
    (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) :
    (Sum.elim v x, istaStep D eta lam v x i) ∈
      Optimization.graphOnBox
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i)
        lb ub (Optimization.softThreshold (lam * eta)) :=
  ⟨hy, istaStep_eq_softThreshold D eta lam v x i⟩

/-- Coordinatewise representation of `orthantPgdStep` (`eq:relustep`) via `Optimization.relu`
and the `i`-th row of `[I - η P | -η I]` acting on `y = (v, x)`. -/
theorem orthantPgdStep_eq_relu {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (v x : Fin n → ℝ) (i : Fin n) :
    orthantPgdStep P eta v x i =
      Optimization.relu
        (dotProduct
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
            (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
          (Sum.elim v x)) :=
  orthantPgdStep_eq_fromCols P eta v x i

/-- Whenever `y = Sum.elim v x` lies in `Optimization.box lb ub`, the coordinatewise orthant PGD
pair `(y, (orthantPgdStep P eta v x) i)` belongs to `Optimization.graphOnBox`. -/
theorem orthantPgdStep_mem_graphOnBox {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (lb ub : Fin n ⊕ Fin n → ℝ) {v x : Fin n → ℝ}
    (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) :
    (Sum.elim v x, orthantPgdStep P eta v x i) ∈
      Optimization.graphOnBox
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        lb ub Optimization.relu :=
  ⟨hy, orthantPgdStep_eq_relu P eta v x i⟩

/-- Coordinatewise representation of `boxPgdStep` (`eq:sat-lin`) via `Optimization.satLin`
and the `i`-th row of `[I - η P | -η I]` acting on `y = (v, x)`. -/
theorem boxPgdStep_eq_satLin {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (b c v x : Fin n → ℝ) (i : Fin n) :
    boxPgdStep P eta b c v x i =
      Optimization.satLin (b i) (c i)
        (dotProduct
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
            (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
          (Sum.elim v x)) :=
  boxPgdStep_eq_fromCols P eta b c v x i

/-- Whenever `y = Sum.elim v x` lies in `Optimization.box lb ub`, the coordinatewise box PGD pair
`(y, (boxPgdStep P eta b c v x) i)` belongs to `Optimization.graphOnBox`. -/
theorem boxPgdStep_mem_graphOnBox {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (b c : Fin n → ℝ) (lb ub : Fin n ⊕ Fin n → ℝ) {v x : Fin n → ℝ}
    (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) :
    (Sum.elim v x, boxPgdStep P eta b c v x i) ∈
      Optimization.graphOnBox
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        lb ub (Optimization.satLin (b i) (c i)) :=
  ⟨hy, boxPgdStep_eq_satLin P eta b c v x i⟩

end ActivationBridges

/-! ### Section 2: Convex Hull, Sorted-Prefix Separation, and Big-M Bridges -/

section HullAndBigMBridges

/-- Every coordinatewise ISTA step (`eq:istastep`) on a box `[lb, ub]` satisfies the exact
polyhedral convex hull constraints `Optimization.IsSoftThreshHullPolytope`
(`thm:softthreshold_convhull`) and its sorted-prefix separation system. -/
theorem istaStep_mem_softThreshHullPolytope {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    {eta lam : ℝ} (hpos : 0 < lam * eta) (lb ub : Fin n ⊕ Fin p → ℝ)
    {v : Fin n → ℝ} {x : Fin p → ℝ} (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) :
    Optimization.IsSoftThreshHullPolytope
      (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i)
      lb ub (lam * eta) (Sum.elim v x) (istaStep D eta lam v x i) := by
  let a := Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i
  have hmem : (Sum.elim v x, istaStep D eta lam v x i) ∈
      convexHull ℝ (Optimization.graphOnBox a lb ub (Optimization.softThreshold (lam * eta))) :=
    subset_convexHull ℝ _ (istaStep_mem_graphOnBox D eta lam lb ub hy i)
  exact (Optimization.mem_convexHull_graphOnBox_softThreshold_iff
    (a := a) (lb := lb) (ub := ub) hpos (Sum.elim v x) (istaStep D eta lam v x i)).mp hmem

/-- Binary Big-$M$ MILP feasibility (`eq:bigM`) for the `i`-th coordinate of an ISTA step
on `Optimization.box lb ub`. -/
theorem istaStep_exists_bigM {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    {eta lam : ℝ} (hpos : 0 < lam * eta) (lb ub : Fin n ⊕ Fin p → ℝ)
    {v : Fin n → ℝ} {x : Fin p → ℝ} (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) :
    ∃ ω ζ : ℝ,
      Optimization.IsSoftThreshBigM
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i)
        (lam * eta)
        (Optimization.boxMin
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i) lb ub)
        (Optimization.boxMax
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i) lb ub)
        (Sum.elim v x) (istaStep D eta lam v x i) ω ζ :=
  (Optimization.exists_isSoftThreshBigM_box_iff
    (a := Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i)
    (w := istaStep D eta lam v x i) hpos hy).mpr
    (istaStep_eq_softThreshold D eta lam v x i)

/-- Every coordinatewise orthant PGD step on a box `[lb, ub]` satisfies the exact polyhedral
convex hull constraints `Optimization.IsReLUHullPolytope` (`thm:relu_convhull`). -/
theorem orthantPgdStep_mem_reluHull {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (lb ub : Fin n ⊕ Fin n → ℝ) {v x : Fin n → ℝ}
    (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) :
    Optimization.IsReLUHullPolytope
      (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
        (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
      lb ub 0 (Sum.elim v x) (orthantPgdStep P eta v x i) := by
  let a := Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
    (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i
  have hmem : (Sum.elim v x, orthantPgdStep P eta v x i) ∈
      convexHull ℝ (Optimization.graphOnBox a lb ub (fun t ↦ Optimization.relu (t + 0))) := by
    simpa [add_zero] using subset_convexHull ℝ _ (orthantPgdStep_mem_graphOnBox P eta lb ub hy i)
  exact (Optimization.mem_convexHull_graphOnBox_relu_iff a lb ub 0
    (Sum.elim v x) (orthantPgdStep P eta v x i)).mp hmem

/-- Binary Big-$M$ MILP feasibility for the `i`-th coordinate of an orthant PGD step on
`Optimization.box lb ub`. -/
theorem orthantPgdStep_exists_bigM {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (lb ub : Fin n ⊕ Fin n → ℝ) {v x : Fin n → ℝ}
    (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) :
    ∃ ω : ℝ,
      Optimization.IsReLUBigM
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        0
        (Optimization.boxMin
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
            (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i) lb ub + 0)
        (Optimization.boxMax
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
            (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i) lb ub + 0)
        (Sum.elim v x) (orthantPgdStep P eta v x i) ω := by
  let a := Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
    (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i
  have heq : orthantPgdStep P eta v x i =
      Optimization.relu (dotProduct a (Sum.elim v x) + 0) := by
    simpa [a, add_zero] using orthantPgdStep_eq_relu P eta v x i
  exact (Optimization.exists_isReLUBigM_box_iff (a := a) hy 0 (orthantPgdStep P eta v x i)).mpr heq

/-- Every coordinatewise box PGD step on `[lb, ub]` with `b i < c i` satisfies the exact polyhedral
convex hull constraints `Optimization.IsSatLinHullPolytope` (`thm:satlin_hull`). -/
theorem boxPgdStep_mem_satLinHull {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (b c : Fin n → ℝ) (lb ub : Fin n ⊕ Fin n → ℝ) {v x : Fin n → ℝ}
    (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) (hbc : b i < c i) :
    Optimization.IsSatLinHullPolytope
      (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
        (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
      lb ub (b i) (c i) (Sum.elim v x) (boxPgdStep P eta b c v x i) := by
  let a := Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
    (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i
  have hmem : (Sum.elim v x, boxPgdStep P eta b c v x i) ∈
      convexHull ℝ (Optimization.graphOnBox a lb ub (Optimization.satLin (b i) (c i))) :=
    subset_convexHull ℝ _ (boxPgdStep_mem_graphOnBox P eta b c lb ub hy i)
  exact (Optimization.mem_convexHull_graphOnBox_satLin_iff a lb ub hbc
    (Sum.elim v x, boxPgdStep P eta b c v x i)).mp hmem

/-- Binary Big-$M$ MILP feasibility (`eq:sat-lin`) for the `i`-th coordinate of a box PGD step on
`Optimization.box lb ub`. -/
theorem boxPgdStep_exists_bigM {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (b c : Fin n → ℝ) (lb ub : Fin n ⊕ Fin n → ℝ) {v x : Fin n → ℝ}
    (hy : Sum.elim v x ∈ Optimization.box lb ub) (i : Fin n) (hbc : b i < c i)
    (hlo : Optimization.boxMin
      (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
        (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
      lb ub ≤ b i)
    (hhi : c i ≤ Optimization.boxMax
      (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
        (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
      lb ub) :
    ∃ ω ζ : ℝ,
      Optimization.IsSatLinBigM
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        (b i) (c i)
        (Optimization.boxMin
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
            (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i) lb ub)
        (Optimization.boxMax
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
            (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i) lb ub)
        (Sum.elim v x) (boxPgdStep P eta b c v x i) ω ζ := by
  let a := Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
    (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i
  exact (Optimization.exists_isSatLinBigM_iff (a := a) (y := Sum.elim v x)
    (w := boxPgdStep P eta b c v x i) hbc hlo hhi
    (Optimization.boxMin_le_dotProduct a hy) (Optimization.dotProduct_le_boxMax a hy)).mpr
    (boxPgdStep_eq_satLin P eta b c v x i)

end HullAndBigMBridges

/-! ### Section 3: Canonical `ParametricQP` Instantiations for Lasso and Network Flow -/

section ParametricQPInstances

private noncomputable def lassoLinCostLinearPart {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) :
    (Fin p → ℝ) →ₗ[ℝ] (Fin (n + n) → ℝ) where
  toFun v := (Sum.elim (-(Dᵀ *ᵥ v)) (0 : Fin n → ℝ)) ∘ finSumFinEquiv.symm
  map_add' x y := by
    ext k
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
    simp only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rcases u with j | j
    · simp [Matrix.mulVec_add]; ring
    · simp
  map_smul' c x := by
    ext k
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.symm_apply_apply]
    rcases u with j | j
    · simp [Matrix.mulVec_smul]
    · simp

private noncomputable def lassoLinCostAffine {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    (lam : ℝ) : (Fin p → ℝ) →ᵃ[ℝ] (Fin (n + n) → ℝ) :=
  (lassoLinCostLinearPart D).toAffineMap +
    AffineMap.const ℝ (Fin p → ℝ) ((Sum.elim (0 : Fin n → ℝ) (fun _ ↦ lam)) ∘ finSumFinEquiv.symm)

private lemma lassoLinCostAffine_apply {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    (lam : ℝ) (x : Fin p → ℝ) :
    lassoLinCostAffine D lam x = (lassoConicQ D x lam) ∘ finSumFinEquiv.symm := by
  ext k
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
  simp only [lassoLinCostAffine, FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
    AffineMap.const_apply, lassoLinCostLinearPart, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, Equiv.symm_apply_apply]
  rcases u with j | j <;> (simp; rfl)

private def lassoRowEquiv (n : ℕ) :
    (Σ _ : Fin 1, Fin (n + n)) ≃ Fin n ⊕ Fin n where
  toFun p := finSumFinEquiv.symm p.2
  invFun s := ⟨0, finSumFinEquiv s⟩
  left_inv := fun ⟨l, i⟩ ↦ by
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    simp
  right_inv := fun s ↦ by simp

/-- Canonical `ParametricQP` (`eq:prob`) encoding the sparse coding Lasso epigraph QP
(`ex:vanillamilp`, `prob:lasso`, `eq:lasso_qpprob`) over a box parameter set `[xLo, xHi]`. -/
noncomputable def lassoParametricQP {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)
    (xLo xHi : Fin p → ℝ) : ParametricQP (n + n) p 1 (fun _ ↦ n + n) where
  quadMat := (lassoConicP D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  linCost := lassoLinCostAffine D lam
  constrMat := (lassoConicA n).submatrix (lassoRowEquiv n) finSumFinEquiv.symm
  rhs := AffineMap.const ℝ (Fin p → ℝ) 0
  cones := fun _ ↦ nonnegOrthant (n + n)
  paramSet := boxCone xLo xHi
  posSemidef_quadMat := (lassoConicP_posSemidef D).submatrix finSumFinEquiv.symm
  isConvexPolyhedron_paramSet := isConvexPolyhedron_boxCone xLo xHi
  selected_cones := fun _ ↦ Or.inr (Or.inl rfl)

/-- Primal feasibility in `lassoParametricQP` is equivalent to `-mu j ≤ z j ∧ z j ≤ mu j`
for every coordinate `j`. -/
theorem lassoParametricQP_isFeasible_iff {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)
    (xLo xHi x : Fin p → ℝ) (z mu : Fin n → ℝ) :
    (∃ r, (lassoParametricQP D lam xLo xHi).IsFeasible x
      ((Sum.elim z mu) ∘ finSumFinEquiv.symm) r) ↔
      ∀ j : Fin n, -mu j ≤ z j ∧ z j ≤ mu j := by
  have hmul : ∀ i : Fin (n + n),
      (((lassoConicA n).submatrix (lassoRowEquiv n) finSumFinEquiv.symm) *ᵥ
        ((Sum.elim z mu) ∘ finSumFinEquiv.symm)) ⟨0, i⟩ =
      (lassoConicA n *ᵥ Sum.elim z mu) (finSumFinEquiv.symm i) := by
    intro i
    change ∑ k : Fin (n + n),
      lassoConicA n (finSumFinEquiv.symm i) (finSumFinEquiv.symm k) *
        (Sum.elim z mu) (finSumFinEquiv.symm k) = _
    exact Fintype.sum_equiv finSumFinEquiv.symm
      (fun k ↦ lassoConicA n (finSumFinEquiv.symm i) (finSumFinEquiv.symm k) *
        (Sum.elim z mu) (finSumFinEquiv.symm k))
      (fun s ↦ lassoConicA n (finSumFinEquiv.symm i) s * Sum.elim z mu s)
      (fun _ ↦ rfl)
  constructor
  · rintro ⟨r, heq, hcone⟩
    refine (lassoConic_feasible_iff z mu).mp fun k ↦ ?_
    obtain ⟨i, rfl⟩ := finSumFinEquiv.symm.surjective k
    have hrow := congr_fun heq ⟨0, i⟩
    simp only [Pi.add_apply, lassoParametricQP, AffineMap.const_apply, Pi.zero_apply] at hrow
    have hr := hcone 0 i
    rw [hmul i] at hrow
    linarith
  · intro hbox
    have hconic := (lassoConic_feasible_iff z mu).mpr hbox
    refine ⟨-(lassoParametricQP D lam xLo xHi).constrMat *ᵥ ((Sum.elim z mu) ∘ finSumFinEquiv.symm),
      ?_, ?_⟩
    · ext ⟨l, i⟩
      have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, lassoParametricQP,
        AffineMap.const_apply, Pi.zero_apply]
      ring
    · intro l i
      have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      simp only [Pi.neg_apply, Matrix.neg_mulVec, lassoParametricQP]
      rw [hmul i]
      exact hconic (finSumFinEquiv.symm i)

/-- For `lam > 0`, `(zStar, |zStar|)` is globally optimal in `lassoParametricQP` at `x`
if and only if `zStar` minimizes `lassoObj D x lam`. -/
theorem lassoParametricQP_isOptimal_iff {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (xLo xHi x : Fin p → ℝ) (zStar : Fin n → ℝ) :
    (lassoParametricQP D lam xLo xHi).IsOptimal x
      ((Sum.elim zStar (fun j ↦ |zStar j|)) ∘ finSumFinEquiv.symm) ↔
      ∀ z : Fin n → ℝ, lassoObj D x lam zStar ≤ lassoObj D x lam z := by
  have hobj : ∀ z mu : Fin n → ℝ,
      (lassoParametricQP D lam xLo xHi).obj ((Sum.elim z mu) ∘ finSumFinEquiv.symm) x =
        lassoQpObj D x lam z mu := by
    intro z mu
    rw [← lassoConic_obj_eq D x lam z mu, ParametricQP.obj_def]
    dsimp [lassoParametricQP]
    rw [lassoLinCostAffine_apply]
    have hquad : dotProduct ((Sum.elim z mu) ∘ finSumFinEquiv.symm)
        (((lassoConicP D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *ᵥ
          ((Sum.elim z mu) ∘ finSumFinEquiv.symm)) =
        dotProduct (Sum.elim z mu) (lassoConicP D *ᵥ Sum.elim z mu) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
      exact Fintype.sum_equiv finSumFinEquiv.symm _
        (fun s ↦ Sum.elim z mu s * ∑ t, lassoConicP D s t * Sum.elim z mu t)
        (fun i ↦ by
          congr 1
          exact Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun _ ↦ rfl))
    have hlin : dotProduct ((lassoConicQ D x lam) ∘ finSumFinEquiv.symm)
        ((Sum.elim z mu) ∘ finSumFinEquiv.symm) =
        dotProduct (lassoConicQ D x lam) (Sum.elim z mu) := by
      simp only [dotProduct, Function.comp_apply]
      exact Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun _ ↦ rfl)
    rw [hquad, hlin]
  rw [← lassoQp_minimizer_iff D x hlam zStar, ParametricQP.isOptimal_iff]
  constructor
  · rintro ⟨_, hmin⟩ z mu hbox
    obtain ⟨r, hr⟩ := (lassoParametricQP_isFeasible_iff D lam xLo xHi x z mu).mpr hbox
    have hle := hmin _ r hr
    rwa [hobj, hobj] at hle
  · intro hmin
    refine ⟨(lassoParametricQP_isFeasible_iff D lam xLo xHi x zStar _).mpr
      fun j ↦ ⟨neg_abs_le (zStar j), le_abs_self (zStar j)⟩, ?_⟩
    intro u r hr
    let z : Fin n → ℝ := fun j ↦ u (finSumFinEquiv (Sum.inl j))
    let mu : Fin n → ℝ := fun j ↦ u (finSumFinEquiv (Sum.inr j))
    have hu : u = (Sum.elim z mu) ∘ finSumFinEquiv.symm := by
      ext k
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases s with j | j
      · rfl
      · rfl
    rw [hu] at hr ⊢
    have hbox := (lassoParametricQP_isFeasible_iff D lam xLo xHi x z mu).mp ⟨r, hr⟩
    rw [hobj, hobj]
    exact hmin z mu hbox

/-- Block row dimensions `[(2 n_e + n_s), n_d]` for the two conic blocks of
`minCostFlowParametricQP`. -/
def minCostFlowBlockDim (nS nD nE : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => (nE + nE) + nS
  | ⟨1, _⟩ => nD

private def minCostFlowRowEquiv (nS nD nE : ℕ) :
    (Σ l : Fin 2, Fin (minCostFlowBlockDim nS nD nE l)) ≃
      (Fin nE ⊕ Fin nE) ⊕ (Fin nS ⊕ Fin nD) where
  toFun
    | ⟨⟨0, _⟩, i⟩ =>
      match finSumFinEquiv.symm i with
      | Sum.inl k => Sum.inl (finSumFinEquiv.symm k)
      | Sum.inr j => Sum.inr (Sum.inl j)
    | ⟨⟨1, _⟩, i⟩ => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl k => ⟨0, finSumFinEquiv (Sum.inl (finSumFinEquiv k))⟩
    | Sum.inr (Sum.inl j) => ⟨0, finSumFinEquiv (Sum.inr j)⟩
    | Sum.inr (Sum.inr i) => ⟨1, i⟩
  left_inv := by
    rintro ⟨⟨l, hl⟩, i⟩
    rcases l with _ | _ | l
    · dsimp
      cases h : finSumFinEquiv.symm i with
      | inl k =>
        have hi : i = finSumFinEquiv (Sum.inl k) := by
          rw [← h]; exact (finSumFinEquiv.apply_symm_apply i).symm
        subst hi
        simp
      | inr j =>
        have hi : i = finSumFinEquiv (Sum.inr j) := by
          rw [← h]; exact (finSumFinEquiv.apply_symm_apply i).symm
        subst hi
        simp
    · rfl
    · omega
  right_inv := by
    rintro (s | (j | i))
    · change (match finSumFinEquiv.symm
          (finSumFinEquiv (Sum.inl (finSumFinEquiv s)) : Fin ((nE + nE) + nS)) with
        | Sum.inl k => Sum.inl (finSumFinEquiv.symm k)
        | Sum.inr j => Sum.inr (Sum.inl j)) = Sum.inl s
      rw [Equiv.symm_apply_apply]
      dsimp only
      rw [Equiv.symm_apply_apply]
    · change (match finSumFinEquiv.symm
          (finSumFinEquiv (Sum.inr j) : Fin ((nE + nE) + nS)) with
        | Sum.inl k => Sum.inl (finSumFinEquiv.symm k)
        | Sum.inr j => Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl j)
      rw [Equiv.symm_apply_apply]
    · rfl

private def minCostFlowRhsLinearPart (nS nD nE : ℕ) :
    (Fin nD → ℝ) →ₗ[ℝ] ((Σ l : Fin 2, Fin (minCostFlowBlockDim nS nD nE l)) → ℝ) where
  toFun v := (Sum.elim (Sum.elim (0 : Fin nE → ℝ) (0 : Fin nE → ℝ))
    (Sum.elim (0 : Fin nS → ℝ) v)) ∘ (minCostFlowRowEquiv nS nD nE)
  map_add' x y := by
    ext idx
    simp only [Pi.add_apply, Function.comp_apply]
    rcases minCostFlowRowEquiv nS nD nE idx with (k | k) | (j | i) <;> simp
  map_smul' r x := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rcases minCostFlowRowEquiv nS nD nE idx with (k | k) | (j | i) <;> simp

private def minCostFlowRhsAffine {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ) :
    (Fin nD → ℝ) →ᵃ[ℝ] ((Σ l : Fin 2, Fin (minCostFlowBlockDim nS nD nE l)) → ℝ) :=
  (minCostFlowRhsLinearPart nS nD nE).toAffineMap +
    AffineMap.const ℝ (Fin nD → ℝ)
      ((Sum.elim (Sum.elim (0 : Fin nE → ℝ) c) (Sum.elim bS (0 : Fin nD → ℝ))) ∘
        (minCostFlowRowEquiv nS nD nE))

private lemma minCostFlowRhsAffine_apply {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ)
    (x : Fin nD → ℝ) :
    minCostFlowRhsAffine c bS x = (minCostFlowB c bS x) ∘ (minCostFlowRowEquiv nS nD nE) := by
  ext idx
  simp only [minCostFlowRhsAffine, FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
    AffineMap.const_apply, minCostFlowRhsLinearPart, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply]
  rcases h : minCostFlowRowEquiv nS nD nE idx with (k | k) | (j | i) <;>
    simp

/-- Canonical `ParametricQP` (`eq:prob`) encoding the minimum-cost network flow linear program
(`prob:mincostflow`) with `P = 0` and block cones `ℝ₊^{2 n_e + n_s} × {0}^{n_d}`. -/
noncomputable def minCostFlowParametricQP {nS nD nE : ℕ}
    (aS : Matrix (Fin nS) (Fin nE) ℝ) (aD : Matrix (Fin nD) (Fin nE) ℝ)
    (c : Fin nE → ℝ) (mu : Fin nE → ℝ) (bS : Fin nS → ℝ) (xLo xHi : Fin nD → ℝ) :
    ParametricQP nE nD 2 (minCostFlowBlockDim nS nD nE) where
  quadMat := 0
  linCost := AffineMap.const ℝ (Fin nD → ℝ) mu
  constrMat := (minCostFlowA aS aD).submatrix (minCostFlowRowEquiv nS nD nE) id
  rhs := minCostFlowRhsAffine c bS
  cones := fun l ↦
    match l with
    | ⟨0, _⟩ => nonnegOrthant ((nE + nE) + nS)
    | ⟨1, _⟩ => zeroCone nD
  paramSet := boxCone xLo xHi
  posSemidef_quadMat := Matrix.PosSemidef.zero
  isConvexPolyhedron_paramSet := isConvexPolyhedron_boxCone xLo xHi
  selected_cones := fun l ↦ by
    rcases l with ⟨_ | _ | l, hl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · omega

/-- Primal feasibility in `minCostFlowParametricQP` is equivalent to the flow constraints
`A_s f ≤ b_s`, `A_d f = x`, and `0 ≤ f ≤ c`. -/
theorem minCostFlowParametricQP_isFeasible_iff {nS nD nE : ℕ}
    (aS : Matrix (Fin nS) (Fin nE) ℝ) (aD : Matrix (Fin nD) (Fin nE) ℝ)
    (c : Fin nE → ℝ) (mu : Fin nE → ℝ) (bS : Fin nS → ℝ) (xLo xHi x : Fin nD → ℝ)
    (f : Fin nE → ℝ) :
    (∃ r, (minCostFlowParametricQP aS aD c mu bS xLo xHi).IsFeasible x f r) ↔
      ((∀ i, (aS *ᵥ f) i ≤ bS i) ∧ aD *ᵥ f = x ∧ ∀ i, 0 ≤ f i ∧ f i ≤ c i) := by
  rw [← minCostFlow_conic_feasible_iff aS aD c bS x f]
  have hmul : ∀ idx,
      (((minCostFlowA aS aD).submatrix (minCostFlowRowEquiv nS nD nE) id) *ᵥ f) idx =
        (minCostFlowA aS aD *ᵥ f) (minCostFlowRowEquiv nS nD nE idx) := fun _ ↦ rfl
  constructor
  · rintro ⟨r, heq, hcone⟩
    have hslack : ∀ s,
        (minCostFlowB c bS x - minCostFlowA aS aD *ᵥ f) s =
          r ((minCostFlowRowEquiv nS nD nE).symm s) := by
      intro s
      have hrow := congr_fun heq ((minCostFlowRowEquiv nS nD nE).symm s)
      dsimp [minCostFlowParametricQP] at hrow
      rw [hmul, minCostFlowRhsAffine_apply] at hrow
      simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.sub_apply] at hrow ⊢
      linarith
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hslack (Sum.inl (Sum.inl i))]
      exact hcone 0 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i))))
    · rw [hslack (Sum.inl (Sum.inr i))]
      exact hcone 0 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i))))
    · rw [hslack (Sum.inr (Sum.inl i))]
      exact hcone 0 (finSumFinEquiv (Sum.inr i))
    · rw [hslack (Sum.inr (Sum.inr i))]
      have h0 : (fun j ↦ r ⟨1, j⟩) = 0 := hcone 1
      exact congr_fun h0 i
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun idx ↦
        (minCostFlowB c bS x - minCostFlowA aS aD *ᵥ f) (minCostFlowRowEquiv nS nD nE idx),
      ?_, ?_⟩
    · ext idx
      dsimp [minCostFlowParametricQP]
      rw [hmul idx, minCostFlowRhsAffine_apply]
      simp only [Function.comp_apply]
      ring
    · intro l
      rcases l with ⟨_ | _ | l, hl⟩
      · intro i
        change 0 ≤ (minCostFlowB c bS x - minCostFlowA aS aD *ᵥ f)
          (minCostFlowRowEquiv nS nD nE ⟨0, i⟩)
        simp only [minCostFlowRowEquiv, Equiv.coe_fn_mk]
        cases h1k : finSumFinEquiv.symm i with
        | inl k =>
          dsimp only
          cases h2k : finSumFinEquiv.symm k with
          | inl j => exact h1 j
          | inr j => exact h2 j
        | inr j => exact h3 j
      · ext i
        exact h4 i
      · omega

/-- Equivalence flattening the `(Fin nE ⊕ Fin nE) ⊕ (Fin nS ⊕ Fin nD)` constraint index of
`minCostFlowA` onto `Fin ((nE + nE) + (nS + nD))` for `pdhgVanillaStep`. -/
def minCostFlowFlatEquiv (nS nD nE : ℕ) :
    Fin ((nE + nE) + (nS + nD)) ≃ (Fin nE ⊕ Fin nE) ⊕ (Fin nS ⊕ Fin nD) :=
  finSumFinEquiv.symm.trans (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm)

private lemma minCostFlowFlat_mulVec {nS nD nE : ℕ}
    (aS : Matrix (Fin nS) (Fin nE) ℝ) (aD : Matrix (Fin nD) (Fin nE) ℝ)
    (f : Fin nE → ℝ) (idx : Fin ((nE + nE) + (nS + nD))) :
    (((minCostFlowA aS aD).submatrix (minCostFlowFlatEquiv nS nD nE) id) *ᵥ f) idx =
      (minCostFlowA aS aD *ᵥ f) (minCostFlowFlatEquiv nS nD nE idx) := rfl

/-- Every primal-dual fixed point `(fStar, wStar)` of standard PDHG (`eq:pdhg_vanilla`) on the
flattened inequality form `min {muᵀ f | A_flat f ≤ b_flat(x)}` is globally optimal in
`minCostFlowParametricQP` whenever `fStar` satisfies the equality block `A_d fStar = x`. -/
theorem minCostFlowParametricQP_isOptimal_of_pdhg_fixedPoint {nS nD nE : ℕ}
    (aS : Matrix (Fin nS) (Fin nE) ℝ) (aD : Matrix (Fin nD) (Fin nE) ℝ)
    (c : Fin nE → ℝ) (mu : Fin nE → ℝ) (bS : Fin nS → ℝ) (xLo xHi x : Fin nD → ℝ)
    {eta : ℝ} (heta : 0 < eta)
    (fStar : Fin nE → ℝ) (wStar : Fin ((nE + nE) + (nS + nD)) → ℝ)
    (hfix :
      pdhgVanillaStep ((minCostFlowA aS aD).submatrix (minCostFlowFlatEquiv nS nD nE) id)
        ((minCostFlowB c bS x) ∘ (minCostFlowFlatEquiv nS nD nE)) mu eta fStar wStar =
        (fStar, wStar))
    (heq : aD *ᵥ fStar = x) :
    (minCostFlowParametricQP aS aD c mu bS xLo xHi).IsOptimal x fStar := by
  obtain ⟨hineq, hopt⟩ := pdhgVanilla_fixedPoint_primal_optimal
    ((minCostFlowA aS aD).submatrix (minCostFlowFlatEquiv nS nD nE) id)
    ((minCostFlowB c bS x) ∘ (minCostFlowFlatEquiv nS nD nE)) mu heta fStar wStar hfix
  have hfeas_flow : (∀ i, (aS *ᵥ fStar) i ≤ bS i) ∧ aD *ᵥ fStar = x ∧
      ∀ i, 0 ≤ fStar i ∧ fStar i ≤ c i := by
    refine ⟨fun i ↦ ?_, heq, fun i ↦ ⟨?_, ?_⟩⟩
    · have hi := hineq ((minCostFlowFlatEquiv nS nD nE).symm (Sum.inr (Sum.inl i)))
      rw [minCostFlowFlat_mulVec] at hi
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
      rw [minCostFlowA_mulVec] at hi
      simpa using hi
    · have hi := hineq ((minCostFlowFlatEquiv nS nD nE).symm (Sum.inl (Sum.inl i)))
      rw [minCostFlowFlat_mulVec] at hi
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
      rw [minCostFlowA_mulVec] at hi
      simpa using hi
    · have hi := hineq ((minCostFlowFlatEquiv nS nD nE).symm (Sum.inl (Sum.inr i)))
      rw [minCostFlowFlat_mulVec] at hi
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
      rw [minCostFlowA_mulVec] at hi
      simpa using hi
  refine ⟨(minCostFlowParametricQP_isFeasible_iff aS aD c mu bS xLo xHi x fStar).mpr hfeas_flow, ?_⟩
  intro f r hr
  obtain ⟨hS, hD, hfc⟩ := (minCostFlowParametricQP_isFeasible_iff aS aD c mu bS xLo xHi x f).mp
    ⟨r, hr⟩
  have hle_b : ∀ idx,
      (((minCostFlowA aS aD).submatrix (minCostFlowFlatEquiv nS nD nE) id) *ᵥ f) idx ≤
        ((minCostFlowB c bS x) ∘ (minCostFlowFlatEquiv nS nD nE)) idx := by
    intro idx
    rw [minCostFlowFlat_mulVec]
    simp only [Function.comp_apply]
    rw [minCostFlowA_mulVec]
    rcases minCostFlowFlatEquiv nS nD nE idx with ((i | i) | (j | k))
    · simp only [Sum.elim_inl, Pi.neg_apply, minCostFlowB_inl_inl]
      linarith [(hfc i).1]
    · simp only [Sum.elim_inl, minCostFlowB_inl_inr]
      exact (hfc i).2
    · simp only [Sum.elim_inr, minCostFlowB_inr_inl]
      exact hS j
    · simp only [Sum.elim_inr, minCostFlowB_inr_inr]
      exact (congr_fun hD k).le
  rw [ParametricQP.obj_eq_dotProduct_of_quadMat_eq_zero _ rfl,
    ParametricQP.obj_eq_dotProduct_of_quadMat_eq_zero _ rfl]
  exact hopt f hle_b

end ParametricQPInstances

/-! ### Section 4: End-to-End OBBT Verification on Piecewise-Affine Algorithms -/

section ObbtAlgorithmIntegration

/-- End-to-end soundness and tightening of convex-hull OBBT (`prob:optboundtightLP`) for ISTA
trajectories (`eq:istastep`), alongside coordinatewise membership in the polyhedral
soft-thresholding convex hull `Optimization.IsSoftThreshHullPolytope`
(`thm:softthreshold_convhull`). -/
theorem ista_obbtConvexHull_sound_and_tighten {p n K : ℕ}
    (D : Matrix (Fin p) (Fin n) ℝ) {eta lam : ℝ} (hpos : 0 < lam * eta)
    (S : Set (Fin n → ℝ)) (X : Set (Fin p → ℝ))
    (lb ub : Fin (K + 1) → (Fin n → ℝ))
    (xLo xHi : Fin p → ℝ)
    (s : Fin (K + 1) → (Fin n → ℝ)) (x : Fin p → ℝ)
    (hs0 : s 0 ∈ S) (hx : x ∈ X)
    (hxBox : ∀ j : Fin p, xLo j ≤ x j ∧ x j ≤ xHi j)
    (hstep : ∀ k : Fin K, s k.succ = istaStep D eta lam (s k.castSucc) x)
    (hbox : ∀ k : Fin (K + 1), ∀ i : Fin n, lb k i ≤ s k i ∧ s k i ≤ ub k i) :
    (∀ k : Fin K, ∀ i : Fin n,
      Optimization.IsSoftThreshHullPolytope
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i)
        (Sum.elim (lb k.castSucc) xLo) (Sum.elim (ub k.castSucc) xHi)
        (lam * eta) (Sum.elim (s k.castSucc) x) (s k.succ i)) ∧
    (let R_conv : Fin K → (Fin p → ℝ) → Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      fun _ x' ↦ convexHull ℝ { uv : (Fin n → ℝ) × (Fin n → ℝ) |
        uv.2 = istaStep D eta lam uv.1 x' }
    ∀ i : Fin n,
      lb (Fin.last K) i ≤ obbtLowerBound S X R_conv lb ub (Fin.last K) i ∧
      obbtLowerBound S X R_conv lb ub (Fin.last K) i ≤ s (Fin.last K) i ∧
      s (Fin.last K) i ≤ obbtUpperBound S X R_conv lb ub (Fin.last K) i ∧
      obbtUpperBound S X R_conv lb ub (Fin.last K) i ≤ ub (Fin.last K) i) := by
  refine ⟨fun k i ↦ ?_,
    obbtConvexHull_final_sound_and_tighten (istaStep D eta lam) S X lb ub s x hs0 hx hstep hbox⟩
  rw [hstep k]
  refine istaStep_mem_softThreshHullPolytope D hpos
    (Sum.elim (lb k.castSucc) xLo) (Sum.elim (ub k.castSucc) xHi) ?_ i
  rintro (j | j)
  · exact hbox k.castSucc j
  · exact hxBox j

/-- End-to-end soundness and tightening of convex-hull OBBT (`prob:optboundtightLP`) for orthant
PGD trajectories (`eq:relustep`), alongside coordinatewise membership in the polyhedral ReLU
convex hull `Optimization.IsReLUHullPolytope` (`thm:relu_convhull`). -/
theorem orthantPgd_obbtConvexHull_sound_and_tighten {n K : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (S X : Set (Fin n → ℝ))
    (lb ub : Fin (K + 1) → (Fin n → ℝ))
    (xLo xHi : Fin n → ℝ)
    (s : Fin (K + 1) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hs0 : s 0 ∈ S) (hx : x ∈ X)
    (hxBox : ∀ j : Fin n, xLo j ≤ x j ∧ x j ≤ xHi j)
    (hstep : ∀ k : Fin K, s k.succ = orthantPgdStep P eta (s k.castSucc) x)
    (hbox : ∀ k : Fin (K + 1), ∀ i : Fin n, lb k i ≤ s k i ∧ s k i ≤ ub k i) :
    (∀ k : Fin K, ∀ i : Fin n,
      Optimization.IsReLUHullPolytope
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        (Sum.elim (lb k.castSucc) xLo) (Sum.elim (ub k.castSucc) xHi)
        0 (Sum.elim (s k.castSucc) x) (s k.succ i)) ∧
    (let R_conv : Fin K → (Fin n → ℝ) → Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      fun _ x' ↦ convexHull ℝ { uv : (Fin n → ℝ) × (Fin n → ℝ) |
        uv.2 = orthantPgdStep P eta uv.1 x' }
    ∀ i : Fin n,
      lb (Fin.last K) i ≤ obbtLowerBound S X R_conv lb ub (Fin.last K) i ∧
      obbtLowerBound S X R_conv lb ub (Fin.last K) i ≤ s (Fin.last K) i ∧
      s (Fin.last K) i ≤ obbtUpperBound S X R_conv lb ub (Fin.last K) i ∧
      obbtUpperBound S X R_conv lb ub (Fin.last K) i ≤ ub (Fin.last K) i) := by
  refine ⟨fun k i ↦ ?_,
    obbtConvexHull_final_sound_and_tighten (orthantPgdStep P eta) S X lb ub s x hs0 hx hstep hbox⟩
  rw [hstep k]
  refine orthantPgdStep_mem_reluHull P eta
    (Sum.elim (lb k.castSucc) xLo) (Sum.elim (ub k.castSucc) xHi) ?_ i
  rintro (j | j)
  · exact hbox k.castSucc j
  · exact hxBox j

/-- End-to-end soundness and tightening of convex-hull OBBT (`prob:optboundtightLP`) for box PGD
trajectories (`eq:sat-lin`), alongside coordinatewise membership in the polyhedral saturated-linear
convex hull `Optimization.IsSatLinHullPolytope` (`thm:satlin_hull`). -/
theorem boxPgd_obbtConvexHull_sound_and_tighten {n K : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ) (b c : Fin n → ℝ)
    (hbc : ∀ i : Fin n, b i < c i)
    (S X : Set (Fin n → ℝ))
    (lb ub : Fin (K + 1) → (Fin n → ℝ))
    (xLo xHi : Fin n → ℝ)
    (s : Fin (K + 1) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hs0 : s 0 ∈ S) (hx : x ∈ X)
    (hxBox : ∀ j : Fin n, xLo j ≤ x j ∧ x j ≤ xHi j)
    (hstep : ∀ k : Fin K, s k.succ = boxPgdStep P eta b c (s k.castSucc) x)
    (hbox : ∀ k : Fin (K + 1), ∀ i : Fin n, lb k i ≤ s k i ∧ s k i ≤ ub k i) :
    (∀ k : Fin K, ∀ i : Fin n,
      Optimization.IsSatLinHullPolytope
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        (Sum.elim (lb k.castSucc) xLo) (Sum.elim (ub k.castSucc) xHi)
        (b i) (c i) (Sum.elim (s k.castSucc) x) (s k.succ i)) ∧
    (let R_conv : Fin K → (Fin n → ℝ) → Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      fun _ x' ↦ convexHull ℝ { uv : (Fin n → ℝ) × (Fin n → ℝ) |
        uv.2 = boxPgdStep P eta b c uv.1 x' }
    ∀ i : Fin n,
      lb (Fin.last K) i ≤ obbtLowerBound S X R_conv lb ub (Fin.last K) i ∧
      obbtLowerBound S X R_conv lb ub (Fin.last K) i ≤ s (Fin.last K) i ∧
      s (Fin.last K) i ≤ obbtUpperBound S X R_conv lb ub (Fin.last K) i ∧
      obbtUpperBound S X R_conv lb ub (Fin.last K) i ≤ ub (Fin.last K) i) := by
  refine ⟨fun k i ↦ ?_,
    obbtConvexHull_final_sound_and_tighten (boxPgdStep P eta b c) S X lb ub s x hs0 hx hstep hbox⟩
  rw [hstep k]
  refine boxPgdStep_mem_satLinHull P eta b c
    (Sum.elim (lb k.castSucc) xLo) (Sum.elim (ub k.castSucc) xHi) ?_ i (hbc i)
  rintro (j | j)
  · exact hbox k.castSucc j
  · exact hxBox j

end ObbtAlgorithmIntegration

/-! ### Section 5: Erratum Counterexample for Soft-Thresholding Branch Thresholds -/

section SoftThresholdErratum

/-- **Erratum witness for `thm:softthreshold_convhull` (Section 2.3, lines 583–584)**:
The displayed piecewise definition in the preprint states `w = aᵀ y - λ` whenever `ℓ_J ≥ 0`
(and `w = aᵀ y + λ` whenever `u_J ≤ 0`), whereas the true condition for the active positive
linear branch to cover the entire box is `ℓ_J ≥ λ` (`u_J ≤ -λ` for the negative branch).
For `d = 1`, `a = (1)`, `y̲ = (0)`, `ȳ = (2)`, and `λ = 1`, we have `ℓ_J = 0 ≥ 0`, and the point
`(y, w) = ((0), 0)` lies in `Φ ⊆ conv(Φ)`, yet `w = 0 ≠ aᵀ y - λ = -1`. -/
theorem erratum_softThreshold_case_split_zero_threshold :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let lb : Fin 1 → ℝ := fun _ ↦ 0
    let ub : Fin 1 → ℝ := fun _ ↦ 2
    let y : Fin 1 → ℝ := fun _ ↦ 0
    let w : ℝ := 0
    0 ≤ Optimization.boxMin a lb ub ∧
      (y, w) ∈ convexHull ℝ (Optimization.graphOnBox a lb ub (Optimization.softThreshold 1)) ∧
      w ≠ dotProduct a y - 1 := by
  intro a lb ub y w
  refine ⟨?_, ?_, ?_⟩
  · rw [Optimization.boxMin_def, Optimization.subsetLowerBound_def]
    have hc : ({(0 : Fin 1)}ᶜ : Finset (Fin 1)) = ∅ := by
      ext z; fin_cases z; simp
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc,
      Finset.sum_empty, add_zero]
    rw [Optimization.lowerCorner_of_nonneg _ _ (by norm_num [a])]
    norm_num [a, lb]
  · refine subset_convexHull ℝ _ ⟨fun _ ↦ ⟨le_rfl, by norm_num⟩, ?_⟩
    simp [a, y, w, Optimization.softThreshold_zero (zero_le_one : (0 : ℝ) ≤ 1)]
  · norm_num [a, y, w]

end SoftThresholdErratum

end

end Papers.arxiv_2412_11330
