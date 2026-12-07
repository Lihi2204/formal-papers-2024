module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilgam Latypov, Yuriy Dorn,
   "$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation
   Costs in Lipschitz Functions", arXiv:2410.03023, https://arxiv.org/abs/2410.03023v2, DOI:
   https://doi.org/10.1007/s43069-024-00411-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_03023.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Strong

/-!
# Coordinatewise Clipping, Problem `(CAoLF)`, Smoothness, and Problem `(APPROX)`

This module formalizes the coordinatewise clipping operator, Problem `(CAoLF)`, gradient
Lipschitzness and concavity approximations, Problem `(APPROX)`, and convexity of the approximated
feasible sets from Sections 3.1, 3.2, and 4 of Latypov and Dorn (arXiv:2410.03023v2), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Coordinatewise monotonicity and clipping**: `CoordMonotonicity`, `HasCoordMonotonicity`,
  `HasCoordMonotonicityPiLp`, the literal positive clipping formula `clipLiteral`, the signed
  displacement `clipSigned`, the coordinatewise projection `projGray` onto the monotone favorable
  region `InGrayRegion`, their exact algebraic and $\ell_p$-norm identities, monotonicity bounds
  `f (projGray dir xref x) ≤ f xref`, and convexity of `x ↦ ‖WithLp.toLp p (clipLiteral ...)‖`.
- **Competitiveness Approximation on Lipschitz Functions `(CAoLF)`**: `CaolfFeasible`,
  `CaolfSignedFeasible`, general coordinate-norm `CaolfCoordFeasible` and
  `CaolfCoordSignedFeasible`, `IsCaolfOptimal`, `caolfObj`, compactness-based existence, and
  convexity of the `(CAoLF)` feasible set (`caolf_feasible_convex`).
- **Smooth/concave approximations and `(APPROX)`**: canonical `TauCeti.IsLipschitzGradOn` and
  `TauCeti.HasLipschitzGrad`, first-order convex and concave supporting-hyperplane inequalities on
  convex sets (`convexOn_add_inner_le_of_hasFDerivAt`, `convexOn_sub_le_inner_of_hasFDerivAt`,
  `concaveOn_le_add_inner_of_hasFDerivAt`, `concaveOn_sub_le_inner_of_hasFDerivAt`), concave and
  convex-smooth $\gamma$-competitiveness bounds (`concaveOn_le_one_add_mul_of_hasFDerivAt`,
  `convexOn_sub_le_quad_of_isLipschitzGradOn`, `convexOn_le_one_add_mul_of_isLipschitzGradOn`,
  `convexOn_quad_approx`), `ApproxFeasible`, `IsApproxOptimal`, `approx_feasible_convex`, and
  `approxFeasible_implies_swcmFeasible`.
-/

public section

open scoped ENNReal NNReal RealInnerProductSpace

/-- Local gradient-Lipschitzness on a set `K` in an inner product space. -/
structure _root_.TauCeti.IsLipschitzGradOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : ℝ) (f : E → ℝ) (g : E → E) (K : Set E) : Prop where
  hasFDerivAt : ∀ ⦃x : E⦄, x ∈ K → HasFDerivAt f (innerSL ℝ (g x)) x
  lipschitz : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ‖g x - g y‖ ≤ L * ‖x - y‖

namespace Papers.arxiv_2410_03023

/-! ### Coordinatewise monotonicity and clipping operators -/

/-- Coordinatewise monotonicity specification for an objective criterion along a coordinate:
nondecreasing (`increasing`), nonincreasing (`decreasing`), or unrestricted (`none`). -/
inductive CoordMonotonicity : Type
  | increasing
  | decreasing
  | none
  deriving DecidableEq, Repr

/-- Default `CoordMonotonicity` value (`.none`). -/
instance instInhabitedCoordMonotonicity : Inhabited CoordMonotonicity := ⟨.none⟩

section Clipping

variable {ι : Type*}

/-- A function `f : (ι → ℝ) → ℝ` has coordinatewise monotonicity specified by `dir` on `S` if
varying any single coordinate `j` nondecreasingly within `S` makes `f` nondecreasing when
`dir j = .increasing` and nonincreasing when `dir j = .decreasing`. -/
def HasCoordMonotonicity (dir : ι → CoordMonotonicity) (S : Set (ι → ℝ))
    (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ j : ι, ∀ x ∈ S, ∀ y ∈ S, (∀ k ≠ j, x k = y k) → x j ≤ y j →
    (dir j = .increasing → f x ≤ f y) ∧ (dir j = .decreasing → f y ≤ f x)

/-- Definitional equality for `HasCoordMonotonicity`. -/
theorem hasCoordMonotonicity_def (dir : ι → CoordMonotonicity) (S : Set (ι → ℝ))
    (f : (ι → ℝ) → ℝ) :
    HasCoordMonotonicity dir S f =
      (∀ j : ι, ∀ x ∈ S, ∀ y ∈ S, (∀ k ≠ j, x k = y k) → x j ≤ y j →
        (dir j = .increasing → f x ≤ f y) ∧ (dir j = .decreasing → f y ≤ f x)) := (rfl)

/-- Logical characterization of `HasCoordMonotonicity`. -/
@[simp, grind =]
theorem hasCoordMonotonicity_iff {dir : ι → CoordMonotonicity} {S : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} :
    HasCoordMonotonicity dir S f ↔
      ∀ j : ι, ∀ x ∈ S, ∀ y ∈ S, (∀ k ≠ j, x k = y k) → x j ≤ y j →
        (dir j = .increasing → f x ≤ f y) ∧ (dir j = .decreasing → f y ≤ f x) := Iff.rfl

/-- Increasing-coordinate projection for `HasCoordMonotonicity`. -/
theorem HasCoordMonotonicity.le_of_increasing {dir : ι → CoordMonotonicity} {S : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} (hf : HasCoordMonotonicity dir S f) {j : ι} (hj : dir j = .increasing)
    {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S) (heq : ∀ k ≠ j, x k = y k) (hle : x j ≤ y j) :
    f x ≤ f y := (hf j x hx y hy heq hle).1 hj

/-- Decreasing-coordinate projection for `HasCoordMonotonicity`. -/
theorem HasCoordMonotonicity.le_of_decreasing {dir : ι → CoordMonotonicity} {S : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} (hf : HasCoordMonotonicity dir S f) {j : ι} (hj : dir j = .decreasing)
    {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S) (heq : ∀ k ≠ j, x k = y k) (hle : x j ≤ y j) :
    f y ≤ f x := (hf j x hx y hy heq hle).2 hj

/-- Restriction of `HasCoordMonotonicity` to a subset `S' ⊆ S`. -/
theorem HasCoordMonotonicity.mono_set {dir : ι → CoordMonotonicity} {S S' : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} (hsub : S' ⊆ S) (hf : HasCoordMonotonicity dir S f) :
    HasCoordMonotonicity dir S' f :=
  fun j x hx y hy heq hle ↦ hf j x (hsub hx) y (hsub hy) heq hle

/-- Unrestricted coordinate monotonicity (`fun _ ↦ .none`) holds vacuously for every function. -/
theorem hasCoordMonotonicity_none (S : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) :
    HasCoordMonotonicity (fun _ ↦ .none) S f := by intro _ _ _ _ _ _ _; simp

/-- Coordinatewise monotonicity predicate on `PiLp p (fun _ : ι ↦ ℝ)`, expressed via
`WithLp.ofLp`. -/
def HasCoordMonotonicityPiLp (p : ℝ≥0∞) (dir : ι → CoordMonotonicity)
    (S : Set (PiLp p (fun _ : ι ↦ ℝ))) (f : PiLp p (fun _ : ι ↦ ℝ) → ℝ) : Prop :=
  ∀ j : ι, ∀ x ∈ S, ∀ y ∈ S, (∀ k ≠ j, x.ofLp k = y.ofLp k) → x.ofLp j ≤ y.ofLp j →
    (dir j = .increasing → f x ≤ f y) ∧ (dir j = .decreasing → f y ≤ f x)

/-- Definitional equality for `HasCoordMonotonicityPiLp`. -/
theorem hasCoordMonotonicityPiLp_def (p : ℝ≥0∞) (dir : ι → CoordMonotonicity)
    (S : Set (PiLp p (fun _ : ι ↦ ℝ))) (f : PiLp p (fun _ : ι ↦ ℝ) → ℝ) :
    HasCoordMonotonicityPiLp p dir S f =
      (∀ j : ι, ∀ x ∈ S, ∀ y ∈ S, (∀ k ≠ j, x.ofLp k = y.ofLp k) → x.ofLp j ≤ y.ofLp j →
        (dir j = .increasing → f x ≤ f y) ∧ (dir j = .decreasing → f y ≤ f x)) := (rfl)

/-- Logical characterization of `HasCoordMonotonicityPiLp`. -/
@[simp, grind =]
theorem hasCoordMonotonicityPiLp_iff {p : ℝ≥0∞} {dir : ι → CoordMonotonicity}
    {S : Set (PiLp p (fun _ : ι ↦ ℝ))} {f : PiLp p (fun _ : ι ↦ ℝ) → ℝ} :
    HasCoordMonotonicityPiLp p dir S f ↔
      ∀ j : ι, ∀ x ∈ S, ∀ y ∈ S, (∀ k ≠ j, x.ofLp k = y.ofLp k) → x.ofLp j ≤ y.ofLp j →
        (dir j = .increasing → f x ≤ f y) ∧ (dir j = .decreasing → f y ≤ f x) := Iff.rfl

/-- Equivalence between `HasCoordMonotonicityPiLp` on `S` and `HasCoordMonotonicity` on
`WithLp.toLp p ⁻¹' S`. -/
theorem hasCoordMonotonicityPiLp_iff_hasCoordMonotonicity_preimage {p : ℝ≥0∞}
    {dir : ι → CoordMonotonicity} {S : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : PiLp p (fun _ : ι ↦ ℝ) → ℝ} :
    HasCoordMonotonicityPiLp p dir S f ↔
      HasCoordMonotonicity dir (WithLp.toLp p ⁻¹' S) (fun u ↦ f (WithLp.toLp p u)) := by
  refine ⟨fun hf j u hu v hv heq hle ↦ hf j (WithLp.toLp p u) hu (WithLp.toLp p v) hv heq hle,
    fun hf j x hx y hy heq hle ↦ ?_⟩
  simpa only [WithLp.toLp_ofLp] using
    hf j x.ofLp (by simpa using hx) y.ofLp (by simpa using hy) heq hle

/-- Equivalence between `HasCoordMonotonicityPiLp` on `S` and `HasCoordMonotonicity` on
`WithLp.ofLp '' S`. -/
theorem hasCoordMonotonicityPiLp_iff_hasCoordMonotonicity_image {p : ℝ≥0∞}
    {dir : ι → CoordMonotonicity} {S : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : PiLp p (fun _ : ι ↦ ℝ) → ℝ} :
    HasCoordMonotonicityPiLp p dir S f ↔
      HasCoordMonotonicity dir (WithLp.ofLp '' S) (fun u ↦ f (WithLp.toLp p u)) := by
  rw [hasCoordMonotonicityPiLp_iff_hasCoordMonotonicity_preimage]
  have hset : WithLp.ofLp '' S = WithLp.toLp p ⁻¹' S := by
    ext u
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ by simpa [← hxu] using hx, fun hu ↦ ⟨WithLp.toLp p u, hu, rfl⟩⟩
  rw [hset]

/-- Restriction of `HasCoordMonotonicityPiLp` to a subset `S' ⊆ S`. -/
theorem HasCoordMonotonicityPiLp.mono_set {p : ℝ≥0∞} {dir : ι → CoordMonotonicity}
    {S S' : Set (PiLp p (fun _ : ι ↦ ℝ))} {f : PiLp p (fun _ : ι ↦ ℝ) → ℝ} (hsub : S' ⊆ S)
    (hf : HasCoordMonotonicityPiLp p dir S f) :
    HasCoordMonotonicityPiLp p dir S' f :=
  fun j x hx y hy heq hle ↦ hf j x (hsub hx) y (hsub hy) heq hle

/-- Unrestricted coordinate monotonicity (`fun _ ↦ .none`) holds vacuously on `PiLp`. -/
theorem hasCoordMonotonicityPiLp_none (p : ℝ≥0∞) (S : Set (PiLp p (fun _ : ι ↦ ℝ)))
    (f : PiLp p (fun _ : ι ↦ ℝ) → ℝ) :
    HasCoordMonotonicityPiLp p (fun _ ↦ .none) S f := by intro _ _ _ _ _ _ _; simp

/-- Literal coordinatewise clipping operator `clipLiteral dir x y`, mapping increasing
coordinates to `max (x j - y j) 0`, decreasing coordinates to `max (y j - x j) 0`, and
unrestricted coordinates to `x j - y j`. -/
def clipLiteral (dir : ι → CoordMonotonicity) (x y : ι → ℝ) (j : ι) : ℝ :=
  match dir j with
  | .increasing => max (x j - y j) 0
  | .decreasing => max (y j - x j) 0
  | .none => x j - y j

/-- Unapplied definitional equality for `clipLiteral`. -/
theorem clipLiteral_def (dir : ι → CoordMonotonicity) (x y : ι → ℝ) :
    clipLiteral dir x y = fun j ↦
      match dir j with
      | .increasing => max (x j - y j) 0
      | .decreasing => max (y j - x j) 0
      | .none => x j - y j := (rfl)

/-- Coordinate evaluation rule for `clipLiteral`. -/
@[simp, grind =]
theorem clipLiteral_apply (dir : ι → CoordMonotonicity) (x y : ι → ℝ) (j : ι) :
    clipLiteral dir x y j =
      match dir j with
      | .increasing => max (x j - y j) 0
      | .decreasing => max (y j - x j) 0
      | .none => x j - y j := (rfl)

/-- With no monotonicity information, `clipLiteral` reduces to `x - y`. -/
@[simp, grind =]
theorem clipLiteral_none (x y : ι → ℝ) : clipLiteral (fun _ ↦ .none) x y = x - y := by ext j; simp

/-- Clipping a point against itself yields `0`. -/
@[simp, grind =]
theorem clipLiteral_self (dir : ι → CoordMonotonicity) (x : ι → ℝ) :
    clipLiteral dir x x = 0 := by ext j; rw [clipLiteral_apply]; cases dir j <;> simp

/-- Coordinatewise contraction: `|clipLiteral dir x y j| ≤ |x j - y j|`. -/
theorem abs_clipLiteral_le_abs_sub (dir : ι → CoordMonotonicity) (x y : ι → ℝ) (j : ι) :
    |clipLiteral dir x y j| ≤ |x j - y j| := by
  rw [clipLiteral_apply]
  cases dir j with
  | increasing =>
    by_cases h : x j - y j ≤ 0
    · simp [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]
  | decreasing =>
    by_cases h : y j - x j ≤ 0
    · simp [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h), abs_sub_comm]
  | none => exact le_rfl

/-- Signed coordinatewise clipping displacement `clipSigned dir x y`, mapping increasing
coordinates to `max (x j - y j) 0`, decreasing coordinates to `min (x j - y j) 0`, and
unrestricted coordinates to `x j - y j`. -/
def clipSigned (dir : ι → CoordMonotonicity) (x y : ι → ℝ) (j : ι) : ℝ :=
  match dir j with
  | .increasing => max (x j - y j) 0
  | .decreasing => min (x j - y j) 0
  | .none => x j - y j

/-- Unapplied definitional equality for `clipSigned`. -/
theorem clipSigned_def (dir : ι → CoordMonotonicity) (x y : ι → ℝ) :
    clipSigned dir x y = fun j ↦
      match dir j with
      | .increasing => max (x j - y j) 0
      | .decreasing => min (x j - y j) 0
      | .none => x j - y j := (rfl)

/-- Coordinate evaluation rule for `clipSigned`. -/
@[simp, grind =]
theorem clipSigned_apply (dir : ι → CoordMonotonicity) (x y : ι → ℝ) (j : ι) :
    clipSigned dir x y j =
      match dir j with
      | .increasing => max (x j - y j) 0
      | .decreasing => min (x j - y j) 0
      | .none => x j - y j := (rfl)

/-- At a `.decreasing` coordinate, `clipSigned` is the negation of `clipLiteral`. -/
theorem clipSigned_of_decreasing_eq_neg_clipLiteral {dir : ι → CoordMonotonicity} {j : ι}
    (hj : dir j = .decreasing) (x y : ι → ℝ) :
    clipSigned dir x y j = -clipLiteral dir x y j := by
  simp only [clipSigned_apply, clipLiteral_apply, hj]
  by_cases h : x j ≤ y j
  · rw [min_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · have hlt : y j < x j := not_le.mp h
    rw [min_eq_right (sub_nonneg.mpr hlt.le), max_eq_right (sub_nonpos.mpr hlt.le), neg_zero]

/-- With no monotonicity information, `clipSigned` reduces to `x - y`. -/
@[simp, grind =]
theorem clipSigned_none (x y : ι → ℝ) : clipSigned (fun _ ↦ .none) x y = x - y := by ext j; simp

/-- Signed clipping of a point against itself yields `0`. -/
@[simp, grind =]
theorem clipSigned_self (dir : ι → CoordMonotonicity) (x : ι → ℝ) :
    clipSigned dir x x = 0 := by ext j; rw [clipSigned_apply]; cases dir j <;> simp

/-- Coordinatewise projection `projGray dir xref x` onto the monotone favorable region anchored
at `xref`. -/
def projGray (dir : ι → CoordMonotonicity) (xref x : ι → ℝ) (j : ι) : ℝ :=
  match dir j with
  | .increasing => min (x j) (xref j)
  | .decreasing => max (x j) (xref j)
  | .none => xref j

/-- Unapplied definitional equality for `projGray`. -/
theorem projGray_def (dir : ι → CoordMonotonicity) (xref x : ι → ℝ) :
    projGray dir xref x = fun j ↦
      match dir j with
      | .increasing => min (x j) (xref j)
      | .decreasing => max (x j) (xref j)
      | .none => xref j := (rfl)

/-- Coordinate evaluation rule for `projGray`. -/
@[simp, grind =]
theorem projGray_apply (dir : ι → CoordMonotonicity) (xref x : ι → ℝ) (j : ι) :
    projGray dir xref x j =
      match dir j with
      | .increasing => min (x j) (xref j)
      | .decreasing => max (x j) (xref j)
      | .none => xref j := (rfl)

/-- Projecting the reference point `xref` onto its own favorable region returns `xref`. -/
@[simp, grind =]
theorem projGray_self (dir : ι → CoordMonotonicity) (xref : ι → ℝ) :
    projGray dir xref xref = xref := by ext j; rw [projGray_apply]; cases dir j <;> simp

/-- Every coordinate of `projGray dir xref x` equals either `xref j` or `x j`. -/
theorem projGray_apply_eq_or (dir : ι → CoordMonotonicity) (xref x : ι → ℝ) (j : ι) :
    projGray dir xref x j = xref j ∨ projGray dir xref x j = x j := by
  rw [projGray_apply]
  cases dir j with
  | increasing => exact Or.symm (min_choice (x j) (xref j))
  | decreasing => exact Or.symm (max_choice (x j) (xref j))
  | none => exact Or.inl rfl

/-- Membership in the monotone favorable ("gray") orthant anchored at `xref`: `y j ≤ xref j` on
increasing coordinates, `xref j ≤ y j` on decreasing coordinates, and `y j = xref j` on
unrestricted coordinates. -/
def InGrayRegion (dir : ι → CoordMonotonicity) (xref y : ι → ℝ) : Prop :=
  ∀ j : ι,
    match dir j with
    | .increasing => y j ≤ xref j
    | .decreasing => xref j ≤ y j
    | .none => y j = xref j

/-- Definitional equality for `InGrayRegion`. -/
theorem inGrayRegion_def (dir : ι → CoordMonotonicity) (xref y : ι → ℝ) :
    InGrayRegion dir xref y =
      (∀ j : ι,
        match dir j with
        | .increasing => y j ≤ xref j
        | .decreasing => xref j ≤ y j
        | .none => y j = xref j) := (rfl)

/-- Logical characterization of `InGrayRegion`. -/
@[simp, grind =]
theorem inGrayRegion_iff {dir : ι → CoordMonotonicity} {xref y : ι → ℝ} :
    InGrayRegion dir xref y ↔
      ∀ j : ι,
        match dir j with
        | .increasing => y j ≤ xref j
        | .decreasing => xref j ≤ y j
        | .none => y j = xref j := Iff.rfl

/-- The reference point `xref` lies in its own gray region. -/
theorem inGrayRegion_self (dir : ι → CoordMonotonicity) (xref : ι → ℝ) :
    InGrayRegion dir xref xref := by rw [inGrayRegion_iff]; intro j; cases dir j <;> simp

/-- Exact displacement identity `x - projGray dir xref x = clipSigned dir x xref`. -/
theorem sub_projGray_eq_clipSigned (dir : ι → CoordMonotonicity) (xref x : ι → ℝ) :
    x - projGray dir xref x = clipSigned dir x xref := by
  ext j
  simp only [Pi.sub_apply, projGray_apply, clipSigned_apply]
  cases dir j with
  | increasing =>
    by_cases h : x j ≤ xref j
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · have hlt : xref j < x j := not_le.mp h
      rw [min_eq_right hlt.le, max_eq_left (sub_nonneg.mpr hlt.le)]
  | decreasing =>
    by_cases h : x j ≤ xref j
    · rw [max_eq_right h, min_eq_left (sub_nonpos.mpr h)]
    · have hlt : xref j < x j := not_le.mp h
      rw [max_eq_left hlt.le, sub_self, min_eq_right (sub_nonneg.mpr hlt.le)]
  | none => rfl

/-- Reconstruction of `projGray` as `x - clipSigned dir x xref`. -/
theorem projGray_eq_sub_clipSigned (dir : ι → CoordMonotonicity) (xref x : ι → ℝ) :
    projGray dir xref x = x - clipSigned dir x xref := by
  rw [← sub_projGray_eq_clipSigned, sub_sub_self]

/-- The projection `projGray dir xref x` always lies in `InGrayRegion dir xref`. -/
theorem projGray_mem_grayRegion (dir : ι → CoordMonotonicity) (xref x : ι → ℝ) :
    InGrayRegion dir xref (projGray dir xref x) := by
  rw [inGrayRegion_iff]
  intro j
  rw [projGray_apply]
  cases dir j with
  | increasing => exact min_le_right _ _
  | decreasing => exact le_max_right _ _
  | none => rfl

/-- Fixed-point characterization of `projGray`: `projGray dir xref y = y` iff
`InGrayRegion dir xref y`. -/
theorem projGray_eq_self_iff_inGrayRegion {dir : ι → CoordMonotonicity} {xref y : ι → ℝ} :
    projGray dir xref y = y ↔ InGrayRegion dir xref y := by
  rw [funext_iff, inGrayRegion_iff]
  refine forall_congr' fun j ↦ ?_
  rw [projGray_apply]
  cases dir j with
  | increasing => exact min_eq_left_iff
  | decreasing => exact max_eq_left_iff
  | none => exact eq_comm

/-- Idempotency of `projGray dir xref`. -/
@[simp, grind =]
theorem projGray_idem (dir : ι → CoordMonotonicity) (xref x : ι → ℝ) :
    projGray dir xref (projGray dir xref x) = projGray dir xref x :=
  projGray_eq_self_iff_inGrayRegion.mpr (projGray_mem_grayRegion dir xref x)

/-- Vanishing characterization for `clipSigned`: `clipSigned dir y xref = 0` iff
`InGrayRegion dir xref y`. -/
theorem clipSigned_eq_zero_iff_inGrayRegion {dir : ι → CoordMonotonicity} {xref y : ι → ℝ} :
    clipSigned dir y xref = 0 ↔ InGrayRegion dir xref y := by
  rw [← sub_projGray_eq_clipSigned, sub_eq_zero, eq_comm, projGray_eq_self_iff_inGrayRegion]

/-- Coordinatewise absolute-value identity `|clipSigned dir x y j| = |clipLiteral dir x y j|`. -/
theorem abs_clipSigned_eq_abs_clipLiteral (dir : ι → CoordMonotonicity) (x y : ι → ℝ) (j : ι) :
    |clipSigned dir x y j| = |clipLiteral dir x y j| := by
  cases h : dir j with
  | increasing => simp [h]
  | decreasing => rw [clipSigned_of_decreasing_eq_neg_clipLiteral h, abs_neg]
  | none => simp [h]

/-- Vanishing characterization for `clipLiteral`: `clipLiteral dir y xref = 0` iff
`InGrayRegion dir xref y`. -/
theorem clipLiteral_eq_zero_iff_inGrayRegion {dir : ι → CoordMonotonicity} {xref y : ι → ℝ} :
    clipLiteral dir y xref = 0 ↔ InGrayRegion dir xref y := by
  rw [← clipSigned_eq_zero_iff_inGrayRegion, funext_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  change clipLiteral dir y xref j = 0 ↔ clipSigned dir y xref j = 0
  rw [← abs_eq_zero (a := clipLiteral dir y xref j),
    ← abs_eq_zero (a := clipSigned dir y xref j), abs_clipSigned_eq_abs_clipLiteral]

/-! ### `PiLp` lattice norm properties, monotonicity bounds, and convexity -/

/-- Coordinatewise absolute-value monotonicity of the `PiLp p` norm (`1 ≤ p`). -/
theorem norm_toLp_le_of_forall_abs_le [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ι → ℝ}
    (hle : ∀ j : ι, |u j| ≤ |v j|) :
    ‖WithLp.toLp p u‖ ≤ ‖WithLp.toLp p v‖ := by
  have hnn : ∀ j : ι, ‖(WithLp.toLp p u) j‖₊ ≤ ‖(WithLp.toLp p v) j‖₊ := fun j ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hle j
  rw [← coe_nnNorm, ← coe_nnNorm, NNReal.coe_le_coe]
  rcases p.dichotomy with rfl | hp
  · rw [← PiLp.nnNorm_ofLp, ← PiLp.nnNorm_ofLp, Pi.nnNorm_def, Pi.nnNorm_def]
    exact Finset.sup_mono_fun fun j _ ↦ hnn j
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    have hpt : p ≠ ∞ := p.toReal_pos_iff_ne_top.mp hp0
    rw [PiLp.nnNorm_eq_sum hpt, PiLp.nnNorm_eq_sum hpt]
    gcongr with j
    exact hnn j

/-- Coordinatewise absolute-value invariance of the `PiLp p` norm (`1 ≤ p`). -/
theorem norm_toLp_eq_of_forall_abs_eq [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : ι → ℝ}
    (heq : ∀ j : ι, |u j| = |v j|) :
    ‖WithLp.toLp p u‖ = ‖WithLp.toLp p v‖ :=
  le_antisymm
    (norm_toLp_le_of_forall_abs_le fun j ↦ (heq j).le)
    (norm_toLp_le_of_forall_abs_le fun j ↦ (heq j).ge)

/-- Exact equality of the `PiLp p` norms of `clipSigned` and `clipLiteral`. -/
theorem norm_toLp_clipSigned_eq_clipLiteral [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (dir : ι → CoordMonotonicity) (x y : ι → ℝ) :
    ‖WithLp.toLp p (clipSigned dir x y)‖ = ‖WithLp.toLp p (clipLiteral dir x y)‖ :=
  norm_toLp_eq_of_forall_abs_eq (abs_clipSigned_eq_abs_clipLiteral dir x y)

/-- Clipping never increases the `PiLp p` distance to the reference point. -/
theorem norm_toLp_clipLiteral_le_norm_sub [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (dir : ι → CoordMonotonicity) (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖WithLp.toLp p (clipLiteral dir x.ofLp y.ofLp)‖ ≤ ‖x - y‖ := by
  have hsub : x - y = WithLp.toLp p (x.ofLp - y.ofLp) := rfl
  rw [hsub]
  exact norm_toLp_le_of_forall_abs_le (abs_clipLiteral_le_abs_sub dir x.ofLp y.ofLp)

/-- Continuity of `x ↦ WithLp.toLp p (clipLiteral dir x.ofLp xref)` on `PiLp p`. -/
theorem continuous_toLp_clipLiteral {p : ℝ≥0∞} (dir : ι → CoordMonotonicity) (xref : ι → ℝ) :
    Continuous (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦
      WithLp.toLp p (clipLiteral dir x.ofLp xref)) := by
  refine (PiLp.continuous_toLp p (fun _ : ι ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  have hcoord : Continuous (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ x.ofLp j) :=
    PiLp.continuous_apply p (fun _ : ι ↦ ℝ) j
  simp only [clipLiteral_apply]
  cases dir j with
  | increasing => exact (hcoord.sub continuous_const).max continuous_const
  | decreasing => exact (continuous_const.sub hcoord).max continuous_const
  | none => exact hcoord.sub continuous_const

private theorem abs_clipLiteral_combo_le (dir : ι → CoordMonotonicity) (xref x₁ x₂ : ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (j : ι) :
    |clipLiteral dir (a • x₁ + b • x₂) xref j| ≤
      a * |clipLiteral dir x₁ xref j| + b * |clipLiteral dir x₂ xref j| := by
  simp only [clipLiteral_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases dir j with
  | increasing =>
    have hnn₁ : 0 ≤ max (x₁ j - xref j) 0 := le_max_right _ _
    have hnn₂ : 0 ≤ max (x₂ j - xref j) 0 := le_max_right _ _
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg hnn₁, abs_of_nonneg hnn₂]
    have hlin : a * x₁ j + b * x₂ j - xref j = a * (x₁ j - xref j) + b * (x₂ j - xref j) := by
      calc
        a * x₁ j + b * x₂ j - xref j = a * x₁ j + b * x₂ j - (a + b) * xref j := by
          rw [hab, one_mul]
        _ = a * (x₁ j - xref j) + b * (x₂ j - xref j) := by ring
    rw [hlin]
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha hnn₁) (mul_nonneg hb hnn₂))
  | decreasing =>
    have hnn₁ : 0 ≤ max (xref j - x₁ j) 0 := le_max_right _ _
    have hnn₂ : 0 ≤ max (xref j - x₂ j) 0 := le_max_right _ _
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg hnn₁, abs_of_nonneg hnn₂]
    have hlin : xref j - (a * x₁ j + b * x₂ j) = a * (xref j - x₁ j) + b * (xref j - x₂ j) := by
      calc
        xref j - (a * x₁ j + b * x₂ j) = (a + b) * xref j - (a * x₁ j + b * x₂ j) := by
          rw [hab, one_mul]
        _ = a * (xref j - x₁ j) + b * (xref j - x₂ j) := by ring
    rw [hlin]
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha hnn₁) (mul_nonneg hb hnn₂))
  | none =>
    have hlin : a * x₁ j + b * x₂ j - xref j = a * (x₁ j - xref j) + b * (x₂ j - xref j) := by
      calc
        a * x₁ j + b * x₂ j - xref j = a * x₁ j + b * x₂ j - (a + b) * xref j := by
          rw [hab, one_mul]
        _ = a * (x₁ j - xref j) + b * (x₂ j - xref j) := by ring
    rw [hlin]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Convexity of the `PiLp p` clipping norm `x ↦ ‖WithLp.toLp p (clipLiteral dir x.ofLp xref)‖`
for any `1 ≤ p ≤ ∞`. -/
theorem convexOn_norm_clipLiteral [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (dir : ι → CoordMonotonicity) (xref : ι → ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ ‖WithLp.toLp p (clipLiteral dir x.ofLp xref)‖) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  let u₁ : PiLp p (fun _ : ι ↦ ℝ) :=
    WithLp.toLp p (fun j ↦ |clipLiteral dir x₁.ofLp xref j|)
  let u₂ : PiLp p (fun _ : ι ↦ ℝ) :=
    WithLp.toLp p (fun j ↦ |clipLiteral dir x₂.ofLp xref j|)
  have hu₁ : ‖u₁‖ = ‖WithLp.toLp p (clipLiteral dir x₁.ofLp xref)‖ :=
    norm_toLp_eq_of_forall_abs_eq fun _ ↦ abs_abs _
  have hu₂ : ‖u₂‖ = ‖WithLp.toLp p (clipLiteral dir x₂.ofLp xref)‖ :=
    norm_toLp_eq_of_forall_abs_eq fun _ ↦ abs_abs _
  have hle :
      ‖WithLp.toLp p (clipLiteral dir (a • x₁ + b • x₂).ofLp xref)‖ ≤ ‖a • u₁ + b • u₂‖ := by
    have hcombo : a • u₁ + b • u₂ = WithLp.toLp p (a • u₁.ofLp + b • u₂.ofLp) := rfl
    rw [hcombo]
    refine norm_toLp_le_of_forall_abs_le fun j ↦ ?_
    have hpos : 0 ≤ (a • u₁.ofLp + b • u₂.ofLp) j :=
      add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))
    rw [abs_of_nonneg hpos]
    exact abs_clipLiteral_combo_le dir xref x₁.ofLp x₂.ofLp ha hb hab j
  calc
    ‖WithLp.toLp p (clipLiteral dir (a • x₁ + b • x₂).ofLp xref)‖ ≤ ‖a • u₁ + b • u₂‖ := hle
    _ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
    _ = a * ‖u₁‖ + b * ‖u₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a * ‖WithLp.toLp p (clipLiteral dir x₁.ofLp xref)‖ +
          b * ‖WithLp.toLp p (clipLiteral dir x₂.ofLp xref)‖ := by rw [hu₁, hu₂]

/-- Convexity of the `PiLp p` signed-clipping norm
`x ↦ ‖WithLp.toLp p (clipSigned dir x.ofLp xref)‖` for any `1 ≤ p ≤ ∞`. -/
theorem convexOn_norm_clipSigned [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (dir : ι → CoordMonotonicity) (xref : ι → ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ ‖WithLp.toLp p (clipSigned dir x.ofLp xref)‖) := by
  have heq : (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ ‖WithLp.toLp p (clipSigned dir x.ofLp xref)‖) =
      fun x ↦ ‖WithLp.toLp p (clipLiteral dir x.ofLp xref)‖ :=
    funext fun x ↦ norm_toLp_clipSigned_eq_clipLiteral p dir x.ofLp xref
  rw [heq]
  exact convexOn_norm_clipLiteral dir xref

/-- Coordinatewise monotonicity comparison on the gray-region projection: if every coordinatewise
hybrid vector between `xref` and `projGray dir xref x` belongs to `S` and `f` has coordinatewise
monotonicity `dir` on `S`, then `f (projGray dir xref x) ≤ f xref`. -/
theorem apply_projGray_le_of_hasCoordMonotonicity [Finite ι] {dir : ι → CoordMonotonicity}
    {S : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} (hf : HasCoordMonotonicity dir S f)
    {xref x : ι → ℝ}
    (hmem : ∀ z : ι → ℝ, (∀ j : ι, z j = xref j ∨ z j = projGray dir xref x j) → z ∈ S) :
    f (projGray dir xref x) ≤ f xref := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let y : ι → ℝ := projGray dir xref x
  let step : Finset ι → (ι → ℝ) := fun s k ↦ if k ∈ s then y k else xref k
  have hstep_mem : ∀ s : Finset ι, step s ∈ S := fun s ↦
    hmem (step s) fun k ↦ by by_cases hk : k ∈ s <;> simp [step, y, hk]
  have hmain : ∀ s : Finset ι, f (step s) ≤ f xref := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hemp : step ∅ = xref := by ext k; simp [step]
      rw [hemp]
    | insert j s hj ih =>
      refine (?_ : f (step (insert j s)) ≤ f (step s)).trans ih
      have hne : ∀ k ≠ j, step (insert j s) k = step s k := fun k hk ↦ by simp [step, hk]
      have h_in : step (insert j s) j = y j := by simp [step]
      have h_out : step s j = xref j := by simp [step, hj]
      cases hdir : dir j with
      | increasing =>
        have hle : step (insert j s) j ≤ step s j := by rw [h_in, h_out]; simp [y, hdir]
        exact hf.le_of_increasing hdir (hstep_mem _) (hstep_mem _) hne hle
      | decreasing =>
        have hle : step s j ≤ step (insert j s) j := by rw [h_in, h_out]; simp [y, hdir]
        exact hf.le_of_decreasing hdir (hstep_mem _) (hstep_mem _)
          (fun k hk ↦ (hne k hk).symm) hle
      | none =>
        have heq : step (insert j s) = step s := by
          ext k
          by_cases hk : k = j
          · subst hk; rw [h_in, h_out]; simp [y, hdir]
          · exact hne k hk
        rw [heq]
  have huniv : step Finset.univ = y := by ext k; simp [step]
  simpa only [huniv, y] using hmain Finset.univ

/-- Global coordinatewise monotonicity implies `f (projGray dir xref x) ≤ f xref` on
`Set.univ`. -/
theorem apply_projGray_le_of_hasCoordMonotonicity_univ [Finite ι] {dir : ι → CoordMonotonicity}
    {f : (ι → ℝ) → ℝ} (hf : HasCoordMonotonicity dir Set.univ f) (xref x : ι → ℝ) :
    f (projGray dir xref x) ≤ f xref :=
  apply_projGray_le_of_hasCoordMonotonicity hf fun _ _ ↦ Set.mem_univ _

/-- On any coordinatewise product set `Set.pi Set.univ T` (such as a box `∏ j, Icc (a j) (b j)`),
coordinatewise monotonicity implies `f (projGray dir xref x) ≤ f xref` for all feasible `x` and
`xref`. -/
theorem apply_projGray_le_of_hasCoordMonotonicity_pi [Finite ι] {dir : ι → CoordMonotonicity}
    {T : ι → Set ℝ} {f : (ι → ℝ) → ℝ}
    (hf : HasCoordMonotonicity dir (Set.pi Set.univ T) f) {xref x : ι → ℝ}
    (hxref : xref ∈ Set.pi Set.univ T) (hx : x ∈ Set.pi Set.univ T) :
    f (projGray dir xref x) ≤ f xref := by
  refine apply_projGray_le_of_hasCoordMonotonicity hf fun z hz j _ ↦ ?_
  rcases hz j with hzj | hzj
  · rw [hzj]; exact hxref j (Set.mem_univ j)
  · rw [hzj]
    rcases projGray_apply_eq_or dir xref x j with hproj | hproj
    · rw [hproj]; exact hxref j (Set.mem_univ j)
    · rw [hproj]; exact hx j (Set.mem_univ j)

/-- `PiLp` version of `apply_projGray_le_of_hasCoordMonotonicity`. -/
theorem apply_projGray_le_of_hasCoordMonotonicityPiLp [Finite ι] {p : ℝ≥0∞}
    {dir : ι → CoordMonotonicity} {S : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : PiLp p (fun _ : ι ↦ ℝ) → ℝ} (hf : HasCoordMonotonicityPiLp p dir S f)
    {xref x : PiLp p (fun _ : ι ↦ ℝ)}
    (hmem : ∀ z : ι → ℝ,
      (∀ j : ι, z j = xref.ofLp j ∨ z j = projGray dir xref.ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S) :
    f (WithLp.toLp p (projGray dir xref.ofLp x.ofLp)) ≤ f xref := by
  have hf' := hasCoordMonotonicityPiLp_iff_hasCoordMonotonicity_preimage.mp hf
  have hle := apply_projGray_le_of_hasCoordMonotonicity hf' (xref := xref.ofLp) (x := x.ofLp) hmem
  simpa only [WithLp.toLp_ofLp] using hle

/-- Global `PiLp` coordinatewise monotonicity implies
`f (WithLp.toLp p (projGray dir xref.ofLp x.ofLp)) ≤ f xref`. -/
theorem apply_projGray_le_of_hasCoordMonotonicityPiLp_univ [Finite ι] {p : ℝ≥0∞}
    {dir : ι → CoordMonotonicity} {f : PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    (hf : HasCoordMonotonicityPiLp p dir Set.univ f) (xref x : PiLp p (fun _ : ι ↦ ℝ)) :
    f (WithLp.toLp p (projGray dir xref.ofLp x.ofLp)) ≤ f xref :=
  apply_projGray_le_of_hasCoordMonotonicityPiLp hf fun _ _ ↦ Set.mem_univ _

/-- Single-criterion competitiveness bound from `PiLp` clipping norm control, coordinatewise
monotonicity on `S`, and `M`-Lipschitzness on `S`. -/
theorem le_one_add_mul_of_norm_clipLiteral_le [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {dir : ι → CoordMonotonicity} {S : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : PiLp p (fun _ : ι ↦ ℝ) → ℝ} {xref x : PiLp p (fun _ : ι ↦ ℝ)} {M γ v : ℝ}
    (hx : x ∈ S)
    (hmem : ∀ z : ι → ℝ,
      (∀ j : ι, z j = xref.ofLp j ∨ z j = projGray dir xref.ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S)
    (hmono : HasCoordMonotonicityPiLp p dir S f) (hM : 0 < M)
    (hlip : LipschitzOnWith (Real.toNNReal M) f S) (hv : v = f xref)
    (hclip : ‖WithLp.toLp p (clipLiteral dir x.ofLp xref.ofLp)‖ ≤ (γ * v) / M) :
    f x ≤ (1 + γ) * v := by
  let y : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p (projGray dir xref.ofLp x.ofLp)
  have hyS : y ∈ S := hmem _ fun _ ↦ Or.inr rfl
  have hfy : f y ≤ f xref := apply_projGray_le_of_hasCoordMonotonicityPiLp hmono hmem
  have hsub : x - y = WithLp.toLp p (clipSigned dir x.ofLp xref.ofLp) := by
    change WithLp.toLp p (x.ofLp - projGray dir xref.ofLp x.ofLp) = _
    rw [sub_projGray_eq_clipSigned]
  have hnorm : ‖x - y‖ ≤ (γ * v) / M := by
    rw [hsub, norm_toLp_clipSigned_eq_clipLiteral]
    exact hclip
  have hdiff : f x - f y ≤ γ * v := by
    have h1 : f x - f y ≤ |f x - f y| := le_abs_self _
    have h2 : |f x - f y| ≤ M * ‖x - y‖ :=
      (lipschitzOnWith_iff_abs_sub_le hM.le).mp hlip x hx y hyS
    have h3 : M * ‖x - y‖ ≤ M * ((γ * v) / M) := mul_le_mul_of_nonneg_left hnorm hM.le
    have h4 : M * ((γ * v) / M) = γ * v := mul_div_cancel₀ _ hM.ne'
    exact h1.trans (h2.trans (h3.trans_eq h4))
  linarith

end Clipping

/-! ### Problem `(CAoLF)`: Competitiveness Approximation on Lipschitz Functions -/

section ProblemCaolfCoord

variable {ι ι' E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- General coordinate-norm `(CAoLF)` feasibility using `clipLiteral` on an arbitrary real normed
space `E` equipped with a linear coordinate isomorphism `e : E ≃ₗ[ℝ] (ι → ℝ)`. -/
def CaolfCoordFeasible (e : E ≃ₗ[ℝ] (ι → ℝ)) (K : Set E) (dir : ι' → ι → CoordMonotonicity)
    (xref : ι' → E) (v M : ι' → ℝ) (γ : ℝ) (x : E) : Prop :=
  x ∈ K ∧ 0 ≤ γ ∧ ∀ i : ι', ‖e.symm (clipLiteral (dir i) (e x) (e (xref i)))‖ ≤ (γ * v i) / M i

/-- Definitional equality for `CaolfCoordFeasible`. -/
theorem caolfCoordFeasible_def (e : E ≃ₗ[ℝ] (ι → ℝ)) (K : Set E)
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → E) (v M : ι' → ℝ) (γ : ℝ) (x : E) :
    CaolfCoordFeasible e K dir xref v M γ x =
      (x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι', ‖e.symm (clipLiteral (dir i) (e x) (e (xref i)))‖ ≤ (γ * v i) / M i) := (rfl)

/-- Logical characterization of `CaolfCoordFeasible`. -/
@[simp, grind =]
theorem caolfCoordFeasible_iff {e : E ≃ₗ[ℝ] (ι → ℝ)} {K : Set E}
    {dir : ι' → ι → CoordMonotonicity} {xref : ι' → E} {v M : ι' → ℝ} {γ : ℝ} {x : E} :
    CaolfCoordFeasible e K dir xref v M γ x ↔
      x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι', ‖e.symm (clipLiteral (dir i) (e x) (e (xref i)))‖ ≤ (γ * v i) / M i := Iff.rfl

/-- General coordinate-norm signed `(CAoLF)` feasibility using `clipSigned` on an arbitrary real
normed space `E` equipped with a linear coordinate isomorphism `e : E ≃ₗ[ℝ] (ι → ℝ)`. -/
def CaolfCoordSignedFeasible (e : E ≃ₗ[ℝ] (ι → ℝ)) (K : Set E)
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → E) (v M : ι' → ℝ) (γ : ℝ) (x : E) : Prop :=
  x ∈ K ∧ 0 ≤ γ ∧ ∀ i : ι', ‖e.symm (clipSigned (dir i) (e x) (e (xref i)))‖ ≤ (γ * v i) / M i

/-- Definitional equality for `CaolfCoordSignedFeasible`. -/
theorem caolfCoordSignedFeasible_def (e : E ≃ₗ[ℝ] (ι → ℝ)) (K : Set E)
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → E) (v M : ι' → ℝ) (γ : ℝ) (x : E) :
    CaolfCoordSignedFeasible e K dir xref v M γ x =
      (x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι', ‖e.symm (clipSigned (dir i) (e x) (e (xref i)))‖ ≤ (γ * v i) / M i) := (rfl)

/-- Logical characterization of `CaolfCoordSignedFeasible`. -/
@[simp, grind =]
theorem caolfCoordSignedFeasible_iff {e : E ≃ₗ[ℝ] (ι → ℝ)} {K : Set E}
    {dir : ι' → ι → CoordMonotonicity} {xref : ι' → E} {v M : ι' → ℝ} {γ : ℝ} {x : E} :
    CaolfCoordSignedFeasible e K dir xref v M γ x ↔
      x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι', ‖e.symm (clipSigned (dir i) (e x) (e (xref i)))‖ ≤ (γ * v i) / M i := Iff.rfl

/-- Signed coordinate `(CAoLF)` feasibility implies `(SWCM)` feasibility under any norm on `E`
(even without coordinate sign invariance). -/
theorem caolfCoordSignedFeasible_implies_swcmFeasible [Finite ι] {e : E ≃ₗ[ℝ] (ι → ℝ)}
    {K : Set E} {S : ι' → Set E} {f : ι' → E → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → E} {v M : ι' → ℝ} (hxS : ∀ i : ι', K ⊆ S i)
    (hmem : ∀ i : ι', ∀ x ∈ K, ∀ z : ι → ℝ,
      (∀ j : ι, z j = e (xref i) j ∨ z j = projGray (dir i) (e (xref i)) (e x) j) →
      e.symm z ∈ S i)
    (hmono : ∀ i : ι', HasCoordMonotonicity (dir i) (e.symm ⁻¹' S i) (fun u ↦ f i (e.symm u)))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i))
    (hv : ∀ i : ι', v i = f i (xref i)) {γ : ℝ} {x : E}
    (h : CaolfCoordSignedFeasible e K dir xref v M γ x) :
    SwcmFeasible K f v γ x := by
  refine swcmFeasible_iff.mpr ⟨h.1, h.2.1, fun i ↦ ?_⟩
  let y : E := e.symm (projGray (dir i) (e (xref i)) (e x))
  have hyS : y ∈ S i := hmem i x h.1 _ fun _ ↦ Or.inr rfl
  have hfy : f i y ≤ f i (xref i) := by
    have hle := apply_projGray_le_of_hasCoordMonotonicity (hmono i)
      (xref := e (xref i)) (x := e x) (hmem i x h.1)
    simpa only [y, LinearEquiv.symm_apply_apply] using hle
  have hsub : x - y = e.symm (clipSigned (dir i) (e x) (e (xref i))) := by
    rw [← sub_projGray_eq_clipSigned, map_sub, LinearEquiv.symm_apply_apply]
  have hnorm : ‖x - y‖ ≤ (γ * v i) / M i := hsub ▸ h.2.2 i
  have hdiff : f i x - f i y ≤ γ * v i := by
    have h1 : f i x - f i y ≤ |f i x - f i y| := le_abs_self _
    have h2 : |f i x - f i y| ≤ M i * ‖x - y‖ :=
      (lipschitzOnWith_iff_abs_sub_le (hM i).le).mp (hlip i) x (hxS i h.1) y hyS
    have h3 : M i * ‖x - y‖ ≤ M i * ((γ * v i) / M i) :=
      mul_le_mul_of_nonneg_left hnorm (hM i).le
    have h4 : M i * ((γ * v i) / M i) = γ * v i := mul_div_cancel₀ _ (hM i).ne'
    exact h1.trans (h2.trans (h3.trans_eq h4))
  linarith [hv i]

end ProblemCaolfCoord

section ProblemCaolf

variable {ι ι' : Type*} [Fintype ι]

/-- Feasibility for Competitiveness Approximation on Lipschitz Functions `(CAoLF)` over
`PiLp p (fun _ : ι ↦ ℝ)` using the literal clipping operator `clipLiteral`. -/
def CaolfFeasible (p : ℝ≥0∞) (K : Set (PiLp p (fun _ : ι ↦ ℝ)))
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ)
    (γ : ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) : Prop :=
  x ∈ K ∧ 0 ≤ γ ∧
    ∀ i : ι', ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i

/-- Definitional equality for `CaolfFeasible`. -/
theorem caolfFeasible_def (p : ℝ≥0∞) (K : Set (PiLp p (fun _ : ι ↦ ℝ)))
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ)
    (γ : ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    CaolfFeasible p K dir xref v M γ x =
      (x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι',
          ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i) := (rfl)

/-- Feasibility for `(CAoLF)` over `PiLp p (fun _ : ι ↦ ℝ)` formulated with the signed
displacement `clipSigned`. -/
def CaolfSignedFeasible (p : ℝ≥0∞) (K : Set (PiLp p (fun _ : ι ↦ ℝ)))
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ)
    (γ : ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) : Prop :=
  x ∈ K ∧ 0 ≤ γ ∧
    ∀ i : ι', ‖WithLp.toLp p (clipSigned (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i

/-- Definitional equality for `CaolfSignedFeasible`. -/
theorem caolfSignedFeasible_def (p : ℝ≥0∞) (K : Set (PiLp p (fun _ : ι ↦ ℝ)))
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ)
    (γ : ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    CaolfSignedFeasible p K dir xref v M γ x =
      (x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι',
          ‖WithLp.toLp p (clipSigned (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i) := (rfl)

/-- Optimality of `(γStar, xStar)` for Problem `(CAoLF)`. -/
def IsCaolfOptimal (p : ℝ≥0∞) (K : Set (PiLp p (fun _ : ι ↦ ℝ)))
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ)
    (γStar : ℝ) (xStar : PiLp p (fun _ : ι ↦ ℝ)) : Prop :=
  CaolfFeasible p K dir xref v M γStar xStar ∧
    ∀ x γ, CaolfFeasible p K dir xref v M γ x → γStar ≤ γ

/-- Definitional equality for `IsCaolfOptimal`. -/
theorem isCaolfOptimal_def (p : ℝ≥0∞) (K : Set (PiLp p (fun _ : ι ↦ ℝ)))
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ)
    (γStar : ℝ) (xStar : PiLp p (fun _ : ι ↦ ℝ)) :
    IsCaolfOptimal p K dir xref v M γStar xStar =
      (CaolfFeasible p K dir xref v M γStar xStar ∧
        ∀ x γ, CaolfFeasible p K dir xref v M γ x → γStar ≤ γ) := (rfl)

section CaolfApi

variable {p : ℝ≥0∞} {K : Set (PiLp p (fun _ : ι ↦ ℝ))} {dir : ι' → ι → CoordMonotonicity}
  {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}

/-- Logical characterization of `CaolfFeasible`. -/
@[simp, grind =]
theorem caolfFeasible_iff {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)} :
    CaolfFeasible p K dir xref v M γ x ↔
      x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι',
          ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i := Iff.rfl

/-- Spatial feasibility projection for `CaolfFeasible`. -/
theorem CaolfFeasible.mem {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)}
    (h : CaolfFeasible p K dir xref v M γ x) : x ∈ K := h.1

/-- Nonnegativity projection for `CaolfFeasible`. -/
theorem CaolfFeasible.nonneg {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)}
    (h : CaolfFeasible p K dir xref v M γ x) : 0 ≤ γ := h.2.1

/-- Clipping-norm bound projection for `CaolfFeasible`. -/
theorem CaolfFeasible.norm_clipLiteral_le {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)}
    (h : CaolfFeasible p K dir xref v M γ x) (i : ι') :
    ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i := h.2.2 i

/-- Logical characterization of `CaolfSignedFeasible`. -/
@[simp, grind =]
theorem caolfSignedFeasible_iff {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)} :
    CaolfSignedFeasible p K dir xref v M γ x ↔
      x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι',
          ‖WithLp.toLp p (clipSigned (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i :=
  Iff.rfl

/-- On `PiLp p` (`1 ≤ p`), signed and literal `(CAoLF)` feasibility coincide identically. -/
theorem caolfSignedFeasible_iff_caolfFeasible [Fact (1 ≤ p)] {γ : ℝ}
    {x : PiLp p (fun _ : ι ↦ ℝ)} :
    CaolfSignedFeasible p K dir xref v M γ x ↔ CaolfFeasible p K dir xref v M γ x := by
  simp only [caolfSignedFeasible_iff, caolfFeasible_iff, norm_toLp_clipSigned_eq_clipLiteral]

/-- With no monotonicity directions (`fun _ _ ↦ .none`), `(CAoLF)` feasibility coincides with
`(T_2)` feasibility. -/
theorem caolfFeasible_none_iff_t2Feasible [Fact (1 ≤ p)] {γ : ℝ}
    {x : PiLp p (fun _ : ι ↦ ℝ)} :
    CaolfFeasible p K (fun _ _ ↦ .none) xref v M γ x ↔ T2Feasible K xref v M γ x := by
  simp only [caolfFeasible_iff, t2Feasible_iff, clipLiteral_none]
  rfl

/-- Every `(T_2)`-feasible pair `(γ, x)` is `(CAoLF)`-feasible for any coordinate monotonicity
assignment `dir`. -/
theorem T2Feasible.caolfFeasible [Fact (1 ≤ p)] {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)}
    (dir : ι' → ι → CoordMonotonicity) (h : T2Feasible K xref v M γ x) :
    CaolfFeasible p K dir xref v M γ x :=
  ⟨h.mem, h.nonneg, fun i ↦
    (norm_toLp_clipLiteral_le_norm_sub (dir i) x (xref i)).trans (h.norm_sub_le i)⟩

/-- Logical characterization of `IsCaolfOptimal`. -/
@[simp, grind =]
theorem isCaolfOptimal_iff {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)} :
    IsCaolfOptimal p K dir xref v M γStar xStar ↔
      CaolfFeasible p K dir xref v M γStar xStar ∧
        ∀ x γ, CaolfFeasible p K dir xref v M γ x → γStar ≤ γ :=
  Iff.rfl

/-- Feasibility projection for `IsCaolfOptimal`. -/
theorem IsCaolfOptimal.feasible {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) :
    CaolfFeasible p K dir xref v M γStar xStar := h.1

/-- Spatial feasibility projection for `IsCaolfOptimal`. -/
theorem IsCaolfOptimal.mem {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) : xStar ∈ K := h.1.mem

/-- Nonnegativity projection for `IsCaolfOptimal`. -/
theorem IsCaolfOptimal.nonneg {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) : 0 ≤ γStar := h.1.nonneg

/-- Minimality projection for `IsCaolfOptimal`. -/
theorem IsCaolfOptimal.le_gamma {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) {x : PiLp p (fun _ : ι ↦ ℝ)} {γ : ℝ}
    (hx : CaolfFeasible p K dir xref v M γ x) : γStar ≤ γ := h.2 x γ hx

/-- Uniqueness of the optimal value `γStar` in `IsCaolfOptimal`. -/
theorem IsCaolfOptimal.gamma_unique {γ₁ γ₂ : ℝ} {x₁ x₂ : PiLp p (fun _ : ι ↦ ℝ)}
    (h₁ : IsCaolfOptimal p K dir xref v M γ₁ x₁)
    (h₂ : IsCaolfOptimal p K dir xref v M γ₂ x₂) : γ₁ = γ₂ :=
  le_antisymm (h₁.le_gamma h₂.feasible) (h₂.le_gamma h₁.feasible)

/-- Incorporating monotonicity information via `(CAoLF)` never increases the optimal `γ` relative
to `(T_2)`. -/
theorem isCaolfOptimal_le_isT2Optimal [Fact (1 ≤ p)] {γCaolf γT2 : ℝ}
    {xCaolf xT2 : PiLp p (fun _ : ι ↦ ℝ)}
    (hCaolf : IsCaolfOptimal p K dir xref v M γCaolf xCaolf)
    (hT2 : IsT2Optimal K xref v M γT2 xT2) :
    γCaolf ≤ γT2 :=
  hCaolf.le_gamma (hT2.feasible.caolfFeasible dir)

/-- Convexity of the joint feasible set `{(γ, x) | CaolfFeasible p K dir xref v M γ x}` when `K`
is convex (`1 ≤ p ≤ ∞`). -/
theorem caolf_feasible_convex [Fact (1 ≤ p)] (hK : Convex ℝ K)
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ) :
    Convex ℝ {q : ℝ × PiLp p (fun _ : ι ↦ ℝ) | CaolfFeasible p K dir xref v M q.1 q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change CaolfFeasible p K dir xref v M q₁.1 q₁.2 at hq₁
  change CaolfFeasible p K dir xref v M q₂.1 q₂.2 at hq₂
  change CaolfFeasible p K dir xref v M (a * q₁.1 + b * q₂.1) (a • q₁.2 + b • q₂.2)
  refine ⟨hK hq₁.mem hq₂.mem ha hb hab,
    add_nonneg (mul_nonneg ha hq₁.nonneg) (mul_nonneg hb hq₂.nonneg), fun i ↦ ?_⟩
  have hconv := (convexOn_norm_clipLiteral (p := p) (dir i) (xref i).ofLp).2
    (Set.mem_univ q₁.2) (Set.mem_univ q₂.2) ha hb hab
  have hbound :
      a * ‖WithLp.toLp p (clipLiteral (dir i) q₁.2.ofLp (xref i).ofLp)‖ +
        b * ‖WithLp.toLp p (clipLiteral (dir i) q₂.2.ofLp (xref i).ofLp)‖ ≤
      ((a * q₁.1 + b * q₂.1) * v i) / M i := by
    calc
      a * ‖WithLp.toLp p (clipLiteral (dir i) q₁.2.ofLp (xref i).ofLp)‖ +
          b * ‖WithLp.toLp p (clipLiteral (dir i) q₂.2.ofLp (xref i).ofLp)‖ ≤
          a * ((q₁.1 * v i) / M i) + b * ((q₂.1 * v i) / M i) :=
        add_le_add (mul_le_mul_of_nonneg_left (hq₁.norm_clipLiteral_le i) ha)
          (mul_le_mul_of_nonneg_left (hq₂.norm_clipLiteral_le i) hb)
      _ = ((a * q₁.1 + b * q₂.1) * v i) / M i := by ring
  exact hconv.trans hbound

end CaolfApi

section CaolfObj

variable [Fintype ι'] [Nonempty ι']

/-- Single-objective scalarization `sup_i (M i * ‖clipLiteral (dir i) x (xref i)‖) / v i` whose
minimization on `K` characterizes `(CAoLF)` when `0 < M i` and `0 < v i`. -/
noncomputable def caolfObj (p : ℝ≥0∞) (dir : ι' → ι → CoordMonotonicity)
    (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (M i * ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖) / v i

/-- Definitional equality for `caolfObj`. -/
theorem caolfObj_def (p : ℝ≥0∞) (dir : ι' → ι → CoordMonotonicity)
    (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    caolfObj p dir xref v M x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (M i * ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖) / v i :=
  (rfl)

/-- Evaluation rule for `caolfObj`. -/
@[simp, grind =]
theorem caolfObj_apply (p : ℝ≥0∞) (dir : ι' → ι → CoordMonotonicity)
    (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    caolfObj p dir xref v M x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (M i * ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖) / v i :=
  (rfl)

/-- Nonnegativity of `caolfObj` when `0 ≤ M i` and `0 ≤ v i`. -/
theorem zero_le_caolfObj {p : ℝ≥0∞} [Fact (1 ≤ p)] {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ} (hM : ∀ i : ι', 0 ≤ M i)
    (hv : ∀ i : ι', 0 ≤ v i) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    0 ≤ caolfObj p dir xref v M x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι'›
  have h0 : 0 ≤ (M i₀ * ‖WithLp.toLp p (clipLiteral (dir i₀) x.ofLp (xref i₀).ofLp)‖) / v i₀ :=
    div_nonneg (mul_nonneg (hM i₀) (norm_nonneg _)) (hv i₀)
  exact h0.trans (Finset.le_sup'
    (fun j ↦ (M j * ‖WithLp.toLp p (clipLiteral (dir j) x.ofLp (xref j).ofLp)‖) / v j)
    (Finset.mem_univ i₀))

/-- Upper-bound characterization for `caolfObj`. -/
theorem caolfObj_le_iff {p : ℝ≥0∞} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)} {c : ℝ} :
    caolfObj p dir xref v M x ≤ c ↔
      ∀ i : ι', (M i * ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖) / v i ≤ c := by
  simp only [caolfObj_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Equivalence between `(CAoLF)` feasibility and `caolfObj p dir xref v M x ≤ γ` when
`0 < M i` and `0 < v i`. -/
theorem caolfFeasible_iff_caolfObj_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set (PiLp p (fun _ : ι ↦ ℝ))} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hM : ∀ i : ι', 0 < M i) (hv : ∀ i : ι', 0 < v i) {γ : ℝ}
    {x : PiLp p (fun _ : ι ↦ ℝ)} :
    CaolfFeasible p K dir xref v M γ x ↔ x ∈ K ∧ caolfObj p dir xref v M x ≤ γ := by
  simp only [caolfFeasible_iff, caolfObj_le_iff]
  constructor
  · rintro ⟨hx, _, hle⟩
    exact ⟨hx, fun i ↦ (div_le_iff₀ (hv i)).mpr ((le_div_iff₀' (hM i)).mp (hle i))⟩
  · rintro ⟨hx, hle⟩
    have hγ : 0 ≤ γ :=
      (zero_le_caolfObj (fun i ↦ (hM i).le) (fun i ↦ (hv i).le) x).trans
        (caolfObj_le_iff.mpr hle)
    exact ⟨hx, hγ, fun i ↦ (le_div_iff₀' (hM i)).mpr ((div_le_iff₀ (hv i)).mp (hle i))⟩

/-- Characterization of `IsCaolfOptimal` as minimizing `caolfObj` on `K` when `0 < M i` and
`0 < v i`. -/
theorem isCaolfOptimal_iff_isMinOn_caolfObj {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set (PiLp p (fun _ : ι ↦ ℝ))} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hM : ∀ i : ι', 0 < M i) (hv : ∀ i : ι', 0 < v i) {γStar : ℝ}
    {xStar : PiLp p (fun _ : ι ↦ ℝ)} :
    IsCaolfOptimal p K dir xref v M γStar xStar ↔
      xStar ∈ K ∧ IsMinOn (caolfObj p dir xref v M) K xStar ∧
        γStar = caolfObj p dir xref v M xStar := by
  constructor
  · intro h
    have hxStar : xStar ∈ K := h.mem
    have hle1 : caolfObj p dir xref v M xStar ≤ γStar :=
      ((caolfFeasible_iff_caolfObj_le hM hv).mp h.feasible).2
    have hfeasSelf : CaolfFeasible p K dir xref v M (caolfObj p dir xref v M xStar) xStar :=
      (caolfFeasible_iff_caolfObj_le hM hv).mpr ⟨hxStar, le_rfl⟩
    have hγ : γStar = caolfObj p dir xref v M xStar :=
      le_antisymm (h.le_gamma hfeasSelf) hle1
    refine ⟨hxStar, fun x hx ↦ ?_, hγ⟩
    exact hγ ▸ h.le_gamma ((caolfFeasible_iff_caolfObj_le hM hv).mpr ⟨hx, le_rfl⟩)
  · rintro ⟨hxStar, hmin, rfl⟩
    refine ⟨(caolfFeasible_iff_caolfObj_le hM hv).mpr ⟨hxStar, le_rfl⟩, fun x γ hx ↦ ?_⟩
    obtain ⟨hxK, hγx⟩ := (caolfFeasible_iff_caolfObj_le hM hv).mp hx
    exact (hmin hxK).trans hγx

/-- Continuity of `caolfObj` on `PiLp p (fun _ : ι ↦ ℝ)`. -/
theorem continuous_caolfObj {p : ℝ≥0∞} [Fact (1 ≤ p)] (dir : ι' → ι → CoordMonotonicity)
    (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) (v M : ι' → ℝ) :
    Continuous (caolfObj p dir xref v M) := by
  have heq : caolfObj p dir xref v M = fun x ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (M i * ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖) / v i :=
    funext (caolfObj_apply p dir xref v M)
  rw [heq]
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
  exact (continuous_const.mul
    (continuous_toLp_clipLiteral (dir i) (xref i).ofLp).norm).div_const (v i)

end CaolfObj

/-- Existence of an optimal `(CAoLF)` solution `(γStar, xStar)` on any nonempty compact set `K`
with strictly positive constants `M` and benchmarks `v`. -/
theorem exists_isCaolfOptimal [Finite ι'] [Nonempty ι'] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set (PiLp p (fun _ : ι ↦ ℝ))} (hKne : K.Nonempty) (hK : IsCompact K)
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → PiLp p (fun _ : ι ↦ ℝ)) {v M : ι' → ℝ}
    (hM : ∀ i : ι', 0 < M i) (hv : ∀ i : ι', 0 < v i) :
    ∃ γStar xStar, IsCaolfOptimal p K dir xref v M γStar xStar := by
  have : Fintype ι' := Fintype.ofFinite ι'
  obtain ⟨xStar, hxStar, hmin⟩ :=
    hK.exists_isMinOn hKne (continuous_caolfObj dir xref v M).continuousOn
  exact ⟨caolfObj p dir xref v M xStar, xStar,
    (isCaolfOptimal_iff_isMinOn_caolfObj hM hv).mpr ⟨hxStar, hmin, rfl⟩⟩

end ProblemCaolf

/-! ### Smoothness, concavity, and Problem `(APPROX)` -/

section SmoothnessAndApprox

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section InnerProductApi

variable {K K' : Set E} {L L' : ℝ} {f : E → ℝ} {g : E → E}

/-- First-order supporting-hyperplane inequality on a convex domain `K`: if `ConvexOn ℝ K f`,
`x ∈ K`, `y ∈ K`, and `f` has gradient `g y` at `y`, then `f y + ⟪g y, x - y⟫ ≤ f x`. -/
theorem convexOn_add_inner_le_of_hasFDerivAt (hf : ConvexOn ℝ K f) {x y : E} (hx : x ∈ K)
    (hy : y ∈ K) (hd : HasFDerivAt f (innerSL ℝ (g y)) y) :
    f y + ⟪g y, x - y⟫ ≤ f x := by
  simpa using
    (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hy hx hd.hasFDerivWithinAt

/-- First-order difference bound `f x - f y ≤ ⟪g x, x - y⟫` for a convex function on `K`. -/
theorem convexOn_sub_le_inner_of_hasFDerivAt (hf : ConvexOn ℝ K f) {x y : E} (hx : x ∈ K)
    (hy : y ∈ K) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    f x - f y ≤ ⟪g x, x - y⟫ := by
  have hle := convexOn_add_inner_le_of_hasFDerivAt hf hy hx hd
  have hneg : ⟪g x, y - x⟫ = -⟪g x, x - y⟫ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- First-order overestimation inequality `f x ≤ f y + ⟪g y, x - y⟫` for a concave function on
`K`. -/
theorem concaveOn_le_add_inner_of_hasFDerivAt (hf : ConcaveOn ℝ K f) {x y : E} (hx : x ∈ K)
    (hy : y ∈ K) (hd : HasFDerivAt f (innerSL ℝ (g y)) y) :
    f x ≤ f y + ⟪g y, x - y⟫ := by
  have hd_neg : HasFDerivAt (-f) (innerSL ℝ ((-g) y)) y := by
    simpa only [Pi.neg_apply, map_neg] using hd.neg
  have hle := convexOn_add_inner_le_of_hasFDerivAt (neg_convexOn_iff.mpr hf) hx hy hd_neg
  simp only [Pi.neg_apply, inner_neg_left] at hle
  linarith

/-- First-order difference bound `f x - f y ≤ ⟪g y, x - y⟫` for a concave function on `K`. -/
theorem concaveOn_sub_le_inner_of_hasFDerivAt (hf : ConcaveOn ℝ K f) {x y : E} (hx : x ∈ K)
    (hy : y ∈ K) (hd : HasFDerivAt f (innerSL ℝ (g y)) y) :
    f x - f y ≤ ⟪g y, x - y⟫ := by
  linarith [concaveOn_le_add_inner_of_hasFDerivAt hf hx hy hd]

/-- Linearized competitiveness guarantee for a concave criterion: if `⟪g xref, x - xref⟫ ≤ γ * v`
with `v = f xref`, then `f x ≤ (1 + γ) * v`. -/
theorem concaveOn_le_one_add_mul_of_hasFDerivAt (hf : ConcaveOn ℝ K f) {x xref : E} (hx : x ∈ K)
    (hxref : xref ∈ K) (hd : HasFDerivAt f (innerSL ℝ (g xref)) xref) {γ v : ℝ} (hv : v = f xref)
    (hlin : ⟪g xref, x - xref⟫ ≤ γ * v) :
    f x ≤ (1 + γ) * v := by
  linarith [concaveOn_sub_le_inner_of_hasFDerivAt hf hx hxref hd]

/-- Quadratic upper bound `f x - f xref ≤ L * ‖x - xref‖ ^ 2 + ⟪g xref, x - xref⟫` for a convex
function satisfying `TauCeti.IsLipschitzGradOn L f g K`, proved via
`⟪g x, x - xref⟫ = ⟪g x - g xref, x - xref⟫ + ⟪g xref, x - xref⟫`. -/
theorem convexOn_sub_le_quad_of_isLipschitzGradOn (hf : ConvexOn ℝ K f)
    (hsmooth : TauCeti.IsLipschitzGradOn L f g K) {x xref : E} (hx : x ∈ K) (hxref : xref ∈ K) :
    f x - f xref ≤ L * ‖x - xref‖ ^ 2 + ⟪g xref, x - xref⟫ := by
  have h1 := convexOn_sub_le_inner_of_hasFDerivAt hf hx hxref (hsmooth.hasFDerivAt hx)
  have hsplit : ⟪g x, x - xref⟫ = ⟪g x - g xref, x - xref⟫ + ⟪g xref, x - xref⟫ := by
    rw [← inner_add_left, sub_add_cancel]
  have hcs : ⟪g x - g xref, x - xref⟫ ≤ L * ‖x - xref‖ ^ 2 := by
    calc
      ⟪g x - g xref, x - xref⟫ ≤ ‖g x - g xref‖ * ‖x - xref‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖x - xref‖) * ‖x - xref‖ :=
        mul_le_mul_of_nonneg_right (hsmooth.lipschitz hx hxref) (norm_nonneg _)
      _ = L * ‖x - xref‖ ^ 2 := by ring
  linarith

/-- Quadratic competitiveness guarantee for a convex function satisfying
`TauCeti.IsLipschitzGradOn L f g K`: if `L * ‖x - xref‖ ^ 2 + ⟪g xref, x - xref⟫ ≤ γ * v` with
`v = f xref`, then `f x ≤ (1 + γ) * v`. -/
theorem convexOn_le_one_add_mul_of_isLipschitzGradOn (hf : ConvexOn ℝ K f)
    (hsmooth : TauCeti.IsLipschitzGradOn L f g K) {x xref : E} (hx : x ∈ K) (hxref : xref ∈ K)
    {γ v : ℝ} (hv : v = f xref) (hquad : L * ‖x - xref‖ ^ 2 + ⟪g xref, x - xref⟫ ≤ γ * v) :
    f x ≤ (1 + γ) * v := by
  linarith [convexOn_sub_le_quad_of_isLipschitzGradOn hf hsmooth hx hxref]

/-- Global `TauCeti.HasLipschitzGrad` specialization of
`convexOn_le_one_add_mul_of_isLipschitzGradOn`. -/
theorem convexOn_le_one_add_mul_of_hasLipschitzGrad (hf : ConvexOn ℝ K f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {x xref : E} (hx : x ∈ K) (hxref : xref ∈ K)
    {γ v : ℝ} (hv : v = f xref) (hquad : L * ‖x - xref‖ ^ 2 + ⟪g xref, x - xref⟫ ≤ γ * v) :
    f x ≤ (1 + γ) * v :=
  convexOn_le_one_add_mul_of_isLipschitzGradOn hf
    ⟨fun x _ ↦ hsmooth.hasFDerivAt x, fun x y _ _ ↦ hsmooth.lipschitz x y⟩
    hx hxref hv hquad

/-- Convexity of the quadratic surrogate `x ↦ L * ‖x - xref‖ ^ 2 + ⟪gXref, x - xref⟫` for
`0 ≤ L`. -/
theorem convexOn_quad_approx (hL : 0 ≤ L) (xref gXref : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ L * ‖x - xref‖ ^ 2 + ⟪gXref, x - xref⟫) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  let u := x₁ - xref
  let w := x₂ - xref
  have hshift : a • x₁ + b • x₂ - xref = a • u + b • w := by
    calc
      a • x₁ + b • x₂ - xref = a • x₁ + b • x₂ - (a + b) • xref := by rw [hab, one_smul]
      _ = a • (x₁ - xref) + b • (x₂ - xref) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hlin : ⟪gXref, a • u + b • w⟫ = a * ⟪gXref, u⟫ + b * ⟪gXref, w⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hsq : ‖a • u + b • w‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2 := by
    have htri : ‖a • u + b • w‖ ≤ a * ‖u‖ + b * ‖w‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq₁ : ‖a • u + b • w‖ ^ 2 ≤ (a * ‖u‖ + b * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : 0 ≤ (a + b) * (a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2) - (a * ‖u‖ + b * ‖w‖) ^ 2 := by
      have hid : (a + b) * (a * ‖u‖ ^ 2 + b * ‖w‖ ^ 2) - (a * ‖u‖ + b * ‖w‖) ^ 2 =
          a * b * (‖u‖ - ‖w‖) ^ 2 := by ring
      rw [hid]; exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    rw [hab, one_mul] at hdiff; linarith
  have hLsq := mul_le_mul_of_nonneg_left hsq hL
  simp only [smul_eq_mul]
  rw [hshift, hlin]
  change L * ‖a • u + b • w‖ ^ 2 + (a * ⟪gXref, u⟫ + b * ⟪gXref, w⟫) ≤
    a * (L * ‖u‖ ^ 2 + ⟪gXref, u⟫) + b * (L * ‖w‖ ^ 2 + ⟪gXref, w⟫)
  linarith

end InnerProductApi

end InnerProduct

/-! ### Combined Problem `(APPROX)` on `EuclideanSpace ℝ ι` -/

section ProblemApprox

variable {ι ι' : Type*} [Fintype ι]

/-- Feasibility for the combined approximation problem `(APPROX)` over `EuclideanSpace ℝ ι`,
where each criterion `i : ι'` may simultaneously carry any subset of Lipschitz-clipping
(`isLip i`), concave (`isConcave i`), and convex-smooth (`isConvexSmooth i`) constraints. -/
def ApproxFeasible (K : Set (EuclideanSpace ℝ ι)) (isLip isConcave isConvexSmooth : ι' → Prop)
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → EuclideanSpace ℝ ι)
    (g : ι' → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (v M L : ι' → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ K ∧ 0 ≤ γ ∧
    ∀ i : ι',
      (isLip i → ‖WithLp.toLp 2 (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i) ∧
      (isConcave i → ⟪g i (xref i), x - xref i⟫ ≤ γ * v i) ∧
      (isConvexSmooth i → L i * ‖x - xref i‖ ^ 2 + ⟪g i (xref i), x - xref i⟫ ≤ γ * v i)

/-- Definitional equality for `ApproxFeasible`. -/
theorem approxFeasible_def (K : Set (EuclideanSpace ℝ ι))
    (isLip isConcave isConvexSmooth : ι' → Prop) (dir : ι' → ι → CoordMonotonicity)
    (xref : ι' → EuclideanSpace ℝ ι) (g : ι' → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v M L : ι' → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ ι) :
    ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x =
      (x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι',
          (isLip i →
            ‖WithLp.toLp 2 (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i) ∧
          (isConcave i → ⟪g i (xref i), x - xref i⟫ ≤ γ * v i) ∧
          (isConvexSmooth i →
            L i * ‖x - xref i‖ ^ 2 + ⟪g i (xref i), x - xref i⟫ ≤ γ * v i)) := (rfl)

/-- Optimality of `(γStar, xStar)` for Problem `(APPROX)`. -/
def IsApproxOptimal (K : Set (EuclideanSpace ℝ ι)) (isLip isConcave isConvexSmooth : ι' → Prop)
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → EuclideanSpace ℝ ι)
    (g : ι' → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (v M L : ι' → ℝ) (γStar : ℝ)
    (xStar : EuclideanSpace ℝ ι) : Prop :=
  ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γStar xStar ∧
    ∀ x γ, ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x → γStar ≤ γ

/-- Definitional equality for `IsApproxOptimal`. -/
theorem isApproxOptimal_def (K : Set (EuclideanSpace ℝ ι))
    (isLip isConcave isConvexSmooth : ι' → Prop) (dir : ι' → ι → CoordMonotonicity)
    (xref : ι' → EuclideanSpace ℝ ι) (g : ι' → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (v M L : ι' → ℝ) (γStar : ℝ) (xStar : EuclideanSpace ℝ ι) :
    IsApproxOptimal K isLip isConcave isConvexSmooth dir xref g v M L γStar xStar =
      (ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γStar xStar ∧
        ∀ x γ, ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x →
          γStar ≤ γ) := (rfl)

section ApproxApi

variable {K : Set (EuclideanSpace ℝ ι)} {isLip isConcave isConvexSmooth : ι' → Prop}
  {dir : ι' → ι → CoordMonotonicity} {xref : ι' → EuclideanSpace ℝ ι}
  {g : ι' → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {v M L : ι' → ℝ}

/-- Logical characterization of `ApproxFeasible`. -/
@[simp, grind =]
theorem approxFeasible_iff {γ : ℝ} {x : EuclideanSpace ℝ ι} :
    ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x ↔
      x ∈ K ∧ 0 ≤ γ ∧
        ∀ i : ι',
          (isLip i →
            ‖WithLp.toLp 2 (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ ≤ (γ * v i) / M i) ∧
          (isConcave i → ⟪g i (xref i), x - xref i⟫ ≤ γ * v i) ∧
          (isConvexSmooth i →
            L i * ‖x - xref i‖ ^ 2 + ⟪g i (xref i), x - xref i⟫ ≤ γ * v i) := Iff.rfl

/-- Spatial feasibility projection for `ApproxFeasible`. -/
theorem ApproxFeasible.mem {γ : ℝ} {x : EuclideanSpace ℝ ι}
    (h : ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x) : x ∈ K := h.1

/-- Nonnegativity projection for `ApproxFeasible`. -/
theorem ApproxFeasible.nonneg {γ : ℝ} {x : EuclideanSpace ℝ ι}
    (h : ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x) : 0 ≤ γ := h.2.1

/-- When only the Lipschitz flags are active, `ApproxFeasible` reduces to `CaolfFeasible 2`. -/
theorem approxFeasible_iff_caolfFeasible {γ : ℝ} {x : EuclideanSpace ℝ ι} :
    ApproxFeasible K (fun _ ↦ True) (fun _ ↦ False) (fun _ ↦ False) dir xref g v M L γ x ↔
      CaolfFeasible 2 K dir xref v M γ x := by
  simp [approxFeasible_iff, caolfFeasible_iff]

/-- Logical characterization of `IsApproxOptimal`. -/
@[simp, grind =]
theorem isApproxOptimal_iff {γStar : ℝ} {xStar : EuclideanSpace ℝ ι} :
    IsApproxOptimal K isLip isConcave isConvexSmooth dir xref g v M L γStar xStar ↔
      ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γStar xStar ∧
        ∀ x γ, ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x →
          γStar ≤ γ := Iff.rfl

/-- Convexity of the joint feasible set of `(APPROX)` when `K` is convex and active smoothness
constants `L i` are nonnegative. -/
theorem approx_feasible_convex (hK : Convex ℝ K)
    (dir : ι' → ι → CoordMonotonicity) (xref : ι' → EuclideanSpace ℝ ι)
    (g : ι' → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (v M : ι' → ℝ)
    (hL : ∀ i : ι', isConvexSmooth i → 0 ≤ L i) :
    Convex ℝ {q : ℝ × EuclideanSpace ℝ ι |
      ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L q.1 q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L q₁.1 q₁.2 at hq₁
  change ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L q₂.1 q₂.2 at hq₂
  change ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L
    (a * q₁.1 + b * q₂.1) (a • q₁.2 + b • q₂.2)
  refine ⟨hK hq₁.mem hq₂.mem ha hb hab,
    add_nonneg (mul_nonneg ha hq₁.nonneg) (mul_nonneg hb hq₂.nonneg), fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hLip
    have hconv := (convexOn_norm_clipLiteral (p := 2) (dir i) (xref i).ofLp).2
      (Set.mem_univ q₁.2) (Set.mem_univ q₂.2) ha hb hab
    have hbound :
        a * ‖WithLp.toLp 2 (clipLiteral (dir i) q₁.2.ofLp (xref i).ofLp)‖ +
          b * ‖WithLp.toLp 2 (clipLiteral (dir i) q₂.2.ofLp (xref i).ofLp)‖ ≤
        ((a * q₁.1 + b * q₂.1) * v i) / M i := by
      calc
        a * ‖WithLp.toLp 2 (clipLiteral (dir i) q₁.2.ofLp (xref i).ofLp)‖ +
            b * ‖WithLp.toLp 2 (clipLiteral (dir i) q₂.2.ofLp (xref i).ofLp)‖ ≤
            a * ((q₁.1 * v i) / M i) + b * ((q₂.1 * v i) / M i) :=
          add_le_add (mul_le_mul_of_nonneg_left ((hq₁.2.2 i).1 hLip) ha)
            (mul_le_mul_of_nonneg_left ((hq₂.2.2 i).1 hLip) hb)
        _ = ((a * q₁.1 + b * q₂.1) * v i) / M i := by ring
    exact hconv.trans hbound
  · intro hConc
    have hshift : a • q₁.2 + b • q₂.2 - xref i = a • (q₁.2 - xref i) + b • (q₂.2 - xref i) := by
      calc
        a • q₁.2 + b • q₂.2 - xref i = a • q₁.2 + b • q₂.2 - (a + b) • xref i := by
          rw [hab, one_smul]
        _ = a • (q₁.2 - xref i) + b • (q₂.2 - xref i) := by
          rw [add_smul, smul_sub, smul_sub]; abel
    have h₁ := mul_le_mul_of_nonneg_left ((hq₁.2.2 i).2.1 hConc) ha
    have h₂ := mul_le_mul_of_nonneg_left ((hq₂.2.2 i).2.1 hConc) hb
    rw [hshift, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith
  · intro hSmooth
    have hconv := (convexOn_quad_approx (hL i hSmooth) (xref i) (g i (xref i))).2
      (Set.mem_univ q₁.2) (Set.mem_univ q₂.2) ha hb hab
    simp only [smul_eq_mul] at hconv
    have h₁ := mul_le_mul_of_nonneg_left ((hq₁.2.2 i).2.2 hSmooth) ha
    have h₂ := mul_le_mul_of_nonneg_left ((hq₂.2.2 i).2.2 hSmooth) hb
    linarith

/-- Soundness of `(APPROX)`: every `(APPROX)`-feasible pair `(γ, x)` is `(SWCM)`-feasible whenever
each criterion `i` satisfies at least one active approximation regime (`isLip i ∨ isConcave i ∨
isConvexSmooth i`) along with the corresponding regularity assumption. -/
theorem approxFeasible_implies_swcmFeasible {S : ι' → Set (EuclideanSpace ℝ ι)}
    {f : ι' → EuclideanSpace ℝ ι → ℝ}
    (hcover : ∀ i : ι', isLip i ∨ isConcave i ∨ isConvexSmooth i)
    (href : ∀ i : ι', xref i ∈ K) (hv : ∀ i : ι', v i = f i (xref i))
    (hLipReg : ∀ i : ι', isLip i → K ⊆ S i ∧ 0 < M i ∧
      HasCoordMonotonicityPiLp 2 (dir i) (S i) (f i) ∧
      LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i) ∧
      ∀ x ∈ K, ∀ z : ι → ℝ,
        (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
        WithLp.toLp 2 z ∈ S i)
    (hConcReg : ∀ i : ι', isConcave i →
      ConcaveOn ℝ K (f i) ∧ HasFDerivAt (f i) (innerSL ℝ (g i (xref i))) (xref i))
    (hSmoothReg : ∀ i : ι', isConvexSmooth i →
      ConvexOn ℝ K (f i) ∧ TauCeti.IsLipschitzGradOn (L i) (f i) (g i) K)
    {γ : ℝ} {x : EuclideanSpace ℝ ι}
    (h : ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x) :
    SwcmFeasible K f v γ x := by
  refine swcmFeasible_iff.mpr ⟨h.mem, h.nonneg, fun i ↦ ?_⟩
  rcases hcover i with hL_i | hC_i | hS_i
  · obtain ⟨hKS, hMi, hmono, hlip, hmem⟩ := hLipReg i hL_i
    exact le_one_add_mul_of_norm_clipLiteral_le (hKS h.mem) (hmem x h.mem) hmono hMi hlip (hv i)
      ((h.2.2 i).1 hL_i)
  · obtain ⟨hconc, hdf⟩ := hConcReg i hC_i
    exact concaveOn_le_one_add_mul_of_hasFDerivAt hconc h.mem (href i) hdf (hv i)
      ((h.2.2 i).2.1 hC_i)
  · obtain ⟨hconv, hsmooth⟩ := hSmoothReg i hS_i
    exact convexOn_le_one_add_mul_of_isLipschitzGradOn hconv hsmooth h.mem (href i) (hv i)
      ((h.2.2 i).2.2 hS_i)

/-- Global-Lipschitz specialization of `approxFeasible_implies_swcmFeasible` (with
`S i = Set.univ` for the Lipschitz criteria). -/
theorem approxFeasible_implies_swcmFeasible_univ {f : ι' → EuclideanSpace ℝ ι → ℝ}
    (hcover : ∀ i : ι', isLip i ∨ isConcave i ∨ isConvexSmooth i)
    (href : ∀ i : ι', xref i ∈ K) (hv : ∀ i : ι', v i = f i (xref i))
    (hLipReg : ∀ i : ι', isLip i → 0 < M i ∧
      HasCoordMonotonicityPiLp 2 (dir i) Set.univ (f i) ∧
      LipschitzOnWith (Real.toNNReal (M i)) (f i) Set.univ)
    (hConcReg : ∀ i : ι', isConcave i →
      ConcaveOn ℝ K (f i) ∧ HasFDerivAt (f i) (innerSL ℝ (g i (xref i))) (xref i))
    (hSmoothReg : ∀ i : ι', isConvexSmooth i →
      ConvexOn ℝ K (f i) ∧ TauCeti.IsLipschitzGradOn (L i) (f i) (g i) K)
    {γ : ℝ} {x : EuclideanSpace ℝ ι}
    (h : ApproxFeasible K isLip isConcave isConvexSmooth dir xref g v M L γ x) :
    SwcmFeasible K f v γ x :=
  approxFeasible_implies_swcmFeasible (S := fun _ ↦ Set.univ) hcover href hv
    (fun i hi ↦ ⟨Set.subset_univ _, (hLipReg i hi).1, (hLipReg i hi).2.1, (hLipReg i hi).2.2,
      fun _ _ _ _ ↦ Set.mem_univ _⟩)
    hConcReg hSmoothReg h

/-- The optimal value of `(SWCM)` never exceeds the optimal value of `(APPROX)`. -/
theorem isSwcmOptimal_le_isApproxOptimal {S : ι' → Set (EuclideanSpace ℝ ι)}
    {f : ι' → EuclideanSpace ℝ ι → ℝ}
    (hcover : ∀ i : ι', isLip i ∨ isConcave i ∨ isConvexSmooth i)
    (href : ∀ i : ι', xref i ∈ K) (hv : ∀ i : ι', v i = f i (xref i))
    (hLipReg : ∀ i : ι', isLip i → K ⊆ S i ∧ 0 < M i ∧
      HasCoordMonotonicityPiLp 2 (dir i) (S i) (f i) ∧
      LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i) ∧
      ∀ x ∈ K, ∀ z : ι → ℝ,
        (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
        WithLp.toLp 2 z ∈ S i)
    (hConcReg : ∀ i : ι', isConcave i →
      ConcaveOn ℝ K (f i) ∧ HasFDerivAt (f i) (innerSL ℝ (g i (xref i))) (xref i))
    (hSmoothReg : ∀ i : ι', isConvexSmooth i →
      ConvexOn ℝ K (f i) ∧ TauCeti.IsLipschitzGradOn (L i) (f i) (g i) K)
    {γSwcm γApprox : ℝ} {xSwcm xApprox : EuclideanSpace ℝ ι}
    (hSwcm : IsSwcmOptimal K f v γSwcm xSwcm)
    (hApprox :
      IsApproxOptimal K isLip isConcave isConvexSmooth dir xref g v M L γApprox xApprox) :
    γSwcm ≤ γApprox :=
  hSwcm.le_gamma (approxFeasible_implies_swcmFeasible hcover href hv hLipReg hConcReg hSmoothReg
    hApprox.1)

end ApproxApi

end ProblemApprox

end SmoothnessAndApprox

end Papers.arxiv_2410_03023
