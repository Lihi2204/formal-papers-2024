module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gesa Sarnighausen, Anne Wald, Alexander
   Meaney, "Dynamic computerized tomography using inexact models and motion estimation",
   arXiv:2403.08714 (v1), https://arxiv.org/abs/2403.08714v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Module

/-!
# Sequential Subspace Optimization, Hyperplane Intersections, and RESESOP Stripe Projections

This module formalizes the Hilbert-space geometry and metric projection formulas for the sequential
subspace optimization (SESOP) and regularizing sequential subspace optimization (RESESOP) methods
under standard Lean axioms:

1. **Operator equation and solution set**: closed convex `solutionSet A g` for `A : X →L[ℝ] Y`.
2. **Hyperplanes, half-spaces, and stripes**: closed/open/convex properties for `hyperplane`,
   `halfspaceLe`, `halfspaceGe`, `halfspaceLt`, `halfspaceGt`, and `stripe`, explicit projections
   `projHyperplane` and `projStripe`, agreement with `GameTheory.hilbertProjection`, displacement
   norms, and Pythagorean error-drop identities.
3. **SESOP subspaces and contraction**: `sesopHyperplane`, `sesopSubspace`, inclusion of
   `solutionSet A g`, and one-step Pythagorean contraction of `sesopStep`.
4. **Hyperplane-intersection projection and stripe localization**: localization of projections onto
   finite stripe intersections `stripeInter` in `f + Submodule.span ℝ (u '' I)`, dual quadratic
   minimization via `hyperplaneDualObj`, automatic nonemptiness, unique dual minimizers, and Gram
   equations under `LinearIndependent ℝ u` (for both `Fintype ι` and `Fin n`).
5. **RESESOP stripes, discrepancy principle, CT modalities, and two-stripe projection**:
   `resesopStripe` ball inclusions, `satisfiesGlobalDiscrepancy`, CT modalities `ctModalityV1`–
   `ctModalityV4`, `projTwoHyperplaneStep`, and the three-branch two-stripe projection theorem
   `projTwoStripeStep` with a non-orthogonal planar witness.

## Main declarations

- `Papers.arxiv_2403_08714.solutionSet`, `Papers.arxiv_2403_08714.hyperplane`,
  `Papers.arxiv_2403_08714.halfspaceLe`, `Papers.arxiv_2403_08714.halfspaceGe`,
  `Papers.arxiv_2403_08714.halfspaceLt`, `Papers.arxiv_2403_08714.halfspaceGt`,
  `Papers.arxiv_2403_08714.stripe`, `Papers.arxiv_2403_08714.projHyperplane`,
  `Papers.arxiv_2403_08714.projStripe`,
  `Papers.arxiv_2403_08714.hilbertProjection_hyperplane_eq`,
  `Papers.arxiv_2403_08714.hilbertProjection_stripe_eq`.
- `Papers.arxiv_2403_08714.sesopHyperplane`, `Papers.arxiv_2403_08714.sesopSubspace`,
  `Papers.arxiv_2403_08714.solutionSet_subset_sesopSubspace`,
  `Papers.arxiv_2403_08714.sesopStep`, `Papers.arxiv_2403_08714.norm_sesopStep_sub_sq_add_le`.
- `Papers.arxiv_2403_08714.stripeInter`,
  `Papers.arxiv_2403_08714.hilbertProjection_stripeInter_sub_mem_span`,
  `Papers.arxiv_2403_08714.exists_hilbertProjection_stripeInter_eq`,
  `Papers.arxiv_2403_08714.hyperplaneInter`, `Papers.arxiv_2403_08714.hyperplaneDualObj`,
  `Papers.arxiv_2403_08714.half_norm_sub_eq_hyperplaneDualObj_add`,
  `Papers.arxiv_2403_08714.exists_minimizer_hyperplaneDualObj_hilbertProjection`,
  `Papers.arxiv_2403_08714.eq_hilbertProjection_of_minimizer_hyperplaneDualObj`,
  `Papers.arxiv_2403_08714.hyperplaneInter_nonempty_of_linearIndependent`,
  `Papers.arxiv_2403_08714.existsUnique_forall_le_hyperplaneDualObj`,
  `Papers.arxiv_2403_08714.existsUnique_minimizer_hyperplaneDualObj`.
- `Papers.arxiv_2403_08714.resesopStripe`,
  `Papers.arxiv_2403_08714.solutionSet_inter_ball_subset_resesopStripe`,
  `Papers.arxiv_2403_08714.solutionSet_inter_closedBall_subset_resesopStripe`,
  `Papers.arxiv_2403_08714.satisfiesGlobalDiscrepancy`,
  `Papers.arxiv_2403_08714.ctModalityV1`, `Papers.arxiv_2403_08714.ctModalityV2`,
  `Papers.arxiv_2403_08714.ctModalityV3`, `Papers.arxiv_2403_08714.ctModalityV4`,
  `Papers.arxiv_2403_08714.gramDet`, `Papers.arxiv_2403_08714.projTwoHyperplaneStep`,
  `Papers.arxiv_2403_08714.projTwoStripeStep`,
  `Papers.arxiv_2403_08714.hilbertProjection_stripe_inter_eq_projTwoStripeStep`.

## Source correspondence

Anchored to `SWM_arxiv.tex`:

- `\label{ss:Res-Kac}`, `\label{eq:invProb}` (lines 220–228): `solutionSet`, `isClosed_solutionSet`,
  `convex_solutionSet`.
- `\label{s:sesop}` (lines 241–259): `hyperplane`, `halfspaceLe`, `halfspaceGe`, `halfspaceLt`,
  `halfspaceGt`, `stripe`, `projHyperplane`, `projStripe`, `hilbertProjection_hyperplane_eq`,
  `hilbertProjection_stripe_eq`.
- `\label{SESOP}`, `\label{eq:sesopOnHyperplane}` (lines 294–322): `sesopHyperplane`,
  `sesopSubspace`, `inner_adjoint_eq_of_mem_solutionSet`, `solutionSet_subset_sesopSubspace`,
  `sesopStep`, `norm_sesopStep_sub_sq_add_le`.
- `\label{lem:projectionIntersection}`, `\label{eq:projection}` (lines 330–348): `stripeInter`,
  `hilbertProjection_stripeInter_sub_mem_span`, `hyperplaneInter`, `hyperplaneDualObj`,
  `exists_minimizer_hyperplaneDualObj_hilbertProjection`,
  `eq_hilbertProjection_of_minimizer_hyperplaneDualObj`,
  `hyperplaneInter_nonempty_of_linearIndependent`, `existsUnique_minimizer_hyperplaneDualObj`.
- `\label{ss:resesop}` (lines 440–464): `resesopStripe`,
  `solutionSet_inter_ball_subset_resesopStripe`,
  `solutionSet_inter_closedBall_subset_resesopStripe`, `satisfiesGlobalDiscrepancy`.
- `\label{ex:diffVersion}` (lines 575–585): `ctModalityV1`–`ctModalityV4`,
  `card_ctModalityV1`–`card_ctModalityV4`.
- `\label{alg1:resesop}` (lines 1478–1518): `gramDet`, `projTwoHyperplaneStep`,
  `hilbertProjection_hyperplane_inter_eq_projTwoHyperplaneStep`, `projTwoStripeStep`,
  `hilbertProjection_stripe_inter_eq_projTwoStripeStep`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Set
open scoped InnerProductSpace

namespace Papers.arxiv_2403_08714

/-! ### 1. Operator Equation and Solution Set -/

section SolutionSet
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Solution set `{f : X | A f = g}` of a bounded linear operator equation `A f = g`. -/
def solutionSet (A : X →L[ℝ] Y) (g : Y) : Set X := {f : X | A f = g}

/-- Definitional unfolding of `solutionSet`. -/
theorem solutionSet_def (A : X →L[ℝ] Y) (g : Y) : solutionSet A g = {f : X | A f = g} := rfl

/-- Membership characterization for `solutionSet`. -/
@[simp, grind =] theorem mem_solutionSet_iff {A : X →L[ℝ] Y} {g : Y} {f : X} :
    f ∈ solutionSet A g ↔ A f = g := Iff.rfl

/-- The solution set `solutionSet A g` of a continuous linear equation is closed. -/
theorem isClosed_solutionSet (A : X →L[ℝ] Y) (g : Y) : IsClosed (solutionSet A g) :=
  isClosed_eq A.continuous continuous_const

/-- The solution set `solutionSet A g` of a linear operator equation is convex. -/
theorem convex_solutionSet (A : X →L[ℝ] Y) (g : Y) : Convex ℝ (solutionSet A g) := by
  intro x hx y hy a b _ _ hab
  simp only [mem_solutionSet_iff] at hx hy ⊢
  rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]

end SolutionSet

/-! ### 2. Hyperplanes, Half-Spaces, Stripes, and Closed-Form Projections -/

section HyperplanesAndStripes
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Affine hyperplane `{f : X | inner ℝ u f = α}` with normal vector `u` and level `α`. -/
def hyperplane (u : X) (α : ℝ) : Set X := {f : X | inner ℝ u f = α}

/-- Definitional unfolding of `hyperplane`. -/
theorem hyperplane_def (u : X) (α : ℝ) : hyperplane u α = {f : X | inner ℝ u f = α} := rfl

/-- Membership characterization for `hyperplane`. -/
@[simp, grind =] theorem mem_hyperplane_iff {u : X} {α : ℝ} {f : X} :
    f ∈ hyperplane u α ↔ inner ℝ u f = α := Iff.rfl

/-- Closed lower half-space `{f : X | inner ℝ u f ≤ α}`. -/
def halfspaceLe (u : X) (α : ℝ) : Set X := {f : X | inner ℝ u f ≤ α}

/-- Definitional unfolding of `halfspaceLe`. -/
theorem halfspaceLe_def (u : X) (α : ℝ) : halfspaceLe u α = {f : X | inner ℝ u f ≤ α} := rfl

/-- Membership characterization for `halfspaceLe`. -/
@[simp, grind =] theorem mem_halfspaceLe_iff {u : X} {α : ℝ} {f : X} :
    f ∈ halfspaceLe u α ↔ inner ℝ u f ≤ α := Iff.rfl

/-- Closed upper half-space `{f : X | α ≤ inner ℝ u f}`. -/
def halfspaceGe (u : X) (α : ℝ) : Set X := {f : X | α ≤ inner ℝ u f}

/-- Definitional unfolding of `halfspaceGe`. -/
theorem halfspaceGe_def (u : X) (α : ℝ) : halfspaceGe u α = {f : X | α ≤ inner ℝ u f} := rfl

/-- Membership characterization for `halfspaceGe`. -/
@[simp, grind =] theorem mem_halfspaceGe_iff {u : X} {α : ℝ} {f : X} :
    f ∈ halfspaceGe u α ↔ α ≤ inner ℝ u f := Iff.rfl

/-- Open lower half-space `{f : X | inner ℝ u f < α}`. -/
def halfspaceLt (u : X) (α : ℝ) : Set X := {f : X | inner ℝ u f < α}

/-- Definitional unfolding of `halfspaceLt`. -/
theorem halfspaceLt_def (u : X) (α : ℝ) : halfspaceLt u α = {f : X | inner ℝ u f < α} := rfl

/-- Membership characterization for `halfspaceLt`. -/
@[simp, grind =] theorem mem_halfspaceLt_iff {u : X} {α : ℝ} {f : X} :
    f ∈ halfspaceLt u α ↔ inner ℝ u f < α := Iff.rfl

/-- Open upper half-space `{f : X | α < inner ℝ u f}`. -/
def halfspaceGt (u : X) (α : ℝ) : Set X := {f : X | α < inner ℝ u f}

/-- Definitional unfolding of `halfspaceGt`. -/
theorem halfspaceGt_def (u : X) (α : ℝ) : halfspaceGt u α = {f : X | α < inner ℝ u f} := rfl

/-- Membership characterization for `halfspaceGt`. -/
@[simp, grind =] theorem mem_halfspaceGt_iff {u : X} {α : ℝ} {f : X} :
    f ∈ halfspaceGt u α ↔ α < inner ℝ u f := Iff.rfl

/-- Closed slab (stripe) `{f : X | |inner ℝ u f - α| ≤ ξ}` around `hyperplane u α`. -/
def stripe (u : X) (α ξ : ℝ) : Set X := {f : X | |inner ℝ u f - α| ≤ ξ}

/-- Definitional unfolding of `stripe`. -/
theorem stripe_def (u : X) (α ξ : ℝ) : stripe u α ξ = {f : X | |inner ℝ u f - α| ≤ ξ} := rfl

/-- Membership characterization for `stripe`. -/
@[simp, grind =] theorem mem_stripe_iff {u : X} {α ξ : ℝ} {f : X} :
    f ∈ stripe u α ξ ↔ |inner ℝ u f - α| ≤ ξ := Iff.rfl

/-- Every hyperplane `hyperplane u α` is closed. -/
theorem isClosed_hyperplane (u : X) (α : ℝ) : IsClosed (hyperplane u α) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Every hyperplane `hyperplane u α` is convex. -/
theorem convex_hyperplane (u : X) (α : ℝ) : Convex ℝ (hyperplane u α) := by
  intro x hx y hy a b _ _ hab
  simp only [mem_hyperplane_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
  linear_combination α * hab

/-- Every closed lower half-space `halfspaceLe u α` is closed. -/
theorem isClosed_halfspaceLe (u : X) (α : ℝ) : IsClosed (halfspaceLe u α) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Every closed lower half-space `halfspaceLe u α` is convex. -/
theorem convex_halfspaceLe (u : X) (α : ℝ) : Convex ℝ (halfspaceLe u α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_halfspaceLe_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcomb : a * α + b * α = α := by linear_combination α * hab
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Every closed upper half-space `halfspaceGe u α` is closed. -/
theorem isClosed_halfspaceGe (u : X) (α : ℝ) : IsClosed (halfspaceGe u α) :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- Every closed upper half-space `halfspaceGe u α` is convex. -/
theorem convex_halfspaceGe (u : X) (α : ℝ) : Convex ℝ (halfspaceGe u α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_halfspaceGe_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcomb : a * α + b * α = α := by linear_combination α * hab
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Every open lower half-space `halfspaceLt u α` is open. -/
theorem isOpen_halfspaceLt (u : X) (α : ℝ) : IsOpen (halfspaceLt u α) :=
  isOpen_lt (continuous_const.inner continuous_id) continuous_const

/-- Every open upper half-space `halfspaceGt u α` is open. -/
theorem isOpen_halfspaceGt (u : X) (α : ℝ) : IsOpen (halfspaceGt u α) :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id)

/-- Every stripe `stripe u α ξ` is the intersection of `halfspaceLe u (α + ξ)` and
`halfspaceGe u (α - ξ)`. -/
theorem stripe_eq_inter_halfspace (u : X) (α ξ : ℝ) :
    stripe u α ξ = halfspaceLe u (α + ξ) ∩ halfspaceGe u (α - ξ) := by
  ext f
  simp only [mem_stripe_iff, mem_inter_iff, mem_halfspaceLe_iff, mem_halfspaceGe_iff, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

/-- Every stripe `stripe u α ξ` is closed. -/
theorem isClosed_stripe (u : X) (α ξ : ℝ) : IsClosed (stripe u α ξ) := by
  rw [stripe_eq_inter_halfspace]
  exact (isClosed_halfspaceLe u (α + ξ)).inter (isClosed_halfspaceGe u (α - ξ))

/-- Every stripe `stripe u α ξ` is convex. -/
theorem convex_stripe (u : X) (α ξ : ℝ) : Convex ℝ (stripe u α ξ) := by
  rw [stripe_eq_inter_halfspace]
  exact (convex_halfspaceLe u (α + ξ)).inter (convex_halfspaceGe u (α - ξ))

/-- The upper bounding hyperplane `hyperplane u (α + ξ)` lies in `stripe u α ξ` for `0 ≤ ξ`. -/
theorem hyperplane_add_subset_stripe (u : X) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    hyperplane u (α + ξ) ⊆ stripe u α ξ := fun _ hf ↦ by
  rw [mem_stripe_iff, mem_hyperplane_iff.mp hf, add_sub_cancel_left, abs_of_nonneg hξ]

/-- The lower bounding hyperplane `hyperplane u (α - ξ)` lies in `stripe u α ξ` for `0 ≤ ξ`. -/
theorem hyperplane_sub_subset_stripe (u : X) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    hyperplane u (α - ξ) ⊆ stripe u α ξ := fun _ hf ↦ by
  have hsub : α - ξ - α = -ξ := by ring
  rw [mem_stripe_iff, mem_hyperplane_iff.mp hf, hsub, abs_neg, abs_of_nonneg hξ]

/-- A stripe of zero half-width reduces to the central hyperplane `hyperplane u α`. -/
@[simp]
theorem stripe_zero_right (u : X) (α : ℝ) : stripe u α 0 = hyperplane u α := by
  ext f; simp [sub_eq_zero]

/-- For `u ≠ 0`, `hyperplane u α` is nonempty (witnessed by `(α / ‖u‖ ^ 2) • u`). -/
theorem hyperplane_nonempty {u : X} (hu : u ≠ 0) (α : ℝ) : (hyperplane u α).Nonempty := by
  refine ⟨(α / ‖u‖ ^ 2) • u, ?_⟩
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [mem_hyperplane_iff, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]

/-- For `u ≠ 0` and `0 ≤ ξ`, `stripe u α ξ` is nonempty. -/
theorem stripe_nonempty {u : X} (hu : u ≠ 0) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (stripe u α ξ).Nonempty :=
  (hyperplane_nonempty hu (α + ξ)).mono (hyperplane_add_subset_stripe u α hξ)

/-- Closed-form orthogonal projection `f - ((inner ℝ u f - α) / ‖u‖ ^ 2) • u` onto
`hyperplane u α`. -/
noncomputable def projHyperplane (u : X) (α : ℝ) (f : X) : X :=
  f - ((inner ℝ u f - α) / ‖u‖ ^ 2) • u

/-- Functional definitional unfolding of `projHyperplane`. -/
theorem projHyperplane_def (u : X) (α : ℝ) :
    projHyperplane u α = fun f ↦ f - ((inner ℝ u f - α) / ‖u‖ ^ 2) • u := rfl

/-- Pointwise evaluation formula for `projHyperplane`. -/
@[simp, grind =]
theorem projHyperplane_apply (u : X) (α : ℝ) (f : X) :
    projHyperplane u α f = f - ((inner ℝ u f - α) / ‖u‖ ^ 2) • u := rfl

/-- For `u ≠ 0`, `projHyperplane u α f` belongs to `hyperplane u α`. -/
theorem projHyperplane_mem_hyperplane {u : X} (hu : u ≠ 0) (α : ℝ) (f : X) :
    projHyperplane u α f ∈ hyperplane u α := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [mem_hyperplane_iff, projHyperplane_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2, sub_sub_cancel]

/-- Points already in `hyperplane u α` are fixed by `projHyperplane u α`. -/
theorem projHyperplane_eq_self {u : X} {α : ℝ} {f : X} (hf : f ∈ hyperplane u α) :
    projHyperplane u α f = f := by rw [mem_hyperplane_iff] at hf; simp [hf]

/-- Orthogonality of `f - projHyperplane u α f` to every chord in `hyperplane u α`. -/
theorem inner_sub_projHyperplane_eq_zero {u : X} (hu : u ≠ 0) {α : ℝ} (f : X) {y : X}
    (hy : y ∈ hyperplane u α) :
    inner ℝ (f - projHyperplane u α f) (y - projHyperplane u α f) = 0 := by
  have hp : inner ℝ u (projHyperplane u α f) = α := projHyperplane_mem_hyperplane hu α f
  have hdiff : f - projHyperplane u α f = ((inner ℝ u f - α) / ‖u‖ ^ 2) • u := by
    rw [projHyperplane_apply, sub_sub_cancel]
  rw [hdiff, real_inner_smul_left, inner_sub_right, mem_hyperplane_iff.mp hy, hp, sub_self,
    mul_zero]

/-- Exact displacement norm `‖projHyperplane u α f - f‖ = |inner ℝ u f - α| / ‖u‖` for `u ≠ 0`. -/
theorem norm_projHyperplane_sub_self {u : X} (hu : u ≠ 0) (α : ℝ) (f : X) :
    ‖projHyperplane u α f - f‖ = |inner ℝ u f - α| / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsub : projHyperplane u α f - f = -(((inner ℝ u f - α) / ‖u‖ ^ 2) • u) := by
    rw [projHyperplane_apply, sub_sub_cancel_left]
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
  field_simp [hu_pos.ne']

/-- Exact Pythagorean identity for `projHyperplane` relative to any `z ∈ hyperplane u α`. -/
theorem norm_projHyperplane_sub_sq_add {u : X} (hu : u ≠ 0) {α : ℝ} (f : X) {z : X}
    (hz : z ∈ hyperplane u α) :
    ‖projHyperplane u α f - z‖ ^ 2 + ‖projHyperplane u α f - f‖ ^ 2 = ‖f - z‖ ^ 2 := by
  set p := projHyperplane u α f
  have horth : inner ℝ (f - p) (p - z) = 0 := by
    have hneg : p - z = -(z - p) := by abel
    rw [hneg, inner_neg_right, inner_sub_projHyperplane_eq_zero hu f hz, neg_zero]
  have hid := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add f p z
  rw [norm_sub_rev p f]; linarith

/-- Explicit squared-error drop identity for `projHyperplane` relative to `z ∈ hyperplane u α`. -/
theorem norm_projHyperplane_sub_sq_eq {u : X} (hu : u ≠ 0) {α : ℝ} (f : X) {z : X}
    (hz : z ∈ hyperplane u α) :
    ‖projHyperplane u α f - z‖ ^ 2 = ‖f - z‖ ^ 2 - (|inner ℝ u f - α| / ‖u‖) ^ 2 := by
  rw [← norm_projHyperplane_sub_self hu α f]
  linarith [norm_projHyperplane_sub_sq_add hu f hz]

/-- In a complete space, `GameTheory.hilbertProjection` onto `hyperplane u α` (`u ≠ 0`) equals
`projHyperplane u α`. -/
theorem hilbertProjection_hyperplane_eq [CompleteSpace X] {u : X} (hu : u ≠ 0) (α : ℝ) (f : X) :
    GameTheory.hilbertProjection (hyperplane u α) (hyperplane_nonempty hu α)
        (isClosed_hyperplane u α).isComplete (convex_hyperplane u α) f =
      projHyperplane u α f :=
  ((GameTheory.eq_hilbertProjection_iff (hyperplane_nonempty hu α)
    (isClosed_hyperplane u α).isComplete (convex_hyperplane u α)).mpr
    ⟨projHyperplane_mem_hyperplane hu α f, fun _ hy ↦
      (inner_sub_projHyperplane_eq_zero hu f hy).le⟩).symm

/-- Closed-form metric projection onto `stripe u α ξ`, branching on `halfspaceGt u (α + ξ)` and
`halfspaceLt u (α - ξ)`. -/
noncomputable def projStripe (u : X) (α ξ : ℝ) (f : X) : X :=
  if α + ξ < inner ℝ u f then projHyperplane u (α + ξ) f
  else if inner ℝ u f < α - ξ then projHyperplane u (α - ξ) f
  else f

/-- Definitional unfolding of `projStripe`. -/
theorem projStripe_def (u : X) (α ξ : ℝ) (f : X) :
    projStripe u α ξ f =
      if α + ξ < inner ℝ u f then projHyperplane u (α + ξ) f
      else if inner ℝ u f < α - ξ then projHyperplane u (α - ξ) f
      else f := rfl

/-- On `halfspaceGt u (α + ξ)`, `projStripe` projects onto `hyperplane u (α + ξ)`. -/
@[simp]
theorem projStripe_of_mem_halfspaceGt {u : X} {α ξ : ℝ} {f : X}
    (hf : f ∈ halfspaceGt u (α + ξ)) :
    projStripe u α ξ f = projHyperplane u (α + ξ) f := by
  rw [mem_halfspaceGt_iff] at hf; rw [projStripe_def]; split_ifs; rfl

/-- On `halfspaceLt u (α - ξ)` with `0 ≤ ξ`, `projStripe` projects onto `hyperplane u (α - ξ)`. -/
@[simp]
theorem projStripe_of_mem_halfspaceLt {u : X} {α ξ : ℝ} (hξ : 0 ≤ ξ) {f : X}
    (hf : f ∈ halfspaceLt u (α - ξ)) :
    projStripe u α ξ f = projHyperplane u (α - ξ) f := by
  rw [mem_halfspaceLt_iff] at hf; rw [projStripe_def]
  split_ifs with h1 <;> first | linarith | rfl

/-- Points inside `stripe u α ξ` are fixed by `projStripe u α ξ`. -/
@[simp]
theorem projStripe_of_mem_stripe {u : X} {α ξ : ℝ} {f : X} (hf : f ∈ stripe u α ξ) :
    projStripe u α ξ f = f := by
  rw [mem_stripe_iff, abs_le] at hf; rw [projStripe_def]
  split_ifs with h1 h2 <;> first | linarith | rfl

/-- For `u ≠ 0` and `0 ≤ ξ`, `projStripe u α ξ f` belongs to `stripe u α ξ`. -/
theorem projStripe_mem_stripe {u : X} (hu : u ≠ 0) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (f : X) :
    projStripe u α ξ f ∈ stripe u α ξ := by
  rw [projStripe_def]
  split_ifs with h1 h2
  · exact hyperplane_add_subset_stripe u α hξ (projHyperplane_mem_hyperplane hu (α + ξ) f)
  · exact hyperplane_sub_subset_stripe u α hξ (projHyperplane_mem_hyperplane hu (α - ξ) f)
  · exact mem_stripe_iff.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Obtuse-angle variational characterization of `projStripe u α ξ f` on `stripe u α ξ`. -/
theorem inner_sub_projStripe_le_zero {u : X} (hu : u ≠ 0) (α ξ : ℝ) (f : X) :
    ∀ y ∈ stripe u α ξ, inner ℝ (f - projStripe u α ξ f) (y - projStripe u α ξ f) ≤ 0 := by
  intro y hy
  have hy_b : α - ξ ≤ inner ℝ u y ∧ inner ℝ u y ≤ α + ξ := by
    rw [mem_stripe_iff, abs_le] at hy; exact ⟨by linarith, by linarith⟩
  have hu2_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [projStripe_def]
  split_ifs with h1 h2
  · have hp : inner ℝ u (projHyperplane u (α + ξ) f) = α + ξ :=
      projHyperplane_mem_hyperplane hu (α + ξ) f
    have hdiff : f - projHyperplane u (α + ξ) f = ((inner ℝ u f - (α + ξ)) / ‖u‖ ^ 2) • u := by
      rw [projHyperplane_apply, sub_sub_cancel]
    rw [hdiff, real_inner_smul_left, inner_sub_right, hp]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hu2_pos.le) (by linarith)
  · have hp : inner ℝ u (projHyperplane u (α - ξ) f) = α - ξ :=
      projHyperplane_mem_hyperplane hu (α - ξ) f
    have hdiff : f - projHyperplane u (α - ξ) f = ((inner ℝ u f - (α - ξ)) / ‖u‖ ^ 2) • u := by
      rw [projHyperplane_apply, sub_sub_cancel]
    rw [hdiff, real_inner_smul_left, inner_sub_right, hp]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hu2_pos.le) (by linarith)
  · simp

/-- In a complete space, `GameTheory.hilbertProjection` onto `stripe u α ξ` (`u ≠ 0`, `0 ≤ ξ`)
equals `projStripe u α ξ`. -/
theorem hilbertProjection_stripe_eq [CompleteSpace X] {u : X} (hu : u ≠ 0) (α : ℝ) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (f : X) :
    GameTheory.hilbertProjection (stripe u α ξ) (stripe_nonempty hu α hξ)
        (isClosed_stripe u α ξ).isComplete (convex_stripe u α ξ) f =
      projStripe u α ξ f :=
  ((GameTheory.eq_hilbertProjection_iff (stripe_nonempty hu α hξ)
    (isClosed_stripe u α ξ).isComplete (convex_stripe u α ξ)).mpr
    ⟨projStripe_mem_stripe hu α hξ f, inner_sub_projStripe_le_zero hu α ξ f⟩).symm

/-- Exact displacement norm `‖projStripe u α ξ f - f‖ = max (|inner ℝ u f - α| - ξ) 0 / ‖u‖`. -/
theorem norm_projStripe_sub_self {u : X} (hu : u ≠ 0) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (f : X) :
    ‖projStripe u α ξ f - f‖ = max (|inner ℝ u f - α| - ξ) 0 / ‖u‖ := by
  rw [projStripe_def]
  split_ifs with h1 h2
  · rw [norm_projHyperplane_sub_self hu (α + ξ) f, abs_of_pos (by linarith),
      abs_of_nonneg (by linarith : 0 ≤ inner ℝ u f - α), max_eq_left (by linarith)]
    ring
  · rw [norm_projHyperplane_sub_self hu (α - ξ) f, ← abs_neg (inner ℝ u f - (α - ξ)), neg_sub,
      abs_of_pos (by linarith), ← abs_neg (inner ℝ u f - α), neg_sub,
      abs_of_nonneg (by linarith : 0 ≤ α - inner ℝ u f), max_eq_left (by linarith)]
    ring
  · have hle : |inner ℝ u f - α| - ξ ≤ 0 := by
      linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |inner ℝ u f - α| ≤ ξ)]
    rw [sub_self, norm_zero, max_eq_right hle, zero_div]

/-- Pythagorean error-contraction inequality for `projStripe` relative to `z ∈ stripe u α ξ`. -/
theorem norm_projStripe_sub_sq_add_le {u : X} (hu : u ≠ 0) {α ξ : ℝ} (f : X)
    {z : X} (hz : z ∈ stripe u α ξ) :
    ‖projStripe u α ξ f - z‖ ^ 2 + ‖projStripe u α ξ f - f‖ ^ 2 ≤ ‖f - z‖ ^ 2 := by
  set p := projStripe u α ξ f
  have hobtuse : inner ℝ (f - p) (z - p) ≤ 0 := inner_sub_projStripe_le_zero hu α ξ f z hz
  have hneg : p - z = -(z - p) := by abel
  have hnonneg : 0 ≤ inner ℝ (f - p) (p - z) := by rw [hneg, inner_neg_right]; linarith
  have hid := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add f p z
  rw [norm_sub_rev p f]; linarith

/-- Explicit squared-error drop bound for `projStripe` relative to any `z ∈ stripe u α ξ`. -/
theorem norm_projStripe_sub_sq_le {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ) (f : X)
    {z : X} (hz : z ∈ stripe u α ξ) :
    ‖projStripe u α ξ f - z‖ ^ 2 ≤
      ‖f - z‖ ^ 2 - (max (|inner ℝ u f - α| - ξ) 0 / ‖u‖) ^ 2 := by
  rw [← norm_projStripe_sub_self hu α hξ f]
  linarith [norm_projStripe_sub_sq_add_le hu f hz]

end HyperplanesAndStripes

/-! ### 3. SESOP Algorithm and Solution-Set Inclusion -/

section SESOP
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- SESOP search hyperplane `hyperplane (A.adjoint w) (inner ℝ w g)` for dual weight `w : Y`. -/
noncomputable def sesopHyperplane (A : X →L[ℝ] Y) (g : Y) (w : Y) : Set X :=
  hyperplane (A.adjoint w) (inner ℝ w g)

/-- Definitional unfolding of `sesopHyperplane`. -/
theorem sesopHyperplane_def (A : X →L[ℝ] Y) (g : Y) (w : Y) :
    sesopHyperplane A g w = hyperplane (A.adjoint w) (inner ℝ w g) := rfl

/-- Membership characterization for `sesopHyperplane`. -/
@[simp, grind =]
theorem mem_sesopHyperplane_iff {A : X →L[ℝ] Y} {g w : Y} {f : X} :
    f ∈ sesopHyperplane A g w ↔ inner ℝ (A.adjoint w) f = inner ℝ w g := Iff.rfl

/-- Finite intersection `⋂ i ∈ I, sesopHyperplane A g (w i)` of SESOP hyperplanes. -/
noncomputable def sesopSubspace {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι)
    (w : ι → Y) : Set X := ⋂ i ∈ I, sesopHyperplane A g (w i)

/-- Definitional unfolding of `sesopSubspace`. -/
theorem sesopSubspace_def {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι) (w : ι → Y) :
    sesopSubspace A g I w = ⋂ i ∈ I, sesopHyperplane A g (w i) := rfl

/-- Membership characterization for `sesopSubspace`. -/
@[simp, grind =]
theorem mem_sesopSubspace_iff {ι : Type*} {A : X →L[ℝ] Y} {g : Y} {I : Finset ι} {w : ι → Y}
    {f : X} :
    f ∈ sesopSubspace A g I w ↔ ∀ i ∈ I, inner ℝ (A.adjoint (w i)) f = inner ℝ (w i) g := by
  simp [sesopSubspace_def]

/-- Every SESOP intersection subspace `sesopSubspace A g I w` is closed. -/
theorem isClosed_sesopSubspace {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι) (w : ι → Y) :
    IsClosed (sesopSubspace A g I w) :=
  isClosed_biInter fun i _ ↦ isClosed_hyperplane (A.adjoint (w i)) (inner ℝ (w i) g)

/-- Every SESOP intersection subspace `sesopSubspace A g I w` is convex. -/
theorem convex_sesopSubspace {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι) (w : ι → Y) :
    Convex ℝ (sesopSubspace A g I w) :=
  convex_iInter₂ fun i _ ↦ convex_hyperplane (A.adjoint (w i)) (inner ℝ (w i) g)

/-- Every `z ∈ solutionSet A g` satisfies `inner ℝ (A.adjoint w) z = inner ℝ w g`. -/
theorem inner_adjoint_eq_of_mem_solutionSet {A : X →L[ℝ] Y} {g : Y} (w : Y) {z : X}
    (hz : z ∈ solutionSet A g) : inner ℝ (A.adjoint w) z = inner ℝ w g := by
  rw [ContinuousLinearMap.adjoint_inner_left, mem_solutionSet_iff.mp hz]

/-- Every SESOP hyperplane `sesopHyperplane A g w` contains `solutionSet A g`. -/
theorem solutionSet_subset_sesopHyperplane (A : X →L[ℝ] Y) (g : Y) (w : Y) :
    solutionSet A g ⊆ sesopHyperplane A g w := fun _ hz ↦ inner_adjoint_eq_of_mem_solutionSet w hz

/-- Every SESOP intersection `sesopSubspace A g I w` contains `solutionSet A g`. -/
theorem solutionSet_subset_sesopSubspace {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι)
    (w : ι → Y) : solutionSet A g ⊆ sesopSubspace A g I w :=
  fun _ hz ↦ mem_iInter₂.mpr fun i _ ↦ solutionSet_subset_sesopHyperplane A g (w i) hz

/-- Nonemptiness of `solutionSet A g` implies nonemptiness of `sesopSubspace A g I w`. -/
theorem sesopSubspace_nonempty_of_solutionSet_nonempty {ι : Type*} (A : X →L[ℝ] Y) (g : Y)
    (I : Finset ι) (w : ι → Y) (hsol : (solutionSet A g).Nonempty) :
    (sesopSubspace A g I w).Nonempty := hsol.mono (solutionSet_subset_sesopSubspace A g I w)

/-- One SESOP iteration step projecting `f : X` onto `sesopSubspace A g I w`. -/
noncomputable def sesopStep {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι) (w : ι → Y)
    (hne : (sesopSubspace A g I w).Nonempty) (f : X) : X :=
  GameTheory.hilbertProjection (sesopSubspace A g I w) hne
    (isClosed_sesopSubspace A g I w).isComplete (convex_sesopSubspace A g I w) f

/-- Definitional unfolding of `sesopStep`. -/
theorem sesopStep_def {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι) (w : ι → Y)
    (hne : (sesopSubspace A g I w).Nonempty) (f : X) :
    sesopStep A g I w hne f =
      GameTheory.hilbertProjection (sesopSubspace A g I w) hne
        (isClosed_sesopSubspace A g I w).isComplete (convex_sesopSubspace A g I w) f := rfl

/-- Every SESOP iterate `sesopStep A g I w hne f` belongs to `sesopSubspace A g I w`. -/
theorem sesopStep_mem {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι) (w : ι → Y)
    (hne : (sesopSubspace A g I w).Nonempty) (f : X) :
    sesopStep A g I w hne f ∈ sesopSubspace A g I w :=
  GameTheory.hilbertProjection_mem (sesopSubspace A g I w) hne
    (isClosed_sesopSubspace A g I w).isComplete (convex_sesopSubspace A g I w) f

/-- One-step Pythagorean error contraction of `sesopStep` toward every `z ∈ solutionSet A g`. -/
theorem norm_sesopStep_sub_sq_add_le {ι : Type*} (A : X →L[ℝ] Y) (g : Y) (I : Finset ι)
    (w : ι → Y) (hne : (sesopSubspace A g I w).Nonempty) (f : X) {z : X}
    (hz : z ∈ solutionSet A g) :
    ‖sesopStep A g I w hne f - z‖ ^ 2 + ‖sesopStep A g I w hne f - f‖ ^ 2 ≤ ‖f - z‖ ^ 2 := by
  rw [norm_sub_rev (sesopStep A g I w hne f) f, sesopStep_def]
  exact MonotoneEquation.norm_hilbertProjection_sub_sq_add_le hne
    (isClosed_sesopSubspace A g I w).isComplete (convex_sesopSubspace A g I w) f
    (solutionSet_subset_sesopSubspace A g I w hz)

/-- Corollary of `norm_sesopStep_sub_sq_add_le` assuming `hsol : (solutionSet A g).Nonempty`. -/
theorem norm_sesopStep_sub_sq_add_le_of_solutionSet_nonempty {ι : Type*} (A : X →L[ℝ] Y) (g : Y)
    (I : Finset ι) (w : ι → Y) (hsol : (solutionSet A g).Nonempty) (f : X) {z : X}
    (hz : z ∈ solutionSet A g) :
    let hne := sesopSubspace_nonempty_of_solutionSet_nonempty A g I w hsol
    ‖sesopStep A g I w hne f - z‖ ^ 2 + ‖sesopStep A g I w hne f - f‖ ^ 2 ≤ ‖f - z‖ ^ 2 :=
  norm_sesopStep_sub_sq_add_le A g I w _ f hz

end SESOP

/-! ### 4. Projection onto Intersections of Hyperplanes and Finite Stripe Subspace Localization -/

section HyperplaneIntersection
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Finite intersection `⋂ i ∈ I, stripe (u i) (α i) (ξ i)` of stripes indexed by `I`. -/
def stripeInter {ι : Type*} (I : Finset ι) (u : ι → X) (α ξ : ι → ℝ) : Set X :=
  ⋂ i ∈ I, stripe (u i) (α i) (ξ i)

/-- Definitional unfolding of `stripeInter`. -/
theorem stripeInter_def {ι : Type*} (I : Finset ι) (u : ι → X) (α ξ : ι → ℝ) :
    stripeInter I u α ξ = ⋂ i ∈ I, stripe (u i) (α i) (ξ i) := rfl

/-- Membership characterization for `stripeInter`. -/
@[simp, grind =]
theorem mem_stripeInter_iff {ι : Type*} {I : Finset ι} {u : ι → X} {α ξ : ι → ℝ} {f : X} :
    f ∈ stripeInter I u α ξ ↔ ∀ i ∈ I, |inner ℝ (u i) f - α i| ≤ ξ i := by simp [stripeInter_def]

/-- Every finite intersection of stripes `stripeInter I u α ξ` is closed. -/
theorem isClosed_stripeInter {ι : Type*} (I : Finset ι) (u : ι → X) (α ξ : ι → ℝ) :
    IsClosed (stripeInter I u α ξ) :=
  isClosed_biInter fun i _ ↦ isClosed_stripe (u i) (α i) (ξ i)

/-- Every finite intersection of stripes `stripeInter I u α ξ` is convex. -/
theorem convex_stripeInter {ι : Type*} (I : Finset ι) (u : ι → X) (α ξ : ι → ℝ) :
    Convex ℝ (stripeInter I u α ξ) :=
  convex_iInter₂ fun i _ ↦ convex_stripe (u i) (α i) (ξ i)

private theorem exists_sum_eq_of_mem_span_image {ι : Type*} (I : Finset ι) (u : ι → X) {x : X}
    (hx : x ∈ Submodule.span ℝ (u '' (I : Set ι))) :
    ∃ t : ι → ℝ, (∀ i ∉ I, t i = 0) ∧ x = ∑ i ∈ I, t i • u i := by
  classical
  refine Submodule.span_induction ?_ ⟨0, fun _ _ ↦ rfl, by simp⟩ ?_ ?_ hx
  · rintro y ⟨i₀, hi₀, rfl⟩
    refine ⟨fun i ↦ if i = i₀ then 1 else 0, fun i hi ↦ ?_, by simp [Finset.mem_coe.mp hi₀]⟩
    have hne : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀); simp [hne]
  · rintro _ _ _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    exact ⟨t₁ + t₂, fun i hi ↦ by simp [ht₁ i hi, ht₂ i hi], by simp [add_smul, sum_add_distrib]⟩
  · rintro c _ _ ⟨t, ht, rfl⟩
    exact ⟨c • t, fun i hi ↦ by simp [ht i hi], by simp [mul_smul, smul_sum]⟩

/-- Subspace localization for metric projections onto finite intersections of stripes: the
displacement `P_S(f) - f` belongs to `Submodule.span ℝ (u '' (I : Set ι))`. -/
theorem hilbertProjection_stripeInter_sub_mem_span [CompleteSpace X] {ι : Type*} (I : Finset ι)
    (u : ι → X) (α ξ : ι → ℝ) (hS : (stripeInter I u α ξ).Nonempty) (f : X) :
    GameTheory.hilbertProjection (stripeInter I u α ξ) hS
      (isClosed_stripeInter I u α ξ).isComplete (convex_stripeInter I u α ξ) f - f ∈
      Submodule.span ℝ (u '' (I : Set ι)) := by
  set S := stripeInter I u α ξ
  set p := GameTheory.hilbertProjection S hS
    (isClosed_stripeInter I u α ξ).isComplete (convex_stripeInter I u α ξ) f
  let V : Submodule ℝ X := Submodule.span ℝ (u '' (I : Set ι))
  have _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (I.finite_toSet.image u)
  let v : X := V.starProjection (p - f)
  have hv_mem : v ∈ V := V.starProjection_apply_mem (p - f)
  have horth : (p - f) - v ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (p - f)
  set q : X := f + v
  have hp_mem : p ∈ S := GameTheory.hilbertProjection_mem S hS
    (isClosed_stripeInter I u α ξ).isComplete (convex_stripeInter I u α ξ) f
  have hq_mem : q ∈ S := mem_stripeInter_iff.mpr fun i hi ↦ by
    have hui : u i ∈ V := Submodule.subset_span ⟨i, hi, rfl⟩
    have hpq : p - q = (p - f) - v := by dsimp only [q]; abel
    have h0 : inner ℝ (p - q) (u i) = 0 := by
      rw [hpq]; exact (Submodule.mem_orthogonal' V ((p - f) - v)).mp horth (u i) hui
    rw [real_inner_comm (u i) (p - q), inner_sub_right] at h0
    have hinner_eq : inner ℝ (u i) q = inner ℝ (u i) p := by linarith
    rw [hinner_eq]; exact mem_stripeInter_iff.mp hp_mem i hi
  have hvi : inner ℝ (f - p) (q - p) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hS (isClosed_stripeInter I u α ξ).isComplete
      (convex_stripeInter I u α ξ) f hq_mem
  have hv_orth : inner ℝ v ((p - f) - v) = 0 := by
    rw [real_inner_comm ((p - f) - v) v]
    exact (Submodule.mem_orthogonal' V ((p - f) - v)).mp horth v hv_mem
  have hfp : f - p = -(v + ((p - f) - v)) := by abel
  have hqp : q - p = -((p - f) - v) := by dsimp only [q]; abel
  have hnorm_le : ‖(p - f) - v‖ ^ 2 ≤ 0 := by
    calc ‖(p - f) - v‖ ^ 2 = inner ℝ (v + ((p - f) - v)) ((p - f) - v) := by
          rw [inner_add_left, hv_orth, zero_add, real_inner_self_eq_norm_sq]
      _ = inner ℝ (f - p) (q - p) := by rw [hfp, hqp, inner_neg_left, inner_neg_right, neg_neg]
      _ ≤ 0 := hvi
  have hpf_eq : p - f = v := sub_eq_zero.mp <|
    norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm hnorm_le (sq_nonneg _)
  rwa [hpf_eq]

/-- Coordinate representation of `GameTheory.hilbertProjection` onto a finite intersection of
stripes: `P_S(f) = f - ∑ i ∈ I, t i • u i` for coefficients `t` supported on `I`. -/
theorem exists_hilbertProjection_stripeInter_eq [CompleteSpace X] {ι : Type*} (I : Finset ι)
    (u : ι → X) (α ξ : ι → ℝ) (hS : (stripeInter I u α ξ).Nonempty) (f : X) :
    ∃ t : ι → ℝ, (∀ i ∉ I, t i = 0) ∧
      GameTheory.hilbertProjection (stripeInter I u α ξ) hS
        (isClosed_stripeInter I u α ξ).isComplete (convex_stripeInter I u α ξ) f =
        f - ∑ i ∈ I, t i • u i := by
  set p := GameTheory.hilbertProjection (stripeInter I u α ξ) hS
    (isClosed_stripeInter I u α ξ).isComplete (convex_stripeInter I u α ξ) f
  have hmem : f - p ∈ Submodule.span ℝ (u '' (I : Set ι)) := by
    have hneg : f - p = -(p - f) := by abel
    rw [hneg]; exact Submodule.neg_mem _ (hilbertProjection_stripeInter_sub_mem_span I u α ξ hS f)
  obtain ⟨t, ht_supp, ht_eq⟩ := exists_sum_eq_of_mem_span_image I u hmem
  exact ⟨t, ht_supp, by rw [← ht_eq]; abel⟩

/-- Intersection `⋂ i, hyperplane (u i) (α i)` of an indexed family of hyperplanes. -/
def hyperplaneInter {ι : Type*} (u : ι → X) (α : ι → ℝ) : Set X := ⋂ i, hyperplane (u i) (α i)

/-- Definitional unfolding of `hyperplaneInter`. -/
theorem hyperplaneInter_def {ι : Type*} (u : ι → X) (α : ι → ℝ) :
    hyperplaneInter u α = ⋂ i, hyperplane (u i) (α i) := rfl

/-- Membership characterization for `hyperplaneInter`. -/
@[simp, grind =]
theorem mem_hyperplaneInter_iff {ι : Type*} {u : ι → X} {α : ι → ℝ} {f : X} :
    f ∈ hyperplaneInter u α ↔ ∀ i, inner ℝ (u i) f = α i := by simp [hyperplaneInter_def]

/-- Every intersection of hyperplanes `hyperplaneInter u α` is closed. -/
theorem isClosed_hyperplaneInter {ι : Type*} (u : ι → X) (α : ι → ℝ) :
    IsClosed (hyperplaneInter u α) := isClosed_iInter fun i ↦ isClosed_hyperplane (u i) (α i)

/-- Every intersection of hyperplanes `hyperplaneInter u α` is convex. -/
theorem convex_hyperplaneInter {ι : Type*} (u : ι → X) (α : ι → ℝ) :
    Convex ℝ (hyperplaneInter u α) := convex_iInter fun i ↦ convex_hyperplane (u i) (α i)

/-- Over a finite index type, `hyperplaneInter u α` coincides with the zero-width `stripeInter`. -/
theorem hyperplaneInter_eq_stripeInter_zero {ι : Type*} [Fintype ι] (u : ι → X) (α : ι → ℝ) :
    hyperplaneInter u α = stripeInter Finset.univ u α 0 := by ext f; simp [sub_eq_zero]

/-- Dual quadratic objective `(1 / 2) * ‖f - ∑ i, t i • u i‖ ^ 2 + ∑ i, t i * α i`. -/
noncomputable def hyperplaneDualObj {ι : Type*} [Fintype ι] (f : X) (u : ι → X) (α : ι → ℝ)
    (t : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖f - ∑ i, t i • u i‖ ^ 2 + ∑ i, t i * α i

/-- Functional definitional unfolding of `hyperplaneDualObj`. -/
theorem hyperplaneDualObj_def {ι : Type*} [Fintype ι] (f : X) (u : ι → X) (α : ι → ℝ) :
    hyperplaneDualObj f u α =
      fun t ↦ (1 / 2 : ℝ) * ‖f - ∑ i, t i • u i‖ ^ 2 + ∑ i, t i * α i := rfl

/-- Pointwise evaluation formula for `hyperplaneDualObj`. -/
@[simp, grind =]
theorem hyperplaneDualObj_apply {ι : Type*} [Fintype ι] (f : X) (u : ι → X) (α : ι → ℝ)
    (t : ι → ℝ) :
    hyperplaneDualObj f u α t = (1 / 2 : ℝ) * ‖f - ∑ i, t i • u i‖ ^ 2 + ∑ i, t i * α i := rfl

/-- Primal-dual squared-distance identity: for any `z ∈ hyperplaneInter u α` and `t : ι → ℝ`,
`(1 / 2) * ‖z - (f - ∑ i, t i • u i)‖ ^ 2` equals `hyperplaneDualObj f u α t` plus a constant. -/
theorem half_norm_sub_eq_hyperplaneDualObj_add {ι : Type*} [Fintype ι] (f : X) (u : ι → X)
    (α : ι → ℝ) {z : X} (hz : z ∈ hyperplaneInter u α) (t : ι → ℝ) :
    (1 / 2 : ℝ) * ‖z - (f - ∑ i, t i • u i)‖ ^ 2 =
      hyperplaneDualObj f u α t + ((1 / 2 : ℝ) * ‖z‖ ^ 2 - inner ℝ z f) := by
  rw [mem_hyperplaneInter_iff] at hz
  have hnorm := norm_sub_sq_real z (f - ∑ i, t i • u i)
  have hinner_sum : inner ℝ z (∑ i, t i • u i) = ∑ i, t i * α i := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (u i) z, hz i]
  rw [hyperplaneDualObj_apply, hnorm, inner_sub_right, hinner_sum]; ring

/-- Membership of `f - ∑ j, t j • u j` in `hyperplaneInter u α` is equivalent to the Gram system
`∑ j, inner ℝ (u i) (u j) * t j = inner ℝ (u i) f - α i` for all `i`. -/
theorem sub_sum_mem_hyperplaneInter_iff_gram {ι : Type*} [Fintype ι] (f : X) (u : ι → X)
    (α : ι → ℝ) (t : ι → ℝ) :
    f - ∑ j, t j • u j ∈ hyperplaneInter u α ↔
      ∀ i, ∑ j, inner ℝ (u i) (u j) * t j = inner ℝ (u i) f - α i := by
  rw [mem_hyperplaneInter_iff]
  refine forall_congr' fun i ↦ ?_
  have hinner : inner ℝ (u i) (f - ∑ j, t j • u j) =
      inner ℝ (u i) f - ∑ j, inner ℝ (u i) (u j) * t j := by
    rw [inner_sub_right, inner_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm]
  rw [hinner]; constructor <;> intro h <;> linarith

/-- Existence of a global minimizer `t_tilde` of `hyperplaneDualObj f u α` representing
`GameTheory.hilbertProjection` onto a nonempty `hyperplaneInter u α`. -/
theorem exists_minimizer_hyperplaneDualObj_hilbertProjection [CompleteSpace X] {ι : Type*}
    [Fintype ι] (f : X) (u : ι → X) (α : ι → ℝ) (hH : (hyperplaneInter u α).Nonempty) :
    ∃ t_tilde : ι → ℝ,
      IsLeast (Set.univ.image (hyperplaneDualObj f u α)) (hyperplaneDualObj f u α t_tilde) ∧
      (∀ t : ι → ℝ, hyperplaneDualObj f u α t_tilde ≤ hyperplaneDualObj f u α t) ∧
      GameTheory.hilbertProjection (hyperplaneInter u α) hH
        (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f =
        f - ∑ i, t_tilde i • u i := by
  set p := GameTheory.hilbertProjection (hyperplaneInter u α) hH
    (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f
  have hS : (stripeInter Finset.univ u α 0).Nonempty := by
    rwa [← hyperplaneInter_eq_stripeInter_zero]
  obtain ⟨t_tilde, _, ht_eq_stripe⟩ :=
    exists_hilbertProjection_stripeInter_eq Finset.univ u α 0 hS f
  have hp_mem : p ∈ hyperplaneInter u α := GameTheory.hilbertProjection_mem (hyperplaneInter u α) hH
    (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f
  have hp_eq : p = f - ∑ i, t_tilde i • u i := by
    have hcongr : p = GameTheory.hilbertProjection (stripeInter Finset.univ u α 0) hS
        (isClosed_stripeInter Finset.univ u α 0).isComplete
        (convex_stripeInter Finset.univ u α 0) f :=
      (GameTheory.eq_hilbertProjection_iff hS
        (isClosed_stripeInter Finset.univ u α 0).isComplete
        (convex_stripeInter Finset.univ u α 0)).mpr
        ⟨by rwa [← hyperplaneInter_eq_stripeInter_zero], fun y hy ↦ by
          rw [← hyperplaneInter_eq_stripeInter_zero] at hy
          exact GameTheory.inner_hilbertProjection_le_zero hH
            (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f hy⟩
    rw [hcongr, ht_eq_stripe]
  have hzero := half_norm_sub_eq_hyperplaneDualObj_add f u α hp_mem t_tilde
  rw [← hp_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hzero
  have hmin : ∀ t : ι → ℝ, hyperplaneDualObj f u α t_tilde ≤ hyperplaneDualObj f u α t := fun t ↦ by
    have ht := half_norm_sub_eq_hyperplaneDualObj_add f u α hp_mem t
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖p - (f - ∑ i, t i • u i)‖ ^ 2 := by positivity
    linarith
  exact ⟨t_tilde, ⟨⟨t_tilde, trivial, rfl⟩, fun _ ⟨t, _, h⟩ ↦ h ▸ hmin t⟩, hmin, hp_eq⟩

/-- Converse characterization: for **every** global minimizer `t_tilde` of
`hyperplaneDualObj f u α`, `f - ∑ i, t_tilde i • u i` equals `GameTheory.hilbertProjection` onto
`hyperplaneInter u α`. -/
theorem eq_hilbertProjection_of_minimizer_hyperplaneDualObj [CompleteSpace X] {ι : Type*}
    [Fintype ι] (f : X) (u : ι → X) (α : ι → ℝ) (hH : (hyperplaneInter u α).Nonempty)
    {t_tilde : ι → ℝ}
    (hmin : ∀ t : ι → ℝ, hyperplaneDualObj f u α t_tilde ≤ hyperplaneDualObj f u α t) :
    f - ∑ i, t_tilde i • u i =
      GameTheory.hilbertProjection (hyperplaneInter u α) hH
        (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f := by
  set p := GameTheory.hilbertProjection (hyperplaneInter u α) hH
    (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f
  obtain ⟨t₀, _, _, hp_eq⟩ := exists_minimizer_hyperplaneDualObj_hilbertProjection f u α hH
  change p = f - ∑ i, t₀ i • u i at hp_eq
  have hp_mem : p ∈ hyperplaneInter u α := GameTheory.hilbertProjection_mem (hyperplaneInter u α) hH
    (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f
  have ht₀ := half_norm_sub_eq_hyperplaneDualObj_add f u α hp_mem t₀
  rw [← hp_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at ht₀
  have ht_tilde := half_norm_sub_eq_hyperplaneDualObj_add f u α hp_mem t_tilde
  have hle : hyperplaneDualObj f u α t_tilde ≤ hyperplaneDualObj f u α t₀ := hmin t₀
  have hsq_zero : ‖p - (f - ∑ i, t_tilde i • u i)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖p - (f - ∑ i, t_tilde i • u i)‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))).symm

/-- Linear independence of `u : ι → X` over a finite index type implies that
`hyperplaneInter u α` is nonempty for every `α : ι → ℝ` (via invertibility of `Matrix.gram ℝ u`). -/
theorem hyperplaneInter_nonempty_of_linearIndependent {ι : Type*} [Finite ι] {u : ι → X}
    (hu : LinearIndependent ℝ u) (α : ι → ℝ) : (hyperplaneInter u α).Nonempty := by
  classical
  cases nonempty_fintype ι
  let G : Matrix ι ι ℝ := Matrix.gram ℝ u
  have hunit : IsUnit G.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hu)
  let c : ι → ℝ := G⁻¹.mulVec α
  refine ⟨∑ j, c j • u j, mem_hyperplaneInter_iff.mpr fun i ↦ ?_⟩
  have hmul : (G.mulVec c) i = α i := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunit, Matrix.one_mulVec]
  calc inner ℝ (u i) (∑ j, c j • u j)
      = ∑ j, G i j * c j := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm]; rfl
    _ = α i := hmul

/-- Under `LinearIndependent ℝ u`, `hyperplaneDualObj f u α` has a unique global minimizer, which
simultaneously represents `GameTheory.hilbertProjection` onto `hyperplaneInter u α` and solves the
Gram linear system. -/
theorem existsUnique_minimizer_hyperplaneDualObj [CompleteSpace X] {ι : Type*} [Fintype ι]
    (f : X) {u : ι → X} (hu : LinearIndependent ℝ u) (α : ι → ℝ) :
    ∃! t_tilde : ι → ℝ,
      (∀ t : ι → ℝ, hyperplaneDualObj f u α t_tilde ≤ hyperplaneDualObj f u α t) ∧
      GameTheory.hilbertProjection (hyperplaneInter u α)
        (hyperplaneInter_nonempty_of_linearIndependent hu α)
        (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f =
        f - ∑ i, t_tilde i • u i ∧
      (∀ i : ι, ∑ j, inner ℝ (u i) (u j) * t_tilde j = inner ℝ (u i) f - α i) := by
  have hH := hyperplaneInter_nonempty_of_linearIndependent hu α
  obtain ⟨t_tilde, _, hmin, hp_eq⟩ :=
    exists_minimizer_hyperplaneDualObj_hilbertProjection f u α hH
  have hp_mem : f - ∑ i, t_tilde i • u i ∈ hyperplaneInter u α := by
    rw [← hp_eq]
    exact GameTheory.hilbertProjection_mem (hyperplaneInter u α) hH
      (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f
  refine ⟨t_tilde, ⟨hmin, hp_eq, (sub_sum_mem_hyperplaneInter_iff_gram f u α t_tilde).mp hp_mem⟩,
    fun t' ⟨hmin', _, _⟩ ↦ ?_⟩
  have hsub : f - ∑ i, t' i • u i = f - ∑ i, t_tilde i • u i :=
    (eq_hilbertProjection_of_minimizer_hyperplaneDualObj f u α hH hmin').trans hp_eq
  have hsum_eq : ∑ i, t' i • u i = ∑ i, t_tilde i • u i := by
    calc ∑ i, t' i • u i = f - (f - ∑ i, t' i • u i) := by abel
      _ = f - (f - ∑ i, t_tilde i • u i) := by rw [hsub]
      _ = ∑ i, t_tilde i • u i := by abel
  have hdiff_zero : ∑ i, (t' i - t_tilde i) • u i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hsum_eq, sub_self]
  ext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu (t' - t_tilde) hdiff_zero i)

/-- Unique global minimizer of `hyperplaneDualObj f u α` under `LinearIndependent ℝ u`. -/
theorem existsUnique_forall_le_hyperplaneDualObj [CompleteSpace X] {ι : Type*} [Fintype ι]
    (f : X) {u : ι → X} (hu : LinearIndependent ℝ u) (α : ι → ℝ) :
    ∃! t_tilde : ι → ℝ,
      ∀ t : ι → ℝ, hyperplaneDualObj f u α t_tilde ≤ hyperplaneDualObj f u α t := by
  obtain ⟨t_tilde, ⟨hmin, _, _⟩, huniq⟩ := existsUnique_minimizer_hyperplaneDualObj f hu α
  refine ⟨t_tilde, hmin, fun t' hmin' ↦ ?_⟩
  have hp_eq' := (eq_hilbertProjection_of_minimizer_hyperplaneDualObj f u α
    (hyperplaneInter_nonempty_of_linearIndependent hu α) hmin').symm
  have hp_mem' : f - ∑ i, t' i • u i ∈ hyperplaneInter u α := by
    rw [← hp_eq']
    exact GameTheory.hilbertProjection_mem (hyperplaneInter u α)
      (hyperplaneInter_nonempty_of_linearIndependent hu α)
      (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f
  exact huniq t' ⟨hmin', hp_eq', (sub_sum_mem_hyperplaneInter_iff_gram f u α t').mp hp_mem'⟩

/-- `Fin n` specialization of `exists_minimizer_hyperplaneDualObj_hilbertProjection`. -/
theorem exists_minimizer_hyperplaneDualObj_fin [CompleteSpace X] {n : ℕ} (f : X)
    (u : Fin n → X) (α : Fin n → ℝ) (hH : (hyperplaneInter u α).Nonempty) :
    ∃ t_tilde : Fin n → ℝ,
      (∀ t : Fin n → ℝ, hyperplaneDualObj f u α t_tilde ≤ hyperplaneDualObj f u α t) ∧
      GameTheory.hilbertProjection (hyperplaneInter u α) hH
        (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f =
        f - ∑ i : Fin n, t_tilde i • u i := by
  obtain ⟨t_tilde, _, hmin, hp_eq⟩ := exists_minimizer_hyperplaneDualObj_hilbertProjection f u α hH
  exact ⟨t_tilde, hmin, hp_eq⟩

/-- `Fin n` specialization of `existsUnique_minimizer_hyperplaneDualObj`. -/
theorem existsUnique_minimizer_hyperplaneDualObj_fin [CompleteSpace X] {n : ℕ} (f : X)
    {u : Fin n → X} (hu : LinearIndependent ℝ u) (α : Fin n → ℝ) :
    ∃! t_tilde : Fin n → ℝ,
      (∀ t : Fin n → ℝ, hyperplaneDualObj f u α t_tilde ≤ hyperplaneDualObj f u α t) ∧
      GameTheory.hilbertProjection (hyperplaneInter u α)
        (hyperplaneInter_nonempty_of_linearIndependent hu α)
        (isClosed_hyperplaneInter u α).isComplete (convex_hyperplaneInter u α) f =
        f - ∑ i : Fin n, t_tilde i • u i ∧
      (∀ i : Fin n, ∑ j : Fin n, inner ℝ (u i) (u j) * t_tilde j = inner ℝ (u i) f - α i) :=
  existsUnique_minimizer_hyperplaneDualObj f hu α

end HyperplaneIntersection

/-! ### 5. RESESOP Stripes, Discrepancy Principle, CT Modalities, and Two-Stripe Projection -/

section RESESOP
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- RESESOP regularized search stripe
`stripe (A_eta.adjoint w) (inner ℝ w g_delta) ((δ + η * ρ) * ‖w‖)`. -/
noncomputable def resesopStripe [CompleteSpace X] [CompleteSpace Y] (A_eta : X →L[ℝ] Y)
    (g_delta : Y) (η δ ρ : ℝ) (w : Y) : Set X :=
  stripe (A_eta.adjoint w) (inner ℝ w g_delta) ((δ + η * ρ) * ‖w‖)

/-- Definitional unfolding of `resesopStripe`. -/
theorem resesopStripe_def [CompleteSpace X] [CompleteSpace Y] (A_eta : X →L[ℝ] Y) (g_delta : Y)
    (η δ ρ : ℝ) (w : Y) :
    resesopStripe A_eta g_delta η δ ρ w =
      stripe (A_eta.adjoint w) (inner ℝ w g_delta) ((δ + η * ρ) * ‖w‖) := rfl

/-- Membership characterization for `resesopStripe`. -/
@[simp, grind =]
theorem mem_resesopStripe_iff [CompleteSpace X] [CompleteSpace Y] {A_eta : X →L[ℝ] Y}
    {g_delta : Y} {η δ ρ : ℝ} {w : Y} {f : X} :
    f ∈ resesopStripe A_eta g_delta η δ ρ w ↔
      |inner ℝ (A_eta.adjoint w) f - inner ℝ w g_delta| ≤ (δ + η * ρ) * ‖w‖ := Iff.rfl

/-- Every RESESOP stripe `resesopStripe A_eta g_delta η δ ρ w` is closed. -/
theorem isClosed_resesopStripe [CompleteSpace X] [CompleteSpace Y] (A_eta : X →L[ℝ] Y)
    (g_delta : Y) (η δ ρ : ℝ) (w : Y) : IsClosed (resesopStripe A_eta g_delta η δ ρ w) :=
  isClosed_stripe _ _ _

/-- Every RESESOP stripe `resesopStripe A_eta g_delta η δ ρ w` is convex. -/
theorem convex_resesopStripe [CompleteSpace X] [CompleteSpace Y] (A_eta : X →L[ℝ] Y)
    (g_delta : Y) (η δ ρ : ℝ) (w : Y) : Convex ℝ (resesopStripe A_eta g_delta η δ ρ w) :=
  convex_stripe _ _ _

private theorem solutionSet_inter_subset_resesopStripe [CompleteSpace X] [CompleteSpace Y]
    {A A_eta : X →L[ℝ] Y} {g g_delta : Y} {η δ ρ : ℝ} {B : Set X}
    (hmodel : ∀ f ∈ B, ‖A_eta f - A f‖ ≤ η * ρ) (hdata : ‖g - g_delta‖ ≤ δ) (w : Y) :
    solutionSet A g ∩ B ⊆ resesopStripe A_eta g_delta η δ ρ w := by
  rintro z ⟨hz_sol, hz_B⟩
  rw [mem_resesopStripe_iff, ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right]
  have hsplit : A_eta z - g_delta = (A_eta z - A z) + (g - g_delta) := by
    rw [mem_solutionSet_iff.mp hz_sol]; abel
  calc |inner ℝ w (A_eta z - g_delta)|
      ≤ ‖w‖ * ‖(A_eta z - A z) + (g - g_delta)‖ := by
        rw [← hsplit]; exact abs_real_inner_le_norm w (A_eta z - g_delta)
    _ ≤ ‖w‖ * (‖A_eta z - A z‖ + ‖g - g_delta‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg w)
    _ ≤ ‖w‖ * (η * ρ + δ) :=
        mul_le_mul_of_nonneg_left (add_le_add (hmodel z hz_B) hdata) (norm_nonneg w)
    _ = (δ + η * ρ) * ‖w‖ := by ring

/-- Every exact solution in `solutionSet A g ∩ Metric.ball 0 ρ` belongs to `resesopStripe` when
`‖A_eta f - A f‖ ≤ η * ρ` on `Metric.ball 0 ρ` and `‖g - g_delta‖ ≤ δ`. -/
theorem solutionSet_inter_ball_subset_resesopStripe [CompleteSpace X] [CompleteSpace Y]
    {A A_eta : X →L[ℝ] Y} {g g_delta : Y} {η δ ρ : ℝ}
    (hmodel : ∀ f ∈ Metric.ball (0 : X) ρ, ‖A_eta f - A f‖ ≤ η * ρ)
    (hdata : ‖g - g_delta‖ ≤ δ) (w : Y) :
    solutionSet A g ∩ Metric.ball 0 ρ ⊆ resesopStripe A_eta g_delta η δ ρ w :=
  solutionSet_inter_subset_resesopStripe hmodel hdata w

/-- Every exact solution in `solutionSet A g ∩ Metric.closedBall 0 ρ` belongs to `resesopStripe`
when `‖A_eta f - A f‖ ≤ η * ρ` on `Metric.closedBall 0 ρ` and `‖g - g_delta‖ ≤ δ`. -/
theorem solutionSet_inter_closedBall_subset_resesopStripe [CompleteSpace X] [CompleteSpace Y]
    {A A_eta : X →L[ℝ] Y} {g g_delta : Y} {η δ ρ : ℝ}
    (hmodel : ∀ f ∈ Metric.closedBall (0 : X) ρ, ‖A_eta f - A f‖ ≤ η * ρ)
    (hdata : ‖g - g_delta‖ ≤ δ) (w : Y) :
    solutionSet A g ∩ Metric.closedBall 0 ρ ⊆ resesopStripe A_eta g_delta η δ ρ w :=
  solutionSet_inter_subset_resesopStripe hmodel hdata w

/-- Global Morozov discrepancy stopping predicate `‖A_eta f - g_delta‖ ≤ τ * (η * ρ + δ)`. -/
def satisfiesGlobalDiscrepancy (A_eta : X →L[ℝ] Y) (g_delta : Y) (τ η ρ δ : ℝ) (f : X) : Prop :=
  ‖A_eta f - g_delta‖ ≤ τ * (η * ρ + δ)

/-- Definitional unfolding of `satisfiesGlobalDiscrepancy`. -/
theorem satisfiesGlobalDiscrepancy_def (A_eta : X →L[ℝ] Y) (g_delta : Y) (τ η ρ δ : ℝ) (f : X) :
    satisfiesGlobalDiscrepancy A_eta g_delta τ η ρ δ f =
      (‖A_eta f - g_delta‖ ≤ τ * (η * ρ + δ)) := rfl

/-- Equivalence characterization for `satisfiesGlobalDiscrepancy`. -/
@[simp, grind =]
theorem satisfiesGlobalDiscrepancy_iff {A_eta : X →L[ℝ] Y} {g_delta : Y} {τ η ρ δ : ℝ} {f : X} :
    satisfiesGlobalDiscrepancy A_eta g_delta τ η ρ δ f ↔
      ‖A_eta f - g_delta‖ ≤ τ * (η * ρ + δ) := Iff.rfl

/-- Violation of `satisfiesGlobalDiscrepancy` for `1 ≤ τ` and `0 ≤ η * ρ + δ` places `f` strictly
in `halfspaceGt (A_eta.adjoint w) (inner ℝ w g_delta + (δ + η * ρ) * ‖w‖)` for
`w = A_eta f - g_delta`. -/
theorem mem_halfspaceGt_of_not_satisfiesGlobalDiscrepancy [CompleteSpace X] [CompleteSpace Y]
    {A_eta : X →L[ℝ] Y} {g_delta : Y} {τ η ρ δ : ℝ} (hτ : 1 ≤ τ) (herr : 0 ≤ η * ρ + δ)
    {f : X} (hnot : ¬ satisfiesGlobalDiscrepancy A_eta g_delta τ η ρ δ f) :
    let w := A_eta f - g_delta
    f ∈ halfspaceGt (A_eta.adjoint w) (inner ℝ w g_delta + (δ + η * ρ) * ‖w‖) := by
  dsimp only
  set w := A_eta f - g_delta
  rw [satisfiesGlobalDiscrepancy_iff, not_le] at hnot
  have hw_gt : η * ρ + δ < ‖w‖ := by nlinarith
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt herr hw_gt
  rw [mem_halfspaceGt_iff, ContinuousLinearMap.adjoint_inner_left]
  have h : A_eta f = g_delta + w := by dsimp only [w]; abel
  rw [h, inner_add_right, real_inner_self_eq_norm_sq]; nlinarith

end RESESOP

/-! ### 5a. Computerized Tomography Discretization Modalities V1–V4 -/

section CTModalities

/-- Finite set `{0, ..., K - 1}` of `K` X-ray source positions in discretized CT. -/
def ctSourceSet (K : ℕ) : Finset ℕ := Finset.range K

/-- Definitional unfolding of `ctSourceSet`. -/
theorem ctSourceSet_def (K : ℕ) : ctSourceSet K = Finset.range K := rfl

/-- Cardinality of `ctSourceSet K`. -/
@[simp, grind =]
theorem card_ctSourceSet (K : ℕ) : (ctSourceSet K).card = K := Finset.card_range K

/-- Finite set `{0, ..., L - 1}` of `L` detector points in discretized CT. -/
def ctDetectorSet (L : ℕ) : Finset ℕ := Finset.range L

/-- Definitional unfolding of `ctDetectorSet`. -/
theorem ctDetectorSet_def (L : ℕ) : ctDetectorSet L = Finset.range L := rfl

/-- Cardinality of `ctDetectorSet L`. -/
@[simp, grind =]
theorem card_ctDetectorSet (L : ℕ) : (ctDetectorSet L).card = L := Finset.card_range L

/-- CT modality V1: Kaczmarz projections over `ctSourceSet K ×ˢ ctDetectorSet L` and `{0}`. -/
def ctModalityV1 (K L : ℕ) : Finset (ℕ × ℕ) × Finset ℕ :=
  (ctSourceSet K ×ˢ ctDetectorSet L, {0})

/-- Definitional unfolding of `ctModalityV1`. -/
theorem ctModalityV1_def (K L : ℕ) :
    ctModalityV1 K L = (ctSourceSet K ×ˢ ctDetectorSet L, {0}) := rfl

/-- Exact `(K * L, 1)` subproblem and averaging cardinalities for CT modality V1. -/
@[simp, grind =]
theorem card_ctModalityV1 (K L : ℕ) :
    ((ctModalityV1 K L).1.card, (ctModalityV1 K L).2.card) = (K * L, 1) := by
  simp [ctModalityV1_def]

/-- CT modality V2: Kaczmarz projections over `ctSourceSet K` and averaging over
`ctDetectorSet L`. -/
def ctModalityV2 (K L : ℕ) : Finset ℕ × Finset ℕ := (ctSourceSet K, ctDetectorSet L)

/-- Definitional unfolding of `ctModalityV2`. -/
theorem ctModalityV2_def (K L : ℕ) : ctModalityV2 K L = (ctSourceSet K, ctDetectorSet L) := rfl

/-- Exact `(K, L)` subproblem and averaging cardinalities for CT modality V2. -/
@[simp, grind =]
theorem card_ctModalityV2 (K L : ℕ) :
    ((ctModalityV2 K L).1.card, (ctModalityV2 K L).2.card) = (K, L) := by simp [ctModalityV2_def]

/-- CT modality V3: Kaczmarz projections over `ctDetectorSet L` and averaging over
`ctSourceSet K`. -/
def ctModalityV3 (K L : ℕ) : Finset ℕ × Finset ℕ := (ctDetectorSet L, ctSourceSet K)

/-- Definitional unfolding of `ctModalityV3`. -/
theorem ctModalityV3_def (K L : ℕ) : ctModalityV3 K L = (ctDetectorSet L, ctSourceSet K) := rfl

/-- Exact `(L, K)` subproblem and averaging cardinalities for CT modality V3. -/
@[simp, grind =]
theorem card_ctModalityV3 (K L : ℕ) :
    ((ctModalityV3 K L).1.card, (ctModalityV3 K L).2.card) = (L, K) := by simp [ctModalityV3_def]

/-- CT modality V4: singleton projection `{0}` and full averaging over
`ctSourceSet K ×ˢ ctDetectorSet L`. -/
def ctModalityV4 (K L : ℕ) : Finset ℕ × Finset (ℕ × ℕ) :=
  ({0}, ctSourceSet K ×ˢ ctDetectorSet L)

/-- Definitional unfolding of `ctModalityV4`. -/
theorem ctModalityV4_def (K L : ℕ) :
    ctModalityV4 K L = ({0}, ctSourceSet K ×ˢ ctDetectorSet L) := rfl

/-- Exact `(1, K * L)` subproblem and averaging cardinalities for CT modality V4. -/
@[simp, grind =]
theorem card_ctModalityV4 (K L : ℕ) :
    ((ctModalityV4 K L).1.card, (ctModalityV4 K L).2.card) = (1, K * L) := by
  simp [ctModalityV4_def]

end CTModalities

/-! ### 5b. Two-Direction Hyperplane and Stripe Projection Formulas -/

section TwoDirectionProjection
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Two-direction Gram determinant `‖u_new‖ ^ 2 * ‖u_old‖ ^ 2 - inner ℝ u_new u_old ^ 2`. -/
noncomputable def gramDet (u_new u_old : X) : ℝ :=
  ‖u_new‖ ^ 2 * ‖u_old‖ ^ 2 - inner ℝ u_new u_old ^ 2

/-- Definitional unfolding of `gramDet`. -/
theorem gramDet_def (u_new u_old : X) :
    gramDet u_new u_old = ‖u_new‖ ^ 2 * ‖u_old‖ ^ 2 - inner ℝ u_new u_old ^ 2 := rfl

/-- Pointwise evaluation formula for `gramDet`. -/
@[simp, grind =]
theorem gramDet_apply (u_new u_old : X) :
    gramDet u_new u_old = ‖u_new‖ ^ 2 * ‖u_old‖ ^ 2 - inner ℝ u_new u_old ^ 2 := rfl

/-- By Cauchy–Schwarz, `gramDet u_new u_old` is always nonnegative. -/
theorem gramDet_nonneg (u_new u_old : X) : 0 ≤ gramDet u_new u_old := by
  have hsq : |inner ℝ u_new u_old| ^ 2 ≤ (‖u_new‖ * ‖u_old‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u_new u_old) 2
  rw [sq_abs, mul_pow] at hsq; rw [gramDet_apply]; linarith

/-- Whenever `gramDet u_new u_old ≠ 0`, `0 < gramDet u_new u_old`. -/
theorem gramDet_pos_of_ne_zero {u_new u_old : X} (h : gramDet u_new u_old ≠ 0) :
    0 < gramDet u_new u_old := lt_of_le_of_ne (gramDet_nonneg u_new u_old) h.symm

/-- Agreement of `gramDet u_new u_old` with `(Matrix.gram ℝ ![u_new, u_old]).det`. -/
theorem gramDet_eq_det_gram (u_new u_old : X) :
    gramDet u_new u_old = (Matrix.gram ℝ ![u_new, u_old]).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq, real_inner_comm u_new u_old, gramDet_apply]
  ring

/-- Nonvanishing of `gramDet u_new u_old` is equivalent to `LinearIndependent ℝ ![u_new, u_old]`. -/
theorem gramDet_ne_zero_iff_linearIndependent {u_new u_old : X} :
    gramDet u_new u_old ≠ 0 ↔ LinearIndependent ℝ ![u_new, u_old] := by
  rw [gramDet_eq_det_gram]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent (n := Fin 2) (𝕜 := ℝ)

/-- If `gramDet u_new u_old = 0` and `u_new ≠ 0`, then `u_old` is a scalar multiple of `u_new`. -/
theorem eq_smul_of_gramDet_eq_zero {u_new u_old : X} (hu_new : u_new ≠ 0)
    (hdet : gramDet u_new u_old = 0) :
    u_old = (inner ℝ u_new u_old / ‖u_new‖ ^ 2) • u_new := by
  have hu2_ne : ‖u_new‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_new)
  set c := inner ℝ u_new u_old / ‖u_new‖ ^ 2
  have hsq : ‖u_old - c • u_new‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm u_new u_old]
    dsimp only [c]; rw [gramDet_apply] at hdet; field_simp [hu2_ne]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Closed-form two-hyperplane update projecting `f_tilde ∈ hyperplane u_new β_new` onto
`hyperplane u_new β_new ∩ hyperplane u_old β_old`. -/
noncomputable def projTwoHyperplaneStep (u_new u_old : X) (β_old : ℝ) (f_tilde : X) : X :=
  let t := (inner ℝ u_old f_tilde - β_old) / gramDet u_new u_old
  f_tilde + (inner ℝ u_new u_old * t) • u_new - (‖u_new‖ ^ 2 * t) • u_old

/-- Definitional unfolding of `projTwoHyperplaneStep`. -/
theorem projTwoHyperplaneStep_def (u_new u_old : X) (β_old : ℝ) (f_tilde : X) :
    projTwoHyperplaneStep u_new u_old β_old f_tilde =
      let t := (inner ℝ u_old f_tilde - β_old) / gramDet u_new u_old
      f_tilde + (inner ℝ u_new u_old * t) • u_new - (‖u_new‖ ^ 2 * t) • u_old := rfl

/-- Pointwise evaluation formula for `projTwoHyperplaneStep`. -/
@[simp, grind =]
theorem projTwoHyperplaneStep_apply (u_new u_old : X) (β_old : ℝ) (f_tilde : X) :
    projTwoHyperplaneStep u_new u_old β_old f_tilde =
      f_tilde +
        (inner ℝ u_new u_old * ((inner ℝ u_old f_tilde - β_old) / gramDet u_new u_old)) • u_new -
        (‖u_new‖ ^ 2 * ((inner ℝ u_old f_tilde - β_old) / gramDet u_new u_old)) • u_old := rfl

/-- If `f_tilde ∈ hyperplane u_new β_new` and `gramDet u_new u_old ≠ 0`, then
`projTwoHyperplaneStep u_new u_old β_old f_tilde` lies in
`hyperplane u_new β_new ∩ hyperplane u_old β_old`. -/
theorem projTwoHyperplaneStep_mem_inter {u_new u_old : X} (hdet : gramDet u_new u_old ≠ 0)
    {β_new : ℝ} (β_old : ℝ) {f_tilde : X} (hf : f_tilde ∈ hyperplane u_new β_new) :
    projTwoHyperplaneStep u_new u_old β_old f_tilde ∈
      hyperplane u_new β_new ∩ hyperplane u_old β_old := by
  rw [mem_hyperplane_iff] at hf
  set t := (inner ℝ u_old f_tilde - β_old) / gramDet u_new u_old
  refine ⟨?_, ?_⟩
  · rw [mem_hyperplane_iff, projTwoHyperplaneStep_def]; dsimp only
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hf]
    ring
  · rw [mem_hyperplane_iff, projTwoHyperplaneStep_def]; dsimp only
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm u_new u_old]
    change inner ℝ u_old f_tilde + inner ℝ u_new u_old * t * inner ℝ u_new u_old -
        ‖u_new‖ ^ 2 * t * ‖u_old‖ ^ 2 = β_old
    have ht : gramDet u_new u_old * t = inner ℝ u_old f_tilde - β_old := mul_div_cancel₀ _ hdet
    have hcalc : inner ℝ u_new u_old * t * inner ℝ u_new u_old - ‖u_new‖ ^ 2 * t * ‖u_old‖ ^ 2 =
        -(gramDet u_new u_old * t) := by rw [gramDet_apply]; ring
    linarith

/-- Nonemptiness of `hyperplane u_new β_new ∩ hyperplane u_old β_old` when `gramDet ≠ 0`. -/
theorem hyperplane_inter_nonempty_of_gramDet_ne_zero {u_new u_old : X}
    (hdet : gramDet u_new u_old ≠ 0) (β_new β_old : ℝ) :
    (hyperplane u_new β_new ∩ hyperplane u_old β_old).Nonempty := by
  have hu_new : u_new ≠ 0 := by rintro rfl; simp [gramDet] at hdet
  exact ⟨projTwoHyperplaneStep u_new u_old β_old (projHyperplane u_new β_new 0),
    projTwoHyperplaneStep_mem_inter hdet β_old (projHyperplane_mem_hyperplane hu_new β_new 0)⟩

/-- Exact two-hyperplane metric projection formula: for `gramDet u_new u_old ≠ 0` and
`f_tilde ∈ hyperplane u_new β_new`, `projTwoHyperplaneStep u_new u_old β_old f_tilde` equals
`GameTheory.hilbertProjection` onto `hyperplane u_new β_new ∩ hyperplane u_old β_old`. -/
theorem hilbertProjection_hyperplane_inter_eq_projTwoHyperplaneStep [CompleteSpace X]
    {u_new u_old : X} (hdet : gramDet u_new u_old ≠ 0) {β_new : ℝ} (β_old : ℝ) {f_tilde : X}
    (hf : f_tilde ∈ hyperplane u_new β_new) :
    GameTheory.hilbertProjection (hyperplane u_new β_new ∩ hyperplane u_old β_old)
        (hyperplane_inter_nonempty_of_gramDet_ne_zero hdet β_new β_old)
        ((isClosed_hyperplane u_new β_new).inter (isClosed_hyperplane u_old β_old)).isComplete
        ((convex_hyperplane u_new β_new).inter (convex_hyperplane u_old β_old)) f_tilde =
      projTwoHyperplaneStep u_new u_old β_old f_tilde := by
  set p := projTwoHyperplaneStep u_new u_old β_old f_tilde
  have hp_mem := projTwoHyperplaneStep_mem_inter hdet β_old hf
  refine ((GameTheory.eq_hilbertProjection_iff
    (hyperplane_inter_nonempty_of_gramDet_ne_zero hdet β_new β_old)
    ((isClosed_hyperplane u_new β_new).inter (isClosed_hyperplane u_old β_old)).isComplete
    ((convex_hyperplane u_new β_new).inter (convex_hyperplane u_old β_old))).mpr ?_).symm
  refine ⟨hp_mem, fun y hy ↦ ?_⟩
  have hy_new : inner ℝ u_new (y - p) = 0 := by
    rw [inner_sub_right, mem_hyperplane_iff.mp hy.1, mem_hyperplane_iff.mp hp_mem.1, sub_self]
  have hy_old : inner ℝ u_old (y - p) = 0 := by
    rw [inner_sub_right, mem_hyperplane_iff.mp hy.2, mem_hyperplane_iff.mp hp_mem.2, sub_self]
  set t := (inner ℝ u_old f_tilde - β_old) / gramDet u_new u_old
  have hdiff : f_tilde - p = -(inner ℝ u_new u_old * t) • u_new + (‖u_new‖ ^ 2 * t) • u_old := by
    change f_tilde - (f_tilde + (inner ℝ u_new u_old * t) • u_new - (‖u_new‖ ^ 2 * t) • u_old) = _
    module
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left, hy_new, hy_old]; simp

private theorem sub_projTwoHyperplaneStep_projHyperplane (u_new u_old : X) (β_new β_old : ℝ)
    (f : X) :
    let f_tilde := projHyperplane u_new β_new f
    let c₁ := (inner ℝ u_new f - β_new) / ‖u_new‖ ^ 2
    let t := (inner ℝ u_old f_tilde - β_old) / gramDet u_new u_old
    f - projTwoHyperplaneStep u_new u_old β_old f_tilde =
      (c₁ - inner ℝ u_new u_old * t) • u_new + (‖u_new‖ ^ 2 * t) • u_old := by
  intro f_tilde c₁ t
  change f - (f_tilde + (inner ℝ u_new u_old * t) • u_new - (‖u_new‖ ^ 2 * t) • u_old) = _
  have hf_tilde : f_tilde = f - c₁ • u_new := rfl
  rw [hf_tilde]; module

/-- Branch 1 of two-stripe projection: when `projHyperplane u_new (α_new + ξ_new) f` stays in
`stripe u_old α_old ξ_old`, it equals `GameTheory.hilbertProjection` onto the intersection. -/
theorem hilbertProjection_stripe_inter_of_mem_stripe [CompleteSpace X]
    {u_old : X} {α_old ξ_old : ℝ} {u_new : X} {α_new ξ_new : ℝ} (hξ_new : 0 ≤ ξ_new)
    (hu_new : u_new ≠ 0) (hinter : (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new).Nonempty)
    {f : X} (hf_new : f ∈ halfspaceGt u_new (α_new + ξ_new))
    (hf_tilde : projHyperplane u_new (α_new + ξ_new) f ∈ stripe u_old α_old ξ_old) :
    GameTheory.hilbertProjection (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new) hinter
        ((isClosed_stripe u_old α_old ξ_old).inter (isClosed_stripe u_new α_new ξ_new)).isComplete
        ((convex_stripe u_old α_old ξ_old).inter (convex_stripe u_new α_new ξ_new)) f =
      projHyperplane u_new (α_new + ξ_new) f := by
  set f_tilde := projHyperplane u_new (α_new + ξ_new) f
  have hf_tilde_hyp := projHyperplane_mem_hyperplane hu_new (α_new + ξ_new) f
  refine ((GameTheory.eq_hilbertProjection_iff hinter
    ((isClosed_stripe u_old α_old ξ_old).inter (isClosed_stripe u_new α_new ξ_new)).isComplete
    ((convex_stripe u_old α_old ξ_old).inter (convex_stripe u_new α_new ξ_new))).mpr
    ⟨⟨hf_tilde, hyperplane_add_subset_stripe u_new α_new hξ_new hf_tilde_hyp⟩, fun y hy ↦ ?_⟩).symm
  have hdiff : f - f_tilde = ((inner ℝ u_new f - (α_new + ξ_new)) / ‖u_new‖ ^ 2) • u_new := by
    dsimp only [f_tilde]; rw [projHyperplane_apply, sub_sub_cancel]
  rw [hdiff, real_inner_smul_left, inner_sub_right, mem_hyperplane_iff.mp hf_tilde_hyp]
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (by linarith [mem_halfspaceGt_iff.mp hf_new]) (sq_nonneg _))
    (by linarith [(abs_le.mp (mem_stripe_iff.mp hy.2)).2])

/-- Branch 2 of two-stripe projection: when `projHyperplane u_new (α_new + ξ_new) f` enters
`halfspaceGt u_old (α_old + ξ_old)`, the projection equals `projTwoHyperplaneStep`. -/
theorem hilbertProjection_stripe_inter_of_mem_halfspaceGt [CompleteSpace X]
    {u_old : X} {α_old ξ_old : ℝ} (hξ_old : 0 ≤ ξ_old) {u_new : X} {α_new ξ_new : ℝ}
    (hξ_new : 0 ≤ ξ_new) (hu_new : u_new ≠ 0) (hdet : gramDet u_new u_old ≠ 0)
    (hinter : (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new).Nonempty)
    {f : X} (hf_old : f ∈ stripe u_old α_old ξ_old)
    (hf_new : f ∈ halfspaceGt u_new (α_new + ξ_new))
    (hf_tilde : projHyperplane u_new (α_new + ξ_new) f ∈ halfspaceGt u_old (α_old + ξ_old)) :
    GameTheory.hilbertProjection (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new) hinter
        ((isClosed_stripe u_old α_old ξ_old).inter (isClosed_stripe u_new α_new ξ_new)).isComplete
        ((convex_stripe u_old α_old ξ_old).inter (convex_stripe u_new α_new ξ_new)) f =
      projTwoHyperplaneStep u_new u_old (α_old + ξ_old)
        (projHyperplane u_new (α_new + ξ_new) f) := by
  set f_tilde := projHyperplane u_new (α_new + ξ_new) f
  set p := projTwoHyperplaneStep u_new u_old (α_old + ξ_old) f_tilde
  have hp_hyps := projTwoHyperplaneStep_mem_inter hdet (α_old + ξ_old)
    (projHyperplane_mem_hyperplane hu_new (α_new + ξ_new) f)
  refine ((GameTheory.eq_hilbertProjection_iff hinter
    ((isClosed_stripe u_old α_old ξ_old).inter (isClosed_stripe u_new α_new ξ_new)).isComplete
    ((convex_stripe u_old α_old ξ_old).inter (convex_stripe u_new α_new ξ_new))).mpr
    ⟨⟨hyperplane_add_subset_stripe u_old α_old hξ_old hp_hyps.2,
      hyperplane_add_subset_stripe u_new α_new hξ_new hp_hyps.1⟩, fun y hy ↦ ?_⟩).symm
  set c₁ := (inner ℝ u_new f - (α_new + ξ_new)) / ‖u_new‖ ^ 2
  set t := (inner ℝ u_old f_tilde - (α_old + ξ_old)) / gramDet u_new u_old
  have hu2_pos : 0 < ‖u_new‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_new)
  have hc₁_pos : 0 < c₁ := div_pos (by linarith [mem_halfspaceGt_iff.mp hf_new]) hu2_pos
  have ht_pos : 0 < t :=
    div_pos (by linarith [mem_halfspaceGt_iff.mp hf_tilde]) (gramDet_pos_of_ne_zero hdet)
  have hinner_neg : inner ℝ u_new u_old < 0 := by
    have hff : f - f_tilde = c₁ • u_new := by
      dsimp only [f_tilde, c₁]; rw [projHyperplane_apply, sub_sub_cancel]
    have hlt : inner ℝ u_old (f - f_tilde) < 0 := by
      rw [inner_sub_right]
      linarith [mem_halfspaceGt_iff.mp hf_tilde, (abs_le.mp (mem_stripe_iff.mp hf_old)).2]
    rw [hff, real_inner_smul_right, real_inner_comm u_new u_old] at hlt; nlinarith
  change inner ℝ (f - projTwoHyperplaneStep u_new u_old (α_old + ξ_old) f_tilde) (y - p) ≤ 0
  rw [sub_projTwoHyperplaneStep_projHyperplane u_new u_old (α_new + ξ_new) (α_old + ξ_old) f,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    mem_hyperplane_iff.mp hp_hyps.1, mem_hyperplane_iff.mp hp_hyps.2]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by nlinarith)
      (by linarith [(abs_le.mp (mem_stripe_iff.mp hy.2)).2]))
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu2_pos.le ht_pos.le)
      (by linarith [(abs_le.mp (mem_stripe_iff.mp hy.1)).2]))

/-- Branch 3 of two-stripe projection: when `projHyperplane u_new (α_new + ξ_new) f` enters
`halfspaceLt u_old (α_old - ξ_old)`, the projection equals `projTwoHyperplaneStep`. -/
theorem hilbertProjection_stripe_inter_of_mem_halfspaceLt [CompleteSpace X]
    {u_old : X} {α_old ξ_old : ℝ} (hξ_old : 0 ≤ ξ_old) {u_new : X} {α_new ξ_new : ℝ}
    (hξ_new : 0 ≤ ξ_new) (hu_new : u_new ≠ 0) (hdet : gramDet u_new u_old ≠ 0)
    (hinter : (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new).Nonempty)
    {f : X} (hf_old : f ∈ stripe u_old α_old ξ_old)
    (hf_new : f ∈ halfspaceGt u_new (α_new + ξ_new))
    (hf_tilde : projHyperplane u_new (α_new + ξ_new) f ∈ halfspaceLt u_old (α_old - ξ_old)) :
    GameTheory.hilbertProjection (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new) hinter
        ((isClosed_stripe u_old α_old ξ_old).inter (isClosed_stripe u_new α_new ξ_new)).isComplete
        ((convex_stripe u_old α_old ξ_old).inter (convex_stripe u_new α_new ξ_new)) f =
      projTwoHyperplaneStep u_new u_old (α_old - ξ_old)
        (projHyperplane u_new (α_new + ξ_new) f) := by
  set f_tilde := projHyperplane u_new (α_new + ξ_new) f
  set p := projTwoHyperplaneStep u_new u_old (α_old - ξ_old) f_tilde
  have hp_hyps := projTwoHyperplaneStep_mem_inter hdet (α_old - ξ_old)
    (projHyperplane_mem_hyperplane hu_new (α_new + ξ_new) f)
  refine ((GameTheory.eq_hilbertProjection_iff hinter
    ((isClosed_stripe u_old α_old ξ_old).inter (isClosed_stripe u_new α_new ξ_new)).isComplete
    ((convex_stripe u_old α_old ξ_old).inter (convex_stripe u_new α_new ξ_new))).mpr
    ⟨⟨hyperplane_sub_subset_stripe u_old α_old hξ_old hp_hyps.2,
      hyperplane_add_subset_stripe u_new α_new hξ_new hp_hyps.1⟩, fun y hy ↦ ?_⟩).symm
  set c₁ := (inner ℝ u_new f - (α_new + ξ_new)) / ‖u_new‖ ^ 2
  set t := (inner ℝ u_old f_tilde - (α_old - ξ_old)) / gramDet u_new u_old
  have hu2_pos : 0 < ‖u_new‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_new)
  have hc₁_pos : 0 < c₁ := div_pos (by linarith [mem_halfspaceGt_iff.mp hf_new]) hu2_pos
  have ht_neg : t < 0 := div_neg_of_neg_of_pos
    (by linarith [mem_halfspaceLt_iff.mp hf_tilde]) (gramDet_pos_of_ne_zero hdet)
  have hinner_pos : 0 < inner ℝ u_new u_old := by
    have hff : f - f_tilde = c₁ • u_new := by
      dsimp only [f_tilde, c₁]; rw [projHyperplane_apply, sub_sub_cancel]
    have hgt : 0 < inner ℝ u_old (f - f_tilde) := by
      rw [inner_sub_right]
      linarith [mem_halfspaceLt_iff.mp hf_tilde, (abs_le.mp (mem_stripe_iff.mp hf_old)).1]
    rw [hff, real_inner_smul_right, real_inner_comm u_new u_old] at hgt; nlinarith
  change inner ℝ (f - projTwoHyperplaneStep u_new u_old (α_old - ξ_old) f_tilde) (y - p) ≤ 0
  rw [sub_projTwoHyperplaneStep_projHyperplane u_new u_old (α_new + ξ_new) (α_old - ξ_old) f,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    mem_hyperplane_iff.mp hp_hyps.1, mem_hyperplane_iff.mp hp_hyps.2]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by nlinarith)
      (by linarith [(abs_le.mp (mem_stripe_iff.mp hy.2)).2]))
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu2_pos.le ht_neg.le)
      (by linarith [(abs_le.mp (mem_stripe_iff.mp hy.1)).1]))

/-- Nonemptiness of `stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new` forces
`gramDet u_new u_old ≠ 0` whenever `projHyperplane u_new (α_new + ξ_new) f` exits
`stripe u_old α_old ξ_old`. -/
theorem gramDet_ne_zero_of_projHyperplane_notMem_stripe
    {u_old : X} {α_old ξ_old : ℝ} {u_new : X} {α_new ξ_new : ℝ} (hu_new : u_new ≠ 0)
    (hinter : (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new).Nonempty)
    {f : X} (hf_old : f ∈ stripe u_old α_old ξ_old)
    (hf_new : f ∈ halfspaceGt u_new (α_new + ξ_new))
    (hnot : projHyperplane u_new (α_new + ξ_new) f ∉ stripe u_old α_old ξ_old) :
    gramDet u_new u_old ≠ 0 := by
  intro hdet
  obtain ⟨y, hy_old, hy_new⟩ := hinter
  have hu_eq := eq_smul_of_gramDet_eq_zero hu_new hdet
  set f_tilde := projHyperplane u_new (α_new + ξ_new) f
  have hf_tilde_new : inner ℝ u_new f_tilde = α_new + ξ_new :=
    projHyperplane_mem_hyperplane hu_new (α_new + ξ_new) f
  have hy_new_ub : inner ℝ u_new y ≤ α_new + ξ_new := by
    linarith [(abs_le.mp (mem_stripe_iff.mp hy_new)).2]
  have hf_new_gt : α_new + ξ_new < inner ℝ u_new f := mem_halfspaceGt_iff.mp hf_new
  set d := inner ℝ u_new f - inner ℝ u_new y
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  set a := (α_new + ξ_new - inner ℝ u_new y) / d
  set b := (inner ℝ u_new f - (α_new + ξ_new)) / d
  have hab : a + b = 1 := by
    dsimp only [a, b]; rw [← add_div]
    have hnum : α_new + ξ_new - inner ℝ u_new y + (inner ℝ u_new f - (α_new + ξ_new)) = d := by
      dsimp only [d]; ring
    rw [hnum, div_self hd_pos.ne']
  have hcomb_new : inner ℝ u_new f_tilde = a * inner ℝ u_new f + b * inner ℝ u_new y := by
    rw [hf_tilde_new]; dsimp only [a, b]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    have hnum : (α_new + ξ_new - inner ℝ u_new y) * inner ℝ u_new f +
        (inner ℝ u_new f - (α_new + ξ_new)) * inner ℝ u_new y = (α_new + ξ_new) * d := by
      dsimp only [d]; ring
    rw [hnum, mul_div_cancel_right₀ _ hd_pos.ne']
  have hcomb_old : inner ℝ u_old f_tilde = a * inner ℝ u_old f + b * inner ℝ u_old y := by
    rw [hu_eq, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hcomb_new]; ring
  have hconv := convex_stripe u_old α_old ξ_old hf_old hy_old
    (div_nonneg (by linarith) hd_pos.le) (div_nonneg (by linarith) hd_pos.le) hab
  rw [mem_stripe_iff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← hcomb_old] at hconv
  exact hnot hconv

/-- Complete closed-form two-stripe projection operator from RESESOP-Kaczmarz. -/
noncomputable def projTwoStripeStep (u_old : X) (α_old ξ_old : ℝ) (u_new : X)
    (α_new ξ_new : ℝ) (f : X) : X :=
  let f_tilde := projHyperplane u_new (α_new + ξ_new) f
  if α_old + ξ_old < inner ℝ u_old f_tilde then
    projTwoHyperplaneStep u_new u_old (α_old + ξ_old) f_tilde
  else if inner ℝ u_old f_tilde < α_old - ξ_old then
    projTwoHyperplaneStep u_new u_old (α_old - ξ_old) f_tilde
  else f_tilde

/-- Definitional unfolding of `projTwoStripeStep`. -/
theorem projTwoStripeStep_def (u_old : X) (α_old ξ_old : ℝ) (u_new : X) (α_new ξ_new : ℝ)
    (f : X) :
    projTwoStripeStep u_old α_old ξ_old u_new α_new ξ_new f =
      let f_tilde := projHyperplane u_new (α_new + ξ_new) f
      if α_old + ξ_old < inner ℝ u_old f_tilde then
        projTwoHyperplaneStep u_new u_old (α_old + ξ_old) f_tilde
      else if inner ℝ u_old f_tilde < α_old - ξ_old then
        projTwoHyperplaneStep u_new u_old (α_old - ξ_old) f_tilde
      else f_tilde := rfl

/-- Unified two-stripe metric projection theorem: for `0 ≤ ξ_old`, `0 ≤ ξ_new`, `u_new ≠ 0`,
nonempty intersection, and `f ∈ stripe u_old α_old ξ_old ∩ halfspaceGt u_new (α_new + ξ_new)`,
`GameTheory.hilbertProjection` onto the two-stripe intersection equals `projTwoStripeStep`. -/
theorem hilbertProjection_stripe_inter_eq_projTwoStripeStep [CompleteSpace X]
    {u_old : X} {α_old ξ_old : ℝ} (hξ_old : 0 ≤ ξ_old)
    {u_new : X} {α_new ξ_new : ℝ} (hξ_new : 0 ≤ ξ_new) (hu_new : u_new ≠ 0)
    (hinter : (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new).Nonempty)
    {f : X} (hf_old : f ∈ stripe u_old α_old ξ_old)
    (hf_new : f ∈ halfspaceGt u_new (α_new + ξ_new)) :
    GameTheory.hilbertProjection (stripe u_old α_old ξ_old ∩ stripe u_new α_new ξ_new) hinter
        ((isClosed_stripe u_old α_old ξ_old).inter (isClosed_stripe u_new α_new ξ_new)).isComplete
        ((convex_stripe u_old α_old ξ_old).inter (convex_stripe u_new α_new ξ_new)) f =
      projTwoStripeStep u_old α_old ξ_old u_new α_new ξ_new f := by
  set f_tilde := projHyperplane u_new (α_new + ξ_new) f
  rw [projTwoStripeStep_def]
  change _ = if α_old + ξ_old < inner ℝ u_old f_tilde then
      projTwoHyperplaneStep u_new u_old (α_old + ξ_old) f_tilde
    else if inner ℝ u_old f_tilde < α_old - ξ_old then
      projTwoHyperplaneStep u_new u_old (α_old - ξ_old) f_tilde else f_tilde
  split_ifs with hgt hlt
  · refine hilbertProjection_stripe_inter_of_mem_halfspaceGt hξ_old hξ_new hu_new ?_ hinter
      hf_old hf_new hgt
    exact gramDet_ne_zero_of_projHyperplane_notMem_stripe hu_new hinter hf_old hf_new fun h ↦ by
      linarith [(abs_le.mp (mem_stripe_iff.mp h)).2]
  · refine hilbertProjection_stripe_inter_of_mem_halfspaceLt hξ_old hξ_new hu_new ?_ hinter
      hf_old hf_new hlt
    exact gramDet_ne_zero_of_projHyperplane_notMem_stripe hu_new hinter hf_old hf_new fun h ↦ by
      linarith [(abs_le.mp (mem_stripe_iff.mp h)).1]
  · exact hilbertProjection_stripe_inter_of_mem_stripe hξ_new hu_new hinter hf_new
      (mem_stripe_iff.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))

/-- Non-orthogonal planar benchmark witness in `EuclideanSpace ℝ (Fin 2)` certifying joint
satisfiability of the two-stripe projection hypotheses and exact evaluation to `!₂[1, 2]`. -/
theorem planar_twoStripe_projection_witness :
    let u_old : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let u_new : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
    let f : EuclideanSpace ℝ (Fin 2) := !₂[0, 5]
    LinearIndependent ℝ ![u_new, u_old] ∧ gramDet u_new u_old = 1 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ stripe u_old 0 1 ∩ stripe u_new 0 1 ∧
    f ∈ stripe u_old 0 1 ∩ halfspaceGt u_new (0 + 1) ∧
    projHyperplane u_new (0 + 1) f ∈ halfspaceGt u_old (0 + 1) ∧
    projTwoStripeStep u_old 0 1 u_new 0 1 f = !₂[(1 : ℝ), 2] := by
  dsimp only
  have hgram : gramDet (!₂[(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1 := by
    rw [gramDet_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two]
  have hnorm_new : ‖(!₂[(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
  have hf_tilde_eq : projHyperplane (!₂[(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) (0 + 1) !₂[0, 5] =
      !₂[2, 3] := by
    ext i; rw [projHyperplane_apply, hnorm_new, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp <;> norm_num
  refine ⟨gramDet_ne_zero_iff_linearIndependent.mp (by rw [hgram]; exact one_ne_zero), hgram,
    by simp, ⟨by rw [mem_stripe_iff, EuclideanSpace.inner_eq_star_dotProduct]; simp,
      by rw [mem_halfspaceGt_iff, EuclideanSpace.inner_eq_star_dotProduct]; simp⟩,
    by rw [hf_tilde_eq, mem_halfspaceGt_iff, EuclideanSpace.inner_eq_star_dotProduct]; simp, ?_⟩
  rw [projTwoStripeStep_def]; dsimp only; rw [hf_tilde_eq]
  have hcond : (0 : ℝ) + 1 < inner ℝ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 3] := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
  split_ifs with h
  · ext i
    rw [projTwoHyperplaneStep_apply, hgram, hnorm_new,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp <;> norm_num
  · exact absurd hcond h

end TwoDirectionProjection

end Papers.arxiv_2403_08714
