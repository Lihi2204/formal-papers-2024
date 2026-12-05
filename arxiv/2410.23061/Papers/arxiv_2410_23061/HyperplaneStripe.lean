module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S Feinler, Bernadette N Hahn,
   "Learned RESESOP for solving inverse problems with inexact forward operator",
   arXiv:2410.23061, https://arxiv.org/abs/2410.23061, DOI:
   https://doi.org/10.1088/1361-6420/adef73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Normed.Module.Convex

/-!
# ReSeSOp Hyperplanes, Stripes, and Projections

Formalization of Section 2.1 (`lines 209–303`) of Mathias S. Feinler and Bernadette N. Hahn,
*Learned RESESOP for solving inverse problems with inexact forward operator*
(`templateArxiv.tex`), establishing the Hilbert-space hyperplane
and stripe geometry underlying Sequential Subspace Optimization (SESOP) and Regularized Sequential
Subspace Optimization (ReSeSOp) for inverse problems with exact and noisy data / inexact forward
operators.

## Main declarations

- **Solution sets & inexactness residual bound**:
  - `ReSeSOp.solutionSet`, `ReSeSOp.isClosed_solutionSet`, `ReSeSOp.convex_solutionSet`,
    `ReSeSOp.bddSolutionSet`, `ReSeSOp.convex_bddSolutionSet`,
    `ReSeSOp.norm_inexact_apply_sub_le`.
- **Hyperplanes, half-spaces, and stripes**:
  - `ReSeSOp.hyperplane`, `ReSeSOp.halfSpaceLe`, `ReSeSOp.halfSpaceGe`, `ReSeSOp.halfSpaceLt`,
    `ReSeSOp.halfSpaceGt`, `ReSeSOp.stripe`, `ReSeSOp.upperBoundingHyperplane`,
    `ReSeSOp.lowerBoundingHyperplane`.
  - `ReSeSOp.stripe_eq_inter_halfSpaces`, `ReSeSOp.upperBoundingHyperplane_subset_stripe`,
    `ReSeSOp.lowerBoundingHyperplane_subset_stripe`, `ReSeSOp.isClosed_hyperplane`,
    `ReSeSOp.isClosed_stripe`, `ReSeSOp.convex_hyperplane`, `ReSeSOp.convex_stripe`.
- **Metric projections onto hyperplanes and stripes**:
  - `ReSeSOp.projHyperplane`, `ReSeSOp.projHyperplane_mem_hyperplane`,
    `ReSeSOp.projHyperplane_eq_self_iff`, `ReSeSOp.norm_sub_sq_projHyperplane`,
    `ReSeSOp.projHyperplane_metric_minimal`, `ReSeSOp.projHyperplane_metric_strict`,
    `ReSeSOp.infDist_hyperplane_eq`, `ReSeSOp.projHyperplane_eq_add_starProjection`.
  - `ReSeSOp.projStripe`, `ReSeSOp.projStripe_mem_stripe`, `ReSeSOp.projStripe_eq_self_iff`,
    `ReSeSOp.projStripe_fejer_sq`, `ReSeSOp.projStripe_metric_minimal`,
    `ReSeSOp.projStripe_metric_strict`, `ReSeSOp.infDist_stripe_eq`,
    `ReSeSOp.norm_sub_projHyperplane_upper_le_lower`,
    `ReSeSOp.norm_sub_projHyperplane_upper_lt_lower`, `ReSeSOp.projStripe_eq_upper_of_lt`.
- **Exact SESOP & Inexact ReSeSOp steps**:
  - `ReSeSOp.solutionSet_subset_hyperplane`, `ReSeSOp.hyperplaneIntersection`,
    `ReSeSOp.solutionSet_subset_hyperplaneIntersection`,
    `ReSeSOp.isClosed_hyperplaneIntersection`, `ReSeSOp.convex_hyperplaneIntersection`,
    `ReSeSOp.existsUnique_norm_eq_iInf_hyperplaneIntersection`,
    `ReSeSOp.hyperplaneIntersectionDir`,
    `ReSeSOp.add_starProjection_mem_hyperplaneIntersection`,
    `ReSeSOp.norm_sub_sq_add_starProjection_hyperplaneIntersection`,
    `ReSeSOp.eq_add_starProjection_of_norm_eq_iInf_hyperplaneIntersection`.
  - `ReSeSOp.sesopStep`, `ReSeSOp.sesopStep_fejer_sq`, `ReSeSOp.sesopStep_norm_sub_sq_lt`.
  - `ReSeSOp.bddSolutionSet_subset_stripe`, `ReSeSOp.resesopStep`,
    `ReSeSOp.resesopSimplifiedStep`, `ReSeSOp.resesopStep_eq_simplified`,
    `ReSeSOp.resesopStep_eq_projStripe`, `ReSeSOp.adjoint_residual_ne_zero`,
    `ReSeSOp.resesopStep_fejer_sq`, `ReSeSOp.resesopSimplifiedStep_fejer_sq`,
    `ReSeSOp.resesopSimplifiedStep_norm_sub_sq_lt`.
  - `ReSeSOp.exists_nontrivial_resesop_strict_witness`.

## Source correspondence

Formalizes `templateArxiv.tex`, Section 2.1 (`lines 209–303`):
- Solution set $\mathcal{M}_{\mathcal{A}, y}$ (`lines 215–220`): `ReSeSOp.solutionSet`.
- Definition (`lines 228–242`): `ReSeSOp.hyperplane`, `ReSeSOp.halfSpaceLe`,
  `ReSeSOp.halfSpaceGe`, `ReSeSOp.halfSpaceLt`, `ReSeSOp.halfSpaceGt`, `ReSeSOp.stripe`,
  `ReSeSOp.upperBoundingHyperplane`, `ReSeSOp.lowerBoundingHyperplane`.
- Inclusion $\mathcal{M}_{\mathcal{A}, y} \subset H(\mathcal{A}^* w, \langle w, y \rangle)$
  (`lines 245–248`): `ReSeSOp.solutionSet_subset_hyperplane`.
- Exact SESOP intersection $H_k$ and metric projection (`lines 251–269`, `\eqref{eq:sesop2}`):
  `ReSeSOp.hyperplaneIntersection`, `ReSeSOp.existsUnique_norm_eq_iInf_hyperplaneIntersection`,
  `ReSeSOp.projHyperplane`, `ReSeSOp.sesopStep`, `ReSeSOp.sesopStep_fejer_sq`.
- Noisy/inexact ReSeSOp (`\label{subsec:ReSeSOp1}`, `lines 271–303`, `\eqref{eq:ReSeSOp1suchr}`,
  `\eqref{eq:projection_simplified}`): `ReSeSOp.bddSolutionSet`,
  `ReSeSOp.norm_inexact_apply_sub_le`, `ReSeSOp.bddSolutionSet_subset_stripe`,
  `ReSeSOp.projStripe`, `ReSeSOp.norm_sub_projHyperplane_upper_le_lower`,
  `ReSeSOp.resesopStep`, `ReSeSOp.resesopSimplifiedStep`,
  `ReSeSOp.resesopStep_eq_simplified`, `ReSeSOp.resesopStep_fejer_sq`,
  `ReSeSOp.resesopSimplifiedStep_fejer_sq`.
- Typographic and implicit-domain conventions handled in `templateArxiv.tex` (`lines 222–303`):
  line 222 writes $\mathcal{M}_{A, y}$ for $\mathcal{M}_{\mathcal{A}, y}$; line 288 writes double
  norm bars for $|\langle (\mathcal{A}^\eta)^* w, x \rangle - \langle w, y^\delta \rangle|$;
  line 301 omits a closing parenthesis in `\| w(s^{(k)} \|`; lines 247, 254, 287, 297 instantiate
  $u = \mathcal{A}^* w$ or $(\mathcal{A}^\eta)^* w$ for general $w \in Y$ (handled by omitting
  $u \ne 0$ in set definitions and proving $(\mathcal{A}^\eta)^* w \ne 0$ in
  `ReSeSOp.adjoint_residual_ne_zero`); and line 293 selects the upper bounding hyperplane under
  the tacit outside-stripe regime $\alpha \le \langle u, x \rangle$ and
  $\alpha + \xi < \langle u, x \rangle$, made explicit in `ReSeSOp.projStripe_eq_upper_of_lt`
  and `ReSeSOp.resesopSimplifiedStep_eq_projStripe`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2410_23061

namespace ReSeSOp

/-! ### Solution sets and inexact residual bound -/

section SolutionSets

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The exact solution set `ℳ_{A, y} = {s ∈ X | A s = y}` of a bounded linear operator equation
`A s = y`. -/
def solutionSet (A : X →L[ℝ] Y) (y : Y) : Set X :=
  {s | A s = y}

/-- Definitional characterization of `ReSeSOp.solutionSet`. -/
theorem solutionSet_def (A : X →L[ℝ] Y) (y : Y) : solutionSet A y = {s | A s = y} :=
  rfl

@[simp, grind =]
theorem mem_solutionSet_iff {A : X →L[ℝ] Y} {y : Y} {s : X} : s ∈ solutionSet A y ↔ A s = y :=
  Iff.rfl

/-- The solution set `solutionSet A y` is closed in `X`. -/
theorem isClosed_solutionSet (A : X →L[ℝ] Y) (y : Y) : IsClosed (solutionSet A y) :=
  isClosed_singleton.preimage A.continuous

/-- The solution set `solutionSet A y` is convex. -/
theorem convex_solutionSet (A : X →L[ℝ] Y) (y : Y) : Convex ℝ (solutionSet A y) := by
  intro x hx z hz a b _ _ hab
  simp only [mem_solutionSet_iff] at hx hz ⊢
  rw [map_add, map_smul, map_smul, hx, hz, ← add_smul, hab, one_smul]

/-- The bounded solution set `ℳ^ρ_{A, y} = ℳ_{A, y} ∩ B_ρ(0)` inside the open ball of radius `ρ`
centered at `0`. -/
def bddSolutionSet (A : X →L[ℝ] Y) (y : Y) (ρ : ℝ) : Set X :=
  solutionSet A y ∩ Metric.ball 0 ρ

/-- Definitional characterization of `ReSeSOp.bddSolutionSet`. -/
theorem bddSolutionSet_def (A : X →L[ℝ] Y) (y : Y) (ρ : ℝ) :
    bddSolutionSet A y ρ = solutionSet A y ∩ Metric.ball 0 ρ :=
  rfl

@[simp, grind =]
theorem mem_bddSolutionSet_iff {A : X →L[ℝ] Y} {y : Y} {ρ : ℝ} {s : X} :
    s ∈ bddSolutionSet A y ρ ↔ A s = y ∧ ‖s‖ < ρ := by
  simp [bddSolutionSet_def, Metric.mem_ball, dist_zero_right]

/-- Every element of `bddSolutionSet A y ρ` belongs to `solutionSet A y`. -/
theorem bddSolutionSet_subset_solutionSet (A : X →L[ℝ] Y) (y : Y) (ρ : ℝ) :
    bddSolutionSet A y ρ ⊆ solutionSet A y :=
  inter_subset_left

/-- Every element of `bddSolutionSet A y ρ` lies in the open ball `Metric.ball 0 ρ`. -/
theorem bddSolutionSet_subset_ball (A : X →L[ℝ] Y) (y : Y) (ρ : ℝ) :
    bddSolutionSet A y ρ ⊆ Metric.ball 0 ρ :=
  inter_subset_right

/-- The bounded solution set `bddSolutionSet A y ρ` is convex. -/
theorem convex_bddSolutionSet (A : X →L[ℝ] Y) (y : Y) (ρ : ℝ) :
    Convex ℝ (bddSolutionSet A y ρ) :=
  (convex_solutionSet A y).inter (convex_ball 0 ρ)

/-- Residual bound for an inexact forward operator `A_eta` and noisy data `y_delta` evaluated on
any solution `z ∈ bddSolutionSet A y ρ`: `‖A_eta z - y_delta‖ ≤ η * ρ + δ`. -/
theorem norm_inexact_apply_sub_le {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hη : 0 ≤ η) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    {z : X} (hz : z ∈ bddSolutionSet A y ρ) :
    ‖A_eta z - y_delta‖ ≤ η * ρ + δ := by
  have hz_mem := mem_bddSolutionSet_iff.mp hz
  have hz_le : ‖z‖ ≤ ρ := hz_mem.2.le
  have hdiff : A_eta z - y_delta = (A_eta - A) z + (A z - y_delta) := by
    simp only [FunLike.coe_sub, Pi.sub_apply]
    abel
  have hA' : ‖A_eta - A‖ ≤ η := by simpa [norm_sub_rev] using hA
  have h1 : ‖(A_eta - A) z‖ ≤ η * ρ := by
    calc ‖(A_eta - A) z‖ ≤ ‖A_eta - A‖ * ‖z‖ := (A_eta - A).le_opNorm z
      _ ≤ η * ρ := mul_le_mul hA' hz_le (norm_nonneg z) hη
  have h2 : ‖A z - y_delta‖ ≤ δ := by simpa [hz_mem.1] using hy
  calc ‖A_eta z - y_delta‖ = ‖(A_eta - A) z + (A z - y_delta)‖ := by rw [hdiff]
    _ ≤ ‖(A_eta - A) z‖ + ‖A z - y_delta‖ := norm_add_le _ _
    _ ≤ η * ρ + δ := add_le_add h1 h2

end SolutionSets

/-! ### Hyperplanes, half-spaces, and stripes -/

section HyperplanesAndStripes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The affine hyperplane `H(u, α) = {f ∈ X | ⟪u, f⟫_ℝ = α}`. -/
def hyperplane (u : X) (α : ℝ) : Set X :=
  {f | ⟪u, f⟫_ℝ = α}

/-- Definitional characterization of `ReSeSOp.hyperplane`. -/
theorem hyperplane_def (u : X) (α : ℝ) : hyperplane u α = {f | ⟪u, f⟫_ℝ = α} :=
  rfl

@[simp, grind =]
theorem mem_hyperplane_iff {u : X} {α : ℝ} {f : X} : f ∈ hyperplane u α ↔ ⟪u, f⟫_ℝ = α :=
  Iff.rfl

/-- The closed lower half-space `H_≤(u, α) = {f ∈ X | ⟪u, f⟫_ℝ ≤ α}`. -/
def halfSpaceLe (u : X) (α : ℝ) : Set X :=
  {f | ⟪u, f⟫_ℝ ≤ α}

/-- Definitional characterization of `ReSeSOp.halfSpaceLe`. -/
theorem halfSpaceLe_def (u : X) (α : ℝ) : halfSpaceLe u α = {f | ⟪u, f⟫_ℝ ≤ α} :=
  rfl

@[simp, grind =]
theorem mem_halfSpaceLe_iff {u : X} {α : ℝ} {f : X} : f ∈ halfSpaceLe u α ↔ ⟪u, f⟫_ℝ ≤ α :=
  Iff.rfl

/-- The closed upper half-space `H_≥(u, α) = {f ∈ X | α ≤ ⟪u, f⟫_ℝ}`. -/
def halfSpaceGe (u : X) (α : ℝ) : Set X :=
  {f | α ≤ ⟪u, f⟫_ℝ}

/-- Definitional characterization of `ReSeSOp.halfSpaceGe`. -/
theorem halfSpaceGe_def (u : X) (α : ℝ) : halfSpaceGe u α = {f | α ≤ ⟪u, f⟫_ℝ} :=
  rfl

@[simp, grind =]
theorem mem_halfSpaceGe_iff {u : X} {α : ℝ} {f : X} : f ∈ halfSpaceGe u α ↔ α ≤ ⟪u, f⟫_ℝ :=
  Iff.rfl

/-- The open lower half-space `H_<(u, α) = {f ∈ X | ⟪u, f⟫_ℝ < α}`. -/
def halfSpaceLt (u : X) (α : ℝ) : Set X :=
  {f | ⟪u, f⟫_ℝ < α}

/-- Definitional characterization of `ReSeSOp.halfSpaceLt`. -/
theorem halfSpaceLt_def (u : X) (α : ℝ) : halfSpaceLt u α = {f | ⟪u, f⟫_ℝ < α} :=
  rfl

@[simp, grind =]
theorem mem_halfSpaceLt_iff {u : X} {α : ℝ} {f : X} : f ∈ halfSpaceLt u α ↔ ⟪u, f⟫_ℝ < α :=
  Iff.rfl

/-- The open upper half-space `H_>(u, α) = {f ∈ X | α < ⟪u, f⟫_ℝ}`. -/
def halfSpaceGt (u : X) (α : ℝ) : Set X :=
  {f | α < ⟪u, f⟫_ℝ}

/-- Definitional characterization of `ReSeSOp.halfSpaceGt`. -/
theorem halfSpaceGt_def (u : X) (α : ℝ) : halfSpaceGt u α = {f | α < ⟪u, f⟫_ℝ} :=
  rfl

@[simp, grind =]
theorem mem_halfSpaceGt_iff {u : X} {α : ℝ} {f : X} : f ∈ halfSpaceGt u α ↔ α < ⟪u, f⟫_ℝ :=
  Iff.rfl

/-- The closed stripe `H(u, α, ξ) = {f ∈ X | |⟪u, f⟫_ℝ - α| ≤ ξ}`. -/
def stripe (u : X) (α ξ : ℝ) : Set X :=
  {f | |⟪u, f⟫_ℝ - α| ≤ ξ}

/-- Definitional characterization of `ReSeSOp.stripe`. -/
theorem stripe_def (u : X) (α ξ : ℝ) : stripe u α ξ = {f | |⟪u, f⟫_ℝ - α| ≤ ξ} :=
  rfl

@[simp, grind =]
theorem mem_stripe_iff {u : X} {α ξ : ℝ} {f : X} : f ∈ stripe u α ξ ↔ |⟪u, f⟫_ℝ - α| ≤ ξ :=
  Iff.rfl

/-- The upper bounding hyperplane `H(u, α + ξ)` of the stripe `H(u, α, ξ)`. -/
def upperBoundingHyperplane (u : X) (α ξ : ℝ) : Set X :=
  hyperplane u (α + ξ)

/-- Definitional characterization of `ReSeSOp.upperBoundingHyperplane`. -/
theorem upperBoundingHyperplane_def (u : X) (α ξ : ℝ) :
    upperBoundingHyperplane u α ξ = hyperplane u (α + ξ) :=
  rfl

@[simp, grind =]
theorem mem_upperBoundingHyperplane_iff {u : X} {α ξ : ℝ} {f : X} :
    f ∈ upperBoundingHyperplane u α ξ ↔ ⟪u, f⟫_ℝ = α + ξ :=
  Iff.rfl

/-- The lower bounding hyperplane `H(u, α - ξ)` of the stripe `H(u, α, ξ)`. -/
def lowerBoundingHyperplane (u : X) (α ξ : ℝ) : Set X :=
  hyperplane u (α - ξ)

/-- Definitional characterization of `ReSeSOp.lowerBoundingHyperplane`. -/
theorem lowerBoundingHyperplane_def (u : X) (α ξ : ℝ) :
    lowerBoundingHyperplane u α ξ = hyperplane u (α - ξ) :=
  rfl

@[simp, grind =]
theorem mem_lowerBoundingHyperplane_iff {u : X} {α ξ : ℝ} {f : X} :
    f ∈ lowerBoundingHyperplane u α ξ ↔ ⟪u, f⟫_ℝ = α - ξ :=
  Iff.rfl

/-- A hyperplane is the intersection of the two closed half-spaces it bounds. -/
theorem hyperplane_eq_inter_halfSpaces (u : X) (α : ℝ) :
    hyperplane u α = halfSpaceLe u α ∩ halfSpaceGe u α := by
  ext f
  simp only [mem_hyperplane_iff, mem_inter_iff, mem_halfSpaceLe_iff, mem_halfSpaceGe_iff]
  exact le_antisymm_iff

/-- A stripe equals the intersection of the closed half-spaces bounded by its upper and lower
bounding hyperplanes. -/
theorem stripe_eq_inter_halfSpaces (u : X) (α ξ : ℝ) :
    stripe u α ξ = halfSpaceLe u (α + ξ) ∩ halfSpaceGe u (α - ξ) := by
  ext f
  simp only [mem_stripe_iff, mem_inter_iff, mem_halfSpaceLe_iff, mem_halfSpaceGe_iff,
    abs_sub_le_iff]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- A stripe of zero half-width coincides with the central hyperplane. -/
theorem stripe_zero (u : X) (α : ℝ) : stripe u α 0 = hyperplane u α := by
  ext f
  simp [sub_eq_zero]

/-- For `0 ≤ ξ`, the central hyperplane lies inside `stripe u α ξ`. -/
theorem hyperplane_subset_stripe {u : X} {α ξ : ℝ} (hξ : 0 ≤ ξ) :
    hyperplane u α ⊆ stripe u α ξ := by
  intro f hf
  simpa [mem_hyperplane_iff.mp hf] using hξ

/-- For `0 ≤ ξ`, the upper bounding hyperplane lies inside `stripe u α ξ`. -/
theorem upperBoundingHyperplane_subset_stripe {u : X} {α ξ : ℝ} (hξ : 0 ≤ ξ) :
    upperBoundingHyperplane u α ξ ⊆ stripe u α ξ := by
  intro f hf
  rw [mem_upperBoundingHyperplane_iff] at hf
  rw [mem_stripe_iff, hf, add_sub_cancel_left, abs_of_nonneg hξ]

/-- For `0 ≤ ξ`, the lower bounding hyperplane lies inside `stripe u α ξ`. -/
theorem lowerBoundingHyperplane_subset_stripe {u : X} {α ξ : ℝ} (hξ : 0 ≤ ξ) :
    lowerBoundingHyperplane u α ξ ⊆ stripe u α ξ := by
  intro f hf
  rw [mem_lowerBoundingHyperplane_iff] at hf
  rw [mem_stripe_iff, hf, sub_sub_cancel_left, abs_neg, abs_of_nonneg hξ]

/-- Every hyperplane is closed. -/
theorem isClosed_hyperplane (u : X) (α : ℝ) : IsClosed (hyperplane u α) :=
  isClosed_eq (continuous_const.inner (𝕜 := ℝ) continuous_id) continuous_const

/-- Every closed lower half-space is closed. -/
theorem isClosed_halfSpaceLe (u : X) (α : ℝ) : IsClosed (halfSpaceLe u α) :=
  isClosed_le (continuous_const.inner (𝕜 := ℝ) continuous_id) continuous_const

/-- Every closed upper half-space is closed. -/
theorem isClosed_halfSpaceGe (u : X) (α : ℝ) : IsClosed (halfSpaceGe u α) :=
  isClosed_le continuous_const (continuous_const.inner (𝕜 := ℝ) continuous_id)

/-- Every open lower half-space is open. -/
theorem isOpen_halfSpaceLt (u : X) (α : ℝ) : IsOpen (halfSpaceLt u α) :=
  isOpen_lt (continuous_const.inner (𝕜 := ℝ) continuous_id) continuous_const

/-- Every open upper half-space is open. -/
theorem isOpen_halfSpaceGt (u : X) (α : ℝ) : IsOpen (halfSpaceGt u α) :=
  isOpen_lt continuous_const (continuous_const.inner (𝕜 := ℝ) continuous_id)

/-- Every stripe is closed. -/
theorem isClosed_stripe (u : X) (α ξ : ℝ) : IsClosed (stripe u α ξ) := by
  rw [stripe_eq_inter_halfSpaces]
  exact (isClosed_halfSpaceLe u (α + ξ)).inter (isClosed_halfSpaceGe u (α - ξ))

/-- Every upper bounding hyperplane is closed. -/
theorem isClosed_upperBoundingHyperplane (u : X) (α ξ : ℝ) :
    IsClosed (upperBoundingHyperplane u α ξ) :=
  isClosed_hyperplane u (α + ξ)

/-- Every lower bounding hyperplane is closed. -/
theorem isClosed_lowerBoundingHyperplane (u : X) (α ξ : ℝ) :
    IsClosed (lowerBoundingHyperplane u α ξ) :=
  isClosed_hyperplane u (α - ξ)

/-- Every hyperplane is convex. -/
theorem convex_hyperplane (u : X) (α : ℝ) : Convex ℝ (hyperplane u α) := by
  intro x hx y hy a b _ _ hab
  simp only [mem_hyperplane_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
  calc a * α + b * α = (a + b) * α := by ring
    _ = α := by rw [hab, one_mul]

/-- Every closed lower half-space is convex. -/
theorem convex_halfSpaceLe (u : X) (α : ℝ) : Convex ℝ (halfSpaceLe u α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_halfSpaceLe_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ ≤ a * α + b * α := by gcongr
    _ = α := by rw [← add_mul, hab, one_mul]

/-- Every closed upper half-space is convex. -/
theorem convex_halfSpaceGe (u : X) (α : ℝ) : Convex ℝ (halfSpaceGe u α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_halfSpaceGe_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc α = (a + b) * α := by rw [hab, one_mul]
    _ = a * α + b * α := add_mul _ _ _
    _ ≤ a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ := by gcongr

/-- Every open lower half-space is convex. -/
theorem convex_halfSpaceLt (u : X) (α : ℝ) : Convex ℝ (halfSpaceLt u α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_halfSpaceLt_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    simpa [hab] using hy
  · have hxa : a * ⟪u, x⟫_ℝ < a * α := mul_lt_mul_of_pos_left hx ha_pos
    have hyb : b * ⟪u, y⟫_ℝ ≤ b * α := mul_le_mul_of_nonneg_left hy.le hb
    calc a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ < a * α + b * α := add_lt_add_of_lt_of_le hxa hyb
      _ = α := by rw [← add_mul, hab, one_mul]

/-- Every open upper half-space is convex. -/
theorem convex_halfSpaceGt (u : X) (α : ℝ) : Convex ℝ (halfSpaceGt u α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_halfSpaceGt_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    simpa [hab] using hy
  · have hxa : a * α < a * ⟪u, x⟫_ℝ := mul_lt_mul_of_pos_left hx ha_pos
    have hyb : b * α ≤ b * ⟪u, y⟫_ℝ := mul_le_mul_of_nonneg_left hy.le hb
    calc α = (a + b) * α := by rw [hab, one_mul]
      _ = a * α + b * α := add_mul _ _ _
      _ < a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ := add_lt_add_of_lt_of_le hxa hyb

/-- Every stripe is convex. -/
theorem convex_stripe (u : X) (α ξ : ℝ) : Convex ℝ (stripe u α ξ) := by
  rw [stripe_eq_inter_halfSpaces]
  exact (convex_halfSpaceLe u (α + ξ)).inter (convex_halfSpaceGe u (α - ξ))

/-- Every upper bounding hyperplane is convex. -/
theorem convex_upperBoundingHyperplane (u : X) (α ξ : ℝ) :
    Convex ℝ (upperBoundingHyperplane u α ξ) :=
  convex_hyperplane u (α + ξ)

/-- Every lower bounding hyperplane is convex. -/
theorem convex_lowerBoundingHyperplane (u : X) (α ξ : ℝ) :
    Convex ℝ (lowerBoundingHyperplane u α ξ) :=
  convex_hyperplane u (α - ξ)

/-- Every hyperplane with nonzero normal vector `u` is nonempty. -/
theorem hyperplane_nonempty {u : X} (hu : u ≠ 0) (α : ℝ) : (hyperplane u α).Nonempty := by
  refine ⟨(α / ‖u‖ ^ 2) • u, ?_⟩
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [mem_hyperplane_iff, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm]

/-- Every stripe with nonzero normal vector `u` and `0 ≤ ξ` is nonempty. -/
theorem stripe_nonempty {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ) :
    (stripe u α ξ).Nonempty :=
  (hyperplane_nonempty hu α).mono (hyperplane_subset_stripe hξ)

end HyperplanesAndStripes

/-! ### Projection onto a hyperplane -/

section HyperplaneProjection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Orthogonal/metric projection of `x` onto the hyperplane `H(u, α)`:
`x - ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u`. Returns `x` when `u = 0`. -/
def projHyperplane (u : X) (α : ℝ) (x : X) : X :=
  x - ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u

/-- Definitional characterization of `ReSeSOp.projHyperplane`. -/
theorem projHyperplane_def (u : X) (α : ℝ) :
    projHyperplane u α = fun x ↦ x - ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u :=
  rfl

@[simp, grind =]
theorem projHyperplane_apply (u : X) (α : ℝ) (x : X) :
    projHyperplane u α x = x - ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u :=
  rfl

/-- Projecting onto `hyperplane 0 α` is the identity map. -/
theorem projHyperplane_zero (α : ℝ) (x : X) : projHyperplane (0 : X) α x = x := by
  simp

/-- Any point already on `hyperplane u α` is fixed by `projHyperplane u α`. -/
theorem projHyperplane_of_mem {u : X} {α : ℝ} {x : X} (hx : x ∈ hyperplane u α) :
    projHyperplane u α x = x := by
  rw [mem_hyperplane_iff] at hx
  simp [hx]

/-- When `u ≠ 0`, `projHyperplane u α x` lies in `hyperplane u α`. -/
theorem projHyperplane_mem_hyperplane {u : X} (hu : u ≠ 0) (α : ℝ) (x : X) :
    projHyperplane u α x ∈ hyperplane u α := by
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [mem_hyperplane_iff, projHyperplane_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm]
  ring

/-- When `u ≠ 0`, a point equals its hyperplane projection iff it already lies in the
hyperplane. -/
theorem projHyperplane_eq_self_iff {u : X} (hu : u ≠ 0) {α : ℝ} {x : X} :
    projHyperplane u α x = x ↔ x ∈ hyperplane u α := by
  refine ⟨fun h ↦ ?_, projHyperplane_of_mem⟩
  rw [← h]
  exact projHyperplane_mem_hyperplane hu α x

/-- Projection onto `hyperplane u α` is idempotent when `u ≠ 0`. -/
theorem projHyperplane_idem {u : X} (hu : u ≠ 0) (α : ℝ) (x : X) :
    projHyperplane u α (projHyperplane u α x) = projHyperplane u α x :=
  projHyperplane_of_mem (projHyperplane_mem_hyperplane hu α x)

/-- Exact distance from `x` to its projection onto `hyperplane u α` when `u ≠ 0`. -/
theorem norm_sub_projHyperplane {u : X} (hu : u ≠ 0) (α : ℝ) (x : X) :
    ‖x - projHyperplane u α x‖ = |⟪u, x⟫_ℝ - α| / ‖u‖ := by
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [projHyperplane_apply, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (sq_nonneg ‖u‖), sq, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hnorm_pos.ne']

/-- Orthogonality of the projection residual `x - projHyperplane u α x` to
`projHyperplane u α x - y` for any `y ∈ hyperplane u α` when `u ≠ 0`. -/
theorem inner_projHyperplane_sub_eq_zero {u : X} (hu : u ≠ 0) {α : ℝ} (x : X) {y : X}
    (hy : y ∈ hyperplane u α) :
    ⟪projHyperplane u α x - y, x - projHyperplane u α x⟫_ℝ = 0 := by
  have hp := mem_hyperplane_iff.mp (projHyperplane_mem_hyperplane hu α x)
  rw [mem_hyperplane_iff] at hy
  have h1 : ⟪projHyperplane u α x - y, u⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_comm u, hp, real_inner_comm u, hy, sub_self]
  have h2 : x - projHyperplane u α x = ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u := by
    rw [projHyperplane_apply, sub_sub_cancel]
  rw [h2, real_inner_smul_right, h1, mul_zero]

/-- Pythagorean identity for `projHyperplane`: when `u ≠ 0` and `y ∈ hyperplane u α`,
`‖projHyperplane u α x - y‖ ^ 2 + ‖projHyperplane u α x - x‖ ^ 2 = ‖x - y‖ ^ 2`. -/
theorem norm_sub_sq_projHyperplane {u : X} (hu : u ≠ 0) {α : ℝ} (x : X) {y : X}
    (hy : y ∈ hyperplane u α) :
    ‖projHyperplane u α x - y‖ ^ 2 + ‖projHyperplane u α x - x‖ ^ 2 = ‖x - y‖ ^ 2 := by
  have hsplit : x - y = (projHyperplane u α x - y) + (x - projHyperplane u α x) := by abel
  have horth := inner_projHyperplane_sub_eq_zero hu x hy
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, norm_sub_rev x (projHyperplane u α x)]

/-- Metric projection minimality for `projHyperplane`: for `u ≠ 0` and `y ∈ hyperplane u α`,
`‖x - projHyperplane u α x‖ ≤ ‖x - y‖`. -/
theorem projHyperplane_metric_minimal {u : X} (hu : u ≠ 0) {α : ℝ} (x : X) {y : X}
    (hy : y ∈ hyperplane u α) :
    ‖x - projHyperplane u α x‖ ≤ ‖x - y‖ := by
  have hpyth := norm_sub_sq_projHyperplane hu x hy
  have hsq : ‖x - projHyperplane u α x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_rev (projHyperplane u α x) x] at hpyth
    linarith [sq_nonneg ‖projHyperplane u α x - y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Strict metric projection uniqueness for `projHyperplane`: if `u ≠ 0`, `y ∈ hyperplane u α`,
and `y ≠ projHyperplane u α x`, then `‖x - projHyperplane u α x‖ < ‖x - y‖`. -/
theorem projHyperplane_metric_strict {u : X} (hu : u ≠ 0) {α : ℝ} (x : X) {y : X}
    (hy : y ∈ hyperplane u α) (hne : y ≠ projHyperplane u α x) :
    ‖x - projHyperplane u α x‖ < ‖x - y‖ := by
  have hpyth := norm_sub_sq_projHyperplane hu x hy
  have hpos : 0 < ‖projHyperplane u α x - y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hsq : ‖x - projHyperplane u α x‖ ^ 2 < ‖x - y‖ ^ 2 := by
    rw [norm_sub_rev (projHyperplane u α x) x] at hpyth
    linarith
  nlinarith [norm_nonneg (x - projHyperplane u α x), norm_nonneg (x - y)]

/-- Distance from `x` to `projHyperplane u α x` equals `Metric.infDist x (hyperplane u α)` when
`u ≠ 0`. -/
theorem dist_projHyperplane_eq_infDist {u : X} (hu : u ≠ 0) (α : ℝ) (x : X) :
    dist x (projHyperplane u α x) = Metric.infDist x (hyperplane u α) := by
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem (projHyperplane_mem_hyperplane hu α x))
  rw [Metric.le_infDist (hyperplane_nonempty hu α)]
  intro y hy
  simpa only [dist_eq_norm] using projHyperplane_metric_minimal hu x hy

/-- Closed-form distance from `x` to `hyperplane u α` when `u ≠ 0`:
`Metric.infDist x (hyperplane u α) = |⟪u, x⟫_ℝ - α| / ‖u‖`. -/
theorem infDist_hyperplane_eq {u : X} (hu : u ≠ 0) (α : ℝ) (x : X) :
    Metric.infDist x (hyperplane u α) = |⟪u, x⟫_ℝ - α| / ‖u‖ := by
  rw [← dist_projHyperplane_eq_infDist hu α x, dist_eq_norm, norm_sub_projHyperplane hu]

/-- When `0 ≤ ξ` and `α ≤ ⟪u, x⟫_ℝ`, the upper bounding hyperplane `H(u, α + ξ)` is no further
from `x` than the lower bounding hyperplane `H(u, α - ξ)`. -/
theorem norm_sub_projHyperplane_upper_le_lower {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ)
    {x : X} (hx : α ≤ ⟪u, x⟫_ℝ) :
    ‖x - projHyperplane u (α + ξ) x‖ ≤ ‖x - projHyperplane u (α - ξ) x‖ := by
  rw [norm_sub_projHyperplane hu, norm_sub_projHyperplane hu]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg u)
  have ht : 0 ≤ ⟪u, x⟫_ℝ - α := sub_nonneg.mpr hx
  rw [show ⟪u, x⟫_ℝ - (α + ξ) = (⟪u, x⟫_ℝ - α) - ξ by ring,
    show ⟪u, x⟫_ℝ - (α - ξ) = (⟪u, x⟫_ℝ - α) + ξ by ring,
    abs_of_nonneg (add_nonneg ht hξ)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strict distance advantage of the upper bounding hyperplane when `0 < ξ` and `α < ⟪u, x⟫_ℝ`. -/
theorem norm_sub_projHyperplane_upper_lt_lower {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 < ξ)
    {x : X} (hx : α < ⟪u, x⟫_ℝ) :
    ‖x - projHyperplane u (α + ξ) x‖ < ‖x - projHyperplane u (α - ξ) x‖ := by
  rw [norm_sub_projHyperplane hu, norm_sub_projHyperplane hu]
  refine div_lt_div_of_pos_right ?_ (norm_pos_iff.mpr hu)
  have ht : 0 < ⟪u, x⟫_ℝ - α := sub_pos.mpr hx
  rw [show ⟪u, x⟫_ℝ - (α + ξ) = (⟪u, x⟫_ℝ - α) - ξ by ring,
    show ⟪u, x⟫_ℝ - (α - ξ) = (⟪u, x⟫_ℝ - α) + ξ by ring,
    abs_of_pos (add_pos ht hξ)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Symmetric case: when `0 ≤ ξ` and `⟪u, x⟫_ℝ ≤ α`, the lower bounding hyperplane `H(u, α - ξ)` is
no further from `x` than the upper bounding hyperplane `H(u, α + ξ)`. -/
theorem norm_sub_projHyperplane_lower_le_upper {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ)
    {x : X} (hx : ⟪u, x⟫_ℝ ≤ α) :
    ‖x - projHyperplane u (α - ξ) x‖ ≤ ‖x - projHyperplane u (α + ξ) x‖ := by
  rw [norm_sub_projHyperplane hu, norm_sub_projHyperplane hu]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg u)
  have ht : 0 ≤ α - ⟪u, x⟫_ℝ := sub_nonneg.mpr hx
  rw [show ⟪u, x⟫_ℝ - (α - ξ) = -((α - ⟪u, x⟫_ℝ) - ξ) by ring, abs_neg,
    show ⟪u, x⟫_ℝ - (α + ξ) = -((α - ⟪u, x⟫_ℝ) + ξ) by ring, abs_neg,
    abs_of_nonneg (add_nonneg ht hξ)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strict distance advantage of the lower bounding hyperplane when `0 < ξ` and `⟪u, x⟫_ℝ < α`. -/
theorem norm_sub_projHyperplane_lower_lt_upper {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 < ξ)
    {x : X} (hx : ⟪u, x⟫_ℝ < α) :
    ‖x - projHyperplane u (α - ξ) x‖ < ‖x - projHyperplane u (α + ξ) x‖ := by
  rw [norm_sub_projHyperplane hu, norm_sub_projHyperplane hu]
  refine div_lt_div_of_pos_right ?_ (norm_pos_iff.mpr hu)
  have ht : 0 < α - ⟪u, x⟫_ℝ := sub_pos.mpr hx
  rw [show ⟪u, x⟫_ℝ - (α - ξ) = -((α - ⟪u, x⟫_ℝ) - ξ) by ring, abs_neg,
    show ⟪u, x⟫_ℝ - (α + ξ) = -((α - ⟪u, x⟫_ℝ) + ξ) by ring, abs_neg,
    abs_of_pos (add_pos ht hξ)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Affine orthogonal-projection representation of `projHyperplane`: for any `z₀ ∈ hyperplane u α`,
`projHyperplane u α x` equals `z₀` plus the orthogonal projection of `x - z₀` onto `(ℝ ∙ u)ᗮ`. -/
theorem projHyperplane_eq_add_starProjection {u : X} {α : ℝ}
    {z₀ : X} (hz₀ : z₀ ∈ hyperplane u α) (x : X) :
    projHyperplane u α x = z₀ + (ℝ ∙ u)ᗮ.starProjection (x - z₀) := by
  rw [mem_hyperplane_iff] at hz₀
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton ℝ (x - z₀),
    inner_sub_right, hz₀, projHyperplane_apply]
  abel

end HyperplaneProjection

/-! ### Projection onto a stripe -/

section StripeProjection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Metric projection of `x` onto the stripe `H(u, α, ξ)`: clamps to the upper bounding
hyperplane `H(u, α + ξ)` when `α + ξ < ⟪u, x⟫_ℝ`, to the lower bounding hyperplane `H(u, α - ξ)`
when `⟪u, x⟫_ℝ < α - ξ`, and returns `x` when `x` already lies in the stripe. -/
def projStripe (u : X) (α ξ : ℝ) (x : X) : X :=
  if α + ξ < ⟪u, x⟫_ℝ then projHyperplane u (α + ξ) x
  else if ⟪u, x⟫_ℝ < α - ξ then projHyperplane u (α - ξ) x
  else x

/-- Definitional characterization of `ReSeSOp.projStripe`. -/
theorem projStripe_def (u : X) (α ξ : ℝ) (x : X) :
    projStripe u α ξ x =
      if α + ξ < ⟪u, x⟫_ℝ then projHyperplane u (α + ξ) x
      else if ⟪u, x⟫_ℝ < α - ξ then projHyperplane u (α - ξ) x
      else x :=
  rfl

/-- Above the stripe (`α + ξ < ⟪u, x⟫_ℝ`), `projStripe` equals projection onto the upper bounding
hyperplane. -/
theorem projStripe_eq_upper_of_lt {u : X} {α ξ : ℝ} {x : X} (hx : α + ξ < ⟪u, x⟫_ℝ) :
    projStripe u α ξ x = projHyperplane u (α + ξ) x := by
  rw [projStripe_def]
  split_ifs
  rfl

/-- For `0 ≤ ξ` and `α + ξ ≤ ⟪u, x⟫_ℝ`, `projStripe` equals projection onto the upper bounding
hyperplane. -/
theorem projStripe_eq_upper_of_le {u : X} {α ξ : ℝ} (hξ : 0 ≤ ξ) {x : X}
    (hx : α + ξ ≤ ⟪u, x⟫_ℝ) :
    projStripe u α ξ x = projHyperplane u (α + ξ) x := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact projStripe_eq_upper_of_lt hlt
  · rw [projStripe_def]
    split_ifs
    · rfl
    · linarith
    · exact (projHyperplane_of_mem (mem_hyperplane_iff.mpr heq.symm)).symm

/-- For `0 ≤ ξ` and `⟪u, x⟫_ℝ < α - ξ`, `projStripe` equals projection onto the lower bounding
hyperplane. -/
theorem projStripe_eq_lower_of_lt {u : X} {α ξ : ℝ} (hξ : 0 ≤ ξ) {x : X}
    (hx : ⟪u, x⟫_ℝ < α - ξ) :
    projStripe u α ξ x = projHyperplane u (α - ξ) x := by
  rw [projStripe_def]
  split_ifs
  · linarith
  · rfl

/-- For `0 ≤ ξ` and `⟪u, x⟫_ℝ ≤ α - ξ`, `projStripe` equals projection onto the lower bounding
hyperplane. -/
theorem projStripe_eq_lower_of_le {u : X} {α ξ : ℝ} (hξ : 0 ≤ ξ) {x : X}
    (hx : ⟪u, x⟫_ℝ ≤ α - ξ) :
    projStripe u α ξ x = projHyperplane u (α - ξ) x := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact projStripe_eq_lower_of_lt hξ hlt
  · rw [projStripe_def]
    split_ifs
    · linarith
    · rfl
    · exact (projHyperplane_of_mem (mem_hyperplane_iff.mpr heq)).symm

/-- Any point inside `stripe u α ξ` is fixed by `projStripe u α ξ`. -/
theorem projStripe_eq_self_of_mem {u : X} {α ξ : ℝ} {x : X} (hx : x ∈ stripe u α ξ) :
    projStripe u α ξ x = x := by
  have habs := abs_sub_le_iff.mp (mem_stripe_iff.mp hx)
  rw [projStripe_def]
  split_ifs
  · linarith
  · linarith
  · rfl

/-- Projecting onto a zero-width stripe coincides with projecting onto the central hyperplane. -/
theorem projStripe_zero (u : X) (α : ℝ) (x : X) :
    projStripe u α 0 x = projHyperplane u α x := by
  rw [projStripe_def, add_zero, sub_zero]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have heq : ⟪u, x⟫_ℝ = α := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    exact (projHyperplane_of_mem (mem_hyperplane_iff.mpr heq)).symm

/-- When `u ≠ 0` and `0 ≤ ξ`, `projStripe u α ξ x` always belongs to `stripe u α ξ`. -/
theorem projStripe_mem_stripe {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ) (x : X) :
    projStripe u α ξ x ∈ stripe u α ξ := by
  rw [projStripe_def]
  split_ifs with h1 h2
  · exact upperBoundingHyperplane_subset_stripe hξ (projHyperplane_mem_hyperplane hu (α + ξ) x)
  · exact lowerBoundingHyperplane_subset_stripe hξ (projHyperplane_mem_hyperplane hu (α - ξ) x)
  · rw [mem_stripe_iff]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- When `u ≠ 0` and `0 ≤ ξ`, a point is fixed by `projStripe u α ξ` iff it belongs to
`stripe u α ξ`. -/
theorem projStripe_eq_self_iff {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ) {x : X} :
    projStripe u α ξ x = x ↔ x ∈ stripe u α ξ := by
  refine ⟨fun h ↦ ?_, projStripe_eq_self_of_mem⟩
  rw [← h]
  exact projStripe_mem_stripe hu hξ x

/-- Stripe projection is idempotent when `u ≠ 0` and `0 ≤ ξ`. -/
theorem projStripe_idem {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ) (x : X) :
    projStripe u α ξ (projStripe u α ξ x) = projStripe u α ξ x :=
  projStripe_eq_self_of_mem (projStripe_mem_stripe hu hξ x)

/-- Variational inequality characterizing the metric projection onto `stripe u α ξ`: for `u ≠ 0`
and `z ∈ stripe u α ξ`, `⟪x - projStripe u α ξ x, z - projStripe u α ξ x⟫_ℝ ≤ 0`. -/
theorem inner_sub_projStripe_le_zero {u : X} (hu : u ≠ 0) {α ξ : ℝ} (x : X)
    {z : X} (hz : z ∈ stripe u α ξ) :
    ⟪x - projStripe u α ξ x, z - projStripe u α ξ x⟫_ℝ ≤ 0 := by
  have hz_bnd := abs_sub_le_iff.mp (mem_stripe_iff.mp hz)
  rw [projStripe_def]
  split_ifs with h1 h2
  · have hp := mem_hyperplane_iff.mp (projHyperplane_mem_hyperplane hu (α + ξ) x)
    have hdiff : x - projHyperplane u (α + ξ) x = ((⟪u, x⟫_ℝ - (α + ξ)) / ‖u‖ ^ 2) • u := by
      rw [projHyperplane_apply, sub_sub_cancel]
    rw [hdiff, real_inner_smul_left, inner_sub_right, hp]
    have hcoeff : 0 < (⟪u, x⟫_ℝ - (α + ξ)) / ‖u‖ ^ 2 :=
      div_pos (sub_pos.mpr h1) (pow_pos (norm_pos_iff.mpr hu) 2)
    have hinner : ⟪u, z⟫_ℝ - (α + ξ) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff.le hinner
  · have hp := mem_hyperplane_iff.mp (projHyperplane_mem_hyperplane hu (α - ξ) x)
    have hdiff : x - projHyperplane u (α - ξ) x = ((⟪u, x⟫_ℝ - (α - ξ)) / ‖u‖ ^ 2) • u := by
      rw [projHyperplane_apply, sub_sub_cancel]
    rw [hdiff, real_inner_smul_left, inner_sub_right, hp]
    have hcoeff : (⟪u, x⟫_ℝ - (α - ξ)) / ‖u‖ ^ 2 < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr h2) (pow_pos (norm_pos_iff.mpr hu) 2)
    have hinner : 0 ≤ ⟪u, z⟫_ℝ - (α - ξ) := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff.le hinner
  · simp

/-- Fejér monotonicity in squared norm for `projStripe`: when `u ≠ 0` and
`z ∈ stripe u α ξ`,
`‖projStripe u α ξ x - z‖ ^ 2 + ‖projStripe u α ξ x - x‖ ^ 2 ≤ ‖x - z‖ ^ 2`. -/
theorem projStripe_fejer_sq {u : X} (hu : u ≠ 0) {α ξ : ℝ} (x : X)
    {z : X} (hz : z ∈ stripe u α ξ) :
    ‖projStripe u α ξ x - z‖ ^ 2 + ‖projStripe u α ξ x - x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  have hsplit : x - z = (x - projStripe u α ξ x) - (z - projStripe u α ξ x) := by abel
  have hvar := inner_sub_projStripe_le_zero hu x hz
  conv_rhs => rw [hsplit, norm_sub_sq_real]
  rw [norm_sub_rev (projStripe u α ξ x) x, norm_sub_rev (projStripe u α ξ x) z]
  linarith

/-- Metric projection minimality for `projStripe`: when `u ≠ 0` and `z ∈ stripe u α ξ`,
`‖x - projStripe u α ξ x‖ ≤ ‖x - z‖`. -/
theorem projStripe_metric_minimal {u : X} (hu : u ≠ 0) {α ξ : ℝ} (x : X)
    {z : X} (hz : z ∈ stripe u α ξ) :
    ‖x - projStripe u α ξ x‖ ≤ ‖x - z‖ := by
  have hfej := projStripe_fejer_sq hu x hz
  have hsq : ‖x - projStripe u α ξ x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [norm_sub_rev (projStripe u α ξ x) x] at hfej
    linarith [sq_nonneg ‖projStripe u α ξ x - z‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Strict metric projection uniqueness for `projStripe`: when `u ≠ 0`, `z ∈ stripe u α ξ`,
and `z ≠ projStripe u α ξ x`, `‖x - projStripe u α ξ x‖ < ‖x - z‖`. -/
theorem projStripe_metric_strict {u : X} (hu : u ≠ 0) {α ξ : ℝ} (x : X)
    {z : X} (hz : z ∈ stripe u α ξ) (hne : z ≠ projStripe u α ξ x) :
    ‖x - projStripe u α ξ x‖ < ‖x - z‖ := by
  have hfej := projStripe_fejer_sq hu x hz
  have hpos : 0 < ‖projStripe u α ξ x - z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hsq : ‖x - projStripe u α ξ x‖ ^ 2 < ‖x - z‖ ^ 2 := by
    rw [norm_sub_rev (projStripe u α ξ x) x] at hfej
    linarith
  nlinarith [norm_nonneg (x - projStripe u α ξ x), norm_nonneg (x - z)]

/-- Distance from `x` to `projStripe u α ξ x` equals `Metric.infDist x (stripe u α ξ)` when
`u ≠ 0` and `0 ≤ ξ`. -/
theorem dist_projStripe_eq_infDist {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ) (x : X) :
    dist x (projStripe u α ξ x) = Metric.infDist x (stripe u α ξ) := by
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem (projStripe_mem_stripe hu hξ x))
  rw [Metric.le_infDist (stripe_nonempty hu hξ)]
  intro z hz
  simpa only [dist_eq_norm] using projStripe_metric_minimal hu x hz

/-- Closed-form distance from `x` to `stripe u α ξ` when `u ≠ 0` and `0 ≤ ξ`:
`Metric.infDist x (stripe u α ξ) = max 0 (|⟪u, x⟫_ℝ - α| - ξ) / ‖u‖`. -/
theorem infDist_stripe_eq {u : X} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ) (x : X) :
    Metric.infDist x (stripe u α ξ) = max 0 (|⟪u, x⟫_ℝ - α| - ξ) / ‖u‖ := by
  rw [← dist_projStripe_eq_infDist hu hξ x, dist_eq_norm, projStripe_def]
  split_ifs with h1 h2
  · rw [norm_sub_projHyperplane hu]
    have hpos : 0 < ⟪u, x⟫_ℝ - (α + ξ) := sub_pos.mpr h1
    have hge : 0 ≤ ⟪u, x⟫_ℝ - α := by linarith
    rw [abs_of_pos hpos, abs_of_nonneg hge, show ⟪u, x⟫_ℝ - α - ξ = ⟪u, x⟫_ℝ - (α + ξ) by ring,
      max_eq_right hpos.le]
  · rw [norm_sub_projHyperplane hu]
    have hneg : ⟪u, x⟫_ℝ - (α - ξ) < 0 := sub_neg.mpr h2
    have hle : ⟪u, x⟫_ℝ - α ≤ 0 := by linarith
    rw [abs_of_neg hneg, abs_of_nonpos hle,
      show -(⟪u, x⟫_ℝ - α) - ξ = -(⟪u, x⟫_ℝ - (α - ξ)) by ring,
      max_eq_right (neg_pos.mpr hneg).le]
  · rw [sub_self, norm_zero]
    have hle : |⟪u, x⟫_ℝ - α| ≤ ξ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [max_eq_left (sub_nonpos.mpr hle), zero_div]

end StripeProjection

/-! ### Exact SESOP hyperplane intersections and iteration step -/

section ExactSESOP

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Every solution of `A s = y` lies in the hyperplane `H(A.adjoint w, ⟪w, y⟫_ℝ)` for any
`w ∈ Y`. -/
theorem solutionSet_subset_hyperplane (A : X →L[ℝ] Y) (y w : Y) :
    solutionSet A y ⊆ hyperplane (A.adjoint w) ⟪w, y⟫_ℝ := by
  intro s hs
  rw [mem_hyperplane_iff, ContinuousLinearMap.adjoint_inner_left, mem_solutionSet_iff.mp hs]

/-- Intersection of hyperplanes `H_k = ⋂ j, H(A.adjoint (w j), ⟪w j, y⟫_ℝ)` used in a SESOP
iteration step with search directions `A.adjoint (w j)`. -/
def hyperplaneIntersection (A : X →L[ℝ] Y) (y : Y) {J : Type*} (w : J → Y) : Set X :=
  ⋂ j, hyperplane (A.adjoint (w j)) ⟪w j, y⟫_ℝ

/-- Definitional characterization of `ReSeSOp.hyperplaneIntersection`. -/
theorem hyperplaneIntersection_def (A : X →L[ℝ] Y) (y : Y) {J : Type*} (w : J → Y) :
    hyperplaneIntersection A y w = ⋂ j, hyperplane (A.adjoint (w j)) ⟪w j, y⟫_ℝ :=
  rfl

@[simp, grind =]
theorem mem_hyperplaneIntersection_iff {A : X →L[ℝ] Y} {y : Y} {J : Type*} {w : J → Y} {s : X} :
    s ∈ hyperplaneIntersection A y w ↔ ∀ j, ⟪A.adjoint (w j), s⟫_ℝ = ⟪w j, y⟫_ℝ := by
  simp [hyperplaneIntersection_def]

/-- The exact solution set `solutionSet A y` is contained in `hyperplaneIntersection A y w` for
every family `w : J → Y`. -/
theorem solutionSet_subset_hyperplaneIntersection (A : X →L[ℝ] Y) (y : Y) {J : Type*}
    (w : J → Y) :
    solutionSet A y ⊆ hyperplaneIntersection A y w :=
  subset_iInter fun j ↦ solutionSet_subset_hyperplane A y (w j)

/-- The hyperplane intersection `hyperplaneIntersection A y w` is closed. -/
theorem isClosed_hyperplaneIntersection (A : X →L[ℝ] Y) (y : Y) {J : Type*} (w : J → Y) :
    IsClosed (hyperplaneIntersection A y w) :=
  isClosed_iInter fun j ↦ isClosed_hyperplane (A.adjoint (w j)) ⟪w j, y⟫_ℝ

/-- The hyperplane intersection `hyperplaneIntersection A y w` is convex. -/
theorem convex_hyperplaneIntersection (A : X →L[ℝ] Y) (y : Y) {J : Type*} (w : J → Y) :
    Convex ℝ (hyperplaneIntersection A y w) :=
  convex_iInter fun j ↦ convex_hyperplane (A.adjoint (w j)) ⟪w j, y⟫_ℝ

/-- The closed direction submodule `{d : X | ∀ j, ⟪A.adjoint (w j), d⟫_ℝ = 0}` parallel to
`hyperplaneIntersection A y w`. -/
def hyperplaneIntersectionDir (A : X →L[ℝ] Y) {J : Type*} (w : J → Y) : Submodule ℝ X where
  carrier := {d : X | ∀ j, ⟪A.adjoint (w j), d⟫_ℝ = 0}
  add_mem' ha hb j := by simp only [inner_add_right, ha j, hb j, add_zero]
  zero_mem' j := inner_zero_right _
  smul_mem' c x hx j := by simp only [real_inner_smul_right, hx j, mul_zero]

@[simp, grind =]
theorem mem_hyperplaneIntersectionDir_iff {A : X →L[ℝ] Y} {J : Type*} {w : J → Y} {d : X} :
    d ∈ hyperplaneIntersectionDir A w ↔ ∀ j, ⟪A.adjoint (w j), d⟫_ℝ = 0 :=
  Iff.rfl

/-- The direction submodule `hyperplaneIntersectionDir A w` is closed in `X`. -/
theorem isClosed_hyperplaneIntersectionDir (A : X →L[ℝ] Y) {J : Type*} (w : J → Y) :
    IsClosed (hyperplaneIntersectionDir A w : Set X) := by
  have heq : (hyperplaneIntersectionDir A w : Set X) =
      ⋂ j, hyperplane (A.adjoint (w j)) 0 := by
    ext d
    simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_hyperplane (A.adjoint (w j)) 0

/-- Complete-space orthogonal projection instance for `hyperplaneIntersectionDir A w`. -/
instance instHasOrthogonalProjectionHyperplaneIntersectionDir (A : X →L[ℝ] Y) {J : Type*}
    (w : J → Y) :
    (hyperplaneIntersectionDir A w).HasOrthogonalProjection :=
  have : CompleteSpace (hyperplaneIntersectionDir A w) :=
    (isClosed_hyperplaneIntersectionDir A w).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Shifting a point `z₀ ∈ hyperplaneIntersection A y w` by an element of
`hyperplaneIntersectionDir A w` remains in `hyperplaneIntersection A y w`, and conversely. -/
theorem add_mem_hyperplaneIntersection_iff {A : X →L[ℝ] Y} {y : Y} {J : Type*} {w : J → Y}
    {z₀ : X} (hz₀ : z₀ ∈ hyperplaneIntersection A y w) (d : X) :
    z₀ + d ∈ hyperplaneIntersection A y w ↔ d ∈ hyperplaneIntersectionDir A w := by
  rw [mem_hyperplaneIntersection_iff] at hz₀
  simp only [mem_hyperplaneIntersection_iff, mem_hyperplaneIntersectionDir_iff, inner_add_right,
    hz₀]
  exact forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Metric projection `z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀)` onto a
nonempty hyperplane intersection lies in `hyperplaneIntersection A y w`. -/
theorem add_starProjection_mem_hyperplaneIntersection {A : X →L[ℝ] Y} {y : Y} {J : Type*}
    {w : J → Y} {z₀ : X} (hz₀ : z₀ ∈ hyperplaneIntersection A y w) (x : X) :
    z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀) ∈
      hyperplaneIntersection A y w :=
  (add_mem_hyperplaneIntersection_iff hz₀ _).mpr (Submodule.starProjection_apply_mem _ _)

/-- Pythagorean identity for the metric projection `v = z₀ + P(x - z₀)` onto
`hyperplaneIntersection A y w`: for every `z ∈ hyperplaneIntersection A y w`,
`‖v - z‖ ^ 2 + ‖v - x‖ ^ 2 = ‖x - z‖ ^ 2`. -/
theorem norm_sub_sq_add_starProjection_hyperplaneIntersection {A : X →L[ℝ] Y} {y : Y}
    {J : Type*} {w : J → Y} {z₀ : X} (hz₀ : z₀ ∈ hyperplaneIntersection A y w) (x : X)
    {z : X} (hz : z ∈ hyperplaneIntersection A y w) :
    ‖z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀) - z‖ ^ 2 +
        ‖z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀) - x‖ ^ 2 =
      ‖x - z‖ ^ 2 := by
  set P := (hyperplaneIntersectionDir A w).starProjection
  have hv_mem : P (x - z₀) - (z - z₀) ∈ hyperplaneIntersectionDir A w :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
      ((add_mem_hyperplaneIntersection_iff hz₀ (z - z₀)).mp (by simpa [add_sub_cancel] using hz))
  have horth : ⟪(x - z₀) - P (x - z₀), P (x - z₀) - (z - z₀)⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (x - z₀) _ hv_mem
  have h1 : z₀ + P (x - z₀) - z = P (x - z₀) - (z - z₀) := by abel
  have h2 : x - (z₀ + P (x - z₀)) = (x - z₀) - P (x - z₀) := by abel
  have hsplit : x - z = (x - (z₀ + P (x - z₀))) + (z₀ + P (x - z₀) - z) := by abel
  rw [hsplit, norm_add_sq_real, h2, h1, horth, mul_zero, add_zero,
    norm_sub_rev (z₀ + P (x - z₀)) x, ← h2, add_comm]

/-- Existence and uniqueness of the metric projection onto a nonempty hyperplane intersection
`hyperplaneIntersection A y w` in a Hilbert space `X`. -/
theorem existsUnique_norm_eq_iInf_hyperplaneIntersection {A : X →L[ℝ] Y} {y : Y} {J : Type*}
    {w : J → Y} (hne : (hyperplaneIntersection A y w).Nonempty) (x : X) :
    ∃! v : X, v ∈ hyperplaneIntersection A y w ∧
      ‖x - v‖ = ⨅ z : hyperplaneIntersection A y w, ‖x - z‖ := by
  have hconv := convex_hyperplaneIntersection A y w
  obtain ⟨v, hv, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_hyperplaneIntersection A y w).isComplete hconv x
  refine ⟨v, ⟨hv, hv_min⟩, fun v' ⟨hv', hv'_min⟩ ↦ ?_⟩
  set δ := ⨅ z : hyperplaneIntersection A y w, ‖x - z‖
  have hmid_mem : ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v') ∈ hyperplaneIntersection A y w :=
    hconv hv hv' (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : δ ≤ ‖x - ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v')‖ :=
    ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      (⟨(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v', hmid_mem⟩ : hyperplaneIntersection A y w)
  have hsum : (x - v) + (x - v') = (2 : ℝ) • (x - ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v')) := by
    rw [smul_sub, smul_add, smul_smul, smul_smul]
    norm_num
    rw [two_smul]
    abel
  have hsum_ge : 2 * δ ≤ ‖(x - v) + (x - v')‖ := by
    rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hδ_nonneg : 0 ≤ δ := by
    rw [← hv_min]
    exact norm_nonneg _
  have hsum_sq : (2 * δ) ^ 2 ≤ ‖(x - v) + (x - v')‖ ^ 2 :=
    sq_le_sq₀ (mul_nonneg (by norm_num) hδ_nonneg) (norm_nonneg _) |>.mpr hsum_ge
  have hpara : ‖(x - v) + (x - v')‖ ^ 2 + ‖(x - v) - (x - v')‖ ^ 2 =
      2 * (‖x - v‖ ^ 2 + ‖x - v'‖ ^ 2) :=
    parallelogram_law_with_norm ℝ (x - v) (x - v')
  have hdiff_zero : ‖(x - v) - (x - v')‖ ^ 2 = 0 := by
    have hle : ‖(x - v) - (x - v')‖ ^ 2 ≤ 0 := by
      rw [hv_min, hv'_min] at hpara
      linarith
    exact le_antisymm hle (sq_nonneg _)
  have hsub_eq : (x - v) - (x - v') = v' - v := by abel
  rw [hsub_eq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hdiff_zero
  exact hdiff_zero

/-- The star-projection formula `z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀)`
achieves the infimum distance to `hyperplaneIntersection A y w`. -/
theorem dist_add_starProjection_eq_infDist_hyperplaneIntersection {A : X →L[ℝ] Y} {y : Y}
    {J : Type*} {w : J → Y} {z₀ : X} (hz₀ : z₀ ∈ hyperplaneIntersection A y w) (x : X) :
    dist x (z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀)) =
      Metric.infDist x (hyperplaneIntersection A y w) := by
  set v := z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀)
  refine le_antisymm ?_
    (Metric.infDist_le_dist_of_mem (add_starProjection_mem_hyperplaneIntersection hz₀ x))
  rw [Metric.le_infDist ⟨z₀, hz₀⟩]
  intro z hz
  have hpyth := norm_sub_sq_add_starProjection_hyperplaneIntersection hz₀ x hz
  have hsq : ‖x - v‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [norm_sub_rev v x] at hpyth
    linarith [sq_nonneg ‖v - z‖]
  simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Any metric projection onto `hyperplaneIntersection A y w` coincides with the affine
star-projection `z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀)` for every base
point `z₀ ∈ hyperplaneIntersection A y w`. -/
theorem eq_add_starProjection_of_norm_eq_iInf_hyperplaneIntersection {A : X →L[ℝ] Y} {y : Y}
    {J : Type*} {w : J → Y} {z₀ : X} (hz₀ : z₀ ∈ hyperplaneIntersection A y w) {x v : X}
    (hv : v ∈ hyperplaneIntersection A y w)
    (hv_min : ‖x - v‖ = ⨅ z : hyperplaneIntersection A y w, ‖x - z‖) :
    v = z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀) := by
  set v₀ := z₀ + (hyperplaneIntersectionDir A w).starProjection (x - z₀)
  have hv₀_mem : v₀ ∈ hyperplaneIntersection A y w :=
    add_starProjection_mem_hyperplaneIntersection hz₀ x
  have hv₀_min : ‖x - v₀‖ = ⨅ z : hyperplaneIntersection A y w, ‖x - z‖ := by
    have hdist := dist_add_starProjection_eq_infDist_hyperplaneIntersection hz₀ x
    simpa only [dist_eq_norm, Metric.infDist_eq_iInf] using hdist
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_norm_eq_iInf_hyperplaneIntersection ⟨z₀, hz₀⟩ x
  exact (hu_uniq v ⟨hv, hv_min⟩).trans (hu_uniq v₀ ⟨hv₀_mem, hv₀_min⟩).symm

/-- Single-direction exact SESOP iteration step (`\eqref{eq:sesop2}`): projects `s` onto the
hyperplane `H(A.adjoint w, ⟪w, y⟫_ℝ)`. -/
def sesopStep (A : X →L[ℝ] Y) (y w : Y) (s : X) : X :=
  projHyperplane (A.adjoint w) ⟪w, y⟫_ℝ s

/-- Definitional characterization of `ReSeSOp.sesopStep`. -/
theorem sesopStep_def (A : X →L[ℝ] Y) (y w : Y) :
    sesopStep A y w = fun s ↦ projHyperplane (A.adjoint w) ⟪w, y⟫_ℝ s :=
  rfl

@[simp, grind =]
theorem sesopStep_apply (A : X →L[ℝ] Y) (y w : Y) (s : X) :
    sesopStep A y w s = projHyperplane (A.adjoint w) ⟪w, y⟫_ℝ s :=
  rfl

/-- When `A.adjoint w ≠ 0`, `sesopStep A y w s` lies in `hyperplane (A.adjoint w) ⟪w, y⟫_ℝ`. -/
theorem sesopStep_mem_hyperplane {A : X →L[ℝ] Y} {y w : Y} (hw : A.adjoint w ≠ 0) (s : X) :
    sesopStep A y w s ∈ hyperplane (A.adjoint w) ⟪w, y⟫_ℝ :=
  projHyperplane_mem_hyperplane hw ⟪w, y⟫_ℝ s

/-- Fejér monotonicity (Pythagorean inequality) for `sesopStep`: for every exact solution
`s_star ∈ solutionSet A y`,
`‖sesopStep A y w s - s_star‖ ^ 2 + ‖sesopStep A y w s - s‖ ^ 2 ≤ ‖s - s_star‖ ^ 2`. -/
theorem sesopStep_fejer_sq (A : X →L[ℝ] Y) (y w : Y) (s : X) {s_star : X}
    (hs_star : s_star ∈ solutionSet A y) :
    ‖sesopStep A y w s - s_star‖ ^ 2 + ‖sesopStep A y w s - s‖ ^ 2 ≤ ‖s - s_star‖ ^ 2 := by
  rcases eq_or_ne (A.adjoint w) 0 with hw0 | hwne
  · simp [sesopStep_apply, hw0]
  · have hmem := solutionSet_subset_hyperplane A y w hs_star
    exact (norm_sub_sq_projHyperplane hwne s hmem).le

/-- Strict squared-distance decrease for `sesopStep` whenever `s` is outside the hyperplane
`H(A.adjoint w, ⟪w, y⟫_ℝ)`. -/
theorem sesopStep_norm_sub_sq_lt {A : X →L[ℝ] Y} {y w : Y} {s s_star : X}
    (hs_star : s_star ∈ solutionSet A y) (hs : s ∉ hyperplane (A.adjoint w) ⟪w, y⟫_ℝ) :
    ‖sesopStep A y w s - s_star‖ ^ 2 < ‖s - s_star‖ ^ 2 := by
  have hwne : A.adjoint w ≠ 0 := by
    intro hw0
    apply hs
    have hmem := mem_hyperplane_iff.mp (solutionSet_subset_hyperplane A y w hs_star)
    rw [hw0, inner_zero_left] at hmem
    rw [mem_hyperplane_iff, hw0, inner_zero_left, hmem]
  have hne : sesopStep A y w s ≠ s := fun heq ↦
    hs (heq ▸ sesopStep_mem_hyperplane hwne s)
  have hpos : 0 < ‖sesopStep A y w s - s‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith [sesopStep_fejer_sq A y w s hs_star]

end ExactSESOP

/-! ### Inexact/noisy ReSeSOp with stripes -/

section InexactReSeSOp

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- For an inexact operator `A_eta` (`‖A - A_eta‖ ≤ η`, `0 ≤ η`) and noisy data `y_delta`
(`‖y - y_delta‖ ≤ δ`), the bounded solution set `bddSolutionSet A y ρ` is contained in
the stripe `H((A_eta)^* w, ⟪w, y_delta⟫_ℝ, (δ + η * ρ) * ‖w‖)` for every `w ∈ Y`. -/
theorem bddSolutionSet_subset_stripe {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hη : 0 ≤ η) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    (w : Y) :
    bddSolutionSet A y ρ ⊆
      stripe (A_eta.adjoint w) ⟪w, y_delta⟫_ℝ ((δ + η * ρ) * ‖w‖) := by
  intro z hz
  rw [mem_stripe_iff, ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right]
  have hcs : |⟪w, A_eta z - y_delta⟫_ℝ| ≤ ‖w‖ * ‖A_eta z - y_delta‖ := abs_real_inner_le_norm _ _
  have hres := norm_inexact_apply_sub_le hη hA hy hz
  calc |⟪w, A_eta z - y_delta⟫_ℝ| ≤ ‖w‖ * ‖A_eta z - y_delta‖ := hcs
    _ ≤ ‖w‖ * (η * ρ + δ) := mul_le_mul_of_nonneg_left hres (norm_nonneg w)
    _ = (δ + η * ρ) * ‖w‖ := by ring

/-- Single-direction inexact ReSeSOp step (`\eqref{eq:ReSeSOp1suchr}`): projects `s` onto the
upper bounding hyperplane `H((A_eta)^* w, ⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖)`. -/
def resesopStep (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (w : Y) (s : X) : X :=
  projHyperplane (A_eta.adjoint w) (⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖) s

/-- Definitional characterization of `ReSeSOp.resesopStep`. -/
theorem resesopStep_def (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (w : Y) :
    resesopStep A_eta y_delta δ η ρ w =
      fun s ↦ projHyperplane (A_eta.adjoint w) (⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖) s :=
  rfl

@[simp, grind =]
theorem resesopStep_apply (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (w : Y) (s : X) :
    resesopStep A_eta y_delta δ η ρ w s =
      projHyperplane (A_eta.adjoint w) (⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖) s :=
  rfl

/-- Simplified inexact ReSeSOp step (`\eqref{eq:projection_simplified}`) using the residual
direction `w = A_eta s - y_delta` and `u = (A_eta)^* w`:
`s - (‖w‖ * (‖w‖ - (δ + η * ρ)) / ‖u‖ ^ 2) • u`. -/
def resesopSimplifiedStep (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (s : X) : X :=
  let w := A_eta s - y_delta
  let u := A_eta.adjoint w
  s - ((‖w‖ * (‖w‖ - (δ + η * ρ))) / ‖u‖ ^ 2) • u

/-- Definitional characterization of `ReSeSOp.resesopSimplifiedStep`. -/
theorem resesopSimplifiedStep_def (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) :
    resesopSimplifiedStep A_eta y_delta δ η ρ = fun s ↦
      s - ((‖A_eta s - y_delta‖ * (‖A_eta s - y_delta‖ - (δ + η * ρ))) /
        ‖A_eta.adjoint (A_eta s - y_delta)‖ ^ 2) • A_eta.adjoint (A_eta s - y_delta) :=
  rfl

@[simp, grind =]
theorem resesopSimplifiedStep_apply (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (s : X) :
    resesopSimplifiedStep A_eta y_delta δ η ρ s =
      s - ((‖A_eta s - y_delta‖ * (‖A_eta s - y_delta‖ - (δ + η * ρ))) /
        ‖A_eta.adjoint (A_eta s - y_delta)‖ ^ 2) • A_eta.adjoint (A_eta s - y_delta) :=
  rfl

/-- Substituting `w = A_eta s - y_delta` turns `resesopStep` (`\eqref{eq:ReSeSOp1suchr}`) into
`resesopSimplifiedStep` (`\eqref{eq:projection_simplified}`). -/
theorem resesopStep_eq_simplified (A_eta : X →L[ℝ] Y) (y_delta : Y) (δ η ρ : ℝ) (s : X) :
    resesopStep A_eta y_delta δ η ρ (A_eta s - y_delta) s =
      resesopSimplifiedStep A_eta y_delta δ η ρ s := by
  set w := A_eta s - y_delta
  have hnum : ⟪A_eta.adjoint w, s⟫_ℝ - (⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖) =
      ‖w‖ * (‖w‖ - (δ + η * ρ)) := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    calc ⟪w, A_eta s⟫_ℝ - (⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖) =
          ⟪w, A_eta s - y_delta⟫_ℝ - (δ + η * ρ) * ‖w‖ := by rw [inner_sub_right]; ring
      _ = ‖w‖ ^ 2 - (δ + η * ρ) * ‖w‖ := by rw [real_inner_self_eq_norm_sq]
      _ = ‖w‖ * (‖w‖ - (δ + η * ρ)) := by ring
  rw [resesopStep_apply, projHyperplane_apply, hnum, resesopSimplifiedStep_apply]

/-- Outside the upper side of the stripe
(`⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖ < ⟪A_eta.adjoint w, s⟫_ℝ`), `resesopStep` coincides with the
metric projection onto the stripe. -/
theorem resesopStep_eq_projStripe {A_eta : X →L[ℝ] Y} {y_delta : Y} {δ η ρ : ℝ} {w : Y} {s : X}
    (hs : ⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖ < ⟪A_eta.adjoint w, s⟫_ℝ) :
    resesopStep A_eta y_delta δ η ρ w s =
      projStripe (A_eta.adjoint w) ⟪w, y_delta⟫_ℝ ((δ + η * ρ) * ‖w‖) s :=
  (projStripe_eq_upper_of_lt hs).symm

/-- For the residual direction `w = A_eta s - y_delta`, whenever `δ + η * ρ < ‖A_eta s - y_delta‖`,
`resesopSimplifiedStep` equals the metric projection onto the associated stripe. -/
theorem resesopSimplifiedStep_eq_projStripe {A_eta : X →L[ℝ] Y} {y_delta : Y} {δ η ρ : ℝ} {s : X}
    (hs : δ + η * ρ < ‖A_eta s - y_delta‖) :
    resesopSimplifiedStep A_eta y_delta δ η ρ s =
      projStripe (A_eta.adjoint (A_eta s - y_delta)) ⟪A_eta s - y_delta, y_delta⟫_ℝ
        ((δ + η * ρ) * ‖A_eta s - y_delta‖) s := by
  set w := A_eta s - y_delta
  by_cases hw0 : w = 0
  · simp [resesopSimplifiedStep_apply, projStripe_def, w, hw0]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hlt : ⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖ < ⟪A_eta.adjoint w, s⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hsq : ⟪w, A_eta s⟫_ℝ = ⟪w, y_delta⟫_ℝ + ‖w‖ ^ 2 := by
        have h : ⟪w, A_eta s - y_delta⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
        rw [inner_sub_right] at h
        linarith
      have hmul : (δ + η * ρ) * ‖w‖ < ‖w‖ ^ 2 := by
        rw [sq]
        exact mul_lt_mul_of_pos_right hs hw_pos
      linarith
    rw [← resesopStep_eq_simplified, resesopStep_eq_projStripe hlt]

/-- Whenever `z ∈ bddSolutionSet A y ρ` and `δ + η * ρ < ‖A_eta s - y_delta‖` (with `0 < ρ`,
`0 ≤ η`, `0 ≤ δ`, `‖A - A_eta‖ ≤ η`, `‖y - y_delta‖ ≤ δ`), the adjoint residual search direction
`A_eta.adjoint (A_eta s - y_delta)` is necessarily nonzero. -/
theorem adjoint_residual_ne_zero {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    {s z : X} (hs : δ + η * ρ < ‖A_eta s - y_delta‖) (hz : z ∈ bddSolutionSet A y ρ) :
    A_eta.adjoint (A_eta s - y_delta) ≠ 0 := by
  intro hadj
  set w := A_eta s - y_delta
  have hnonneg : 0 ≤ δ + η * ρ := by positivity
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hnonneg hs
  have hdiff_inner : ⟪w, A_eta s - A_eta z⟫_ℝ = 0 := by
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, hadj, inner_zero_left]
  have hw_eq : ‖w‖ ^ 2 = ⟪w, A_eta z - y_delta⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq w]
    have hsplit : w = (A_eta s - A_eta z) + (A_eta z - y_delta) := by dsimp [w]; abel
    have hw' : ⟪w, w⟫_ℝ = ⟪w, (A_eta s - A_eta z) + (A_eta z - y_delta)⟫_ℝ := by rw [← hsplit]
    rw [hw', inner_add_right, hdiff_inner, zero_add]
  have hle : ‖w‖ ^ 2 ≤ ‖w‖ * (η * ρ + δ) := by
    rw [hw_eq]
    calc ⟪w, A_eta z - y_delta⟫_ℝ ≤ |⟪w, A_eta z - y_delta⟫_ℝ| := le_abs_self _
      _ ≤ ‖w‖ * ‖A_eta z - y_delta‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (η * ρ + δ) :=
        mul_le_mul_of_nonneg_left (norm_inexact_apply_sub_le hη hA hy hz) (norm_nonneg w)
  have hw_le : ‖w‖ ≤ δ + η * ρ := by
    have hmul : ‖w‖ * ‖w‖ ≤ ‖w‖ * (δ + η * ρ) := by
      simpa only [sq, add_comm] using hle
    exact le_of_mul_le_mul_left hmul hw_pos
  exact not_le_of_gt hs hw_le

/-- Fejér monotonicity in squared norm for `resesopStep` (`\eqref{eq:ReSeSOp1suchr}`) when `s`
lies on or above the upper bounding hyperplane:
`‖resesopStep A_eta y_delta δ η ρ w s - z‖ ^ 2 +
‖resesopStep A_eta y_delta δ η ρ w s - s‖ ^ 2 ≤ ‖s - z‖ ^ 2`. -/
theorem resesopStep_fejer_sq {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    (w : Y) {s : X} (hw : ⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖ ≤ ⟪A_eta.adjoint w, s⟫_ℝ)
    {z : X} (hz : z ∈ bddSolutionSet A y ρ) :
    ‖resesopStep A_eta y_delta δ η ρ w s - z‖ ^ 2 +
        ‖resesopStep A_eta y_delta δ η ρ w s - s‖ ^ 2 ≤
      ‖s - z‖ ^ 2 := by
  rcases eq_or_ne (A_eta.adjoint w) 0 with hadj0 | hadjne
  · simp [resesopStep_apply, hadj0]
  · have hξ : 0 ≤ (δ + η * ρ) * ‖w‖ := mul_nonneg (by positivity) (norm_nonneg w)
    have hstripe := bddSolutionSet_subset_stripe hη hA hy w hz
    rw [resesopStep_apply, ← projStripe_eq_upper_of_le hξ hw]
    exact projStripe_fejer_sq hadjne s hstripe

/-- Strict squared-distance decrease for `resesopStep` when `s` lies strictly above the upper
bounding hyperplane (`⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖ < ⟪A_eta.adjoint w, s⟫_ℝ`) and
`z ∈ bddSolutionSet A y ρ`. -/
theorem resesopStep_norm_sub_sq_lt {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    (w : Y) {s : X} (hw : ⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖ < ⟪A_eta.adjoint w, s⟫_ℝ)
    {z : X} (hz : z ∈ bddSolutionSet A y ρ) :
    ‖resesopStep A_eta y_delta δ η ρ w s - z‖ ^ 2 < ‖s - z‖ ^ 2 := by
  have hstripe := bddSolutionSet_subset_stripe hη hA hy w hz
  have hz_bnd := abs_sub_le_iff.mp (mem_stripe_iff.mp hstripe)
  have hadjne : A_eta.adjoint w ≠ 0 := by
    intro hadj0
    rw [hadj0, inner_zero_left] at hw hz_bnd
    linarith
  have hne : resesopStep A_eta y_delta δ η ρ w s ≠ s := by
    intro heq
    have hmem := mem_hyperplane_iff.mp (projHyperplane_mem_hyperplane hadjne
      (⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖) s)
    rw [← resesopStep_apply, heq] at hmem
    linarith
  have hpos : 0 < ‖resesopStep A_eta y_delta δ η ρ w s - s‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith [resesopStep_fejer_sq hρ hη hδ hA hy w hw.le hz]

private lemma residual_upper_le_of_norm_le {A_eta : X →L[ℝ] Y} {y_delta : Y} {δ η ρ : ℝ}
    {s : X} (hs : δ + η * ρ ≤ ‖A_eta s - y_delta‖) :
    ⟪A_eta s - y_delta, y_delta⟫_ℝ + (δ + η * ρ) * ‖A_eta s - y_delta‖ ≤
      ⟪A_eta.adjoint (A_eta s - y_delta), s⟫_ℝ := by
  set w := A_eta s - y_delta
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hsq : ⟪w, A_eta s⟫_ℝ = ⟪w, y_delta⟫_ℝ + ‖w‖ ^ 2 := by
    have h : ⟪w, A_eta s - y_delta⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    rw [inner_sub_right] at h
    linarith
  have hmul : (δ + η * ρ) * ‖w‖ ≤ ‖w‖ ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg w)
  linarith

/-- Fejér monotonicity in squared norm for `resesopSimplifiedStep`
(`\eqref{eq:projection_simplified}`) whenever `δ + η * ρ ≤ ‖A_eta s - y_delta‖` and
`z ∈ bddSolutionSet A y ρ`. -/
theorem resesopSimplifiedStep_fejer_sq {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    {s : X} (hs : δ + η * ρ ≤ ‖A_eta s - y_delta‖) {z : X} (hz : z ∈ bddSolutionSet A y ρ) :
    ‖resesopSimplifiedStep A_eta y_delta δ η ρ s - z‖ ^ 2 +
        ‖resesopSimplifiedStep A_eta y_delta δ η ρ s - s‖ ^ 2 ≤
      ‖s - z‖ ^ 2 := by
  rw [← resesopStep_eq_simplified]
  exact resesopStep_fejer_sq hρ hη hδ hA hy (A_eta s - y_delta)
    (residual_upper_le_of_norm_le hs) hz

/-- Fejér monotonicity in squared norm for `resesopStep` at the residual direction
`w = A_eta s - y_delta` whenever `δ + η * ρ ≤ ‖A_eta s - y_delta‖` and
`z ∈ bddSolutionSet A y ρ`. -/
theorem resesopStep_residual_fejer_sq {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    {s : X} (hs : δ + η * ρ ≤ ‖A_eta s - y_delta‖) {z : X} (hz : z ∈ bddSolutionSet A y ρ) :
    ‖resesopStep A_eta y_delta δ η ρ (A_eta s - y_delta) s - z‖ ^ 2 +
        ‖resesopStep A_eta y_delta δ η ρ (A_eta s - y_delta) s - s‖ ^ 2 ≤
      ‖s - z‖ ^ 2 := by
  rw [resesopStep_eq_simplified]
  exact resesopSimplifiedStep_fejer_sq hρ hη hδ hA hy hs hz

/-- Strict squared-distance decrease for `resesopSimplifiedStep` whenever
`δ + η * ρ < ‖A_eta s - y_delta‖` and `z ∈ bddSolutionSet A y ρ`. -/
theorem resesopSimplifiedStep_norm_sub_sq_lt {A A_eta : X →L[ℝ] Y} {y y_delta : Y} {ρ η δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hA : ‖A - A_eta‖ ≤ η) (hy : ‖y - y_delta‖ ≤ δ)
    {s z : X} (hs : δ + η * ρ < ‖A_eta s - y_delta‖) (hz : z ∈ bddSolutionSet A y ρ) :
    ‖resesopSimplifiedStep A_eta y_delta δ η ρ s - z‖ ^ 2 < ‖s - z‖ ^ 2 := by
  set w := A_eta s - y_delta
  have hnonneg : 0 ≤ δ + η * ρ := by positivity
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hnonneg hs
  have hlt : ⟪w, y_delta⟫_ℝ + (δ + η * ρ) * ‖w‖ < ⟪A_eta.adjoint w, s⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hsq : ⟪w, A_eta s⟫_ℝ = ⟪w, y_delta⟫_ℝ + ‖w‖ ^ 2 := by
      have h : ⟪w, A_eta s - y_delta⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      rw [inner_sub_right] at h
      linarith
    have hmul : (δ + η * ρ) * ‖w‖ < ‖w‖ ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right hs hw_pos
    linarith
  rw [← resesopStep_eq_simplified]
  exact resesopStep_norm_sub_sq_lt hρ hη hδ hA hy w hlt hz

end InexactReSeSOp

/-! ### Non-vacuity witness -/

section Witnesses

/-- Joint non-vacuity witness on any nontrivial real Hilbert space `X`: there exist operators
`A, A_eta : X →L[ℝ] X`, vectors `y, y_delta, s, z : X`, and strictly positive bounds `ρ, η, δ`
jointly satisfying all hypotheses of `adjoint_residual_ne_zero` and
`resesopSimplifiedStep_norm_sub_sq_lt`, yielding a nonzero search direction and strict Fejér
decrease. -/
theorem exists_nontrivial_resesop_strict_witness (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (A A_eta : X →L[ℝ] X) (y y_delta s z : X) (ρ η δ : ℝ),
      0 < ρ ∧ 0 < η ∧ 0 < δ ∧
      ‖A - A_eta‖ ≤ η ∧ ‖y - y_delta‖ ≤ δ ∧
      z ∈ bddSolutionSet A y ρ ∧
      δ + η * ρ < ‖A_eta s - y_delta‖ ∧
      A_eta.adjoint (A_eta s - y_delta) ≠ 0 ∧
      ‖resesopSimplifiedStep A_eta y_delta δ η ρ s - z‖ ^ 2 < ‖s - z‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let u : X := (‖x₀‖⁻¹ : ℝ) • x₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hx₀_pos.ne']
  let A : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let A_eta : X →L[ℝ] X := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X
  let y : X := 0
  let y_delta : X := (1 / 4 : ℝ) • u
  let s : X := (4 : ℝ) • u
  let z : X := 0
  have hA : ‖A - A_eta‖ ≤ (1 / 2 : ℝ) := by
    have hsub : A - A_eta = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X := by
      ext v
      simp only [A, A_eta, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply]
      conv_lhs =>
        lhs
        rw [← one_smul ℝ v]
      rw [← sub_smul]
      norm_num
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (ContinuousLinearMap.norm_id_le)
  have hy : ‖y - y_delta‖ ≤ (1 / 4 : ℝ) := by
    simp only [y, y_delta, zero_sub, norm_neg, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), le_rfl]
  have hz : z ∈ bddSolutionSet A y 1 := by
    simp [mem_bddSolutionSet_iff, A, y, z]
  have hs_res : (1 / 4 : ℝ) + (1 / 2 : ℝ) * 1 < ‖A_eta s - y_delta‖ := by
    have hval : A_eta s - y_delta = (7 / 4 : ℝ) • u := by
      simp only [A_eta, s, y_delta, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, ← sub_smul]
      norm_num
    rw [hval, norm_smul, hu, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨A, A_eta, y, y_delta, s, z, 1, 1 / 2, 1 / 4, one_pos, by norm_num, by norm_num,
    hA, hy, hz, hs_res,
    adjoint_residual_ne_zero one_pos (by norm_num) (by norm_num) hA hy hs_res hz,
    resesopSimplifiedStep_norm_sub_sq_lt one_pos (by norm_num) (by norm_num) hA hy hs_res hz⟩

end Witnesses

end ReSeSOp

end Papers.arxiv_2410_23061
