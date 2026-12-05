module

/- Source paper attribution (adapted work):
   Adapted from: Le Van Hien, "Some Results on the Strict Fréchet Differentiability of the Metric
   Projection Operator in Hilbert Spaces", arXiv:2403.14512 (v1),
   https://arxiv.org/abs/2403.14512. Copyright © 2024 Le Van Hien, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original author is implied.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2403_14512.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Strict Fréchet Differentiability of the Metric Projection onto Closed Balls

Formalization of Section 3 of Le Van Hien, *Some Results on the Strict Fréchet Differentiability of
the Metric Projection Operator in Hilbert Spaces* (`arXiv:2403.14512v1`):

* Closed-form metric projection onto closed balls `Metric.closedBall c r` via
  `TauCeti.projClosedBall`.
* Upward and downward radial direction cones `upwardCone` and `downwardCone` at sphere boundary
  points and their inner-product characterizations.
* Radial coefficient functional `radialCoeffCLM` and orthogonal projection complement
  `orthProjCompCLM` along a nonzero vector, with orthogonality, operator-norm, and limit properties.
* Strict Fréchet differentiability of the origin-centered ball projection `P_{rB}` on the interior
  and exterior, three-branch Gâteaux directional differentiability on the boundary sphere, and
  failure of Fréchet differentiability on the boundary sphere.
* Translation reduction (`metricProj_closedBall_eq_add_sub`) to arbitrarily centered closed balls
  `B(c, r)`, establishing strict Fréchet differentiability on the interior and exterior,
  three-branch directional differentiability on the boundary sphere (with repaired center-shifted
  branch `w = x₀ - c`), and non-Fréchet-differentiability on the boundary sphere.
* Concrete specializations for `H = ℝ` and `H = ℝ²` (`EuclideanSpace ℝ (Fin 2)`), plus the
  separating witness showing Gâteaux directional differentiability does not imply Fréchet
  differentiability.

## Main declarations

* `Papers.arxiv_2403_14512.metricProj_closedBall`, `Papers.arxiv_2403_14512.upwardCone`,
  `Papers.arxiv_2403_14512.downwardCone`, `Papers.arxiv_2403_14512.radialCoeffCLM`,
  `Papers.arxiv_2403_14512.orthProjCompCLM`.
* `Papers.arxiv_2403_14512.strictDifferentiableOn_metricProj_closedBall_zero_interior`,
  `Papers.arxiv_2403_14512.strictDifferentiableOn_metricProj_closedBall_zero_compl`,
  `Papers.arxiv_2403_14512.dirDifferentiableOn_metricProj_closedBall_zero_frontier`,
  `Papers.arxiv_2403_14512.not_differentiableAt_metricProj_closedBall_zero_of_mem_frontier`.
* `Papers.arxiv_2403_14512.metricProj_closedBall_eq_add_sub`,
  `Papers.arxiv_2403_14512.strictDifferentiableOn_metricProj_closedBall_interior`,
  `Papers.arxiv_2403_14512.strictDifferentiableOn_metricProj_closedBall_compl`,
  `Papers.arxiv_2403_14512.dirDifferentiableOn_metricProj_closedBall_frontier`,
  `Papers.arxiv_2403_14512.not_differentiableAt_metricProj_closedBall_of_mem_frontier`.
* `Papers.arxiv_2403_14512.remark24_ii_ball_projection_counterexample`,
  `Papers.arxiv_2403_14512.example35_closedBall_real`,
  `Papers.arxiv_2403_14512.example36_closedBall_euclidean2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.14512v1`):

* Section 3 setup (lines 282–313): `metricProj_closedBall`, `upwardCone`, `downwardCone`,
  `mem_upwardCone_iff_inner`, `mem_downwardCone_iff_inner`, `radialCoeffCLM`,
  `orthProjCompCLM`, and the four operator identities/bounds.
* Section 3, Proposition `\label{Pro32}` (lines 352–372):
  `strictDifferentiableOn_metricProj_closedBall_zero_interior`,
  `hasStrictFDerivAt_metricProj_closedBall_zero_of_mem_interior`,
  `strictDifferentiableOn_metricProj_closedBall_zero_compl`,
  `hasStrictFDerivAt_metricProj_closedBall_zero_of_notMem`,
  `dirDifferentiableOn_metricProj_closedBall_zero_frontier`,
  `hasDirDerivAt_metricProj_closedBall_zero_upward`,
  `hasDirDerivAt_metricProj_closedBall_zero_self`,
  `hasDirDerivAt_metricProj_closedBall_zero_downward`,
  `not_differentiableAt_metricProj_closedBall_zero_of_mem_frontier`.
* Section 3, Lemma `\label{Lem33}` (lines 457–460): `metricProj_closedBall_eq_add_sub`.
* Section 3, Theorem `\label{Thm34}` (lines 472–492):
  `strictDifferentiableOn_metricProj_closedBall_interior`,
  `hasStrictFDerivAt_metricProj_closedBall_of_mem_interior`,
  `strictDifferentiableOn_metricProj_closedBall_compl`,
  `hasStrictFDerivAt_metricProj_closedBall_of_notMem`,
  `dirDifferentiableOn_metricProj_closedBall_frontier`,
  `hasDirDerivAt_metricProj_closedBall_upward`,
  `hasDirDerivAt_metricProj_closedBall_sub_center`,
  `hasDirDerivAt_metricProj_closedBall_downward`,
  `not_differentiableAt_metricProj_closedBall_of_mem_frontier`.
* Section 2, Remark 2.4(ii) (lines 239–242):
  `remark24_ii_ball_projection_counterexample`, `remark24_ii_witness_real`.
* Section 3, Examples 3.5–3.6 (lines 515–534): `example35_closedBall_real`,
  `example36_closedBall_euclidean2`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_14512

/-! ### Closed-ball metric projection and directional cones -/

section Setup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On any real Hilbert space, `Optimization.metricProj (Metric.closedBall c r)` coincides with
`TauCeti.projClosedBall c r` for `0 ≤ r`. -/
theorem metricProj_closedBall (c : H) {r : ℝ} (hr : 0 ≤ r) (x : H) :
    Optimization.metricProj (closedBall c r) x = TauCeti.projClosedBall c r x :=
  ((Optimization.eq_metricProj_iff (nonempty_closedBall.mpr hr) isClosed_closedBall
    (convex_closedBall c r)).mpr ⟨TauCeti.mem_closedBall_projClosedBall hr x,
      fun _ hy ↦ TauCeti.inner_sub_projClosedBall_nonpos c r x hy⟩).symm

/-- Inside `Metric.closedBall c r` (`0 ≤ r`), `Optimization.metricProj (closedBall c r) x = x`. -/
theorem metricProj_closedBall_of_mem {c : H} {r : ℝ} (hr : 0 ≤ r) {x : H}
    (hx : x ∈ closedBall c r) : Optimization.metricProj (closedBall c r) x = x := by
  rw [metricProj_closedBall c hr, TauCeti.projClosedBall_of_mem_closedBall hx]

/-- Outside `Metric.closedBall c r` (`0 ≤ r`),
`Optimization.metricProj (closedBall c r) x = c + (r / ‖x - c‖) • (x - c)`. -/
theorem metricProj_closedBall_of_notMem {c : H} {r : ℝ} (hr : 0 ≤ r) {x : H}
    (hx : x ∉ closedBall c r) :
    Optimization.metricProj (closedBall c r) x = c + (r / ‖x - c‖) • (x - c) := by
  rw [metricProj_closedBall c hr,
    TauCeti.projClosedBall_of_lt_norm_sub (not_le.mp (mt mem_closedBall_iff_norm.mpr hx))]

/-- Outside `Metric.closedBall 0 r` (`0 ≤ r`),
`Optimization.metricProj (closedBall 0 r) x = (r / ‖x‖) • x`. -/
theorem metricProj_closedBall_zero_of_notMem {r : ℝ} (hr : 0 ≤ r) {x : H}
    (hx : x ∉ closedBall (0 : H) r) :
    Optimization.metricProj (closedBall (0 : H) r) x = (r / ‖x‖) • x := by
  simpa using metricProj_closedBall_of_notMem (c := (0 : H)) hr hx

omit [CompleteSpace H] in
/-- Upward (outward/tangent) nonzero directions from `x` relative to `Metric.closedBall c r`:
nonzero `v` such that `‖(x + t • v) - c‖ ≥ r` for all small `t > 0`. -/
def upwardCone (c : H) (r : ℝ) (x : H) : Set H :=
  {v : H | v ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, r ≤ ‖(x + t • v) - c‖}

omit [CompleteSpace H] in
/-- Definitional unfolding of `Papers.arxiv_2403_14512.upwardCone`. -/
theorem upwardCone_def (c : H) (r : ℝ) (x : H) :
    upwardCone c r x =
      {v : H | v ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, r ≤ ‖(x + t • v) - c‖} := rfl

omit [CompleteSpace H] in
/-- Membership characterization for `Papers.arxiv_2403_14512.upwardCone`. -/
@[simp, grind =]
theorem mem_upwardCone_iff {c : H} {r : ℝ} {x v : H} :
    v ∈ upwardCone c r x ↔
      v ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, r ≤ ‖(x + t • v) - c‖ := Iff.rfl

omit [CompleteSpace H] in
/-- Downward (strictly inward) nonzero directions from `x` relative to `Metric.closedBall c r`:
nonzero `v` such that `‖(x + t • v) - c‖ < r` for all small `t > 0`. -/
def downwardCone (c : H) (r : ℝ) (x : H) : Set H :=
  {v : H | v ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, ‖(x + t • v) - c‖ < r}

omit [CompleteSpace H] in
/-- Definitional unfolding of `Papers.arxiv_2403_14512.downwardCone`. -/
theorem downwardCone_def (c : H) (r : ℝ) (x : H) :
    downwardCone c r x =
      {v : H | v ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, ‖(x + t • v) - c‖ < r} := rfl

omit [CompleteSpace H] in
/-- Membership characterization for `Papers.arxiv_2403_14512.downwardCone`. -/
@[simp, grind =]
theorem mem_downwardCone_iff {c : H} {r : ℝ} {x v : H} :
    v ∈ downwardCone c r x ↔
      v ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, ‖(x + t • v) - c‖ < r := Iff.rfl

omit [CompleteSpace H] in
private lemma norm_add_smul_sub_sq {c x v : H} {r t : ℝ} (hxc : ‖x - c‖ = r) :
    ‖(x + t • v) - c‖ ^ 2 = r ^ 2 + t * (2 * ⟪x - c, v⟫ + t * ‖v‖ ^ 2) := by
  have heq : (x + t • v) - c = (x - c) + t • v := by abel
  rw [heq, norm_add_sq_real, hxc, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

omit [CompleteSpace H] in
/-- At a boundary point `x ∈ frontier (closedBall c r)` (`r > 0`), `v ∈ upwardCone c r x` holds if
and only if `v ≠ 0` and `0 ≤ ⟪x - c, v⟫`. -/
theorem mem_upwardCone_iff_inner {c : H} {r : ℝ} (hr : 0 < r) {x : H}
    (hx : x ∈ frontier (closedBall c r)) {v : H} :
    v ∈ upwardCone c r x ↔ v ≠ 0 ∧ 0 ≤ ⟪x - c, v⟫ := by
  rw [frontier_closedBall c hr.ne', mem_sphere_iff_norm] at hx
  rw [mem_upwardCone_iff]
  constructor
  · rintro ⟨hv, δ, hδ, hle⟩
    refine ⟨hv, ?_⟩
    by_contra hlt
    push Not at hlt
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    let t := min (δ / 2) ((-⟪x - c, v⟫) / ‖v‖ ^ 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos (neg_pos.mpr hlt) hv_pos)
    have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hsq : ‖(x + t • v) - c‖ ^ 2 < r ^ 2 := by
      rw [norm_add_smul_sub_sq hx]
      have ht_le : t * ‖v‖ ^ 2 ≤ -⟪x - c, v⟫ :=
        (le_div_iff₀ hv_pos).mp (min_le_right _ _)
      nlinarith
    have hnorm := hle t ⟨ht_pos, ht_lt⟩
    nlinarith [norm_nonneg ((x + t • v) - c)]
  · rintro ⟨hv, hinn⟩
    refine ⟨hv, 1, zero_lt_one, fun t ht ↦ ?_⟩
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hsq : r ^ 2 ≤ ‖(x + t • v) - c‖ ^ 2 := by
      rw [norm_add_smul_sub_sq hx]
      have hpos : 0 ≤ t * (2 * ⟪x - c, v⟫ + t * ‖v‖ ^ 2) :=
        mul_nonneg ht.1.le (by nlinarith [ht.1, hv_pos])
      linarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)

omit [CompleteSpace H] in
/-- At a boundary point `x ∈ frontier (closedBall c r)` (`r > 0`), `v ∈ downwardCone c r x` holds
if and only if `⟪x - c, v⟫ < 0`. -/
theorem mem_downwardCone_iff_inner {c : H} {r : ℝ} (hr : 0 < r) {x : H}
    (hx : x ∈ frontier (closedBall c r)) {v : H} :
    v ∈ downwardCone c r x ↔ ⟪x - c, v⟫ < 0 := by
  rw [frontier_closedBall c hr.ne', mem_sphere_iff_norm] at hx
  rw [mem_downwardCone_iff]
  constructor
  · rintro ⟨_, δ, hδ, hlt⟩
    by_contra hge
    push Not at hge
    have ht : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
    have hsq : r ^ 2 ≤ ‖(x + (δ / 2) • v) - c‖ ^ 2 := by
      rw [norm_add_smul_sub_sq hx]
      have hpos : 0 ≤ (δ / 2) * (2 * ⟪x - c, v⟫ + (δ / 2) * ‖v‖ ^ 2) :=
        mul_nonneg ht.1.le (by nlinarith [sq_nonneg ‖v‖])
      linarith
    have hnorm := hlt (δ / 2) ht
    nlinarith [norm_nonneg ((x + (δ / 2) • v) - c)]
  · intro hlt
    have hv : v ≠ 0 := by
      rintro rfl
      simp at hlt
    refine ⟨hv, (-2 * ⟪x - c, v⟫) / ‖v‖ ^ 2,
      div_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hv)), fun t ht ↦ ?_⟩
    have hsq : ‖(x + t • v) - c‖ ^ 2 < r ^ 2 := by
      rw [norm_add_smul_sub_sq hx]
      have ht1 : t * ‖v‖ ^ 2 < -2 * ⟪x - c, v⟫ :=
        (lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))).mp ht.2
      nlinarith [ht.1]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq

omit [CompleteSpace H] in
/-- On `x ∈ frontier (closedBall c r)` (`r > 0`), `upwardCone c r x` and `downwardCone c r x`
partition `H \ {0}`. -/
theorem upwardCone_union_downwardCone {c : H} {r : ℝ} (hr : 0 < r) {x : H}
    (hx : x ∈ frontier (closedBall c r)) :
    upwardCone c r x ∪ downwardCone c r x = ({0} : Set H)ᶜ := by
  ext v
  simp only [mem_union, mem_upwardCone_iff_inner hr hx, mem_downwardCone_iff_inner hr hx,
    mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro (⟨hv, _⟩ | hlt)
    · exact hv
    · rintro rfl; simp at hlt
  · intro hv
    rcases le_or_gt 0 ⟪x - c, v⟫ with h | h
    · exact Or.inl ⟨hv, h⟩
    · exact Or.inr h

omit [CompleteSpace H] in
/-- On `x ∈ frontier (closedBall c r)` (`r > 0`), `upwardCone c r x` and `downwardCone c r x` are
disjoint. -/
theorem disjoint_upwardCone_downwardCone {c : H} {r : ℝ} (hr : 0 < r) {x : H}
    (hx : x ∈ frontier (closedBall c r)) :
    Disjoint (upwardCone c r x) (downwardCone c r x) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_upwardCone_iff_inner hr hx] at hv₁
  rw [mem_downwardCone_iff_inner hr hx] at hv₂
  linarith

end Setup

/-! ### Radial and orthogonal complement operators (`a(x, ·)` and `o(x, ·)`) -/

section RadialAndOrthogonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Radial coordinate functional `u ↦ ⟪x, u⟫ / ‖x‖ ^ 2` along a vector `x`. -/
noncomputable def radialCoeffCLM (x : H) : H →L[ℝ] ℝ :=
  (1 / ‖x‖ ^ 2) • innerSL ℝ x

/-- Definitional unfolding of `Papers.arxiv_2403_14512.radialCoeffCLM`. -/
theorem radialCoeffCLM_def (x : H) : radialCoeffCLM x = (1 / ‖x‖ ^ 2) • innerSL ℝ x := rfl

/-- Evaluation formula `radialCoeffCLM x u = ⟪x, u⟫ / ‖x‖ ^ 2`. -/
@[simp, grind =]
theorem radialCoeffCLM_apply (x u : H) : radialCoeffCLM x u = ⟪x, u⟫ / ‖x‖ ^ 2 := by
  simp [radialCoeffCLM_def, div_eq_inv_mul]

/-- Orthogonal complement projection `u ↦ u - (⟪x, u⟫ / ‖x‖ ^ 2) • x` onto `x^⊥`. -/
noncomputable def orthProjCompCLM (x : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • Optimization.rankOneCLM x x

/-- Definitional unfolding of `Papers.arxiv_2403_14512.orthProjCompCLM`. -/
theorem orthProjCompCLM_def (x : H) :
    orthProjCompCLM x =
      ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • Optimization.rankOneCLM x x := rfl

/-- Evaluation formula `orthProjCompCLM x u = u - (⟪x, u⟫ / ‖x‖ ^ 2) • x`. -/
@[simp, grind =]
theorem orthProjCompCLM_apply (x u : H) :
    orthProjCompCLM x u = u - (⟪x, u⟫ / ‖x‖ ^ 2) • x := by
  simp only [orthProjCompCLM_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    Optimization.rankOneCLM_apply, div_eq_inv_mul, mul_one, smul_smul]

/-- Direct-sum decomposition `u = radialCoeffCLM x u • x + orthProjCompCLM x u`. -/
theorem eq_radialCoeffCLM_smul_add_orthProjCompCLM (x u : H) :
    u = radialCoeffCLM x u • x + orthProjCompCLM x u := by
  simp only [radialCoeffCLM_apply, orthProjCompCLM_apply]
  abel

/-- Orthogonality of the radial component and orthogonal complement for `x ≠ 0`. -/
theorem inner_radialCoeffCLM_smul_orthProjCompCLM {x : H} (hx : x ≠ 0) (u : H) :
    ⟪radialCoeffCLM x u • x, orthProjCompCLM x u⟫ = 0 := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [radialCoeffCLM_apply, orthProjCompCLM_apply, inner_smul_left, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hx0]
  ring

/-- `orthProjCompCLM x x = 0` for `x ≠ 0`. -/
theorem orthProjCompCLM_self {x : H} (hx : x ≠ 0) : orthProjCompCLM x x = 0 := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp [orthProjCompCLM_apply, div_self (pow_ne_zero 2 hx0)]

/-- `orthProjCompCLM x (x + h) = orthProjCompCLM x h` for `x ≠ 0`. -/
theorem orthProjCompCLM_add_left {x : H} (hx : x ≠ 0) (h : H) :
    orthProjCompCLM x (x + h) = orthProjCompCLM x h := by
  rw [map_add, orthProjCompCLM_self hx, zero_add]

/-- The orthogonal complement projection is nonexpansive: `‖orthProjCompCLM x h‖ ≤ ‖h‖`. -/
theorem norm_orthProjCompCLM_le (x h : H) : ‖orthProjCompCLM x h‖ ≤ ‖h‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [orthProjCompCLM_apply]
  · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hsq : ‖orthProjCompCLM x h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [orthProjCompCLM_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hsub : 2 * (⟪x, h⟫ / ‖x‖ ^ 2 * ⟪h, x⟫) - (⟪x, h⟫ / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 =
          ⟪x, h⟫ ^ 2 / ‖x‖ ^ 2 := by
        rw [real_inner_comm h x]
        field_simp [hx0]
        ring
      have hnn : 0 ≤ ⟪x, h⟫ ^ 2 / ‖x‖ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    exact le_of_sq_le_sq hsq (norm_nonneg h)

/-- Corollary norm bound `‖orthProjCompCLM x h‖ ≤ ‖h‖ * (1 + 1 / ‖x‖)`. -/
theorem norm_orthProjCompCLM_le_mul (x h : H) :
    ‖orthProjCompCLM x h‖ ≤ ‖h‖ * (1 + 1 / ‖x‖) := by
  have h1 : 1 ≤ 1 + 1 / ‖x‖ := le_add_of_nonneg_right (div_nonneg zero_le_one (norm_nonneg x))
  calc ‖orthProjCompCLM x h‖
    _ ≤ ‖h‖ := norm_orthProjCompCLM_le x h
    _ = ‖h‖ * 1 := (mul_one _).symm
    _ ≤ ‖h‖ * (1 + 1 / ‖x‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg h)

/-- As `u → x` (`x ≠ 0`), `radialCoeffCLM x u → 1`. -/
theorem tendsto_radialCoeffCLM_self {x : H} (hx : x ≠ 0) :
    Tendsto (fun u : H ↦ radialCoeffCLM x u) (𝓝 x) (𝓝 (1 : ℝ)) := by
  have h1 : radialCoeffCLM x x = 1 := by
    simp [radialCoeffCLM_apply, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  simpa only [h1] using (radialCoeffCLM x).continuous.tendsto x

/-- As `u → x` (`x ≠ 0`), `orthProjCompCLM x u → 0`. -/
theorem tendsto_orthProjCompCLM_self {x : H} (hx : x ≠ 0) :
    Tendsto (fun u : H ↦ orthProjCompCLM x u) (𝓝 x) (𝓝 (0 : H)) := by
  simpa only [orthProjCompCLM_self hx] using (orthProjCompCLM x).continuous.tendsto x

end RadialAndOrthogonal

/-! ### Origin-centered closed balls (Proposition 3.2) -/

section OriginBall

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasFDerivAt_projClosedBall_zero_of_lt {r : ℝ} (hr : 0 < r) {x : H}
    (hx : r < ‖x‖) :
    HasFDerivAt (Optimization.metricProj (closedBall (0 : H) r))
      ((r / ‖x‖) • orthProjCompCLM x) x := by
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hr.trans hx)
  have hx_norm_ne : ‖x‖ ≠ 0 := (hr.trans hx).ne'
  have hn : HasFDerivAt (fun y : H ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
    TauCeti.hasFDerivAt_norm_of_ne hx_ne
  have hinv : HasFDerivAt (fun y : H ↦ r / ‖y‖) (-(r / ‖x‖ ^ 3) • innerSL ℝ x) x := by
    have h0 := ((hasDerivAt_inv hx_norm_ne).comp_hasFDerivAt x hn).const_mul r
    refine h0.congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hx_norm_ne]
  have hprod : HasFDerivAt (fun y : H ↦ (r / ‖y‖) • y) ((r / ‖x‖) • orthProjCompCLM x) x := by
    refine (hinv.smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext u
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, id_eq,
      smul_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, orthProjCompCLM_apply,
      smul_eq_mul, smul_sub, smul_smul]
    have hcoeff : r / ‖x‖ * (⟪x, u⟫ / ‖x‖ ^ 2) = r / ‖x‖ ^ 3 * ⟪x, u⟫ := by ring
    rw [hcoeff]
    module
  have hopen : IsOpen ((closedBall (0 : H) r)ᶜ) := isClosed_closedBall.isOpen_compl
  have hx_mem : x ∈ (closedBall (0 : H) r)ᶜ := by
    simpa [mem_closedBall, dist_zero_right] using hx
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hx_mem] with y hy
  exact metricProj_closedBall_zero_of_notMem hr.le hy

private lemma lipschitz_deriv_projClosedBall_zero {r : ℝ} (hr : 0 < r) {x₀ : H}
    (hx₀ : r < ‖x₀‖) :
    let δ : ℝ := (‖x₀‖ - r) / 2
    IsLipschitzOn (fderiv ℝ (Optimization.metricProj (closedBall (0 : H) r))) (ball x₀ δ) := by
  intro δ
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hx₀)
  let m : ℝ := (‖x₀‖ + r) / 2
  let M : ℝ := ‖x₀‖ + δ
  have hm_gt : r < m := by dsimp [m]; linarith
  have hm_pos : 0 < m := hr.trans hm_gt
  have hM_pos : 0 < M := by positivity
  have hm_le : ∀ y ∈ ball x₀ δ, m ≤ ‖y‖ := fun y hy ↦ by
    have hyd : ‖x₀ - y‖ < δ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have htri : ‖x₀‖ - ‖y‖ ≤ ‖x₀ - y‖ := norm_sub_norm_le x₀ y
    dsimp [m, δ] at *; linarith
  have hM_ge : ∀ y ∈ ball x₀ δ, ‖y‖ ≤ M := fun y hy ↦ by
    have hyd : ‖y - x₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
    have htri : ‖y‖ - ‖x₀‖ ≤ ‖y - x₀‖ := norm_sub_norm_le y x₀
    dsimp [M] at *; linarith
  have hfd : ∀ y ∈ ball x₀ δ,
      fderiv ℝ (Optimization.metricProj (closedBall (0 : H) r)) y =
        (r / ‖y‖) • orthProjCompCLM y :=
    fun y hy ↦ (hasFDerivAt_projClosedBall_zero_of_lt hr (hm_gt.trans_le (hm_le y hy))).fderiv
  refine ⟨r / m ^ 2 + (r / m) * (1 / m + M / m ^ 2 + M / m ^ 2 + 1 / m), by positivity, ?_⟩
  intro x₁ hx₁ x₂ hx₂
  rw [hfd x₁ hx₁, hfd x₂ hx₂]
  have hx₁_ge : m ≤ ‖x₁‖ := hm_le x₁ hx₁
  have hx₂_ge : m ≤ ‖x₂‖ := hm_le x₂ hx₂
  have hx₁_le : ‖x₁‖ ≤ M := hM_ge x₁ hx₁
  have hx₂_le : ‖x₂‖ ≤ M := hM_ge x₂ hx₂
  have hx₁_pos : 0 < ‖x₁‖ := hm_pos.trans_le hx₁_ge
  have hx₂_pos : 0 < ‖x₂‖ := hm_pos.trans_le hx₂_ge
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hsplit : ((r / ‖x₁‖) • orthProjCompCLM x₁ - (r / ‖x₂‖) • orthProjCompCLM x₂) u =
      (r / ‖x₁‖ - r / ‖x₂‖) • orthProjCompCLM x₁ u +
        (r / ‖x₂‖) • (orthProjCompCLM x₁ u - orthProjCompCLM x₂ u) := by
    simp only [sub_apply, smul_apply, sub_smul, smul_sub]
    abel
  have hnd : |‖x₁‖ - ‖x₂‖| ≤ ‖x₁ - x₂‖ := abs_norm_sub_norm_le x₁ x₂
  have hterm1 : ‖(r / ‖x₁‖ - r / ‖x₂‖) • orthProjCompCLM x₁ u‖ ≤
      (r / m ^ 2) * ‖x₁ - x₂‖ * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show r / ‖x₁‖ - r / ‖x₂‖ = r * (‖x₂‖ - ‖x₁‖) / (‖x₁‖ * ‖x₂‖) by
        field_simp [hx₁_pos.ne', hx₂_pos.ne'],
      abs_div, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos hx₁_pos hx₂_pos), abs_sub_comm]
    have hcoeff : r * |‖x₁‖ - ‖x₂‖| / (‖x₁‖ * ‖x₂‖) ≤ r / m ^ 2 * ‖x₁ - x₂‖ := by
      have hden : m ^ 2 ≤ ‖x₁‖ * ‖x₂‖ := by nlinarith
      calc r * |‖x₁‖ - ‖x₂‖| / (‖x₁‖ * ‖x₂‖)
        _ ≤ r * ‖x₁ - x₂‖ / m ^ 2 := by gcongr
        _ = r / m ^ 2 * ‖x₁ - x₂‖ := by ring
    calc r * |‖x₁‖ - ‖x₂‖| / (‖x₁‖ * ‖x₂‖) * ‖orthProjCompCLM x₁ u‖
      _ ≤ (r / m ^ 2 * ‖x₁ - x₂‖) * ‖u‖ :=
          mul_le_mul hcoeff (norm_orthProjCompCLM_le x₁ u) (norm_nonneg _) (by positivity)
      _ = r / m ^ 2 * ‖x₁ - x₂‖ * ‖u‖ := by ring
  have hdiff_orth : orthProjCompCLM x₁ u - orthProjCompCLM x₂ u =
      ((1 / ‖x₂‖ ^ 2 - 1 / ‖x₁‖ ^ 2) * ⟪x₁, u⟫) • x₁ -
        ((1 / ‖x₂‖ ^ 2) * ⟪x₁ - x₂, u⟫) • x₁ -
        ((1 / ‖x₂‖ ^ 2) * ⟪x₂, u⟫) • (x₁ - x₂) := by
    simp only [orthProjCompCLM_apply, inner_sub_left]
    module
  have ha : ‖((1 / ‖x₂‖ ^ 2 - 1 / ‖x₁‖ ^ 2) * ⟪x₁, u⟫) • x₁‖ ≤
      (1 / m + M / m ^ 2) * ‖x₁ - x₂‖ * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      show 1 / ‖x₂‖ ^ 2 - 1 / ‖x₁‖ ^ 2 = (‖x₁‖ - ‖x₂‖) * (‖x₁‖ + ‖x₂‖) / (‖x₁‖ ^ 2 * ‖x₂‖ ^ 2) by
        field_simp [hx₁_pos.ne', hx₂_pos.ne']; ring,
      abs_div, abs_mul, abs_of_pos (add_pos hx₁_pos hx₂_pos),
      abs_of_pos (mul_pos (sq_pos_of_pos hx₁_pos) (sq_pos_of_pos hx₂_pos))]
    have h1 : |‖x₁‖ - ‖x₂‖| * (‖x₁‖ + ‖x₂‖) / (‖x₁‖ ^ 2 * ‖x₂‖ ^ 2) * (‖x₁‖ * ‖u‖) * ‖x₁‖ =
        |‖x₁‖ - ‖x₂‖| * ((‖x₁‖ + ‖x₂‖) / ‖x₂‖ ^ 2) * ‖u‖ := by
      field_simp [hx₁_pos.ne', hx₂_pos.ne']
    have h2 : (‖x₁‖ + ‖x₂‖) / ‖x₂‖ ^ 2 ≤ 1 / m + M / m ^ 2 := by
      calc (‖x₁‖ + ‖x₂‖) / ‖x₂‖ ^ 2
        _ = ‖x₁‖ / ‖x₂‖ ^ 2 + 1 / ‖x₂‖ := by field_simp [hx₂_pos.ne']
        _ ≤ M / m ^ 2 + 1 / m := by gcongr
        _ = 1 / m + M / m ^ 2 := by ring
    calc |‖x₁‖ - ‖x₂‖| * (‖x₁‖ + ‖x₂‖) / (‖x₁‖ ^ 2 * ‖x₂‖ ^ 2) * |⟪x₁, u⟫| * ‖x₁‖
      _ ≤ |‖x₁‖ - ‖x₂‖| * (‖x₁‖ + ‖x₂‖) / (‖x₁‖ ^ 2 * ‖x₂‖ ^ 2) * (‖x₁‖ * ‖u‖) * ‖x₁‖ := by
          gcongr; exact abs_real_inner_le_norm x₁ u
      _ = |‖x₁‖ - ‖x₂‖| * ((‖x₁‖ + ‖x₂‖) / ‖x₂‖ ^ 2) * ‖u‖ := h1
      _ ≤ ‖x₁ - x₂‖ * (1 / m + M / m ^ 2) * ‖u‖ := by gcongr
      _ = (1 / m + M / m ^ 2) * ‖x₁ - x₂‖ * ‖u‖ := by ring
  have hb : ‖((1 / ‖x₂‖ ^ 2) * ⟪x₁ - x₂, u⟫) • x₁‖ ≤ (M / m ^ 2) * ‖x₁ - x₂‖ * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / ‖x₂‖ ^ 2)]
    calc (1 / ‖x₂‖ ^ 2) * |⟪x₁ - x₂, u⟫| * ‖x₁‖
      _ ≤ (1 / m ^ 2) * (‖x₁ - x₂‖ * ‖u‖) * M := by gcongr; exact abs_real_inner_le_norm _ _
      _ = M / m ^ 2 * ‖x₁ - x₂‖ * ‖u‖ := by ring
  have hc : ‖((1 / ‖x₂‖ ^ 2) * ⟪x₂, u⟫) • (x₁ - x₂)‖ ≤ (1 / m) * ‖x₁ - x₂‖ * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / ‖x₂‖ ^ 2)]
    have hcalc : (1 / ‖x₂‖ ^ 2) * (‖x₂‖ * ‖u‖) * ‖x₁ - x₂‖ = (1 / ‖x₂‖) * ‖x₁ - x₂‖ * ‖u‖ := by
      field_simp [hx₂_pos.ne']
    calc (1 / ‖x₂‖ ^ 2) * |⟪x₂, u⟫| * ‖x₁ - x₂‖
      _ ≤ (1 / ‖x₂‖ ^ 2) * (‖x₂‖ * ‖u‖) * ‖x₁ - x₂‖ := by gcongr; exact abs_real_inner_le_norm _ _
      _ = (1 / ‖x₂‖) * ‖x₁ - x₂‖ * ‖u‖ := hcalc
      _ ≤ (1 / m) * ‖x₁ - x₂‖ * ‖u‖ := by gcongr
  have hterm2 : ‖(r / ‖x₂‖) • (orthProjCompCLM x₁ u - orthProjCompCLM x₂ u)‖ ≤
      (r / m) * (1 / m + M / m ^ 2 + M / m ^ 2 + 1 / m) * ‖x₁ - x₂‖ * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr hx₂_pos).le, hdiff_orth]
    have hdiff_le :
        ‖((1 / ‖x₂‖ ^ 2 - 1 / ‖x₁‖ ^ 2) * ⟪x₁, u⟫) • x₁ -
            ((1 / ‖x₂‖ ^ 2) * ⟪x₁ - x₂, u⟫) • x₁ -
            ((1 / ‖x₂‖ ^ 2) * ⟪x₂, u⟫) • (x₁ - x₂)‖ ≤
          (1 / m + M / m ^ 2 + M / m ^ 2 + 1 / m) * ‖x₁ - x₂‖ * ‖u‖ := by
      calc ‖_‖
        _ ≤ ‖((1 / ‖x₂‖ ^ 2 - 1 / ‖x₁‖ ^ 2) * ⟪x₁, u⟫) • x₁ -
              ((1 / ‖x₂‖ ^ 2) * ⟪x₁ - x₂, u⟫) • x₁‖ +
            ‖((1 / ‖x₂‖ ^ 2) * ⟪x₂, u⟫) • (x₁ - x₂)‖ := norm_sub_le _ _
        _ ≤ ‖((1 / ‖x₂‖ ^ 2 - 1 / ‖x₁‖ ^ 2) * ⟪x₁, u⟫) • x₁‖ +
            ‖((1 / ‖x₂‖ ^ 2) * ⟪x₁ - x₂, u⟫) • x₁‖ +
            ‖((1 / ‖x₂‖ ^ 2) * ⟪x₂, u⟫) • (x₁ - x₂)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (1 / m + M / m ^ 2) * ‖x₁ - x₂‖ * ‖u‖ + M / m ^ 2 * ‖x₁ - x₂‖ * ‖u‖ +
            1 / m * ‖x₁ - x₂‖ * ‖u‖ := add_le_add (add_le_add ha hb) hc
        _ = (1 / m + M / m ^ 2 + M / m ^ 2 + 1 / m) * ‖x₁ - x₂‖ * ‖u‖ := by ring
    calc (r / ‖x₂‖) * ‖_‖
      _ ≤ (r / m) * ((1 / m + M / m ^ 2 + M / m ^ 2 + 1 / m) * ‖x₁ - x₂‖ * ‖u‖) :=
          mul_le_mul (by gcongr) hdiff_le (norm_nonneg _) (by positivity)
      _ = (r / m) * (1 / m + M / m ^ 2 + M / m ^ 2 + 1 / m) * ‖x₁ - x₂‖ * ‖u‖ := by ring
  rw [hsplit]
  calc ‖(r / ‖x₁‖ - r / ‖x₂‖) • orthProjCompCLM x₁ u +
          (r / ‖x₂‖) • (orthProjCompCLM x₁ u - orthProjCompCLM x₂ u)‖
    _ ≤ ‖(r / ‖x₁‖ - r / ‖x₂‖) • orthProjCompCLM x₁ u‖ +
          ‖(r / ‖x₂‖) • (orthProjCompCLM x₁ u - orthProjCompCLM x₂ u)‖ := norm_add_le _ _
    _ ≤ r / m ^ 2 * ‖x₁ - x₂‖ * ‖u‖ +
          (r / m) * (1 / m + M / m ^ 2 + M / m ^ 2 + 1 / m) * ‖x₁ - x₂‖ * ‖u‖ :=
        add_le_add hterm1 hterm2
    _ = (r / m ^ 2 + (r / m) * (1 / m + M / m ^ 2 + M / m ^ 2 + 1 / m)) * ‖x₁ - x₂‖ * ‖u‖ := by
        ring

/-- On `interior (closedBall 0 r)` (`0 < r`), the metric projection `P_{rB}` has strict Fréchet
derivative `id` at every point `x₀`. -/
theorem hasStrictFDerivAt_metricProj_closedBall_zero_of_mem_interior {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ interior (closedBall (0 : H) r)) :
    HasStrictFDerivAt (Optimization.metricProj (closedBall (0 : H) r))
      (ContinuousLinearMap.id ℝ H) x₀ := by
  have hev : Optimization.metricProj (closedBall (0 : H) r) =ᶠ[𝓝 x₀] fun x ↦ x := by
    filter_upwards [isOpen_interior.mem_nhds hx₀] with y hy
    exact metricProj_closedBall_of_mem hr.le (interior_subset hy)
  exact (hasStrictFDerivAt_id x₀).congr_of_eventuallyEq hev.symm

/-- `Optimization.metricProj (closedBall 0 r)` is strictly Fréchet differentiable on
`interior (closedBall 0 r)` for `0 < r`. -/
theorem strictDifferentiableOn_metricProj_closedBall_zero_interior {r : ℝ} (hr : 0 < r) :
    StrictDifferentiableOn (Optimization.metricProj (closedBall (0 : H) r))
      (interior (closedBall (0 : H) r)) :=
  fun _ hx₀ ↦ ⟨ContinuousLinearMap.id ℝ H,
    hasStrictFDerivAt_metricProj_closedBall_zero_of_mem_interior hr hx₀⟩

/-- On `(closedBall 0 r)ᶜ` (`0 < r`), `P_{rB}` has strict Fréchet derivative
`(r / ‖x₀‖) • orthProjCompCLM x₀` at every point `x₀`. -/
theorem hasStrictFDerivAt_metricProj_closedBall_zero_of_notMem {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ (closedBall (0 : H) r)ᶜ) :
    HasStrictFDerivAt (Optimization.metricProj (closedBall (0 : H) r))
      ((r / ‖x₀‖) • orthProjCompCLM x₀) x₀ := by
  have hgt : r < ‖x₀‖ := by simpa [mem_closedBall, dist_zero_right] using hx₀
  let δ : ℝ := (‖x₀‖ - r) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hgt)
  have hdiff : ∀ y ∈ ball x₀ δ,
      DifferentiableAt ℝ (Optimization.metricProj (closedBall (0 : H) r)) y := by
    intro y hy
    have hyd : ‖y - x₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
    have hlt : r < ‖y‖ := by
      have htri : ‖x₀‖ - ‖y‖ ≤ ‖x₀ - y‖ := norm_sub_norm_le x₀ y
      rw [norm_sub_rev] at htri
      dsimp [δ] at hyd; linarith
    exact HasFDerivAt.differentiableAt (hasFDerivAt_projClosedBall_zero_of_lt hr hlt)
  have hlip := lipschitz_deriv_projClosedBall_zero hr hgt
  have hstr := hasStrictFDerivAt_of_lipschitzOn_fderiv isOpen_ball (convex_ball x₀ δ)
    hdiff hlip (mem_ball_self hδ_pos)
  rwa [(hasFDerivAt_projClosedBall_zero_of_lt hr hgt).fderiv] at hstr

/-- `Optimization.metricProj (closedBall 0 r)` is strictly Fréchet differentiable on
`(closedBall 0 r)ᶜ` for `0 < r`. -/
theorem strictDifferentiableOn_metricProj_closedBall_zero_compl {r : ℝ} (hr : 0 < r) :
    StrictDifferentiableOn (Optimization.metricProj (closedBall (0 : H) r))
      ((closedBall (0 : H) r)ᶜ) :=
  fun _ hx₀ ↦ ⟨_, hasStrictFDerivAt_metricProj_closedBall_zero_of_notMem hr hx₀⟩

/-- On `x₀ ∈ frontier (closedBall 0 r)` (`0 < r`), for any `w ∈ upwardCone 0 r x₀`, `P_{rB}` has
one-sided directional derivative `w - (⟪x₀, w⟫ / r ^ 2) • x₀`. -/
theorem hasDirDerivAt_metricProj_closedBall_zero_upward {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall (0 : H) r)) {w : H}
    (hw : w ∈ upwardCone (0 : H) r x₀) :
    HasDirDerivAt (Optimization.metricProj (closedBall (0 : H) r))
      (w - (⟪x₀, w⟫ / r ^ 2) • x₀) x₀ w := by
  obtain ⟨hw0, hw_inn⟩ := (mem_upwardCone_iff_inner hr hx₀).mp hw
  have hx_norm : ‖x₀‖ = r := by
    rwa [frontier_closedBall (0 : H) hr.ne', mem_sphere_zero_iff_norm] at hx₀
  have hx_mem : x₀ ∈ closedBall (0 : H) r := by
    simpa [mem_closedBall, dist_zero_right] using hx_norm.le
  rw [sub_zero] at hw_inn
  have hline : Tendsto (fun t : ℝ ↦ ‖x₀ + t • w‖) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    have hc : Tendsto (fun t : ℝ ↦ ‖x₀ + t • w‖) (𝓝 (0 : ℝ)) (𝓝 ‖x₀ + (0 : ℝ) • w‖) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).norm).tendsto (0 : ℝ)
    simpa [hx_norm] using hc.mono_left nhdsWithin_le_nhds
  have hcoeff : Tendsto (fun t : ℝ ↦ (r / ‖x₀ + t • w‖ - 1) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (-(⟪x₀, w⟫ / r ^ 2))) := by
    have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (r / ‖x₀ + t • w‖ - 1) / t =
        -(2 * ⟪x₀, w⟫ + t * ‖w‖ ^ 2) / ((‖x₀ + t • w‖ + r) * ‖x₀ + t • w‖) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      have hsq : r ^ 2 < ‖x₀ + t • w‖ ^ 2 := by
        rw [norm_add_sq_real, hx_norm, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht0.le, mul_pow]
        have hpos : 0 < t * (2 * ⟪x₀, w⟫ + t * ‖w‖ ^ 2) :=
          mul_pos ht0 (by nlinarith [ht0, hw_pos])
        linarith
      have hxt : r < ‖x₀ + t • w‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
      have hden1 : ‖x₀ + t • w‖ ≠ 0 := (hr.trans hxt).ne'
      have hden2 : (‖x₀ + t • w‖ + r) * ‖x₀ + t • w‖ ≠ 0 :=
        mul_ne_zero (add_pos (hr.trans hxt) hr).ne' hden1
      have hdiff : (r - ‖x₀ + t • w‖) * (‖x₀ + t • w‖ + r) =
          -(t * (2 * ⟪x₀, w⟫ + t * ‖w‖ ^ 2)) := by
        have hnsq := norm_add_sq_real x₀ (t • w)
        rw [hx_norm, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hnsq
        linarith
      rw [show (r / ‖x₀ + t • w‖ - 1) / t = (r - ‖x₀ + t • w‖) / (t * ‖x₀ + t • w‖) by
        field_simp [ht0.ne', hden1]]
      rw [div_eq_div_iff (mul_ne_zero ht0.ne' hden1) hden2]
      rw [show (r - ‖x₀ + t • w‖) * ((‖x₀ + t • w‖ + r) * ‖x₀ + t • w‖) =
          ((r - ‖x₀ + t • w‖) * (‖x₀ + t • w‖ + r)) * ‖x₀ + t • w‖ by ring, hdiff]
      ring
    have hlim0 : Tendsto (fun t : ℝ ↦
        -(2 * ⟪x₀, w⟫ + t * ‖w‖ ^ 2) / ((‖x₀ + t • w‖ + r) * ‖x₀ + t • w‖)) (𝓝[>] (0 : ℝ))
        (𝓝 (-(2 * ⟪x₀, w⟫ + 0 * ‖w‖ ^ 2) / ((r + r) * r))) := by
      have hnum : Tendsto (fun t : ℝ ↦ -(2 * ⟪x₀, w⟫ + t * ‖w‖ ^ 2)) (𝓝[>] (0 : ℝ))
          (𝓝 (-(2 * ⟪x₀, w⟫ + 0 * ‖w‖ ^ 2))) :=
        (tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)).neg
      exact hnum.div ((hline.add tendsto_const_nhds).mul hline) (by positivity)
    convert hlim0.congr' (heq.mono fun _ h ↦ h.symm) using 2
    field_simp [hr.ne']
    ring
  have hlim : Tendsto (fun t : ℝ ↦
      (r / ‖x₀ + t • w‖) • w + ((r / ‖x₀ + t • w‖ - 1) / t) • x₀) (𝓝[>] (0 : ℝ))
      (𝓝 ((r / r) • w + (-(⟪x₀, w⟫ / r ^ 2)) • x₀)) :=
    ((tendsto_const_nhds.div hline hr.ne').smul_const w).add (hcoeff.smul_const x₀)
  rw [div_self hr.ne', one_smul, neg_smul, ← sub_eq_add_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  have hsq : r ^ 2 < ‖x₀ + t • w‖ ^ 2 := by
    rw [norm_add_sq_real, hx_norm, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht0.le, mul_pow]
    have hpos : 0 < t * (2 * ⟪x₀, w⟫ + t * ‖w‖ ^ 2) := mul_pos ht0 (by nlinarith [ht0, hw_pos])
    linarith
  have hxt : r < ‖x₀ + t • w‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hnot : x₀ + t • w ∉ closedBall (0 : H) r := by
    simpa [mem_closedBall, dist_zero_right] using hxt
  rw [metricProj_closedBall_zero_of_notMem hr.le hnot, metricProj_closedBall_of_mem hr.le hx_mem]
  have hsub : (r / ‖x₀ + t • w‖) • (x₀ + t • w) - x₀ =
      (r / ‖x₀ + t • w‖) • (t • w) + (r / ‖x₀ + t • w‖ - 1) • x₀ := by
    rw [smul_add, sub_smul, one_smul]; abel
  rw [hsub, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp [ht0.ne']
  · congr 1; field_simp [ht0.ne']

/-- On `x₀ ∈ frontier (closedBall 0 r)` (`0 < r`), `P_{rB}` has one-sided directional derivative
`0` along `w = x₀`. -/
theorem hasDirDerivAt_metricProj_closedBall_zero_self {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall (0 : H) r)) :
    HasDirDerivAt (Optimization.metricProj (closedBall (0 : H) r)) 0 x₀ x₀ := by
  have hx_norm : ‖x₀‖ = r := by
    rwa [frontier_closedBall (0 : H) hr.ne', mem_sphere_zero_iff_norm] at hx₀
  have hx_ne : x₀ ≠ 0 := norm_pos_iff.mp (hx_norm ▸ hr)
  have hx_up : x₀ ∈ upwardCone (0 : H) r x₀ :=
    (mem_upwardCone_iff_inner hr hx₀).mpr ⟨hx_ne, by simp⟩
  have hdir := hasDirDerivAt_metricProj_closedBall_zero_upward hr hx₀ hx_up
  simpa [real_inner_self_eq_norm_sq, hx_norm, div_self (pow_ne_zero 2 hr.ne')] using hdir

/-- On `x₀ ∈ frontier (closedBall 0 r)` (`0 < r`), for any `w ∈ downwardCone 0 r x₀`, `P_{rB}` has
one-sided directional derivative `w`. -/
theorem hasDirDerivAt_metricProj_closedBall_zero_downward {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall (0 : H) r)) {w : H}
    (hw : w ∈ downwardCone (0 : H) r x₀) :
    HasDirDerivAt (Optimization.metricProj (closedBall (0 : H) r)) w x₀ w := by
  obtain ⟨_, δ, hδ, hlt⟩ := (mem_downwardCone_iff).mp hw
  have hx_norm : ‖x₀‖ = r := by
    rwa [frontier_closedBall (0 : H) hr.ne', mem_sphere_zero_iff_norm] at hx₀
  have hx_mem : x₀ ∈ closedBall (0 : H) r := by
    simpa [mem_closedBall, dist_zero_right] using hx_norm.le
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hmem : x₀ + t • w ∈ closedBall (0 : H) r := by
    have hnorm := hlt t ht
    simpa [mem_closedBall, dist_eq_norm] using hnorm.le
  rw [metricProj_closedBall_of_mem hr.le hmem, metricProj_closedBall_of_mem hr.le hx_mem,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]

/-- `Optimization.metricProj (closedBall 0 r)` is Gâteaux directionally differentiable on
`frontier (closedBall 0 r)` (`0 < r`). -/
theorem dirDifferentiableOn_metricProj_closedBall_zero_frontier {r : ℝ} (hr : 0 < r) :
    DirDifferentiableOn (Optimization.metricProj (closedBall (0 : H) r))
      (frontier (closedBall (0 : H) r)) := by
  intro x₀ hx₀ w hw0
  have hpart := upwardCone_union_downwardCone hr hx₀
  have hw_mem : w ∈ upwardCone (0 : H) r x₀ ∪ downwardCone (0 : H) r x₀ := by
    rw [hpart]; exact hw0
  rcases hw_mem with hw_up | hw_dn
  · exact ⟨_, hasDirDerivAt_metricProj_closedBall_zero_upward hr hx₀ hw_up⟩
  · exact ⟨_, hasDirDerivAt_metricProj_closedBall_zero_downward hr hx₀ hw_dn⟩

/-- `Optimization.metricProj (closedBall 0 r)` is not Fréchet differentiable at any boundary point
`x₀ ∈ frontier (closedBall 0 r)` (`0 < r`). -/
theorem not_differentiableAt_metricProj_closedBall_zero_of_mem_frontier {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall (0 : H) r)) :
    ¬ DifferentiableAt ℝ (Optimization.metricProj (closedBall (0 : H) r)) x₀ := by
  intro hdiff
  have hx_norm : ‖x₀‖ = r := by
    rwa [frontier_closedBall (0 : H) hr.ne', mem_sphere_zero_iff_norm] at hx₀
  have hx_ne : x₀ ≠ 0 := norm_pos_iff.mp (hx_norm ▸ hr)
  have hdir1 := HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt hdiff) x₀
  have hdir2 := HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt hdiff) (-x₀)
  have h0 : fderiv ℝ (Optimization.metricProj (closedBall (0 : H) r)) x₀ x₀ = 0 :=
    hdir1.unique (hasDirDerivAt_metricProj_closedBall_zero_self hr hx₀)
  have hneg_dn : -x₀ ∈ downwardCone (0 : H) r x₀ := by
    rw [mem_downwardCone_iff_inner hr hx₀, sub_zero, inner_neg_right, real_inner_self_eq_norm_sq,
      hx_norm]
    exact neg_lt_zero.mpr (sq_pos_of_pos hr)
  have hneg : fderiv ℝ (Optimization.metricProj (closedBall (0 : H) r)) x₀ (-x₀) = -x₀ :=
    hdir2.unique (hasDirDerivAt_metricProj_closedBall_zero_downward hr hx₀ hneg_dn)
  rw [map_neg, h0, neg_zero] at hneg
  exact hx_ne (neg_eq_zero.mp hneg.symm)

end OriginBall

/-! ### Arbitrarily centered closed balls (Lemma 3.3 and Theorem 3.4) -/

section GeneralBall

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Translation identity `P_{B(c, r)}(x) = P_{rB}(x - c) + c` for `0 ≤ r`. -/
theorem metricProj_closedBall_eq_add_sub (c : H) {r : ℝ} (hr : 0 ≤ r) (x : H) :
    Optimization.metricProj (closedBall c r) x =
      Optimization.metricProj (closedBall (0 : H) r) (x - c) + c := by
  rw [metricProj_closedBall c hr, metricProj_closedBall 0 hr, TauCeti.projClosedBall_def,
    TauCeti.projClosedBall_def, sub_zero]
  split_ifs <;> abel

/-- On `interior (closedBall c r)` (`0 < r`), `P_{B(c, r)}` has strict Fréchet derivative `id` at
every point `x₀`. -/
theorem hasStrictFDerivAt_metricProj_closedBall_of_mem_interior (c : H) {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ interior (closedBall c r)) :
    HasStrictFDerivAt (Optimization.metricProj (closedBall c r))
      (ContinuousLinearMap.id ℝ H) x₀ := by
  have hshift : x₀ - c ∈ interior (closedBall (0 : H) r) := by
    rw [interior_closedBall (0 : H) hr.ne', mem_ball_zero_iff]
    rw [interior_closedBall c hr.ne', mem_ball_iff_norm] at hx₀
    exact hx₀
  have h0 := hasStrictFDerivAt_metricProj_closedBall_zero_of_mem_interior hr hshift
  have hcomp := (h0.comp x₀ ((hasStrictFDerivAt_id x₀).sub_const c)).const_add c
  have hfun : (fun x : H ↦ c + Optimization.metricProj (closedBall (0 : H) r) (id x - c)) =
      Optimization.metricProj (closedBall c r) := by
    ext x
    dsimp only [id_eq]
    rw [add_comm, metricProj_closedBall_eq_add_sub c hr.le]
  rw [hfun] at hcomp
  simpa using hcomp

/-- `Optimization.metricProj (closedBall c r)` is strictly Fréchet differentiable on
`interior (closedBall c r)` for `0 < r`. -/
theorem strictDifferentiableOn_metricProj_closedBall_interior (c : H) {r : ℝ} (hr : 0 < r) :
    StrictDifferentiableOn (Optimization.metricProj (closedBall c r)) (interior (closedBall c r)) :=
  fun _ hx₀ ↦ ⟨ContinuousLinearMap.id ℝ H,
    hasStrictFDerivAt_metricProj_closedBall_of_mem_interior c hr hx₀⟩

/-- On `(closedBall c r)ᶜ` (`0 < r`), `P_{B(c, r)}` has strict Fréchet derivative
`(r / ‖x₀ - c‖) • orthProjCompCLM (x₀ - c)` at every point `x₀`. -/
theorem hasStrictFDerivAt_metricProj_closedBall_of_notMem (c : H) {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ (closedBall c r)ᶜ) :
    HasStrictFDerivAt (Optimization.metricProj (closedBall c r))
      ((r / ‖x₀ - c‖) • orthProjCompCLM (x₀ - c)) x₀ := by
  have hshift : x₀ - c ∈ (closedBall (0 : H) r)ᶜ := by
    simpa [mem_closedBall, dist_eq_norm] using hx₀
  have h0 := hasStrictFDerivAt_metricProj_closedBall_zero_of_notMem hr hshift
  have hcomp := (h0.comp x₀ ((hasStrictFDerivAt_id x₀).sub_const c)).const_add c
  have hfun : (fun x : H ↦ c + Optimization.metricProj (closedBall (0 : H) r) (id x - c)) =
      Optimization.metricProj (closedBall c r) := by
    ext x
    dsimp only [id_eq]
    rw [add_comm, metricProj_closedBall_eq_add_sub c hr.le]
  rw [hfun] at hcomp
  simpa using hcomp

/-- `Optimization.metricProj (closedBall c r)` is strictly Fréchet differentiable on
`(closedBall c r)ᶜ` for `0 < r`. -/
theorem strictDifferentiableOn_metricProj_closedBall_compl (c : H) {r : ℝ} (hr : 0 < r) :
    StrictDifferentiableOn (Optimization.metricProj (closedBall c r)) ((closedBall c r)ᶜ) :=
  fun _ hx₀ ↦ ⟨_, hasStrictFDerivAt_metricProj_closedBall_of_notMem c hr hx₀⟩

private lemma hasDirDerivAt_translate_iff (c : H) {r : ℝ} (hr : 0 < r) (x₀ w f' : H) :
    HasDirDerivAt (Optimization.metricProj (closedBall c r)) f' x₀ w ↔
      HasDirDerivAt (Optimization.metricProj (closedBall (0 : H) r)) f' (x₀ - c) w := by
  simp only [hasDirDerivAt_iff, metricProj_closedBall_eq_add_sub c hr.le]
  have heq : (fun t : ℝ ↦
      t⁻¹ • ((Optimization.metricProj (closedBall (0 : H) r) ((x₀ + t • w) - c) + c) -
        (Optimization.metricProj (closedBall (0 : H) r) (x₀ - c) + c))) =
      (fun t : ℝ ↦
        t⁻¹ • (Optimization.metricProj (closedBall (0 : H) r) ((x₀ - c) + t • w) -
          Optimization.metricProj (closedBall (0 : H) r) (x₀ - c))) := by
    ext t
    have hs : (x₀ + t • w) - c = (x₀ - c) + t • w := by abel
    rw [hs, add_sub_add_right_eq_sub]
  rw [heq]

omit [CompleteSpace H] in
private lemma mem_frontier_shift_zero {c : H} {r : ℝ} (hr : 0 < r) {x₀ : H}
    (hx₀ : x₀ ∈ frontier (closedBall c r)) :
    x₀ - c ∈ frontier (closedBall (0 : H) r) := by
  rw [frontier_closedBall c hr.ne', mem_sphere_iff_norm] at hx₀
  rw [frontier_closedBall (0 : H) hr.ne', mem_sphere_zero_iff_norm]
  exact hx₀

/-- On `x₀ ∈ frontier (closedBall c r)` (`0 < r`), for any `w ∈ upwardCone c r x₀`, `P_{B(c, r)}`
has one-sided directional derivative `w - (⟪x₀ - c, w⟫ / r ^ 2) • (x₀ - c)`. -/
theorem hasDirDerivAt_metricProj_closedBall_upward {c : H} {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall c r)) {w : H} (hw : w ∈ upwardCone c r x₀) :
    HasDirDerivAt (Optimization.metricProj (closedBall c r))
      (w - (⟪x₀ - c, w⟫ / r ^ 2) • (x₀ - c)) x₀ w := by
  have hx₀' := mem_frontier_shift_zero hr hx₀
  have hw' : w ∈ upwardCone (0 : H) r (x₀ - c) := by
    rw [mem_upwardCone_iff_inner hr hx₀', sub_zero]
    exact (mem_upwardCone_iff_inner hr hx₀).mp hw
  rw [hasDirDerivAt_translate_iff c hr]
  exact hasDirDerivAt_metricProj_closedBall_zero_upward hr hx₀' hw'

/-- On `x₀ ∈ frontier (closedBall c r)` (`0 < r`), `P_{B(c, r)}` has one-sided directional
derivative `0` along `w = x₀ - c`. -/
theorem hasDirDerivAt_metricProj_closedBall_sub_center {c : H} {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall c r)) :
    HasDirDerivAt (Optimization.metricProj (closedBall c r)) 0 x₀ (x₀ - c) := by
  rw [hasDirDerivAt_translate_iff c hr]
  exact hasDirDerivAt_metricProj_closedBall_zero_self hr (mem_frontier_shift_zero hr hx₀)

/-- On `x₀ ∈ frontier (closedBall c r)` (`0 < r`), for any `w ∈ downwardCone c r x₀`,
`P_{B(c, r)}` has one-sided directional derivative `w`. -/
theorem hasDirDerivAt_metricProj_closedBall_downward {c : H} {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall c r)) {w : H} (hw : w ∈ downwardCone c r x₀) :
    HasDirDerivAt (Optimization.metricProj (closedBall c r)) w x₀ w := by
  have hx₀' := mem_frontier_shift_zero hr hx₀
  have hw' : w ∈ downwardCone (0 : H) r (x₀ - c) := by
    rw [mem_downwardCone_iff_inner hr hx₀', sub_zero]
    exact (mem_downwardCone_iff_inner hr hx₀).mp hw
  rw [hasDirDerivAt_translate_iff c hr]
  exact hasDirDerivAt_metricProj_closedBall_zero_downward hr hx₀' hw'

/-- `Optimization.metricProj (closedBall c r)` is Gâteaux directionally differentiable on
`frontier (closedBall c r)` (`0 < r`). -/
theorem dirDifferentiableOn_metricProj_closedBall_frontier (c : H) {r : ℝ} (hr : 0 < r) :
    DirDifferentiableOn (Optimization.metricProj (closedBall c r))
      (frontier (closedBall c r)) := by
  intro x₀ hx₀ w hw0
  have hpart := upwardCone_union_downwardCone hr hx₀
  have hw_mem : w ∈ upwardCone c r x₀ ∪ downwardCone c r x₀ := by
    rw [hpart]; exact hw0
  rcases hw_mem with hw_up | hw_dn
  · exact ⟨_, hasDirDerivAt_metricProj_closedBall_upward hr hx₀ hw_up⟩
  · exact ⟨_, hasDirDerivAt_metricProj_closedBall_downward hr hx₀ hw_dn⟩

/-- `Optimization.metricProj (closedBall c r)` is not Fréchet differentiable at any boundary point
`x₀ ∈ frontier (closedBall c r)` (`0 < r`). -/
theorem not_differentiableAt_metricProj_closedBall_of_mem_frontier (c : H) {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall c r)) :
    ¬ DifferentiableAt ℝ (Optimization.metricProj (closedBall c r)) x₀ := by
  intro hdiff
  have hx₀' := mem_frontier_shift_zero hr hx₀
  have hsub : (fun x : H ↦ Optimization.metricProj (closedBall c r) (x + c) - c) =
      Optimization.metricProj (closedBall (0 : H) r) := by
    ext x
    rw [metricProj_closedBall_eq_add_sub c hr.le, add_sub_cancel_right, add_sub_cancel_right]
  have hdiff0 : DifferentiableAt ℝ (Optimization.metricProj (closedBall (0 : H) r)) (x₀ - c) := by
    rw [← hsub]
    have hshift : DifferentiableAt ℝ (fun x : H ↦ x + c) (x₀ - c) :=
      (differentiableAt_id).add_const c
    have hcomp : DifferentiableAt ℝ
        (Optimization.metricProj (closedBall c r) ∘ fun x : H ↦ x + c) (x₀ - c) := by
      refine DifferentiableAt.comp (x₀ - c) ?_ hshift
      simpa only [sub_add_cancel] using hdiff
    exact hcomp.sub_const c
  exact not_differentiableAt_metricProj_closedBall_zero_of_mem_frontier hr hx₀' hdiff0

end GeneralBall

/-! ### Boundary directional vs Fréchet separation and concrete examples -/

section Examples

/-- At every boundary point `x₀ ∈ frontier (closedBall c r)` (`0 < r`), `P_{B(c, r)}` is Gâteaux
directionally differentiable along every nonzero direction yet fails to be Fréchet differentiable at
`x₀`. -/
theorem remark24_ii_ball_projection_counterexample {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : H) {r : ℝ} (hr : 0 < r)
    {x₀ : H} (hx₀ : x₀ ∈ frontier (closedBall c r)) :
    DirDifferentiableAtPoint (Optimization.metricProj (closedBall c r)) x₀ ∧
      ¬ DifferentiableAt ℝ (Optimization.metricProj (closedBall c r)) x₀ :=
  ⟨dirDifferentiableOn_metricProj_closedBall_frontier c hr x₀ hx₀,
    not_differentiableAt_metricProj_closedBall_of_mem_frontier c hr hx₀⟩

/-- Concrete boundary witness on `ℝ`: projecting onto `closedBall 0 1 = [-1, 1]` is Gâteaux
directionally differentiable at `x₀ = 1` along every nonzero direction, yet not Fréchet
differentiable at `1`. -/
theorem remark24_ii_witness_real :
    DirDifferentiableAtPoint (Optimization.metricProj (closedBall (0 : ℝ) 1)) 1 ∧
      ¬ DifferentiableAt ℝ (Optimization.metricProj (closedBall (0 : ℝ) 1)) 1 := by
  have hx : (1 : ℝ) ∈ frontier (closedBall (0 : ℝ) 1) := by
    rw [frontier_closedBall (0 : ℝ) one_ne_zero, mem_sphere_zero_iff_norm]
    norm_num
  exact remark24_ii_ball_projection_counterexample (0 : ℝ) zero_lt_one hx

/-- Explicit strict Fréchet differentiability and non-differentiability regions for the metric
projection onto `B(c, r) = [c - r, c + r]` in `H = ℝ` (`0 < r`). -/
theorem example35_closedBall_real (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (∀ x ∈ Ioo (c - r) (c + r),
      HasStrictFDerivAt (Optimization.metricProj (closedBall c r))
        (ContinuousLinearMap.id ℝ ℝ) x ∧
      ∀ u : ℝ, fderiv ℝ (Optimization.metricProj (closedBall c r)) x u = u) ∧
    (∀ x, x ∉ Icc (c - r) (c + r) →
      HasStrictFDerivAt (Optimization.metricProj (closedBall c r)) (0 : ℝ →L[ℝ] ℝ) x ∧
      ∀ u : ℝ, fderiv ℝ (Optimization.metricProj (closedBall c r)) x u = 0) ∧
    (∀ x : ℝ, (x = c - r ∨ x = c + r) →
      ¬ DifferentiableAt ℝ (Optimization.metricProj (closedBall c r)) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx_int : x ∈ interior (closedBall c r) := by
      rw [interior_closedBall c hr.ne', Real.ball_eq_Ioo]
      exact hx
    have hs := hasStrictFDerivAt_metricProj_closedBall_of_mem_interior c hr hx_int
    exact ⟨hs, fun u ↦ by rw [HasStrictFDerivAt.hasFDerivAt hs |>.fderiv]; rfl⟩
  · intro x hx
    have hx_compl : x ∈ (closedBall c r)ᶜ := by
      rwa [mem_compl_iff, Real.closedBall_eq_Icc]
    have hs0 := hasStrictFDerivAt_metricProj_closedBall_of_notMem c hr hx_compl
    have hzero : (r / ‖x - c‖) • orthProjCompCLM (x - c) = (0 : ℝ →L[ℝ] ℝ) := by
      have hxc : x - c ≠ 0 := by
        intro h0
        apply hx
        have : x = c := sub_eq_zero.mp h0
        subst this
        exact ⟨by linarith, by linarith⟩
      ext
      simp only [smul_apply, orthProjCompCLM_apply, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs, smul_eq_mul, zero_apply]
      field_simp [hxc]
      ring
    rw [hzero] at hs0
    exact ⟨hs0, fun u ↦ by rw [HasStrictFDerivAt.hasFDerivAt hs0 |>.fderiv]; rfl⟩
  · intro x hx
    have hx_fr : x ∈ frontier (closedBall c r) := by
      rw [frontier_closedBall c hr.ne', mem_sphere_iff_norm, Real.norm_eq_abs, abs_eq hr.le]
      rcases hx with rfl | rfl
      · exact Or.inr (by ring)
      · exact Or.inl (by ring)
    exact not_differentiableAt_metricProj_closedBall_of_mem_frontier c hr hx_fr

private lemma norm_sq_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Explicit strict Fréchet differentiability and non-differentiability regions for the metric
projection onto `B(c, r)` in `H = ℝ²` (`EuclideanSpace ℝ (Fin 2)`, `0 < r`). -/
theorem example36_closedBall_euclidean2 (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (∀ x : EuclideanSpace ℝ (Fin 2), (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 < r ^ 2 →
      StrictDifferentiableAt (Optimization.metricProj (closedBall c r)) x ∧
      ∀ u : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (Optimization.metricProj (closedBall c r)) x u = u) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), r ^ 2 < (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 →
      StrictDifferentiableAt (Optimization.metricProj (closedBall c r)) x ∧
      ∀ u : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (Optimization.metricProj (closedBall c r)) x u =
          (r / √((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2)) •
            (u - ((u 0 * (x 0 - c 0) + u 1 * (x 1 - c 1)) /
              ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2)) • (x - c))) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 →
      ¬ DifferentiableAt ℝ (Optimization.metricProj (closedBall c r)) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hnorm : ‖x - c‖ < r := by
      have hsq : ‖x - c‖ ^ 2 < r ^ 2 := by simpa [norm_sq_euclidean2] using hx
      exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq
    have hx_int : x ∈ interior (closedBall c r) := by
      rwa [interior_closedBall c hr.ne', mem_ball_iff_norm]
    have hs := hasStrictFDerivAt_metricProj_closedBall_of_mem_interior c hr hx_int
    exact ⟨⟨_, hs⟩, fun u ↦ by rw [HasStrictFDerivAt.hasFDerivAt hs |>.fderiv]; rfl⟩
  · intro x hx
    have hnorm : r < ‖x - c‖ := by
      have hsq : r ^ 2 < ‖x - c‖ ^ 2 := by simpa [norm_sq_euclidean2] using hx
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
    have hx_compl : x ∈ (closedBall c r)ᶜ := by
      simpa [mem_closedBall, dist_eq_norm] using hnorm
    have hs := hasStrictFDerivAt_metricProj_closedBall_of_notMem c hr hx_compl
    refine ⟨⟨_, hs⟩, fun u ↦ ?_⟩
    rw [HasStrictFDerivAt.hasFDerivAt hs |>.fderiv]
    have hsqrt_sq : √((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) ^ 2 =
        (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := Real.sq_sqrt (by positivity)
    have hnorm_eq : ‖x - c‖ = √((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) := by
      have hsq_eq : ‖x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := by
        rw [norm_sq_euclidean2]; simp
      rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]
    have hinn : ⟪x - c, u⟫ = u 0 * (x 0 - c 0) + u 1 * (x 1 - c 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [RCLike.inner_apply]
    simp only [smul_apply, orthProjCompCLM_apply, hnorm_eq, hsqrt_sq, hinn]
  · intro x hx
    have hnorm : ‖x - c‖ = r := by
      have hsq : ‖x - c‖ ^ 2 = r ^ 2 := by simpa [norm_sq_euclidean2] using hx
      exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
    have hx_fr : x ∈ frontier (closedBall c r) := by
      rwa [frontier_closedBall c hr.ne', mem_sphere_iff_norm]
    exact not_differentiableAt_metricProj_closedBall_of_mem_frontier c hr hx_fr

end Examples

end Papers.arxiv_2403_14512
