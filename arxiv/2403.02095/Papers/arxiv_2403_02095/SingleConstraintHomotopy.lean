module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02095.ObjectiveHomotopy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Constraint Concave Homotopies and Exponential Sum Examples

This module formalizes homotopy methods for convex optimization problems defined by a single
concave inequality constraint on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

* `concaveHomotopy`, `concaveSublevel`: linear homotopy of concave constraint functions and its
  feasible superlevel family.
* `mem_frontier_concaveSublevel_iff`, `gradient_concaveHomotopy_ne_zero`,
  `isSmoothDescription_concaveHomotopy`, `concaveSublevel_inter_subset`,
  `concaveSublevel_subset_union`, `zero_mem_interior_concaveSublevel_concaveHomotopy`,
  `isBounded_concaveSublevel_concaveHomotopy`, `isCompact_concaveSublevel_concaveHomotopy`,
  `strictConcaveOn_concaveHomotopy`, `isHessianStrictConcaveAt_concaveHomotopy`: boundary,
  containment, compactness, and strict concavity properties of `concaveHomotopy`.
* `isRegularHomotopy_concaveHomotopy`, `existsUnique_optimal_homotopy_path_concaveHomotopy`,
  `tendsto_optimal_homotopy_path_concaveHomotopy_one`,
  `existsUnique_optimal_homotopy_path_concaveHomotopy_Icc`: regularity, optimal ODE path on
  `[0, 1)`, cluster-point optimality, and endpoint convergence.
* `unitBallQuadFun`, `example16B`, `example16P1`, `example16W`,
  `existsUnique_optimal_homotopy_path_example16`: planar four-exponential benchmark domain.

## Source correspondence

From `main.tex` (`arXiv:2403.02095`):
* `\label{ssec:singleConcaveConstraint}`, `\label{prop:convexHomotopy}`: `concaveHomotopy`,
  `concaveSublevel`, `mem_frontier_concaveSublevel_iff`, `gradient_concaveHomotopy_ne_zero`,
  `isSmoothDescription_concaveHomotopy`, `concaveSublevel_inter_subset`,
  `concaveSublevel_subset_union`, `zero_mem_interior_concaveSublevel_concaveHomotopy`,
  `isBounded_concaveSublevel_concaveHomotopy`, `strictConcaveOn_concaveHomotopy`,
  `isHessianStrictConcaveAt_concaveHomotopy`, `isRegularHomotopy_concaveHomotopy`,
  `existsUnique_optimal_homotopy_path_concaveHomotopy`.
* `\label{ex:convexOptimization problem}`: `unitBallQuadFun`, `example16B`, `example16P1`,
  `example16W`, `existsUnique_optimal_homotopy_path_example16`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Pointwise Real

/-! ### 1. Linear Concave Homotopy and Feasible Superlevel Family -/

/-- Linear homotopy `p_t(x) = (1 - t) p₀(x) + t p₁(x)` interpolating between two constraint
functions `p₀, p₁ : EuclideanSpace ℝ (Fin n) → ℝ` for `t ∈ [0, 1]`. -/
def concaveHomotopy {n : ℕ} (p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - t) * p₀ x + t * p₁ x

/-- Definitional equation for `concaveHomotopy`. -/
theorem concaveHomotopy_def {n : ℕ} (p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    concaveHomotopy p₀ p₁ = fun t x ↦ (1 - t) * p₀ x + t * p₁ x := by rfl

/-- Pointwise evaluation formula for `concaveHomotopy`. -/
@[simp, grind =]
theorem concaveHomotopy_apply {n : ℕ} (p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    concaveHomotopy p₀ p₁ t x = (1 - t) * p₀ x + t * p₁ x := by rfl

/-- At `t = 0`, `concaveHomotopy p₀ p₁ 0 = p₀`. -/
@[simp]
theorem concaveHomotopy_zero {n : ℕ} (p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    concaveHomotopy p₀ p₁ 0 = p₀ := by
  ext x; simp [concaveHomotopy_apply]

/-- At `t = 1`, `concaveHomotopy p₀ p₁ 1 = p₁`. -/
@[simp]
theorem concaveHomotopy_one {n : ℕ} (p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    concaveHomotopy p₀ p₁ 1 = p₁ := by
  ext x; simp [concaveHomotopy_apply]

/-- Feasible superlevel set `{x | 0 ≤ p x}` associated with a constraint function `p`. -/
def concaveSublevel {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ p x}

/-- Definitional equation for `concaveSublevel`. -/
theorem concaveSublevel_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    concaveSublevel p = {x | 0 ≤ p x} := by rfl

/-- Membership characterization for `concaveSublevel`. -/
@[simp, grind =]
theorem mem_concaveSublevel_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ concaveSublevel p ↔ 0 ≤ p x := by rfl

/-- Joint $C^m$ smoothness of `Function.uncurry (concaveHomotopy p₀ p₁)`. -/
theorem contDiff_uncurry_concaveHomotopy {n : ℕ} {m : WithTop ℕ∞}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀ : ContDiff ℝ m p₀) (hp₁ : ContDiff ℝ m p₁) :
    ContDiff ℝ m (Function.uncurry (concaveHomotopy p₀ p₁)) :=
  contDiffOn_univ.mp
    ((((contDiff_const.sub contDiff_fst).mul (hp₀.comp contDiff_snd)).add
      (contDiff_fst.mul (hp₁.comp contDiff_snd))).contDiffOn.congr fun ⟨_, _⟩ _ ↦ rfl)

/-- Spatial $C^m$ smoothness of `concaveHomotopy p₀ p₁ t` for every `t : ℝ`. -/
theorem contDiff_concaveHomotopy {n : ℕ} {m : WithTop ℕ∞}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀ : ContDiff ℝ m p₀) (hp₁ : ContDiff ℝ m p₁) (t : ℝ) :
    ContDiff ℝ m (concaveHomotopy p₀ p₁ t) :=
  (hp₀.const_smul (1 - t)).add (hp₁.const_smul t)

/-- Continuity of `concaveHomotopy p₀ p₁ t` from continuity of `p₀` and `p₁`. -/
theorem continuous_concaveHomotopy {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀ : Continuous p₀) (hp₁ : Continuous p₁) (t : ℝ) :
    Continuous (concaveHomotopy p₀ p₁ t) :=
  (continuous_const.mul hp₀).add (continuous_const.mul hp₁)

/-- For every `t ∈ [0, 1]`, `concaveHomotopy p₀ p₁ t` is concave on `univ` whenever `p₀` and `p₁`
are concave on `univ`. -/
theorem concaveOn_concaveHomotopy {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀ : ConcaveOn ℝ univ p₀) (hp₁ : ConcaveOn ℝ univ p₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ univ (concaveHomotopy p₀ p₁ t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h0 := hp₀.2 (mem_univ x) (mem_univ y) ha hb hab
  have h1 := hp₁.2 (mem_univ x) (mem_univ y) ha hb hab
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  simp only [concaveHomotopy_apply, smul_eq_mul] at h0 h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h0 ht0, mul_le_mul_of_nonneg_left h1 ht.1]

/-- The superlevel set `concaveSublevel p` is closed whenever `p` is continuous. -/
theorem isClosed_concaveSublevel {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : Continuous p) : IsClosed (concaveSublevel p) :=
  isClosed_le continuous_const hp

/-- The superlevel set `concaveSublevel p` is convex whenever `p` is concave on `univ`. -/
theorem convex_concaveSublevel {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : ConcaveOn ℝ univ p) : Convex ℝ (concaveSublevel p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_concaveSublevel_iff] at hx hy ⊢
  have h := hp.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  nlinarith

/-- Closedness of `concaveSublevel (concaveHomotopy p₀ p₁ t)` when `p₀, p₁` are continuous. -/
theorem isClosed_concaveSublevel_concaveHomotopy {n : ℕ}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀ : Continuous p₀) (hp₁ : Continuous p₁) (t : ℝ) :
    IsClosed (concaveSublevel (concaveHomotopy p₀ p₁ t)) :=
  isClosed_concaveSublevel (continuous_concaveHomotopy hp₀ hp₁ t)

/-- Convexity of `concaveSublevel (concaveHomotopy p₀ p₁ t)` for `t ∈ [0, 1]` when `p₀, p₁` are
concave on `univ`. -/
theorem convex_concaveSublevel_concaveHomotopy {n : ℕ}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀ : ConcaveOn ℝ univ p₀) (hp₁ : ConcaveOn ℝ univ p₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Convex ℝ (concaveSublevel (concaveHomotopy p₀ p₁ t)) :=
  convex_concaveSublevel (concaveOn_concaveHomotopy hp₀ hp₁ ht)

/-- Strict positivity of `concaveHomotopy p₀ p₁ t` at the origin for `t ∈ [0, 1]`. -/
theorem concaveHomotopy_zero_pos {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < concaveHomotopy p₀ p₁ t 0 := by
  rw [concaveHomotopy_apply]
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · linarith
  · nlinarith [mul_nonneg ht0 hp₀0.le, mul_pos ht_pos hp₁0]

/-! ### 2. Proposition 15: Boundary, Smoothness, Set Bounds, and Strict Concavity -/

private lemma inner_gradient_eq_fderiv_sc {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} : ⟪∇ g x, v⟫_ℝ = fderiv ℝ g x v := by
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ g x) v = fderiv ℝ g x v
  simp [gradient]

/-- Any $C^1$ concave function `p` on `ℝⁿ` with `0 < p 0` has nonvanishing gradient at every root
`p x = 0`. -/
theorem gradient_ne_zero_of_concaveOn_eq_zero {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_c1 : ContDiff ℝ 1 p) (hp_conc : ConcaveOn ℝ univ p) (hp0 : 0 < p 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : p x = 0) :
    ∇ p x ≠ 0 := by
  intro hg0
  have hle := concaveOn_le_inner_gradient hp_c1 hp_conc (mem_univ x) (mem_univ 0)
  rw [hx0, sub_zero, hg0, inner_zero_left] at hle
  linarith

/-- For a $C^1$ concave function `p` on `ℝⁿ` with `0 < p 0`, the interior of `concaveSublevel p` is
precisely `{x | 0 < p x}`. -/
theorem mem_interior_concaveSublevel_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_c1 : ContDiff ℝ 1 p) (hp_conc : ConcaveOn ℝ univ p) (hp0 : 0 < p 0)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (concaveSublevel p) ↔ 0 < p x := by
  refine ⟨fun hint ↦ ?_, fun hpos ↦ mem_interior.mpr
    ⟨{y | 0 < p y}, fun y (hy : 0 < p y) ↦ (hy.le : 0 ≤ p y),
      isOpen_lt continuous_const hp_c1.continuous, hpos⟩⟩
  have hx_ge : 0 ≤ p x := interior_subset hint
  by_contra hnot_pos
  have hx0 : p x = 0 := le_antisymm (not_lt.mp hnot_pos) hx_ge
  have hg_ne := gradient_ne_zero_of_concaveOn_eq_zero hp_c1 hp_conc hp0 hx0
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
  have hd : HasDerivAt (fun θ : ℝ ↦ p (x - θ • ∇ p x)) (-‖∇ p x‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun θ : ℝ ↦ x - θ • ∇ p x) (-∇ p x) 0 := by
      simpa [sub_eq_add_neg] using (((hasDerivAt_id' (0 : ℝ)).smul_const (∇ p x)).neg).const_add x
    have hfd : HasFDerivAt p (fderiv ℝ p x) (x - (0 : ℝ) • ∇ p x) := by
      simpa using (hp_c1.differentiable one_ne_zero x).hasFDerivAt
    refine (hfd.comp_hasDerivAt 0 hline).congr_deriv ?_
    rw [← inner_gradient_eq_fderiv_sc, inner_neg_right, real_inner_self_eq_norm_sq]
  have hneg_d : -‖∇ p x‖ ^ 2 < 0 := neg_neg_of_pos (pow_pos (norm_pos_iff.mpr hg_ne) 2)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually (Iio_mem_nhds hneg_d)))
  let θ : ℝ := min (δ / 2) (ε / (2 * (‖∇ p x‖ + 1)))
  have hθ_pos : 0 < θ := lt_min (half_pos hδ_pos) (div_pos hε_pos (by positivity))
  have hsl := hδ_lt (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)) hθ_pos.ne'
  simp only [zero_add, zero_smul, sub_zero, hx0, smul_eq_mul] at hsl
  have hpt_neg : p (x - θ • ∇ p x) < 0 := by
    by_contra hge; push Not at hge; linarith [mul_nonneg (inv_nonneg.mpr hθ_pos.le) hge]
  have hmem : x - θ • ∇ p x ∈ concaveSublevel p := interior_subset (hε_ball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hθ_pos]
    calc θ * ‖∇ p x‖
        ≤ (ε / (2 * (‖∇ p x‖ + 1))) * ‖∇ p x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < (ε / (2 * (‖∇ p x‖ + 1))) * (2 * (‖∇ p x‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [norm_nonneg (∇ p x)])
            (div_pos hε_pos (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)))
  exact hpt_neg.not_ge hmem

/-- Single-constraint boundary characterization: for a $C^1$ concave function `p` with `0 < p 0`,
`x ∈ frontier (concaveSublevel p) ↔ p x = 0`. -/
theorem mem_frontier_concaveSublevel_single_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_c1 : ContDiff ℝ 1 p) (hp_conc : ConcaveOn ℝ univ p) (hp0 : 0 < p 0)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier (concaveSublevel p) ↔ p x = 0 := by
  rw [frontier, (isClosed_concaveSublevel hp_c1.continuous).closure_eq, Set.mem_sdiff,
    mem_concaveSublevel_iff, mem_interior_concaveSublevel_iff hp_c1 hp_conc hp0, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Every $C^1$ concave function `p` on `ℝⁿ` with `0 < p 0` is a smooth description of
`concaveSublevel p`. -/
theorem isSmoothDescription_concaveSublevel {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_c1 : ContDiff ℝ 1 p) (hp_conc : ConcaveOn ℝ univ p) (hp0 : 0 < p 0) :
    IsSmoothDescription (concaveSublevel p) p := by
  rw [isSmoothDescription_iff]
  refine ⟨hp_c1, fun x hx ↦ ?_⟩
  have hx0 := (mem_frontier_concaveSublevel_single_iff hp_c1 hp_conc hp0).mp hx
  exact ⟨hx0, gradient_ne_zero_of_concaveOn_eq_zero hp_c1 hp_conc hp0 hx0⟩

/-- Boundary characterization for `concaveHomotopy`: for `t ∈ [0, 1]`,
`x ∈ frontier (concaveSublevel (concaveHomotopy p₀ p₁ t))` if and only if
`concaveHomotopy p₀ p₁ t x = 0`. -/
theorem mem_frontier_concaveSublevel_iff {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c1 : ContDiff ℝ 1 p₀) (hp₁_c1 : ContDiff ℝ 1 p₁)
    (hp₀_conc : ConcaveOn ℝ univ p₀) (hp₁_conc : ConcaveOn ℝ univ p₁)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier (concaveSublevel (concaveHomotopy p₀ p₁ t)) ↔
      concaveHomotopy p₀ p₁ t x = 0 :=
  mem_frontier_concaveSublevel_single_iff (contDiff_concaveHomotopy hp₀_c1 hp₁_c1 t)
    (concaveOn_concaveHomotopy hp₀_conc hp₁_conc ht) (concaveHomotopy_zero_pos hp₀0 hp₁0 ht)

/-- Nonvanishing boundary gradient: for `t ∈ [0, 1]`, `∇ (concaveHomotopy p₀ p₁ t) x ≠ 0` at every
boundary point `x ∈ frontier (concaveSublevel (concaveHomotopy p₀ p₁ t))`. -/
theorem gradient_concaveHomotopy_ne_zero {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c1 : ContDiff ℝ 1 p₀) (hp₁_c1 : ContDiff ℝ 1 p₁)
    (hp₀_conc : ConcaveOn ℝ univ p₀) (hp₁_conc : ConcaveOn ℝ univ p₁)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ frontier (concaveSublevel (concaveHomotopy p₀ p₁ t)),
      ∇ (concaveHomotopy p₀ p₁ t) x ≠ 0 :=
  fun _ hx ↦ (isSmoothDescription_concaveSublevel (contDiff_concaveHomotopy hp₀_c1 hp₁_c1 t)
    (concaveOn_concaveHomotopy hp₀_conc hp₁_conc ht)
    (concaveHomotopy_zero_pos hp₀0 hp₁0 ht)).gradient_ne_zero hx

/-- Smooth description property for `concaveHomotopy`: `concaveHomotopy p₀ p₁ t` is a smooth
description of `concaveSublevel (concaveHomotopy p₀ p₁ t)` for every `t ∈ [0, 1]`. -/
theorem isSmoothDescription_concaveHomotopy {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c1 : ContDiff ℝ 1 p₀) (hp₁_c1 : ContDiff ℝ 1 p₁)
    (hp₀_conc : ConcaveOn ℝ univ p₀) (hp₁_conc : ConcaveOn ℝ univ p₁)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSmoothDescription (concaveSublevel (concaveHomotopy p₀ p₁ t)) (concaveHomotopy p₀ p₁ t) :=
  isSmoothDescription_concaveSublevel (contDiff_concaveHomotopy hp₀_c1 hp₁_c1 t)
    (concaveOn_concaveHomotopy hp₀_conc hp₁_conc ht) (concaveHomotopy_zero_pos hp₀0 hp₁0 ht)

/-- Lower superlevel containment `concaveSublevel p₀ ∩ concaveSublevel p₁ ⊆
concaveSublevel (concaveHomotopy p₀ p₁ t)` for all `t ∈ [0, 1]`. -/
theorem concaveSublevel_inter_subset {n : ℕ} (p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    concaveSublevel p₀ ∩ concaveSublevel p₁ ⊆ concaveSublevel (concaveHomotopy p₀ p₁ t) := by
  intro x ⟨hx₀, hx₁⟩
  rw [mem_concaveSublevel_iff] at hx₀ hx₁ ⊢
  rw [concaveHomotopy_apply]
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  nlinarith [mul_nonneg ht0 hx₀, mul_nonneg ht.1 hx₁]

/-- Upper superlevel containment `concaveSublevel (concaveHomotopy p₀ p₁ t) ⊆
concaveSublevel p₀ ∪ concaveSublevel p₁` for all `t ∈ [0, 1]`. -/
theorem concaveSublevel_subset_union {n : ℕ} (p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    concaveSublevel (concaveHomotopy p₀ p₁ t) ⊆ concaveSublevel p₀ ∪ concaveSublevel p₁ := by
  intro x hx
  by_contra hnot
  rw [mem_union, not_or, mem_concaveSublevel_iff, mem_concaveSublevel_iff, not_le, not_le] at hnot
  rw [mem_concaveSublevel_iff, concaveHomotopy_apply] at hx
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · linarith
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 hnot.1.le, mul_neg_of_pos_of_neg ht_pos hnot.2]

/-- Interiority of the origin: `0 ∈ interior (concaveSublevel (concaveHomotopy p₀ p₁ t))` for all
`t ∈ [0, 1]` whenever `p₀, p₁` are continuous and strictly positive at `0`. -/
theorem zero_mem_interior_concaveSublevel_concaveHomotopy {n : ℕ}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_cont : Continuous p₀) (hp₁_cont : Continuous p₁)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (concaveSublevel (concaveHomotopy p₀ p₁ t)) :=
  mem_interior.mpr ⟨{x | 0 < p₀ x} ∩ {x | 0 < p₁ x},
    fun x (hx : 0 < p₀ x ∧ 0 < p₁ x) ↦
      concaveSublevel_inter_subset p₀ p₁ ht ⟨(hx.1.le : 0 ≤ p₀ x), (hx.2.le : 0 ≤ p₁ x)⟩,
    (isOpen_lt continuous_const hp₀_cont).inter (isOpen_lt continuous_const hp₁_cont),
    ⟨hp₀0, hp₁0⟩⟩

/-- Nonempty interior of `concaveSublevel (concaveHomotopy p₀ p₁ t)` for `t ∈ [0, 1]`. -/
theorem nonempty_interior_concaveSublevel_concaveHomotopy {n : ℕ}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_cont : Continuous p₀) (hp₁_cont : Continuous p₁)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (interior (concaveSublevel (concaveHomotopy p₀ p₁ t))).Nonempty :=
  ⟨0, zero_mem_interior_concaveSublevel_concaveHomotopy hp₀_cont hp₁_cont hp₀0 hp₁0 ht⟩

/-- Boundedness preservation: if `concaveSublevel p₀` and `concaveSublevel p₁` are bounded, then
`concaveSublevel (concaveHomotopy p₀ p₁ t)` is bounded for every `t ∈ [0, 1]`. -/
theorem isBounded_concaveSublevel_concaveHomotopy {n : ℕ}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₀ : Bornology.IsBounded (concaveSublevel p₀))
    (h₁ : Bornology.IsBounded (concaveSublevel p₁))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bornology.IsBounded (concaveSublevel (concaveHomotopy p₀ p₁ t)) :=
  (h₀.union h₁).subset (concaveSublevel_subset_union p₀ p₁ ht)

/-- Compactness of `concaveSublevel (concaveHomotopy p₀ p₁ t)` for `t ∈ [0, 1]` when `p₀, p₁` are
continuous with bounded superlevel sets. -/
theorem isCompact_concaveSublevel_concaveHomotopy {n : ℕ}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_cont : Continuous p₀) (hp₁_cont : Continuous p₁)
    (h₀ : Bornology.IsBounded (concaveSublevel p₀))
    (h₁ : Bornology.IsBounded (concaveSublevel p₁))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsCompact (concaveSublevel (concaveHomotopy p₀ p₁ t)) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_concaveSublevel_concaveHomotopy hp₀_cont hp₁_cont t)
    (isBounded_concaveSublevel_concaveHomotopy h₀ h₁ ht)

/-- Strict concavity of `concaveHomotopy p₀ p₁ t` on `univ` for every `t ∈ [0, 1)` whenever `p₀`
is strictly concave and `p₁` is concave. -/
theorem strictConcaveOn_concaveHomotopy {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀ : StrictConcaveOn ℝ univ p₀) (hp₁ : ConcaveOn ℝ univ p₁)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    StrictConcaveOn ℝ univ (concaveHomotopy p₀ p₁ t) := by
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h0 := hp₀.2 hx hy hxy ha hb hab
  have h1 := hp₁.2 hx hy ha.le hb.le hab
  have ht0 : 0 < 1 - t := sub_pos.mpr ht.2
  simp only [concaveHomotopy_apply, smul_eq_mul] at h0 h1 ⊢
  nlinarith [mul_lt_mul_of_pos_left h0 ht0, mul_le_mul_of_nonneg_left h1 ht.1]

/-- Hessian linearity for `concaveHomotopy p₀ p₁ t` when `p₀, p₁` are $C^2$. -/
theorem hessianMatrix_concaveHomotopy {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c2 : ContDiff ℝ 2 p₀) (hp₁_c2 : ContDiff ℝ 2 p₁)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (concaveHomotopy p₀ p₁ t) x =
      (1 - t) • Optimization.hessianMatrix p₀ x + t • Optimization.hessianMatrix p₁ x := by
  have hfd_eq : fderiv ℝ (concaveHomotopy p₀ p₁ t) =
      (1 - t) • fderiv ℝ p₀ + t • fderiv ℝ p₁ := by
    ext y v
    have h0 := (hp₀_c2.differentiable (by norm_num) y).hasFDerivAt.const_smul (1 - t)
    have h1 := (hp₁_c2.differentiable (by norm_num) y).hasFDerivAt.const_smul t
    exact congrFun (congrArg DFunLike.coe (h0.add h1).fderiv) v
  have hd0 : DifferentiableAt ℝ (fderiv ℝ p₀) x :=
    (hp₀_c2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fderiv ℝ p₁) x :=
    (hp₁_c2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd2 := ((hd0.hasFDerivAt.const_smul (1 - t)).add (hd1.hasFDerivAt.const_smul t)).fderiv
  ext j k
  rw [Optimization.hessianMatrix_apply, hfd_eq, hfd2]
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Second-order Hessian strict concavity: if `p₀, p₁` are $C^2$, `p₁` is concave on `univ`, and
`IsHessianStrictConcaveAt p₀ x`, then `IsHessianStrictConcaveAt (concaveHomotopy p₀ p₁ t) x` holds
for every `t ∈ [0, 1)`. -/
theorem isHessianStrictConcaveAt_concaveHomotopy {n : ℕ}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c2 : ContDiff ℝ 2 p₀) (hp₁_c2 : ContDiff ℝ 2 p₁)
    (hp₁_conc : ConcaveOn ℝ univ p₁)
    {x : EuclideanSpace ℝ (Fin n)} (hp₀_strict : IsHessianStrictConcaveAt p₀ x)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    IsHessianStrictConcaveAt (concaveHomotopy p₀ p₁ t) x := by
  rw [isHessianStrictConcaveAt_iff_dotProduct_neg
    (contDiff_concaveHomotopy hp₀_c2 hp₁_c2 t).contDiffAt]
  intro v hv
  have hp₁_hc : IsHessianConcaveAt p₁ x :=
    isHessianConcaveAt_of_concaveOn convex_univ ⟨0, by simp⟩ hp₁_c2 hp₁_conc (mem_univ x)
  have hq0 := hp₀_strict.dotProduct_hessianMatrix_neg hv
  have hq1 := hp₁_hc.dotProduct_hessianMatrix_nonpos v
  have ht0 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [hessianMatrix_concaveHomotopy hp₀_c2 hp₁_c2 t x, add_mulVec, smul_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_neg_of_pos_of_neg ht0 hq0, mul_nonpos_of_nonneg_of_nonpos ht.1 hq1]

/-! ### 3. Regularity and Homotopy ODE Trajectory for Single Concave Constraints -/

/-- Because `x ∈ frontier C_t ↔ p_t(x) = 0`, `concaveHomotopy p₀ p₁` automatically defines a
regular homotopy of smooth descriptions on `[0, 1]`. -/
theorem isRegularHomotopy_concaveHomotopy {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c1 : ContDiff ℝ 1 p₀) (hp₁_c1 : ContDiff ℝ 1 p₁)
    (hp₀_conc : ConcaveOn ℝ univ p₀) (hp₁_conc : ConcaveOn ℝ univ p₁)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0) :
    IsRegularHomotopy (fun t ↦ concaveSublevel (concaveHomotopy p₀ p₁ t))
      (concaveHomotopy p₀ p₁) := by
  rw [isRegularHomotopy_iff, isSmoothDescriptionHomotopy_iff]
  refine ⟨⟨(contDiff_uncurry_concaveHomotopy hp₀_c1 hp₁_c1).contDiffOn,
    fun t ht ↦ isSmoothDescription_concaveHomotopy hp₀_c1 hp₁_c1 hp₀_conc hp₁_conc hp₀0 hp₁0 ht⟩,
    fun _ _ _ _ a _ _ hp_zero t ht ↦
      (mem_frontier_concaveSublevel_iff hp₀_c1 hp₁_c1 hp₀_conc hp₁_conc hp₀0 hp₁0 ht.2).mpr
        (hp_zero t ht)⟩

private lemma concaveHomotopy_family_props {n : ℕ} {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_cont : Continuous p₀) (hp₁_cont : Continuous p₁)
    (hp₀_conc : ConcaveOn ℝ univ p₀) (hp₁_conc : ConcaveOn ℝ univ p₁)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    (h₀_bdd : Bornology.IsBounded (concaveSublevel p₀))
    (h₁_bdd : Bornology.IsBounded (concaveSublevel p₁)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      IsCompact (concaveSublevel (concaveHomotopy p₀ p₁ t)) ∧
      Convex ℝ (concaveSublevel (concaveHomotopy p₀ p₁ t)) ∧
      (interior (concaveSublevel (concaveHomotopy p₀ p₁ t))).Nonempty :=
  fun _ ht ↦ ⟨isCompact_concaveSublevel_concaveHomotopy hp₀_cont hp₁_cont h₀_bdd h₁_bdd ht,
    convex_concaveSublevel_concaveHomotopy hp₀_conc hp₁_conc ht,
    nonempty_interior_concaveSublevel_concaveHomotopy hp₀_cont hp₁_cont hp₀0 hp₁0 ht⟩

/-- Main ODE trajectory theorem for single concave inequality constraints: for $C^3$ concave
functions `p₀, p₁` strictly positive at `0` with bounded superlevel sets and `p₀`
Hessian-strictly-concave everywhere, there is a unique `C¹` solution `a` to the linear homotopy ODE
on `[0, 1)` starting at `a₀`, tracking the maximizer of `f` on
`concaveSublevel (concaveHomotopy p₀ p₁ t)` with bounded trajectory whose cluster points as
`t → 1⁻` maximize `f` on `concaveSublevel p₁`. -/
theorem existsUnique_optimal_homotopy_path_concaveHomotopy {n : ℕ} {k : Fin n}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c3 : ContDiff ℝ 3 p₀) (hp₁_c3 : ContDiff ℝ 3 p₁)
    (hp₀_conc : ConcaveOn ℝ univ p₀) (hp₁_conc : ConcaveOn ℝ univ p₁)
    (hp₀_strict : ∀ x, IsHessianStrictConcaveAt p₀ x)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    (h₀_bdd : Bornology.IsBounded (concaveSublevel p₀))
    (h₁_bdd : Bornology.IsBounded (concaveSublevel p₁))
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hfk : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k ≠ 0)
    {a₀ : EuclideanSpace ℝ (Fin n)}
    (ha₀ : a₀ ∈ concaveSublevel p₀ ∧ IsMaxOn f (concaveSublevel p₀) a₀) :
    let C := fun t ↦ concaveSublevel (concaveHomotopy p₀ p₁ t)
    ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 a (Ico (0 : ℝ) 1) ∧
      a 0 = a₀ ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        linearHomotopyMatrix k f (concaveHomotopy p₀ p₁) (a t) t *ᵥ
          (derivWithin a (Ico (0 : ℝ) 1) t).ofLp +
        linearHomotopyRhs k f (concaveHomotopy p₀ p₁) (a t) t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn f (C t) (a t)) ∧
      Bornology.IsBounded (a '' Ico (0 : ℝ) 1) ∧
      (∃ a₁ ∈ concaveSublevel p₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a) ∧
      (∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a →
        a₁ ∈ concaveSublevel p₁ ∧ IsMaxOn f (concaveSublevel p₁) a₁) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 b (Ico (0 : ℝ) 1) → b 0 = a₀ →
        (∀ t ∈ Ico (0 : ℝ) 1,
          linearHomotopyMatrix k f (concaveHomotopy p₀ p₁) (b t) t *ᵥ
            (derivWithin b (Ico (0 : ℝ) 1) t).ofLp +
          linearHomotopyRhs k f (concaveHomotopy p₀ p₁) (b t) t = 0) →
        EqOn b a (Ico (0 : ℝ) 1)) := by
  intro C
  have hp₀_c1 : ContDiff ℝ 1 p₀ := hp₀_c3.of_le (by norm_num)
  have hp₁_c1 : ContDiff ℝ 1 p₁ := hp₁_c3.of_le (by norm_num)
  have hp₀_c2 : ContDiff ℝ 2 p₀ := hp₀_c3.of_le (by norm_num)
  have hp₁_c2 : ContDiff ℝ 2 p₁ := hp₁_c3.of_le (by norm_num)
  have hC := concaveHomotopy_family_props hp₀_c1.continuous hp₁_c1.continuous
    hp₀_conc hp₁_conc hp₀0 hp₁0 h₀_bdd h₁_bdd
  have hreg := isRegularHomotopy_concaveHomotopy hp₀_c1 hp₁_c1 hp₀_conc hp₁_conc hp₀0 hp₁0
  have hp_c3 : ContDiffOn ℝ 3 (Function.uncurry (concaveHomotopy p₀ p₁))
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (contDiff_uncurry_concaveHomotopy hp₀_c3 hp₁_c3).contDiffOn
  have hsqc : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∈ frontier (C t),
      IsStrictlyQuasiConcaveAt (concaveHomotopy p₀ p₁ t) x := fun t ht x _ ↦
    (isHessianStrictConcaveAt_concaveHomotopy hp₀_c2 hp₁_c2 hp₁_conc (hp₀_strict x) ht)
      |>.isStrictlyQuasiConcaveAt
  have ha₀' : a₀ ∈ C 0 ∧ IsMaxOn f (C 0) a₀ := by simpa [C] using ha₀
  obtain ⟨a, ha_c1, ha0, ha_ode, ha_opt, ha_uniq⟩ :=
    existsUnique_optimal_homotopy_path_Ico hC hreg hp_c3 hsqc f hfk ha₀'
  have hcl := clusterPt_optimal_homotopy_path_one hC hreg (hp_c3.of_le (by norm_num)) f ha_opt
  rw [concaveHomotopy_one] at hcl
  exact ⟨a, ha_c1, ha0, ha_ode, ha_opt, hcl.1, hcl.2.1, hcl.2.2, ha_uniq⟩

/-- When `p₁` is additionally strictly quasi-concave on `frontier (concaveSublevel p₁)`, the target
problem on `concaveSublevel p₁` has a unique maximizer `a₁` and any optimal path `a` on `[0, 1)`
satisfies `Tendsto a (𝓝[<] 1) (𝓝 a₁)`. -/
theorem tendsto_optimal_homotopy_path_concaveHomotopy_one {n : ℕ} {k : Fin n}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c2 : ContDiff ℝ 2 p₀) (hp₁_c2 : ContDiff ℝ 2 p₁)
    (hp₀_conc : ConcaveOn ℝ univ p₀) (hp₁_conc : ConcaveOn ℝ univ p₁)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    (h₀_bdd : Bornology.IsBounded (concaveSublevel p₀))
    (h₁_bdd : Bornology.IsBounded (concaveSublevel p₁))
    (hp₁_sqc : ∀ x ∈ frontier (concaveSublevel p₁), IsStrictlyQuasiConcaveAt p₁ x)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hfk : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k ≠ 0)
    {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ t ∈ Ico (0 : ℝ) 1,
      a t ∈ concaveSublevel (concaveHomotopy p₀ p₁ t) ∧
      IsMaxOn f (concaveSublevel (concaveHomotopy p₀ p₁ t)) (a t)) :
    ∃! a₁ : EuclideanSpace ℝ (Fin n),
      (a₁ ∈ concaveSublevel p₁ ∧ IsMaxOn f (concaveSublevel p₁) a₁) ∧
      Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₁) := by
  have hp₀_c1 : ContDiff ℝ 1 p₀ := hp₀_c2.of_le (by norm_num)
  have hp₁_c1 : ContDiff ℝ 1 p₁ := hp₁_c2.of_le (by norm_num)
  have hf_ne : f ≠ 0 := by rintro rfl; apply hfk; simp [gradient]
  have hC1_cpt : IsCompact (concaveSublevel p₁) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_concaveSublevel hp₁_c1.continuous) h₁_bdd
  have hC1_int : (interior (concaveSublevel p₁)).Nonempty :=
    ⟨0, (mem_interior_concaveSublevel_iff hp₁_c1 hp₁_conc hp₁0).mpr hp₁0⟩
  obtain ⟨a₁, ha₁, ha₁_uniq⟩ := existsUnique_isMaxOn_linear hC1_cpt
    (convex_concaveSublevel hp₁_conc) hC1_int
    (isSmoothDescription_concaveSublevel hp₁_c1 hp₁_conc hp₁0) hp₁_c2 hp₁_sqc hf_ne
  let C := fun t ↦ concaveSublevel (concaveHomotopy p₀ p₁ t)
  have hC := concaveHomotopy_family_props hp₀_c1.continuous hp₁_c1.continuous
    hp₀_conc hp₁_conc hp₀0 hp₁0 h₀_bdd h₁_bdd
  have hreg := isRegularHomotopy_concaveHomotopy hp₀_c1 hp₁_c1 hp₀_conc hp₁_conc hp₀0 hp₁0
  have hC1 : C 1 = concaveSublevel p₁ := by simp [C]
  have htend : Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₁) :=
    tendsto_optimal_homotopy_path_one hC hreg
      (contDiff_uncurry_concaveHomotopy hp₀_c2 hp₁_c2).contDiffOn f ha
      (by simpa [hC1] using ha₁) (fun y hy hy_max ↦ ha₁_uniq y ⟨by simpa [hC1] using hy,
        by simpa [hC1] using hy_max⟩)
  exact ⟨a₁, ⟨ha₁, htend⟩, fun y ⟨hy, _⟩ ↦ ha₁_uniq y hy⟩

/-- When `p₁` is strictly quasi-concave on `frontier (concaveSublevel p₁)`, the unique `C¹` optimal
homotopy ODE trajectory extends across the closed interval `[0, 1]`. -/
theorem existsUnique_optimal_homotopy_path_concaveHomotopy_Icc {n : ℕ} {k : Fin n}
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₀_c3 : ContDiff ℝ 3 p₀) (hp₁_c3 : ContDiff ℝ 3 p₁)
    (hp₀_conc : ConcaveOn ℝ univ p₀) (hp₁_conc : ConcaveOn ℝ univ p₁)
    (hp₀_strict : ∀ x, IsHessianStrictConcaveAt p₀ x)
    (hp₁_sqc : ∀ x ∈ frontier (concaveSublevel p₁), IsStrictlyQuasiConcaveAt p₁ x)
    (hp₀0 : 0 < p₀ 0) (hp₁0 : 0 < p₁ 0)
    (h₀_bdd : Bornology.IsBounded (concaveSublevel p₀))
    (h₁_bdd : Bornology.IsBounded (concaveSublevel p₁))
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hfk : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k ≠ 0)
    {a₀ : EuclideanSpace ℝ (Fin n)}
    (ha₀ : a₀ ∈ concaveSublevel p₀ ∧ IsMaxOn f (concaveSublevel p₀) a₀) :
    let C := fun t ↦ concaveSublevel (concaveHomotopy p₀ p₁ t)
    ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1) ∧
      a 0 = a₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        linearHomotopyMatrix k f (concaveHomotopy p₀ p₁) (a t) t *ᵥ
          (derivWithin a (Icc (0 : ℝ) 1) t).ofLp +
        linearHomotopyRhs k f (concaveHomotopy p₀ p₁) (a t) t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn f (C t) (a t)) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1) → b 0 = a₀ →
        (∀ t ∈ Icc (0 : ℝ) 1,
          linearHomotopyMatrix k f (concaveHomotopy p₀ p₁) (b t) t *ᵥ
            (derivWithin b (Icc (0 : ℝ) 1) t).ofLp +
          linearHomotopyRhs k f (concaveHomotopy p₀ p₁) (b t) t = 0) →
        EqOn b a (Icc (0 : ℝ) 1)) := by
  intro C
  have hp₀_c1 : ContDiff ℝ 1 p₀ := hp₀_c3.of_le (by norm_num)
  have hp₁_c1 : ContDiff ℝ 1 p₁ := hp₁_c3.of_le (by norm_num)
  have hp₀_c2 : ContDiff ℝ 2 p₀ := hp₀_c3.of_le (by norm_num)
  have hp₁_c2 : ContDiff ℝ 2 p₁ := hp₁_c3.of_le (by norm_num)
  have hC := concaveHomotopy_family_props hp₀_c1.continuous hp₁_c1.continuous
    hp₀_conc hp₁_conc hp₀0 hp₁0 h₀_bdd h₁_bdd
  have hreg := isRegularHomotopy_concaveHomotopy hp₀_c1 hp₁_c1 hp₀_conc hp₁_conc hp₀0 hp₁0
  have hsqc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (C t),
      IsStrictlyQuasiConcaveAt (concaveHomotopy p₀ p₁ t) x := fun t ht x hx ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simpa [C] using hp₁_sqc x (by simpa [C] using hx)
    · exact (isHessianStrictConcaveAt_concaveHomotopy hp₀_c2 hp₁_c2 hp₁_conc (hp₀_strict x)
        ⟨ht.1, hlt⟩).isStrictlyQuasiConcaveAt
  exact existsUnique_optimal_homotopy_path_Icc hC hreg
    (contDiff_uncurry_concaveHomotopy hp₀_c3 hp₁_c3).contDiffOn hsqc f hfk (by simpa [C] using ha₀)

/-! ### 4. Example 16: Quadratic Unit-Ball Start and Planar Exponential-Sum Domain -/

/-- Standard quadratic unit-ball constraint function `p₀(x) = 1 - ‖x‖²` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def unitBallQuadFun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - ‖x‖ ^ 2

/-- Definitional equation for `unitBallQuadFun`. -/
theorem unitBallQuadFun_def {n : ℕ} :
    unitBallQuadFun (n := n) = fun x ↦ 1 - ‖x‖ ^ 2 := by rfl

/-- Evaluation formula for `unitBallQuadFun`. -/
@[simp, grind =]
theorem unitBallQuadFun_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    unitBallQuadFun x = 1 - ‖x‖ ^ 2 := by rfl

/-- `unitBallQuadFun` is $C^\infty$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_unitBallQuadFun {n : ℕ} :
    ContDiff ℝ ∞ (unitBallQuadFun (n := n)) := by
  have hsq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x) ^ 2 := by
    ext x
    simp [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_single_left]
  rw [unitBallQuadFun_def]
  exact (contDiff_const (c := (1 : ℝ))).sub (hsq ▸
    ContDiff.sum fun i _ ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.pow 2)

/-- `unitBallQuadFun` is concave on `univ`. -/
theorem concaveOn_unitBallQuadFun {n : ℕ} :
    ConcaveOn ℝ univ (unitBallQuadFun (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [unitBallQuadFun_apply, smul_eq_mul]
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2
        = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - ‖a • x + b • y‖ ^ 2 := by rw [hab, one_mul]
      _ = a * b * ‖x - y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        ring
  nlinarith [hab, mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖), hid]

/-- Strict positivity `0 < unitBallQuadFun 0`. -/
theorem unitBallQuadFun_zero_pos {n : ℕ} :
    0 < unitBallQuadFun (0 : EuclideanSpace ℝ (Fin n)) := by
  simp [unitBallQuadFun_apply]

/-- The superlevel set `concaveSublevel unitBallQuadFun` is the closed unit ball
`closedBall 0 1`. -/
theorem concaveSublevel_unitBallQuadFun {n : ℕ} :
    concaveSublevel (unitBallQuadFun (n := n)) = closedBall 0 1 := by
  ext x
  simp only [mem_concaveSublevel_iff, unitBallQuadFun_apply, mem_closedBall, dist_zero_right]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩

/-- Boundedness of `concaveSublevel unitBallQuadFun`. -/
theorem isBounded_concaveSublevel_unitBallQuadFun {n : ℕ} :
    Bornology.IsBounded (concaveSublevel (unitBallQuadFun (n := n))) := by
  rw [concaveSublevel_unitBallQuadFun]
  exact isBounded_closedBall

/-- Hessian matrix of `unitBallQuadFun`: `∇²p₀(x) = -2 I_n` everywhere. -/
theorem hessianMatrix_unitBallQuadFun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix unitBallQuadFun x = -(2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hfd : ∀ y : EuclideanSpace ℝ (Fin n),
      HasFDerivAt unitBallQuadFun (-(2 : ℝ) • innerSL ℝ y) y := fun y ↦ by
    have hn := (hasFDerivAt_id y).norm_sq
    refine ((hasFDerivAt_const (1 : ℝ) y).sub hn).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [nsmul_eq_mul]
  have hgr : ∇ (unitBallQuadFun (n := n)) = fun y ↦ -(2 : ℝ) • y := by
    ext y k
    have hg : ∇ unitBallQuadFun y = -(2 : ℝ) • y := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_eq_fderiv_sc, (hfd y).fderiv]
      simp [inner_smul_left]
    rw [hg]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (unitBallQuadFun (n := n))) x :=
    ((contDiff_unitBallQuadFun (n := n)).contDiffAt.fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hg_fd : HasFDerivAt (∇ (unitBallQuadFun (n := n)))
      (-(2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
    rw [hgr]; exact (hasFDerivAt_id x).const_smul (-(2 : ℝ))
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hg_fd.fderiv]
  simp [EuclideanSpace.single, Matrix.one_apply, eq_comm]; split_ifs <;> ring

/-- `unitBallQuadFun` is Hessian-strictly-concave at every point `x ∈ EuclideanSpace ℝ (Fin n)`. -/
theorem isHessianStrictConcaveAt_unitBallQuadFun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsHessianStrictConcaveAt unitBallQuadFun x := by
  rw [isHessianStrictConcaveAt_iff_dotProduct_neg
    ((contDiff_unitBallQuadFun (n := n)).of_le (by norm_num)).contDiffAt]
  intro v hv
  rw [hessianMatrix_unitBallQuadFun x, neg_smul, neg_mulVec, smul_mulVec, one_mulVec,
    dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have hnorm_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hnorm_sq]
  have hv_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  linarith

/-- For any nonzero vector `w ≠ 0`, `‖w‖⁻¹ • w` is the unique maximizer of `⟪w, ·⟫` over
`concaveSublevel unitBallQuadFun`. -/
theorem isMaxOn_inner_unitBallQuadFun {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ‖w‖⁻¹ • w ∈ concaveSublevel unitBallQuadFun ∧
      IsMaxOn (innerSL ℝ w) (concaveSublevel unitBallQuadFun) (‖w‖⁻¹ • w) ∧
      ∀ x ∈ concaveSublevel unitBallQuadFun,
        IsMaxOn (innerSL ℝ w) (concaveSublevel unitBallQuadFun) x → x = ‖w‖⁻¹ • w := by
  have h := isMaxOn_distHomotopyObj_zero hw 0
  have hf : distHomotopyObj w 0 0 = (innerSL ℝ w : EuclideanSpace ℝ (Fin n) → ℝ) := by
    ext x; simp [distHomotopyObj_apply]
  simpa [concaveSublevel_def, unitBallQuadFun_def, hf] using h

/-- Four planar exponent vectors `b₀ = (1/5, 1/5)`, `b₁ = (-1/10, 1/5)`, `b₂ = (-1/5, -1/5)`,
`b₃ = (1/10, -1/10)` for the planar exponential-sum benchmark domain. -/
noncomputable def example16B : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 5, 1 / 5]
  | 1 => WithLp.toLp 2 ![-1 / 10, 1 / 5]
  | 2 => WithLp.toLp 2 ![-1 / 5, -1 / 5]
  | 3 => WithLp.toLp 2 ![1 / 10, -1 / 10]

/-- Definitional equation for `example16B`. -/
theorem example16B_def : example16B = fun k : Fin 4 ↦ match k with
  | 0 => WithLp.toLp 2 ![1 / 5, 1 / 5]
  | 1 => WithLp.toLp 2 ![-1 / 10, 1 / 5]
  | 2 => WithLp.toLp 2 ![-1 / 5, -1 / 5]
  | 3 => WithLp.toLp 2 ![1 / 10, -1 / 10] := by rfl

/-- Coordinate values of `example16B`. -/
@[simp, grind =]
theorem example16B_apply (k : Fin 4) : example16B k = match k with
  | 0 => WithLp.toLp 2 ![1 / 5, 1 / 5]
  | 1 => WithLp.toLp 2 ![-1 / 10, 1 / 5]
  | 2 => WithLp.toLp 2 ![-1 / 5, -1 / 5]
  | 3 => WithLp.toLp 2 ![1 / 10, -1 / 10] := by cases k with | mk v h => interval_cases v <;> rfl

/-- Target exponential-sum constraint function `p₁(x) = 10 - ∑_{k=1}^4 exp ⟨b_k, x⟩`. -/
noncomputable def example16P1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 - ∑ k : Fin 4, Real.exp ⟪example16B k, x⟫_ℝ

/-- Definitional equation for `example16P1`. -/
theorem example16P1_def :
    example16P1 = fun x ↦ 10 - ∑ k : Fin 4, Real.exp ⟪example16B k, x⟫_ℝ := by rfl

/-- Evaluation formula for `example16P1`. -/
@[simp, grind =]
theorem example16P1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example16P1 x = 10 - ∑ k : Fin 4, Real.exp ⟪example16B k, x⟫_ℝ := by rfl

/-- Linear objective direction `w = (1, 1/2)` for the planar exponential-sum benchmark. -/
noncomputable def example16W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]

/-- Definitional equation for `example16W`. -/
theorem example16W_def : example16W = WithLp.toLp 2 ![1, 1 / 2] := by rfl

/-- Coordinate access for `example16W`. -/
@[simp, grind =]
theorem example16W_ofLp (i : Fin 2) : example16W.ofLp i = (![1, 1 / 2] : Fin 2 → ℝ) i := by rfl

/-- `example16P1` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_example16P1 : ContDiff ℝ ∞ example16P1 :=
  (contDiff_const (c := (10 : ℝ))).sub
    (ContDiff.sum fun k _ ↦ Real.contDiff_exp.comp (innerSL ℝ (example16B k)).contDiff)

/-- `example16P1` is concave on `ℝ²`. -/
theorem concaveOn_example16P1 : ConcaveOn ℝ univ example16P1 := by
  have hexp_conv : ConvexOn ℝ univ Real.exp :=
    convexOn_univ_of_deriv2_nonneg Real.differentiable_exp
      (by rw [Real.deriv_exp]; exact Real.differentiable_exp) fun u ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_exp, Real.deriv_exp]
        exact (Real.exp_pos u).le
  have hsum_conv : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ k : Fin 4, Real.exp ⟪example16B k, x⟫_ℝ) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [smul_eq_mul] using
      (hexp_conv.comp_linearMap (innerSL ℝ (example16B k)).toLinearMap).2 hx hy ha hb hab
  have heq : example16P1 = fun x ↦ 10 + -(∑ k : Fin 4, Real.exp ⟪example16B k, x⟫_ℝ) := by
    ext x; simp [example16P1_apply, sub_eq_add_neg]
  rw [heq]
  exact (concaveOn_const (10 : ℝ) convex_univ).add hsum_conv.neg

/-- At the origin `0 ∈ ℝ²`, `example16P1 0 = 6 > 0`. -/
theorem example16P1_zero_pos : 0 < example16P1 0 := by
  rw [example16P1_apply]
  simp only [inner_zero_right, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  norm_num

/-- The feasible set `concaveSublevel example16P1` is bounded. -/
theorem isBounded_concaveSublevel_example16P1 :
    Bornology.IsBounded (concaveSublevel example16P1) := by
  refine isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 100) |>.subset
    fun x hx ↦ ?_
  rw [mem_concaveSublevel_iff, example16P1_apply] at hx
  have hk_le : ∀ k : Fin 4, ⟪example16B k, x⟫_ℝ ≤ 9 := fun k ↦ by
    have hterm : Real.exp ⟪example16B k, x⟫_ℝ ≤ ∑ j : Fin 4, Real.exp ⟪example16B j, x⟫_ℝ :=
      Finset.single_le_sum (f := fun j ↦ Real.exp ⟪example16B j, x⟫_ℝ)
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k)
    linarith [Real.add_one_le_exp ⟪example16B k, x⟫_ℝ]
  have h0 := hk_le 0; have h1 := hk_le 1; have h2 := hk_le 2; have h3 := hk_le 3
  simp only [example16B_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, cons_val_zero, cons_val_one] at h0 h1 h2 h3
  have hx0_bds : -60 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 135 / 2 := ⟨by linarith, by linarith⟩
  have hx1_bds : -135 / 2 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 45 := ⟨by linarith, by linarith⟩
  rw [mem_closedBall, dist_zero_right]
  have hns : ‖x‖ ^ 2 ≤ 100 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg x]

/-- Compactness of `concaveSublevel example16P1`. -/
theorem isCompact_concaveSublevel_example16P1 : IsCompact (concaveSublevel example16P1) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_concaveSublevel contDiff_example16P1.continuous)
    isBounded_concaveSublevel_example16P1

/-- Non-vacuous intended-domain instantiation of the single-constraint homotopy trajectory theorem
with `p₀ = unitBallQuadFun`, `p₁ = example16P1`, `f = innerSL ℝ example16W`, and `k = 0`. -/
theorem existsUnique_optimal_homotopy_path_example16 :
    let a₀ := ‖example16W‖⁻¹ • example16W
    let C := fun t ↦ concaveSublevel (concaveHomotopy unitBallQuadFun example16P1 t)
    ∃ a : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ 1 a (Ico (0 : ℝ) 1) ∧
      a 0 = a₀ ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        linearHomotopyMatrix 0 (innerSL ℝ example16W)
          (concaveHomotopy unitBallQuadFun example16P1) (a t) t *ᵥ
          (derivWithin a (Ico (0 : ℝ) 1) t).ofLp +
        linearHomotopyRhs 0 (innerSL ℝ example16W)
          (concaveHomotopy unitBallQuadFun example16P1) (a t) t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn (innerSL ℝ example16W) (C t) (a t)) ∧
      (∃ a₁ ∈ concaveSublevel example16P1, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a) ∧
      (∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a →
        a₁ ∈ concaveSublevel example16P1 ∧
        IsMaxOn (innerSL ℝ example16W) (concaveSublevel example16P1) a₁) := by
  have hw_ne : example16W ≠ 0 := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [example16W_ofLp] at h0
  have hfk : (∇ ((innerSL ℝ example16W : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
      EuclideanSpace ℝ (Fin 2) → ℝ) 0).ofLp 0 ≠ 0 := by
    have hinner : ⟪∇ ((innerSL ℝ example16W : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin 2) → ℝ) 0,
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      rw [inner_gradient_eq_fderiv_sc, (innerSL ℝ example16W).fderiv]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single,
        example16W_ofLp]
    rw [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] at hinner
    rw [hinner]; exact one_ne_zero
  have ha₀ := isMaxOn_inner_unitBallQuadFun hw_ne
  obtain ⟨a, ha_c1, ha0, ha_ode, ha_opt, _, hcl_ex, hcl_opt, _⟩ :=
    existsUnique_optimal_homotopy_path_concaveHomotopy
      (contDiff_unitBallQuadFun.of_le (by norm_num))
      (contDiff_example16P1.of_le (by norm_num))
      concaveOn_unitBallQuadFun concaveOn_example16P1
      isHessianStrictConcaveAt_unitBallQuadFun
      unitBallQuadFun_zero_pos example16P1_zero_pos
      isBounded_concaveSublevel_unitBallQuadFun isBounded_concaveSublevel_example16P1
      (innerSL ℝ example16W) hfk ⟨ha₀.1, ha₀.2.1⟩
  exact ⟨a, ha_c1, ha0, ha_ode, ha_opt, hcl_ex, hcl_opt⟩

end Papers.arxiv_2403_02095
