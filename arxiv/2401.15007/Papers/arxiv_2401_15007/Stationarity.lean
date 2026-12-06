module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Lou, Shigeng Sun, Jorge Nocedal,
   "Design Guidelines for Noise-Tolerant Optimization with Applications in Robust Design",
   arXiv:2401.15007v2, https://arxiv.org/abs/2401.15007v2, DOI: https://doi.org/10.1137/24m1632279.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Projection Geometry, Constrained Stationarity, and Relaxed Line Search Algorithms

Constrained first-order stationarity theory, noisy search-direction lower bounds, and gradient
projection algorithmic models on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms,
formalizing the optimization geometry and algorithmic primitives of `arXiv:2401.15007v2`:

1. **Euclidean projection (`Optimization.metricProj`)**: existence and uniqueness of the closest
   feasible point (`metricProj_mem_and_norm_sub_le`, `eq_metricProj_iff_norm_sub_le`,
   `existsUnique_metricProj_minimizer`), building directly on `Optimization.eq_metricProj_iff` and
   `Optimization.lipschitzWith_one_metricProj`.
2. **Constrained stationarity and noisy search directions**: `projStep`, `searchDir`,
   `noisySearchDir`, `gradNoise`, `dirNoise`, `IsFirstOrderStationary` (with `IsLocalMinOn` and
   `IsMinOn` bridges), fixed-point and inner-product stationarity equivalences, and division-free
   and `noiseSignalRatio` lower bounds on `-⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ`.
3. **Gradient projection algorithms**: `SatisfiesRelaxedArmijo`, `GP-LS` (`gpLSBacktracks`,
   `gpLSStepSize`, `gpLSStep`, `gpLSIter`), `GP-F` (`gpFixedStep`, `gpFixedIter`), and
   `GP-LS-cal` (`selfCalibrateEpsA`, `selfCalibrateAlpha0`, `gpLSCalBacktracks`,
   `gpLSCalStepSize`, `gpLSCalStep`), with feasibility, step-size bounds, and box invariants.

## Main declarations

- `Papers.arxiv_2401_15007.metricProj_mem_and_norm_sub_le`,
  `Papers.arxiv_2401_15007.eq_metricProj_iff_norm_sub_le`,
  `Papers.arxiv_2401_15007.existsUnique_metricProj_minimizer`.
- `Papers.arxiv_2401_15007.projStep`, `Papers.arxiv_2401_15007.searchDir`,
  `Papers.arxiv_2401_15007.noisySearchDir`, `Papers.arxiv_2401_15007.gradNoise`,
  `Papers.arxiv_2401_15007.dirNoise`, `Papers.arxiv_2401_15007.IsFirstOrderStationary`,
  `Papers.arxiv_2401_15007.isFirstOrderStationary_of_isLocalMinOn`,
  `Papers.arxiv_2401_15007.isFirstOrderStationary_iff_isMinOn_of_convexOn`,
  `Papers.arxiv_2401_15007.isFirstOrderStationary_iff_searchDir_eq_zero`,
  `Papers.arxiv_2401_15007.isFirstOrderStationary_iff_inner_searchDir_grad_eq_zero`,
  `Papers.arxiv_2401_15007.noiseSignalRatio`,
  `Papers.arxiv_2401_15007.neg_inner_noisySearchDir_ge_sub_norm_sq`,
  `Papers.arxiv_2401_15007.neg_inner_noisySearchDir_ge`.
- `Papers.arxiv_2401_15007.SatisfiesRelaxedArmijo`, `Papers.arxiv_2401_15007.gpLSBacktracks`,
  `Papers.arxiv_2401_15007.gpLSStepSize`, `Papers.arxiv_2401_15007.gpLSStep`,
  `Papers.arxiv_2401_15007.gpLSIter`, `Papers.arxiv_2401_15007.gpFixedStep`,
  `Papers.arxiv_2401_15007.gpFixedIter`, `Papers.arxiv_2401_15007.selfCalibrateEpsA`,
  `Papers.arxiv_2401_15007.selfCalibrateAlpha0`, `Papers.arxiv_2401_15007.gpLSCalBacktracks`,
  `Papers.arxiv_2401_15007.gpLSCalStepSize`, `Papers.arxiv_2401_15007.gpLSCalStep`.

## Source correspondence

Anchored to `siam_arxiv.tex` (`arXiv:2401.15007v2`):
- Section 4, Equation `(4.1)` and Algorithm 1 (`GP-LS`): `SatisfiesRelaxedArmijo`,
  `gpLSBacktracks`, `gpLSStepSize`, `gpLSStep`, `gpLSIter`, `gpLSStep_mem`, `gpLSIter_mem`.
- Section 5, Equation `(5.1)` (`GP-F`) and Section 5.5, Equations `(5.3)`–`(5.5)` (`GP-LS-cal`):
  `gpFixedStep`, `gpFixedIter`, `selfCalibrateEpsA`, `selfCalibrateAlpha0`, `gpLSCalBacktracks`,
  `gpLSCalStepSize`, `gpLSCalStep`.
- Section 6, Lemmas 6.1–6.5, Remark 6.1, Equations `(6.2)`–`(6.14)`, and Appendix D, Lemma D.1:
  `Optimization.metricProj`, `existsUnique_metricProj_minimizer`, `eq_metricProj_iff_norm_sub_le`,
  `Optimization.eq_metricProj_iff`, `Optimization.lipschitzWith_one_metricProj`, `searchDir`,
  `noisySearchDir`, `gradNoise`, `dirNoise`, `IsFirstOrderStationary`,
  `isFirstOrderStationary_iff_searchDir_eq_zero`,
  `isFirstOrderStationary_iff_inner_searchDir_grad_eq_zero`, `noiseSignalRatio`,
  `neg_inner_noisySearchDir_ge_sub_norm_sq`, `neg_inner_noisySearchDir_ge`.
-/

public section

open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2401_15007

/-! ### Projection onto closed convex sets -/

section Projection
variable {n : ℕ}

local notation "Euc" => EuclideanSpace ℝ (Fin n)

private lemma norm_sub_metricProj_sq_add_le {Ω : Set (Euc)} (hne : Ω.Nonempty)
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) (x : Euc) {y : Euc} (hy : y ∈ Ω) :
    ‖x - Optimization.metricProj Ω x‖ ^ 2 + ‖y - Optimization.metricProj Ω x‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hy
  have hexp := norm_sub_sq_real (x - Optimization.metricProj Ω x) (y - Optimization.metricProj Ω x)
  rw [show x - y = (x - Optimization.metricProj Ω x) - (y - Optimization.metricProj Ω x) by abel,
    hexp]
  linarith

/-- `Optimization.metricProj Ω x` belongs to `Ω` and minimizes the Euclidean distance `‖x - y‖`
over `y ∈ Ω`. -/
theorem metricProj_mem_and_norm_sub_le {Ω : Set (Euc)} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : Euc) :
    Optimization.metricProj Ω x ∈ Ω ∧ ∀ y ∈ Ω, ‖x - Optimization.metricProj Ω x‖ ≤ ‖x - y‖ := by
  refine ⟨Optimization.metricProj_mem hne hclosed hconv x, fun y hy ↦ ?_⟩
  have hsq := norm_sub_metricProj_sq_add_le hne hclosed hconv x hy
  nlinarith [sq_nonneg ‖y - Optimization.metricProj Ω x‖,
    norm_nonneg (x - Optimization.metricProj Ω x), norm_nonneg (x - y)]

/-- Distance-minimizing characterization of `Optimization.metricProj Ω x` on a nonempty closed
convex set `Ω`. -/
theorem eq_metricProj_iff_norm_sub_le {Ω : Set (Euc)} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x z : Euc) :
    z = Optimization.metricProj Ω x ↔ z ∈ Ω ∧ ∀ y ∈ Ω, ‖x - z‖ ≤ ‖x - y‖ := by
  refine ⟨fun hz ↦ hz ▸ metricProj_mem_and_norm_sub_le hne hclosed hconv x, fun ⟨hz, hmin⟩ ↦ ?_⟩
  have hsq := norm_sub_metricProj_sq_add_le hne hclosed hconv x hz
  have hle_sq : ‖x - z‖ ^ 2 ≤ ‖x - Optimization.metricProj Ω x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (hmin (Optimization.metricProj Ω x) (Optimization.metricProj_mem hne hclosed hconv x)) 2
  have hzero : ‖z - Optimization.metricProj Ω x‖ = 0 := by
    nlinarith [norm_nonneg (z - Optimization.metricProj Ω x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Existence and uniqueness of the Euclidean metric projection onto a nonempty closed convex set
`Ω`: for every `x`, there is a unique `z ∈ Ω` satisfying `‖x - z‖ ≤ ‖x - y‖` for all `y ∈ Ω`. -/
theorem existsUnique_metricProj_minimizer {Ω : Set (Euc)} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : Euc) : ∃! z : Euc, z ∈ Ω ∧ ∀ y ∈ Ω, ‖x - z‖ ≤ ‖x - y‖ :=
  ⟨Optimization.metricProj Ω x, metricProj_mem_and_norm_sub_le hne hclosed hconv x,
    fun _ hz ↦ (eq_metricProj_iff_norm_sub_le hne hclosed hconv x _).mpr hz⟩

private lemma norm_metricProj_sub_le {Ω : Set (Euc)} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x y : Euc) :
    ‖Optimization.metricProj Ω x - Optimization.metricProj Ω y‖ ≤ ‖x - y‖ := by
  have hx := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x
    (Optimization.metricProj_mem hne hclosed hconv y)
  have hy := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y
    (Optimization.metricProj_mem hne hclosed hconv x)
  set px := Optimization.metricProj Ω x
  set py := Optimization.metricProj Ω y
  have hsq : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫_ℝ := by
    have h1 : ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ ≤ 0 := add_nonpos hx hy
    have hid : ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ =
        ‖px - py‖ ^ 2 - ⟪x - y, px - py⟫_ℝ := by
      rw [show py - px = -(px - py) by abel, inner_neg_right, ← inner_neg_left, ← inner_add_left,
        show -(x - px) + (y - py) = (px - py) - (x - y) by abel,
        inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hcs := hsq.trans (real_inner_le_norm (x - y) (px - py))
  rcases eq_or_lt_of_le (norm_nonneg (px - py)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hcs) hpos

/-! ### Constrained first-order stationarity and noisy search-direction bounds -/
/-- Projected step `P_Ω[x - α₀ • g] - x` along an arbitrary vector `g`. -/
noncomputable def projStep (Ω : Set (Euc)) (α₀ : ℝ) (g x : Euc) : Euc :=
  Optimization.metricProj Ω (x - α₀ • g) - x
/-- Definitional unfolding of `projStep`. -/
theorem projStep_def (Ω : Set (Euc)) (α₀ : ℝ) (g x : Euc) :
    projStep Ω α₀ g x = Optimization.metricProj Ω (x - α₀ • g) - x := by rfl
/-- Adding `projStep Ω α₀ g x` to `x` recovers `Optimization.metricProj Ω (x - α₀ • g)`. -/
@[simp, grind =] theorem add_projStep_eq_metricProj (Ω : Set (Euc)) (α₀ : ℝ) (g x : Euc) :
    x + projStep Ω α₀ g x = Optimization.metricProj Ω (x - α₀ • g) := by rw [projStep_def]; abel
/-- With `α₀ = 0`, `projStep` vanishes at every `x ∈ Ω`. -/
@[simp, grind =] theorem projStep_zero_alpha {Ω : Set (Euc)} (g : Euc) {x : Euc}
    (hx : x ∈ Ω) : projStep Ω 0 g x = 0 := by simp [projStep_def, hx]
/-- Along `g = 0`, `projStep` vanishes at every `x ∈ Ω`. -/
@[simp, grind =] theorem projStep_zero_vec {Ω : Set (Euc)} (α₀ : ℝ) {x : Euc} (hx : x ∈ Ω) :
    projStep Ω α₀ 0 x = 0 := by simp [projStep_def, hx]
/-- Exact projected-gradient search direction `p(x) = P_Ω[x - α₀ • ∇ f x] - x`. -/
noncomputable def searchDir (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ) (x : Euc) : Euc :=
  Optimization.metricProj Ω (x - α₀ • ∇ f x) - x
/-- Definitional unfolding of `searchDir`. -/
theorem searchDir_def (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ) (x : Euc) :
    searchDir Ω α₀ f x = Optimization.metricProj Ω (x - α₀ • ∇ f x) - x := by rfl
/-- Representation of `searchDir` via `projStep`. -/
theorem searchDir_eq_projStep (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ) (x : Euc) :
    searchDir Ω α₀ f x = projStep Ω α₀ (∇ f x) x := by rfl
/-- Adding `searchDir Ω α₀ f x` to `x` yields `Optimization.metricProj Ω (x - α₀ • ∇ f x)`. -/
@[simp, grind =] theorem add_searchDir_eq_metricProj (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ)
    (x : Euc) : x + searchDir Ω α₀ f x = Optimization.metricProj Ω (x - α₀ • ∇ f x) := by
  rw [searchDir_def]; abel
/-- With `α₀ = 0`, `searchDir` vanishes at every `x ∈ Ω`. -/
@[simp, grind =] theorem searchDir_zero_alpha {Ω : Set (Euc)} (f : Euc → ℝ) {x : Euc}
    (hx : x ∈ Ω) : searchDir Ω 0 f x = 0 := by simp [searchDir_def, hx]
/-- Noisy projected-gradient search direction `p̃(x) = P_Ω[x - α₀ • g̃(x)] - x`. -/
noncomputable def noisySearchDir (Ω : Set (Euc)) (α₀ : ℝ) (gTilde : Euc → Euc)
    (x : Euc) : Euc := Optimization.metricProj Ω (x - α₀ • gTilde x) - x
/-- Definitional unfolding of `noisySearchDir`. -/
theorem noisySearchDir_def (Ω : Set (Euc)) (α₀ : ℝ) (gTilde : Euc → Euc) (x : Euc) :
    noisySearchDir Ω α₀ gTilde x = Optimization.metricProj Ω (x - α₀ • gTilde x) - x := by rfl
/-- Representation of `noisySearchDir` via `projStep`. -/
theorem noisySearchDir_eq_projStep (Ω : Set (Euc)) (α₀ : ℝ) (gTilde : Euc → Euc) (x : Euc) :
    noisySearchDir Ω α₀ gTilde x = projStep Ω α₀ (gTilde x) x := by rfl
/-- Adding `noisySearchDir Ω α₀ gTilde x` to `x` yields
`Optimization.metricProj Ω (x - α₀ • gTilde x)`. -/
@[simp, grind =] theorem add_noisySearchDir_eq_metricProj (Ω : Set (Euc)) (α₀ : ℝ)
    (gTilde : Euc → Euc) (x : Euc) :
    x + noisySearchDir Ω α₀ gTilde x = Optimization.metricProj Ω (x - α₀ • gTilde x) := by
  rw [noisySearchDir_def]; abel
/-- For a constant vector field `fun _ ↦ g`, `noisySearchDir` reduces to `projStep Ω α₀ g x`. -/
@[simp] theorem noisySearchDir_const (Ω : Set (Euc)) (α₀ : ℝ) (g x : Euc) :
    noisySearchDir Ω α₀ (fun _ ↦ g) x = projStep Ω α₀ g x := by rfl
/-- When the gradient oracle is exact (`gTilde = ∇ f`), `noisySearchDir` equals `searchDir`. -/
@[simp, grind =] theorem noisySearchDir_grad (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ)
    (x : Euc) : noisySearchDir Ω α₀ (∇ f) x = searchDir Ω α₀ f x := by rfl
/-- Gradient noise vector `δ_g(x) = (-g̃(x)) - (-∇ f x)`. -/
noncomputable def gradNoise (f : Euc → ℝ) (gTilde : Euc → Euc) (x : Euc) : Euc :=
  (-gTilde x) - (-∇ f x)
/-- Definitional unfolding of `gradNoise`. -/
theorem gradNoise_def (f : Euc → ℝ) (gTilde : Euc → Euc) (x : Euc) :
    gradNoise f gTilde x = (-gTilde x) - (-∇ f x) := by rfl
/-- Algebraic simplification `gradNoise f gTilde x = ∇ f x - gTilde x`. -/
@[simp, grind =] theorem gradNoise_eq_sub (f : Euc → ℝ) (gTilde : Euc → Euc) (x : Euc) :
    gradNoise f gTilde x = ∇ f x - gTilde x := by rw [gradNoise_def]; abel
/-- Symmetry of the gradient noise norm: `‖gradNoise f gTilde x‖ = ‖gTilde x - ∇ f x‖`. -/
theorem norm_gradNoise_eq (f : Euc → ℝ) (gTilde : Euc → Euc) (x : Euc) :
    ‖gradNoise f gTilde x‖ = ‖gTilde x - ∇ f x‖ := by rw [gradNoise_eq_sub, norm_sub_rev]
/-- Search-direction noise vector `δ_p(x) = p̃(x) - p(x)`. -/
noncomputable def dirNoise (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ) (gTilde : Euc → Euc)
    (x : Euc) : Euc := noisySearchDir Ω α₀ gTilde x - searchDir Ω α₀ f x
/-- Definitional unfolding of `dirNoise`. -/
theorem dirNoise_def (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ) (gTilde : Euc → Euc)
    (x : Euc) : dirNoise Ω α₀ f gTilde x = noisySearchDir Ω α₀ gTilde x - searchDir Ω α₀ f x := by
  rfl
/-- `dirNoise` equals
`Optimization.metricProj Ω (x - α₀ • gTilde x) - Optimization.metricProj Ω (x - α₀ • ∇ f x)`. -/
theorem dirNoise_eq_metricProj_sub_metricProj (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ)
    (gTilde : Euc → Euc) (x : Euc) :
    dirNoise Ω α₀ f gTilde x =
      Optimization.metricProj Ω (x - α₀ • gTilde x) -
        Optimization.metricProj Ω (x - α₀ • ∇ f x) := by
  rw [dirNoise_def, noisySearchDir_def, searchDir_def]; abel
/-- Adding `dirNoise` to `searchDir` recovers `noisySearchDir`. -/
@[simp, grind =] theorem add_dirNoise_eq_noisySearchDir (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ)
    (gTilde : Euc → Euc) (x : Euc) :
    searchDir Ω α₀ f x + dirNoise Ω α₀ f gTilde x = noisySearchDir Ω α₀ gTilde x := by
  rw [dirNoise_def]; abel
/-- With exact gradients (`gTilde = ∇ f`), `dirNoise` vanishes identically. -/
@[simp, grind =] theorem dirNoise_grad (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ) (x : Euc) :
    dirNoise Ω α₀ f (∇ f) x = 0 := by simp [dirNoise_def]
/-- First-order stationarity for constrained minimization of `f` over `Ω`: `xStar ∈ Ω`,
`DifferentiableAt ℝ f xStar`, and `0 ≤ ⟪∇ f xStar, y - xStar⟫_ℝ` for every feasible `y ∈ Ω`. -/
def IsFirstOrderStationary (Ω : Set (Euc)) (f : Euc → ℝ) (xStar : Euc) : Prop :=
  xStar ∈ Ω ∧ DifferentiableAt ℝ f xStar ∧ ∀ y ∈ Ω, 0 ≤ ⟪∇ f xStar, y - xStar⟫_ℝ
/-- Definitional unfolding of `IsFirstOrderStationary`. -/
theorem isFirstOrderStationary_def (Ω : Set (Euc)) (f : Euc → ℝ) (xStar : Euc) :
    IsFirstOrderStationary Ω f xStar =
      (xStar ∈ Ω ∧ DifferentiableAt ℝ f xStar ∧ ∀ y ∈ Ω, 0 ≤ ⟪∇ f xStar, y - xStar⟫_ℝ) := by rfl
/-- Equivalence unfolding `IsFirstOrderStationary`. -/
@[simp, grind =] theorem isFirstOrderStationary_iff {Ω : Set (Euc)} {f : Euc → ℝ}
    {xStar : Euc} :
    IsFirstOrderStationary Ω f xStar ↔
      xStar ∈ Ω ∧ DifferentiableAt ℝ f xStar ∧ ∀ y ∈ Ω, 0 ≤ ⟪∇ f xStar, y - xStar⟫_ℝ :=
  Iff.rfl
/-- Necessary optimality condition: any local minimizer `xStar ∈ Ω` of a differentiable function
`f` on a convex set `Ω` satisfies `IsFirstOrderStationary Ω f xStar`. -/
theorem isFirstOrderStationary_of_isLocalMinOn {Ω : Set (Euc)} {f : Euc → ℝ} {xStar : Euc}
    (hconv : Convex ℝ Ω) (hx : xStar ∈ Ω) (hdiff : DifferentiableAt ℝ f xStar)
    (hmin : IsLocalMinOn f Ω xStar) : IsFirstOrderStationary Ω f xStar := by
  refine ⟨hx, hdiff, fun y hy ↦ ?_⟩
  have htan : y - xStar ∈ posTangentConeAt Ω xStar :=
    sub_mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hx hy)
  have hfderiv : HasFDerivWithinAt f (InnerProductSpace.toDual ℝ _ (∇ f xStar)) Ω xStar :=
    hdiff.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hmin.hasFDerivWithinAt_nonneg hfderiv htan
/-- For a convex objective `f` on a convex set `Ω` that is differentiable on `Ω`, first-order
stationarity at `xStar ∈ Ω` is equivalent to global optimality `IsMinOn f Ω xStar`. -/
theorem isFirstOrderStationary_iff_isMinOn_of_convexOn {Ω : Set (Euc)} {f : Euc → ℝ}
    {xStar : Euc} (hconv : Convex ℝ Ω) (hf : ConvexOn ℝ Ω f) (hx : xStar ∈ Ω)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z) :
    IsFirstOrderStationary Ω f xStar ↔ IsMinOn f Ω xStar := by
  refine ⟨fun hstat ↦ isMinOn_iff.mpr fun y hy ↦ ?_,
    fun hmin ↦ isFirstOrderStationary_of_isLocalMinOn hconv hx (hdiff xStar hx) hmin.isLocalMinOn⟩
  by_contra hlt; push Not at hlt
  set δ : ℝ := f xStar - f y; have hδ : 0 < δ := sub_pos.mpr hlt
  set d : Euc := y - xStar
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr fun hd0 ↦
    lt_irrefl (f xStar) (by rwa [sub_eq_zero.mp hd0] at hlt)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
    ((hasGradientAt_iff_isLittleO_nhds_zero.mp (hdiff xStar hx).hasGradientAt).def
      (show 0 < δ / (2 * ‖d‖) by positivity))
  set t : ℝ := min (1 / 2) (r / (2 * ‖d‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_norm : ‖t • d‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (r / (2 * ‖d‖))) hd_pos.le
    have heq : (r / (2 * ‖d‖)) * ‖d‖ = r / 2 := by field_simp [hd_pos.ne']
    linarith
  have herr : ‖f (xStar + t • d) - f xStar - ⟪∇ f xStar, t • d⟫_ℝ‖ ≤
      (δ / (2 * ‖d‖)) * ‖t • d‖ := hr (by simpa [Metric.mem_ball, dist_zero_right] using ht_norm)
  have herr_val : (δ / (2 * ‖d‖)) * ‖t • d‖ = t * δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; field_simp [hd_pos.ne']
  have hconv_le : f (xStar + t • d) ≤ (1 - t) * f xStar + t * f y := by
    rw [show xStar + t • d = (1 - t) • xStar + t • y by
      dsimp only [d]; rw [smul_sub, sub_smul, one_smul]; abel]
    simpa only [smul_eq_mul] using hf.2 hx hy (by linarith) ht_pos.le (sub_add_cancel 1 t)
  have hinner_nonneg : 0 ≤ ⟪∇ f xStar, t • d⟫_ℝ := by
    rw [real_inner_smul_right]; exact mul_nonneg ht_pos.le (hstat.2.2 y hy)
  have habs : |f (xStar + t • d) - f xStar - ⟪∇ f xStar, t • d⟫_ℝ| ≤ t * δ / 2 := by
    rwa [Real.norm_eq_abs, herr_val] at herr
  have hlow := (abs_le.mp habs).1
  have hupp : f (xStar + t • d) - f xStar ≤ -(t * δ) := by dsimp only [δ]; nlinarith
  nlinarith
/-- Squared-norm upper bound for a projected step along any vector `g`:
`‖projStep Ω α₀ g x‖ ^ 2 ≤ -α₀ * ⟪projStep Ω α₀ g x, g⟫_ℝ`. -/
theorem norm_projStep_sq_le {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) (α₀ : ℝ) (g : Euc) :
    ‖projStep Ω α₀ g x‖ ^ 2 ≤ -α₀ * ⟪projStep Ω α₀ g x, g⟫_ℝ := by
  set p := projStep Ω α₀ g x
  have hvi := Optimization.inner_sub_metricProj_le_zero ⟨x, hx⟩ hclosed hconv (x - α₀ • g) hx
  rw [show (x - α₀ • g) - Optimization.metricProj Ω (x - α₀ • g) = -p - α₀ • g by
      dsimp only [p]; rw [projStep_def]; abel,
    show x - Optimization.metricProj Ω (x - α₀ • g) = -p by
      dsimp only [p]; rw [projStep_def]; abel,
    inner_sub_left, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_comm p g] at hvi
  linarith
/-- Nonnegativity of `-⟪projStep Ω α₀ g x, g⟫_ℝ` for `0 < α₀` and `x ∈ Ω`. -/
theorem neg_inner_projStep_nonneg {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {x : Euc} (hx : x ∈ Ω) (g : Euc) :
    0 ≤ -⟪projStep Ω α₀ g x, g⟫_ℝ := by
  nlinarith [norm_projStep_sq_le hclosed hconv hx α₀ g, sq_nonneg ‖projStep Ω α₀ g x‖]
/-- Nonpositivity of `⟪projStep Ω α₀ g x, g⟫_ℝ` for `0 < α₀` and `x ∈ Ω`. -/
theorem inner_projStep_nonpos {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {x : Euc} (hx : x ∈ Ω) (g : Euc) :
    ⟪projStep Ω α₀ g x, g⟫_ℝ ≤ 0 := by linarith [neg_inner_projStep_nonneg hclosed hconv hα₀ hx g]
/-- Squared-norm upper bound `‖searchDir Ω α₀ f x‖ ^ 2 ≤ -α₀ * ⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ`. -/
theorem norm_searchDir_sq_le {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) (α₀ : ℝ) (f : Euc → ℝ) :
    ‖searchDir Ω α₀ f x‖ ^ 2 ≤ -α₀ * ⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ :=
  norm_projStep_sq_le hclosed hconv hx α₀ (∇ f x)
/-- Nonnegativity of the exact stationarity measure `-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ`. -/
theorem neg_inner_searchDir_grad_nonneg {Ω : Set (Euc)} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) {x : Euc} (hx : x ∈ Ω) (f : Euc → ℝ) :
    0 ≤ -⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ :=
  neg_inner_projStep_nonneg hclosed hconv hα₀ hx (∇ f x)
/-- Descent-direction inequality `⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ ≤ 0`. -/
theorem inner_searchDir_grad_nonpos {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {x : Euc} (hx : x ∈ Ω) (f : Euc → ℝ) :
    ⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ ≤ 0 :=
  inner_projStep_nonpos hclosed hconv hα₀ hx (∇ f x)
/-- Identity `|⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ| = -⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ` on `Ω`. -/
theorem abs_inner_searchDir_grad_eq_neg {Ω : Set (Euc)} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) {x : Euc} (hx : x ∈ Ω) (f : Euc → ℝ) :
    |⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ| = -⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ :=
  abs_of_nonpos (inner_searchDir_grad_nonpos hclosed hconv hα₀ hx f)
/-- Squared-norm upper bound for the noisy search direction:
`‖noisySearchDir Ω α₀ gTilde x‖ ^ 2 ≤ -α₀ * ⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ`. -/
theorem norm_noisySearchDir_sq_le {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) (α₀ : ℝ) (gTilde : Euc → Euc) :
    ‖noisySearchDir Ω α₀ gTilde x‖ ^ 2 ≤ -α₀ * ⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ :=
  norm_projStep_sq_le hclosed hconv hx α₀ (gTilde x)
/-- Nonnegativity of `-⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ`. -/
theorem neg_inner_noisySearchDir_nonneg {Ω : Set (Euc)} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) {x : Euc} (hx : x ∈ Ω) (gTilde : Euc → Euc) :
    0 ≤ -⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ :=
  neg_inner_projStep_nonneg hclosed hconv hα₀ hx (gTilde x)
/-- Nonpositivity of `⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ`. -/
theorem inner_noisySearchDir_nonpos {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {x : Euc} (hx : x ∈ Ω) (gTilde : Euc → Euc) :
    ⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ ≤ 0 :=
  inner_projStep_nonpos hclosed hconv hα₀ hx (gTilde x)
/-- Fixed-point search-direction characterization of first-order stationarity: for `xStar ∈ Ω`,
`DifferentiableAt ℝ f xStar`, and `0 < α₀`,
`IsFirstOrderStationary Ω f xStar ↔ searchDir Ω α₀ f xStar = 0`. -/
theorem isFirstOrderStationary_iff_searchDir_eq_zero {Ω : Set (Euc)} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (f : Euc → ℝ) {xStar : Euc} (hx : xStar ∈ Ω)
    (hdiff : DifferentiableAt ℝ f xStar) :
    IsFirstOrderStationary Ω f xStar ↔ searchDir Ω α₀ f xStar = 0 := by
  refine ⟨fun hstat ↦ ?_, fun hp ↦ ⟨hx, hdiff, fun y hy ↦ ?_⟩⟩
  · have hp_mem := Optimization.metricProj_mem ⟨xStar, hx⟩ hclosed hconv (xStar - α₀ • ∇ f xStar)
    have hge : 0 ≤ ⟪searchDir Ω α₀ f xStar, ∇ f xStar⟫_ℝ := by
      rw [searchDir_def, real_inner_comm]; exact hstat.2.2 _ hp_mem
    have hsq := norm_searchDir_sq_le hclosed hconv hx α₀ f
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (searchDir Ω α₀ f xStar)])
  · have heq : xStar = Optimization.metricProj Ω (xStar - α₀ • ∇ f xStar) :=
      (sub_eq_zero.mp (searchDir_def Ω α₀ f xStar ▸ hp)).symm
    have hvi := ((Optimization.eq_metricProj_iff ⟨xStar, hx⟩ hclosed hconv).mp heq).2 y hy
    rw [show (xStar - α₀ • ∇ f xStar) - xStar = -(α₀ • ∇ f xStar) by abel,
      inner_neg_left, real_inner_smul_left] at hvi
    nlinarith
/-- Directional-derivative characterization of first-order stationarity: for `xStar ∈ Ω`,
`DifferentiableAt ℝ f xStar`, and `0 < α₀`,
`IsFirstOrderStationary Ω f xStar ↔ ⟪searchDir Ω α₀ f xStar, ∇ f xStar⟫_ℝ = 0`. -/
theorem isFirstOrderStationary_iff_inner_searchDir_grad_eq_zero {Ω : Set (Euc)}
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (f : Euc → ℝ)
    {xStar : Euc} (hx : xStar ∈ Ω) (hdiff : DifferentiableAt ℝ f xStar) :
    IsFirstOrderStationary Ω f xStar ↔ ⟪searchDir Ω α₀ f xStar, ∇ f xStar⟫_ℝ = 0 := by
  rw [isFirstOrderStationary_iff_searchDir_eq_zero hclosed hconv hα₀ f hx hdiff]
  refine ⟨fun hp ↦ by simp [hp], fun h0 ↦ ?_⟩
  have hsq := norm_searchDir_sq_le hclosed hconv hx α₀ f
  rw [h0, mul_zero] at hsq
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (searchDir Ω α₀ f xStar)])
/-- Strict positivity of `-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ` characterizes non-stationarity of
`x ∈ Ω` when `DifferentiableAt ℝ f x`. -/
theorem neg_inner_searchDir_grad_pos_iff_not_stationary {Ω : Set (Euc)} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (f : Euc → ℝ) {x : Euc} (hx : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ f x) :
    0 < -⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ ↔ ¬ IsFirstOrderStationary Ω f x := by
  rw [isFirstOrderStationary_iff_inner_searchDir_grad_eq_zero hclosed hconv hα₀ f hx hdiff]
  have hnn := neg_inner_searchDir_grad_nonneg hclosed hconv hα₀ hx f
  exact ⟨fun h h0 ↦ by linarith, fun h ↦ lt_of_le_of_ne hnn fun hzero ↦ h (by linarith)⟩
/-- Vector-level Lipschitz perturbation bound: for nonempty closed convex `Ω` and `0 ≤ α₀`,
`‖projStep Ω α₀ gTildeVec x - projStep Ω α₀ g x‖ ≤ α₀ * ‖g - gTildeVec‖`. -/
theorem norm_projStep_sub_projStep_le {Ω : Set (Euc)} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (g gTildeVec x : Euc) :
    ‖projStep Ω α₀ gTildeVec x - projStep Ω α₀ g x‖ ≤ α₀ * ‖g - gTildeVec‖ := by
  rw [show projStep Ω α₀ gTildeVec x - projStep Ω α₀ g x =
      Optimization.metricProj Ω (x - α₀ • gTildeVec) - Optimization.metricProj Ω (x - α₀ • g) by
        rw [projStep_def, projStep_def]; abel]
  calc ‖Optimization.metricProj Ω (x - α₀ • gTildeVec) - Optimization.metricProj Ω (x - α₀ • g)‖
      ≤ ‖(x - α₀ • gTildeVec) - (x - α₀ • g)‖ := norm_metricProj_sub_le hne hclosed hconv _ _
    _ = ‖α₀ • (g - gTildeVec)‖ := by rw [show (x - α₀ • gTildeVec) - (x - α₀ • g) =
        α₀ • (g - gTildeVec) by rw [smul_sub]; abel]
    _ = α₀ * ‖g - gTildeVec‖ := by rw [norm_smul, Real.norm_of_nonneg hα₀]
/-- Search-direction noise bound: for nonempty closed convex `Ω` and `0 ≤ α₀`,
`‖dirNoise Ω α₀ f gTilde x‖ ≤ α₀ * ‖gradNoise f gTilde x‖`. -/
theorem norm_dirNoise_le {Ω : Set (Euc)} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (f : Euc → ℝ)
    (gTilde : Euc → Euc) (x : Euc) :
    ‖dirNoise Ω α₀ f gTilde x‖ ≤ α₀ * ‖gradNoise f gTilde x‖ := by
  simpa only [dirNoise_def, noisySearchDir_eq_projStep, searchDir_eq_projStep,
    gradNoise_eq_sub] using
    norm_projStep_sub_projStep_le hne hclosed hconv hα₀ (∇ f x) (gTilde x) x

private lemma projStep_cross_bounds {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) (α₀ : ℝ) (g gTildeVec : Euc) :
    let p := projStep Ω α₀ g x
    let pTilde := projStep Ω α₀ gTildeVec x
    let δp := pTilde - p
    (-⟪p, δp⟫_ℝ ≤ α₀ * ⟪g, δp⟫_ℝ) ∧ (⟪pTilde, δp⟫_ℝ ≤ -α₀ * ⟪gTildeVec, δp⟫_ℝ) := by
  intro p pTilde δp
  have hvi₁ := Optimization.inner_sub_metricProj_le_zero ⟨x, hx⟩ hclosed hconv (x - α₀ • g)
    (Optimization.metricProj_mem ⟨x, hx⟩ hclosed hconv (x - α₀ • gTildeVec))
  have hvi₂ := Optimization.inner_sub_metricProj_le_zero ⟨x, hx⟩ hclosed hconv
    (x - α₀ • gTildeVec) (Optimization.metricProj_mem ⟨x, hx⟩ hclosed hconv (x - α₀ • g))
  rw [show (x - α₀ • g) - Optimization.metricProj Ω (x - α₀ • g) = -p - α₀ • g by
      dsimp only [p]; rw [projStep_def]; abel,
    show Optimization.metricProj Ω (x - α₀ • gTildeVec) -
        Optimization.metricProj Ω (x - α₀ • g) = δp by
      dsimp only [δp, p, pTilde]; rw [projStep_def, projStep_def]; abel,
    inner_sub_left, inner_neg_left, real_inner_smul_left] at hvi₁
  rw [show (x - α₀ • gTildeVec) - Optimization.metricProj Ω (x - α₀ • gTildeVec) =
        -pTilde - α₀ • gTildeVec by
      dsimp only [pTilde]; rw [projStep_def]; abel,
    show Optimization.metricProj Ω (x - α₀ • g) -
        Optimization.metricProj Ω (x - α₀ • gTildeVec) = -δp by
      dsimp only [δp, p, pTilde]; rw [projStep_def, projStep_def]; abel,
    inner_sub_left, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg,
    real_inner_smul_left] at hvi₂
  exact ⟨by linarith, by linarith⟩
/-- Vector-level monotonicity of projected-step perturbations: for `x ∈ Ω` and `0 < α₀`,
`(1 / α₀) * ‖δp‖ ^ 2 ≤ ⟪δp, g - gTildeVec⟫_ℝ` and `0 ≤ ⟪δp, g - gTildeVec⟫_ℝ`. -/
theorem inner_projStep_sub_ge {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (g gTildeVec : Euc) :
    (1 / α₀) * ‖projStep Ω α₀ gTildeVec x - projStep Ω α₀ g x‖ ^ 2 ≤
      ⟪projStep Ω α₀ gTildeVec x - projStep Ω α₀ g x, g - gTildeVec⟫_ℝ ∧
    0 ≤ ⟪projStep Ω α₀ gTildeVec x - projStep Ω α₀ g x, g - gTildeVec⟫_ℝ := by
  set p := projStep Ω α₀ g x; set pTilde := projStep Ω α₀ gTildeVec x; set δp := pTilde - p
  obtain ⟨h1, h2⟩ := projStep_cross_bounds hclosed hconv hx α₀ g gTildeVec
  have hsum : ‖δp‖ ^ 2 ≤ α₀ * ⟪δp, g - gTildeVec⟫_ℝ := by
    have hnorm : ⟪pTilde, δp⟫_ℝ - ⟪p, δp⟫_ℝ = ‖δp‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hdiff : ⟪g, δp⟫_ℝ - ⟪gTildeVec, δp⟫_ℝ = ⟪δp, g - gTildeVec⟫_ℝ := by
      rw [← inner_sub_left, real_inner_comm]
    nlinarith
  have hdiv : (1 / α₀) * ‖δp‖ ^ 2 ≤ ⟪δp, g - gTildeVec⟫_ℝ := by rwa [one_div, inv_mul_le_iff₀ hα₀]
  exact ⟨hdiv, le_trans (by positivity) hdiv⟩
/-- Monotonicity lower bound on `⟪dirNoise Ω α₀ f gTilde x, gradNoise f gTilde x⟫_ℝ`:
`(1 / α₀) * ‖dirNoise‖ ^ 2 ≤ ⟪dirNoise, gradNoise⟫_ℝ` and `0 ≤ ⟪dirNoise, gradNoise⟫_ℝ`. -/
theorem inner_dirNoise_gradNoise_ge {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (f : Euc → ℝ) (gTilde : Euc → Euc) :
    (1 / α₀) * ‖dirNoise Ω α₀ f gTilde x‖ ^ 2 ≤
      ⟪dirNoise Ω α₀ f gTilde x, gradNoise f gTilde x⟫_ℝ ∧
    0 ≤ ⟪dirNoise Ω α₀ f gTilde x, gradNoise f gTilde x⟫_ℝ := by
  simpa only [dirNoise_def, noisySearchDir_eq_projStep, searchDir_eq_projStep,
    gradNoise_eq_sub] using inner_projStep_sub_ge hclosed hconv hx hα₀ (∇ f x) (gTilde x)
/-- Vector-level cross-term lower bound: for closed convex `Ω`, `x ∈ Ω`, and `0 < α₀`,
`-⟪g, δp⟫_ℝ ≥ (1 / 2) * ⟪p, g⟫_ℝ - (3 * α₀ / 2) * ‖g - gTildeVec‖ ^ 2`. -/
theorem neg_inner_grad_projStep_sub_ge {Ω : Set (Euc)} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : Euc} (hx : x ∈ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (g gTildeVec : Euc) :
    -⟪g, projStep Ω α₀ gTildeVec x - projStep Ω α₀ g x⟫_ℝ ≥
      (1 / 2) * ⟪projStep Ω α₀ g x, g⟫_ℝ - (3 * α₀ / 2) * ‖g - gTildeVec‖ ^ 2 := by
  set p := projStep Ω α₀ g x; set pTilde := projStep Ω α₀ gTildeVec x
  set δp := pTilde - p; set δg := g - gTildeVec
  have h2 := (projStep_cross_bounds hclosed hconv hx α₀ g gTildeVec).2
  have hsplit_g : ⟪gTildeVec, δp⟫_ℝ = ⟪g, δp⟫_ℝ - ⟪δp, δg⟫_ℝ := by
    rw [show gTildeVec = g - δg by dsimp only [δg]; abel, inner_sub_left, real_inner_comm δg δp]
  have hsplit_p : ⟪pTilde, δp⟫_ℝ = ⟪p, δp⟫_ℝ + ‖δp‖ ^ 2 := by
    rw [show pTilde = p + δp by dsimp only [δp]; abel, inner_add_left, real_inner_self_eq_norm_sq]
  have hδp : ‖δp‖ ≤ α₀ * ‖δg‖ :=
    norm_projStep_sub_projStep_le ⟨x, hx⟩ hclosed hconv hα₀.le g gTildeVec x
  have hp_sq : ‖p‖ ^ 2 ≤ -α₀ * ⟪p, g⟫_ℝ := norm_projStep_sq_le hclosed hconv hx α₀ g
  have hcs_p : -‖p‖ * ‖δp‖ ≤ ⟪p, δp⟫_ℝ := by
    linarith [abs_real_inner_le_norm p δp, neg_abs_le ⟪p, δp⟫_ℝ]
  have hp_δp : -α₀ * ‖p‖ * ‖δg‖ ≤ ⟪p, δp⟫_ℝ := by nlinarith [norm_nonneg p]
  have hδp_δg : ⟪δp, δg⟫_ℝ ≤ α₀ * ‖δg‖ ^ 2 := by
    nlinarith [real_inner_le_norm δp δg, norm_nonneg δg]
  have hscaled : α₀ * (-⟪g, δp⟫_ℝ) ≥ α₀ * ((1 / 2) * ⟪p, g⟫_ℝ - (3 * α₀ / 2) * ‖δg‖ ^ 2) := by
    nlinarith [sq_nonneg (‖p‖ - α₀ * ‖δg‖), sq_nonneg ‖δp‖]
  exact le_of_mul_le_mul_left hscaled hα₀
/-- Division-free cross-term lower bound: for closed convex `Ω`, `x ∈ Ω`, and `0 < α₀`,
`-⟪∇ f x, dirNoise Ω α₀ f gTilde x⟫_ℝ ≥
  (1 / 2) * ⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ - (3 * α₀ / 2) * ‖gradNoise f gTilde x‖ ^ 2`. -/
theorem neg_inner_grad_dirNoise_ge {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (f : Euc → ℝ) (gTilde : Euc → Euc) :
    -⟪∇ f x, dirNoise Ω α₀ f gTilde x⟫_ℝ ≥
      (1 / 2) * ⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ - (3 * α₀ / 2) * ‖gradNoise f gTilde x‖ ^ 2 := by
  simpa only [dirNoise_def, noisySearchDir_eq_projStep, searchDir_eq_projStep,
    gradNoise_eq_sub] using neg_inner_grad_projStep_sub_ge hclosed hconv hx hα₀ (∇ f x) (gTilde x)
/-- Vector-level division-free lower bound on `-⟪projStep Ω α₀ gTildeVec x, gTildeVec⟫_ℝ` in terms
of `-⟪projStep Ω α₀ g x, g⟫_ℝ` and `‖g - gTildeVec‖ ^ 2`, valid for arbitrary vectors `g` and
`gTildeVec` (supporting both state-dependent and sample-inconsistent trajectories). -/
theorem neg_inner_projStep_ge_sub_norm_sq {Ω : Set (Euc)} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : Euc} (hx : x ∈ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (g gTildeVec : Euc) :
    -⟪projStep Ω α₀ gTildeVec x, gTildeVec⟫_ℝ ≥
      (1 / 2 - α₀ / 2) * (-⟪projStep Ω α₀ g x, g⟫_ℝ) -
        (3 * α₀ / 2 + 1 / 2) * ‖g - gTildeVec‖ ^ 2 := by
  set p := projStep Ω α₀ g x; set pTilde := projStep Ω α₀ gTildeVec x
  set δp := pTilde - p; set δg := g - gTildeVec
  have hdecomp : -⟪pTilde, gTildeVec⟫_ℝ =
      -⟪p, g⟫_ℝ + (-⟪g, δp⟫_ℝ) + ⟪p, δg⟫_ℝ + ⟪δp, δg⟫_ℝ := by
    have hp : pTilde = p + δp := by dsimp only [δp]; abel
    have hg : gTildeVec = g - δg := by dsimp only [δg]; abel
    rw [hp, inner_add_left, hg, inner_sub_right p g δg, inner_sub_right δp g δg,
      real_inner_comm δp g]
    ring
  have hcs : -‖p‖ * ‖δg‖ ≤ ⟪p, δg⟫_ℝ := by
    linarith [abs_real_inner_le_norm p δg, neg_abs_le ⟪p, δg⟫_ℝ]
  nlinarith [neg_inner_grad_projStep_sub_ge hclosed hconv hx hα₀ g gTildeVec,
    (inner_projStep_sub_ge hclosed hconv hx hα₀ g gTildeVec).2,
    norm_projStep_sq_le hclosed hconv hx α₀ g, sq_nonneg (‖p‖ - ‖δg‖)]
/-- Division-free lower bound on the noisy stationarity measure: for closed convex `Ω`, `x ∈ Ω`,
and `0 < α₀`,
`-⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ ≥
  (1 / 2 - α₀ / 2) * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) -
    (3 * α₀ / 2 + 1 / 2) * ‖gradNoise f gTilde x‖ ^ 2`. -/
theorem neg_inner_noisySearchDir_ge_sub_norm_sq {Ω : Set (Euc)} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : Euc} (hx : x ∈ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) (f : Euc → ℝ)
    (gTilde : Euc → Euc) :
    -⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ ≥
      (1 / 2 - α₀ / 2) * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) -
        (3 * α₀ / 2 + 1 / 2) * ‖gradNoise f gTilde x‖ ^ 2 := by
  simpa only [noisySearchDir_eq_projStep, searchDir_eq_projStep, gradNoise_eq_sub] using
    neg_inner_projStep_ge_sub_norm_sq hclosed hconv hx hα₀ (∇ f x) (gTilde x)
/-- Noise-to-signal ratio `γ(x) = ‖gradNoise f gTilde x‖ / √(-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)`. -/
noncomputable def noiseSignalRatio (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ)
    (gTilde : Euc → Euc) (x : Euc) : ℝ :=
  ‖gradNoise f gTilde x‖ / Real.sqrt (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)
/-- Definitional unfolding of `noiseSignalRatio`. -/
theorem noiseSignalRatio_def (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ) (gTilde : Euc → Euc)
    (x : Euc) :
    noiseSignalRatio Ω α₀ f gTilde x =
      ‖gradNoise f gTilde x‖ / Real.sqrt (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) := by rfl
/-- When the gradient oracle is exact (`gTilde = ∇ f`), `noiseSignalRatio` equals `0`. -/
@[simp, grind =] theorem noiseSignalRatio_grad (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ)
    (x : Euc) : noiseSignalRatio Ω α₀ f (∇ f) x = 0 := by simp [noiseSignalRatio_def]
/-- `noiseSignalRatio` is always nonnegative. -/
theorem noiseSignalRatio_nonneg (Ω : Set (Euc)) (α₀ : ℝ) (f : Euc → ℝ)
    (gTilde : Euc → Euc) (x : Euc) : 0 ≤ noiseSignalRatio Ω α₀ f gTilde x :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
/-- At any non-stationary differentiable feasible point `x ∈ Ω` with `0 < α₀`, the denominator of
`noiseSignalRatio` is strictly positive and
`noiseSignalRatio Ω α₀ f gTilde x ^ 2 * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) =
  ‖gradNoise f gTilde x‖ ^ 2`. -/
theorem noiseSignalRatio_sq {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) {f : Euc → ℝ} (gTilde : Euc → Euc)
    (hdiff : DifferentiableAt ℝ f x) (hstat : ¬ IsFirstOrderStationary Ω f x) :
    noiseSignalRatio Ω α₀ f gTilde x ^ 2 * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) =
      ‖gradNoise f gTilde x‖ ^ 2 := by
  have hs : 0 < -⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ :=
    (neg_inner_searchDir_grad_pos_iff_not_stationary hclosed hconv hα₀ f hx hdiff).mpr hstat
  rw [noiseSignalRatio_def, div_pow, Real.sq_sqrt hs.le, div_mul_cancel₀ _ hs.ne']
/-- Lower bound relating the noisy stationarity measure `-⟪noisySearchDir, gTilde⟫_ℝ` to the exact
stationarity measure `-⟪searchDir, ∇ f⟫_ℝ` via `noiseSignalRatio` at any non-stationary
differentiable feasible point `x ∈ Ω`. -/
theorem neg_inner_noisySearchDir_ge {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : Euc} (hx : x ∈ Ω) {α₀ : ℝ} (hα₀ : 0 < α₀) {f : Euc → ℝ} (gTilde : Euc → Euc)
    (hdiff : DifferentiableAt ℝ f x) (hstat : ¬ IsFirstOrderStationary Ω f x) :
    -⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ ≥
      (1 / 2 - α₀ / 2 - (3 * α₀ / 2 + 1 / 2) * noiseSignalRatio Ω α₀ f gTilde x ^ 2) *
        (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) := by
  rw [ge_iff_le, sub_mul, mul_assoc, noiseSignalRatio_sq hclosed hconv hx hα₀ gTilde hdiff hstat]
  exact neg_inner_noisySearchDir_ge_sub_norm_sq hclosed hconv hx hα₀ f gTilde

/-! ### Algorithmic models: `GP-LS`, `GP-F`, and self-calibrated `GP-LS-cal` -/
/-- Relaxed Armijo sufficient decrease condition with noise margin `2 * εA`:
`fTilde (x + β • pTilde) ≤ fTilde x + c * β * ⟪gTilde, pTilde⟫_ℝ + 2 * εA`. -/
def SatisfiesRelaxedArmijo (fTilde : Euc → ℝ) (c εA : ℝ) (x gTilde pTilde : Euc) (β : ℝ) :
    Prop :=
  fTilde (x + β • pTilde) ≤ fTilde x + c * β * ⟪gTilde, pTilde⟫_ℝ + 2 * εA
/-- Definitional unfolding of `SatisfiesRelaxedArmijo`. -/
theorem satisfiesRelaxedArmijo_def (fTilde : Euc → ℝ) (c εA : ℝ) (x gTilde pTilde : Euc)
    (β : ℝ) : SatisfiesRelaxedArmijo fTilde c εA x gTilde pTilde β =
      (fTilde (x + β • pTilde) ≤ fTilde x + c * β * ⟪gTilde, pTilde⟫_ℝ + 2 * εA) := by rfl
/-- Equivalence unfolding `SatisfiesRelaxedArmijo`. -/
@[simp, grind =] theorem satisfiesRelaxedArmijo_iff {fTilde : Euc → ℝ} {c εA : ℝ}
    {x gTilde pTilde : Euc} {β : ℝ} :
    SatisfiesRelaxedArmijo fTilde c εA x gTilde pTilde β ↔
      fTilde (x + β • pTilde) ≤ fTilde x + c * β * ⟪gTilde, pTilde⟫_ℝ + 2 * εA := Iff.rfl
/-- At `β = 0`, `SatisfiesRelaxedArmijo` holds whenever `0 ≤ εA`. -/
theorem satisfiesRelaxedArmijo_zero_step (fTilde : Euc → ℝ) (c : ℝ) {εA : ℝ} (hεA : 0 ≤ εA)
    (x gTilde pTilde : Euc) : SatisfiesRelaxedArmijo fTilde c εA x gTilde pTilde 0 := by
  rw [satisfiesRelaxedArmijo_iff]; simp only [zero_smul, add_zero, mul_zero, zero_mul]; linarith
/-- Backtracking count in `GP-LS`: the smallest `j : ℕ` for which `ρ ^ j` satisfies the relaxed
Armijo condition along `noisySearchDir Ω α₀ gTilde x`, or `0` if none exists. -/
noncomputable def gpLSBacktracks (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) : ℕ :=
  @dite ℕ (∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j))
    (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)
/-- Definitional unfolding of `gpLSBacktracks`. -/
theorem gpLSBacktracks_def (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) :
    gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x =
      @dite ℕ (∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
          (noisySearchDir Ω α₀ gTilde x) (ρ ^ j))
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl
/-- When the unit step `β = 1` satisfies the relaxed Armijo condition, `gpLSBacktracks` is `0`. -/
theorem gpLSBacktracks_eq_zero_of_one {Ω : Set (Euc)} {fTilde : Euc → ℝ}
    {gTilde : Euc → Euc} {ρ c α₀ εA : ℝ} {x : Euc}
    (h0 : SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x) 1) :
    gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x = 0 := by
  have hex : ∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j) := ⟨0, by simpa using h0⟩
  rw [gpLSBacktracks_def, dite_eq_left hex, @Nat.find_eq_zero _ (Classical.decPred _) hex]
  simpa using h0
/-- Whenever a valid backtracking power `ρ ^ j` exists, `ρ ^ gpLSBacktracks` satisfies the relaxed
Armijo condition. -/
theorem gpLSBacktracks_spec {Ω : Set (Euc)} {fTilde : Euc → ℝ} {gTilde : Euc → Euc}
    {ρ c α₀ εA : ℝ} {x : Euc}
    (h : ∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) :
    SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x)
      (ρ ^ gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x) := by
  rw [gpLSBacktracks_def, dite_eq_left h]; exact @Nat.find_spec _ (Classical.decPred _) h
/-- Minimality of `gpLSBacktracks`: every smaller exponent `j < gpLSBacktracks` violates the
relaxed Armijo condition. -/
theorem gpLSBacktracks_min {Ω : Set (Euc)} {fTilde : Euc → ℝ} {gTilde : Euc → Euc}
    {ρ c α₀ εA : ℝ} {x : Euc}
    (h : ∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j))
    {j : ℕ} (hj : j < gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x) :
    ¬ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x) (ρ ^ j) := by
  rw [gpLSBacktracks_def, dite_eq_left h] at hj; exact @Nat.find_min _ (Classical.decPred _) h j hj
/-- Upper bound on `gpLSBacktracks` from any admissible backtracking index `j`. -/
theorem gpLSBacktracks_le {Ω : Set (Euc)} {fTilde : Euc → ℝ} {gTilde : Euc → Euc}
    {ρ c α₀ εA : ℝ} {x : Euc} {j : ℕ}
    (hj : SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) :
    gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x ≤ j := by
  have hex : ∃ m : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ m) := ⟨j, hj⟩
  rw [gpLSBacktracks_def, dite_eq_left hex]; exact @Nat.find_min' _ (Classical.decPred _) hex j hj
/-- Accepted backtracking step size `β(x) = ρ ^ gpLSBacktracks` in `GP-LS`. -/
noncomputable def gpLSStepSize (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) : ℝ :=
  ρ ^ gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x
/-- Definitional unfolding of `gpLSStepSize`. -/
theorem gpLSStepSize_def (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) :
    gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x = ρ ^ gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x := by
  rfl
/-- At `ρ = 1`, `gpLSStepSize` equals `1`. -/
@[simp, grind =] theorem gpLSStepSize_one_rho (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) (c α₀ εA : ℝ) (x : Euc) :
    gpLSStepSize Ω fTilde gTilde 1 c α₀ εA x = 1 := by simp [gpLSStepSize_def]
/-- Strict positivity of `gpLSStepSize` when `0 < ρ`. -/
theorem gpLSStepSize_pos (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    {ρ : ℝ} (hρ : 0 < ρ) (c α₀ εA : ℝ) (x : Euc) :
    0 < gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x := pow_pos hρ _
/-- Upper bound `gpLSStepSize ≤ 1` for `0 ≤ ρ ≤ 1`. -/
theorem gpLSStepSize_le_one (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (c α₀ εA : ℝ) (x : Euc) :
    gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x ≤ 1 := pow_le_one₀ hρ0 hρ1
/-- Whenever a valid backtracking step exists, `gpLSStepSize` satisfies the relaxed Armijo
condition. -/
theorem gpLSStepSize_spec {Ω : Set (Euc)} {fTilde : Euc → ℝ} {gTilde : Euc → Euc}
    {ρ c α₀ εA : ℝ} {x : Euc}
    (h : ∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) :
    SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x) :=
  gpLSBacktracks_spec h
/-- If the relaxed Armijo condition holds for all `β ∈ (0, B]` with `0 < B` and `0 < ρ < 1`, then
the backtracking search terminates and `min 1 (ρ * B) ≤ gpLSStepSize`. -/
theorem gpLSStepSize_ge_min_of_forall_le {Ω : Set (Euc)} {fTilde : Euc → ℝ}
    {gTilde : Euc → Euc} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {c α₀ εA B : ℝ} (hB : 0 < B)
    {x : Euc}
    (hhold : ∀ β : ℝ, 0 < β → β ≤ B →
      SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x) β) :
    (∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) ∧
    min 1 (ρ * B) ≤ gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x := by
  have htend : Filter.Tendsto (fun j : ℕ ↦ ρ ^ j) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  obtain ⟨j₀, hj₀⟩ := (htend.eventually (gt_mem_nhds hB)).exists
  have hex : ∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j) := ⟨j₀, hhold (ρ ^ j₀) (pow_pos hρ0 j₀) hj₀.le⟩
  refine ⟨hex, ?_⟩
  rw [gpLSStepSize_def]
  rcases Nat.eq_zero_or_pos (gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x) with hz | hpos
  · rw [hz, pow_zero]; exact min_le_left 1 (ρ * B)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hmin_fail := gpLSBacktracks_min hex (hm ▸ Nat.lt_succ_self m)
    have hgt : B < ρ ^ m := by
      by_contra hle; push Not at hle; exact hmin_fail (hhold (ρ ^ m) (pow_pos hρ0 m) hle)
    rw [hm, pow_succ']
    exact le_trans (min_le_right 1 (ρ * B)) (mul_lt_mul_of_pos_left hgt hρ0).le
/-- Single iteration step of `GP-LS`:
`x + gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x • noisySearchDir Ω α₀ gTilde x`. -/
noncomputable def gpLSStep (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) : Euc :=
  x + gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x • noisySearchDir Ω α₀ gTilde x
/-- Definitional unfolding of `gpLSStep`. -/
theorem gpLSStep_def (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) :
    gpLSStep Ω fTilde gTilde ρ c α₀ εA x =
      x + gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x • noisySearchDir Ω α₀ gTilde x := by rfl
/-- Displacement `gpLSStep ... x - x` equals `gpLSStepSize • noisySearchDir`. -/
@[simp, grind =] theorem gpLSStep_sub_self (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) (ρ c α₀ εA : ℝ) (x : Euc) :
    gpLSStep Ω fTilde gTilde ρ c α₀ εA x - x =
      gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x • noisySearchDir Ω α₀ gTilde x := by
  rw [gpLSStep_def]; abel
/-- Convex combination feasibility for any damped projected step `x + β • projStep Ω α₀ g x` with
`0 ≤ β ≤ 1`. -/
theorem add_smul_projStep_mem {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (α₀ : ℝ) (g : Euc) {x : Euc} (hx : x ∈ Ω) :
    x + β • projStep Ω α₀ g x ∈ Ω := by
  have hp_mem : Optimization.metricProj Ω (x - α₀ • g) ∈ Ω :=
    Optimization.metricProj_mem ⟨x, hx⟩ hclosed hconv _
  rw [show x + β • projStep Ω α₀ g x =
      (1 - β) • x + β • Optimization.metricProj Ω (x - α₀ • g) by
    rw [projStep_def, smul_sub, sub_smul, one_smul]; abel]
  exact hconv hx hp_mem (sub_nonneg.mpr hβ1) hβ0 (sub_add_cancel 1 β)
/-- Feasibility preservation of a single `GP-LS` step for `0 < ρ ≤ 1`. -/
theorem gpLSStep_mem {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {fTilde : Euc → ℝ} {gTilde : Euc → Euc} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {c α₀ εA : ℝ} {x : Euc} (hx : x ∈ Ω) : gpLSStep Ω fTilde gTilde ρ c α₀ εA x ∈ Ω := by
  rw [gpLSStep_def, noisySearchDir_eq_projStep]
  exact add_smul_projStep_mem hclosed hconv (gpLSStepSize_pos Ω fTilde gTilde hρ0 c α₀ εA x).le
    (gpLSStepSize_le_one Ω fTilde gTilde hρ0.le hρ1 c α₀ εA x) α₀ (gTilde x) hx
/-- Iterate sequence `x_k` generated by `GP-LS` starting from `x₀`. -/
noncomputable def gpLSIter (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x₀ : Euc) : ℕ → Euc
  | 0 => x₀
  | k + 1 => gpLSStep Ω fTilde gTilde ρ c α₀ εA (gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀ k)
/-- Initial iterate of `gpLSIter`. -/
@[simp, grind =] theorem gpLSIter_zero (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) (ρ c α₀ εA : ℝ) (x₀ : Euc) :
    gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀ 0 = x₀ := by rfl
/-- One-step recursion of `gpLSIter`. -/
@[simp, grind =] theorem gpLSIter_succ (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) (ρ c α₀ εA : ℝ) (x₀ : Euc) (k : ℕ) :
    gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀ (k + 1) =
      gpLSStep Ω fTilde gTilde ρ c α₀ εA (gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀ k) := by rfl
/-- Characterization of `gpLSIter` via `Function.iterate` of `gpLSStep`. -/
theorem gpLSIter_def (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x₀ : Euc) (k : ℕ) :
    gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀ k = (gpLSStep Ω fTilde gTilde ρ c α₀ εA)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gpLSIter_succ, ih, Function.iterate_succ_apply']
/-- Every iterate of `gpLSIter` remains in `Ω` whenever `x₀ ∈ Ω` and `0 < ρ ≤ 1`. -/
theorem gpLSIter_mem {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {fTilde : Euc → ℝ} {gTilde : Euc → Euc} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {c α₀ εA : ℝ} {x₀ : Euc} (hx₀ : x₀ ∈ Ω) (k : ℕ) :
    gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀ k ∈ Ω := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact gpLSStep_mem hclosed hconv hρ0 hρ1 ih
/-- Single iteration step of the fixed-steplength gradient projection method `GP-F`:
`Optimization.metricProj Ω (x - α • gTilde x)`. -/
noncomputable def gpFixedStep (Ω : Set (Euc)) (gTilde : Euc → Euc) (α : ℝ) (x : Euc) :
    Euc :=
  Optimization.metricProj Ω (x - α • gTilde x)
/-- Definitional unfolding of `gpFixedStep`. -/
theorem gpFixedStep_def (Ω : Set (Euc)) (gTilde : Euc → Euc) (α : ℝ) (x : Euc) :
    gpFixedStep Ω gTilde α x = Optimization.metricProj Ω (x - α • gTilde x) := by rfl
/-- With zero step length `α = 0`, `gpFixedStep` fixes every `x ∈ Ω`. -/
@[simp, grind =] theorem gpFixedStep_zero_alpha {Ω : Set (Euc)} (gTilde : Euc → Euc)
    {x : Euc} (hx : x ∈ Ω) : gpFixedStep Ω gTilde 0 x = x := by simp [gpFixedStep_def, hx]
/-- `gpFixedStep` coincides with `x + noisySearchDir Ω α gTilde x`. -/
theorem gpFixedStep_eq_add_noisySearchDir (Ω : Set (Euc)) (gTilde : Euc → Euc) (α : ℝ)
    (x : Euc) : gpFixedStep Ω gTilde α x = x + noisySearchDir Ω α gTilde x := by
  rw [gpFixedStep_def, add_noisySearchDir_eq_metricProj]
/-- Feasibility of `gpFixedStep` on a nonempty closed convex set `Ω`. -/
theorem gpFixedStep_mem {Ω : Set (Euc)} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (gTilde : Euc → Euc) (α : ℝ) (x : Euc) :
    gpFixedStep Ω gTilde α x ∈ Ω := Optimization.metricProj_mem hne hclosed hconv (x - α • gTilde x)
/-- Iterate sequence `x_k` generated by `GP-F` starting from `x₀`. -/
noncomputable def gpFixedIter (Ω : Set (Euc)) (gTilde : Euc → Euc) (α : ℝ) (x₀ : Euc) :
    ℕ → Euc
  | 0 => x₀
  | k + 1 => gpFixedStep Ω gTilde α (gpFixedIter Ω gTilde α x₀ k)
/-- Initial iterate of `gpFixedIter`. -/
@[simp, grind =] theorem gpFixedIter_zero (Ω : Set (Euc)) (gTilde : Euc → Euc) (α : ℝ)
    (x₀ : Euc) : gpFixedIter Ω gTilde α x₀ 0 = x₀ := by rfl
/-- One-step recursion of `gpFixedIter`. -/
@[simp, grind =] theorem gpFixedIter_succ (Ω : Set (Euc)) (gTilde : Euc → Euc) (α : ℝ)
    (x₀ : Euc) (k : ℕ) :
    gpFixedIter Ω gTilde α x₀ (k + 1) = gpFixedStep Ω gTilde α (gpFixedIter Ω gTilde α x₀ k) := by
  rfl
/-- Characterization of `gpFixedIter` via `Function.iterate` of `gpFixedStep`. -/
theorem gpFixedIter_def (Ω : Set (Euc)) (gTilde : Euc → Euc) (α : ℝ) (x₀ : Euc) (k : ℕ) :
    gpFixedIter Ω gTilde α x₀ k = (gpFixedStep Ω gTilde α)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gpFixedIter_succ, ih, Function.iterate_succ_apply']
/-- Every iterate of `gpFixedIter` remains in `Ω` whenever `x₀ ∈ Ω`. -/
theorem gpFixedIter_mem {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (gTilde : Euc → Euc) (α : ℝ) {x₀ : Euc} (hx₀ : x₀ ∈ Ω) (k : ℕ) :
    gpFixedIter Ω gTilde α x₀ k ∈ Ω := by
  induction k with
  | zero => exact hx₀
  | succ k _ => exact gpFixedStep_mem ⟨x₀, hx₀⟩ hclosed hconv gTilde α _

/-! ### Self-calibrated line search strategy (`GP-LS-cal`) -/
/-- Adaptive Armijo relaxation update in `GP-LS-cal` (Eqs. `(5.3)`–`(5.4)`): sets
`min ((3 / 2) * εA) (2 * εf)` when `3 ≤ avg`, `(1 / 2) * εA` when `avg ≤ 1 / 10`, and keeps `εA`
otherwise. -/
noncomputable def selfCalibrateEpsA (εf avg εA : ℝ) : ℝ :=
  if 3 ≤ avg then min ((3 / 2) * εA) (2 * εf)
  else if avg ≤ 1 / 10 then (1 / 2) * εA else εA
/-- Definitional unfolding of `selfCalibrateEpsA`. -/
theorem selfCalibrateEpsA_def (εf avg εA : ℝ) :
    selfCalibrateEpsA εf avg εA = if 3 ≤ avg then min ((3 / 2) * εA) (2 * εf)
      else if avg ≤ 1 / 10 then (1 / 2) * εA else εA := by rfl
/-- High-backtrack regime (`3 ≤ avg`) of `selfCalibrateEpsA`. -/
@[simp, grind =] theorem selfCalibrateEpsA_of_three_le (εf : ℝ) {avg : ℝ} (h : 3 ≤ avg) (εA : ℝ) :
    selfCalibrateEpsA εf avg εA = min ((3 / 2) * εA) (2 * εf) := by
  rw [selfCalibrateEpsA_def, ite_eq_left h]
/-- Low-backtrack regime (`avg ≤ 1 / 10`) of `selfCalibrateEpsA`. -/
theorem selfCalibrateEpsA_of_le_one_tenth (εf : ℝ) {avg : ℝ} (h : avg ≤ 1 / 10)
    (εA : ℝ) : selfCalibrateEpsA εf avg εA = (1 / 2) * εA := by
  rw [selfCalibrateEpsA_def, ite_eq_right (by linarith), ite_eq_left h]
/-- Moderate-backtrack regime (`1 / 10 < avg < 3`) of `selfCalibrateEpsA`. -/
theorem selfCalibrateEpsA_of_lt (εf : ℝ) {avg : ℝ} (hlo : 1 / 10 < avg)
    (hhi : avg < 3) (εA : ℝ) : selfCalibrateEpsA εf avg εA = εA := by
  rw [selfCalibrateEpsA_def, ite_eq_right (not_le.mpr hhi), ite_eq_right (not_le.mpr hlo)]
/-- Adaptive initial trial step-length update in `GP-LS-cal` (Eqs. `(5.3)`–`(5.4)`): sets
`(1 / 2) * α₀` when `3 ≤ avg`, `min ((3 / 2) * α₀) (1 / 10)` when `avg ≤ 1 / 10`, and keeps `α₀`
otherwise. -/
noncomputable def selfCalibrateAlpha0 (avg α₀ : ℝ) : ℝ :=
  if 3 ≤ avg then (1 / 2) * α₀
  else if avg ≤ 1 / 10 then min ((3 / 2) * α₀) (1 / 10) else α₀
/-- Definitional unfolding of `selfCalibrateAlpha0`. -/
theorem selfCalibrateAlpha0_def (avg α₀ : ℝ) :
    selfCalibrateAlpha0 avg α₀ = if 3 ≤ avg then (1 / 2) * α₀
      else if avg ≤ 1 / 10 then min ((3 / 2) * α₀) (1 / 10) else α₀ := by rfl
/-- High-backtrack regime (`3 ≤ avg`) of `selfCalibrateAlpha0`. -/
@[simp, grind =] theorem selfCalibrateAlpha0_of_three_le {avg : ℝ} (h : 3 ≤ avg) (α₀ : ℝ) :
    selfCalibrateAlpha0 avg α₀ = (1 / 2) * α₀ := by
  rw [selfCalibrateAlpha0_def, ite_eq_left h]
/-- Low-backtrack regime (`avg ≤ 1 / 10`) of `selfCalibrateAlpha0`. -/
theorem selfCalibrateAlpha0_of_le_one_tenth {avg : ℝ} (h : avg ≤ 1 / 10)
    (α₀ : ℝ) : selfCalibrateAlpha0 avg α₀ = min ((3 / 2) * α₀) (1 / 10) := by
  rw [selfCalibrateAlpha0_def, ite_eq_right (by linarith), ite_eq_left h]
/-- Moderate-backtrack regime (`1 / 10 < avg < 3`) of `selfCalibrateAlpha0`. -/
theorem selfCalibrateAlpha0_of_lt {avg : ℝ} (hlo : 1 / 10 < avg)
    (hhi : avg < 3) (α₀ : ℝ) : selfCalibrateAlpha0 avg α₀ = α₀ := by
  rw [selfCalibrateAlpha0_def, ite_eq_right (not_le.mpr hhi), ite_eq_right (not_le.mpr hlo)]
/-- Interval-preservation invariant for `selfCalibrateEpsA`: if `0 ≤ εf`, the interval
`[0, 2 * εf]` is invariant under `selfCalibrateEpsA εf avg` for every `avg : ℝ`. -/
theorem selfCalibrateEpsA_mem_Icc {εf : ℝ} (hεf : 0 ≤ εf) (avg : ℝ) {εA : ℝ}
    (hεA : 0 ≤ εA ∧ εA ≤ 2 * εf) :
    0 ≤ selfCalibrateEpsA εf avg εA ∧ selfCalibrateEpsA εf avg εA ≤ 2 * εf := by
  rw [selfCalibrateEpsA_def]; split_ifs
  · exact ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩
  · exact ⟨by linarith, by linarith⟩
  · exact hεA
/-- Interval-preservation invariant for `selfCalibrateAlpha0`: the interval `[0, 1 / 10]` is
invariant under `selfCalibrateAlpha0 avg` for every `avg : ℝ`. -/
theorem selfCalibrateAlpha0_mem_Icc (avg : ℝ) {α₀ : ℝ} (hα₀ : 0 ≤ α₀ ∧ α₀ ≤ 1 / 10) :
    0 ≤ selfCalibrateAlpha0 avg α₀ ∧ selfCalibrateAlpha0 avg α₀ ≤ 1 / 10 := by
  rw [selfCalibrateAlpha0_def]; split_ifs
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩
  · exact hα₀
/-- Asymmetric scaling bias of `GP-LS-cal` on `α₀`: an expansion step followed by a contraction
step contracts `α₀` by at least `(3 / 2) * (1 / 2) = 3 / 4 < 1`. -/
theorem selfCalibrateAlpha0_up_down_le {avg₁ avg₂ : ℝ} (hlo : avg₁ ≤ 1 / 10) (hhi : 3 ≤ avg₂)
    (α₀ : ℝ) : (3 / 2 : ℝ) * (1 / 2) < 1 ∧
      selfCalibrateAlpha0 avg₂ (selfCalibrateAlpha0 avg₁ α₀) ≤ (3 / 4) * α₀ := by
  refine ⟨by norm_num, ?_⟩
  rw [selfCalibrateAlpha0_of_le_one_tenth hlo, selfCalibrateAlpha0_of_three_le hhi]
  linarith [min_le_left ((3 / 2) * α₀) (1 / 10)]
/-- Asymmetric scaling bias of `GP-LS-cal` on `εA`: an expansion step followed by a contraction
step contracts `εA` by at least `(3 / 2) * (1 / 2) = 3 / 4 < 1`. -/
theorem selfCalibrateEpsA_up_down_le (εf : ℝ) {avg₁ avg₂ : ℝ} (hhi : 3 ≤ avg₁)
    (hlo : avg₂ ≤ 1 / 10) (εA : ℝ) : (3 / 2 : ℝ) * (1 / 2) < 1 ∧
      selfCalibrateEpsA εf avg₂ (selfCalibrateEpsA εf avg₁ εA) ≤ (3 / 4) * εA := by
  refine ⟨by norm_num, ?_⟩
  rw [selfCalibrateEpsA_of_three_le εf hhi, selfCalibrateEpsA_of_le_one_tenth εf hlo]
  linarith [min_le_left ((3 / 2) * εA) (2 * εf)]
/-- Capped backtracking count in `GP-LS-cal` with memory size `T`: returns the smallest
`j ≤ 3 * T` for which `ρ ^ j` satisfies the relaxed Armijo condition, or `3 * T + 1` when all
backtracking steps with `ρ ^ (3 * T) ≤ ρ ^ j` are rejected. -/
noncomputable def gpLSCalBacktracks (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) : ℕ :=
  @dite ℕ (∃ j : ℕ, j ≤ 3 * T ∧ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j))
    (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 3 * T + 1)
/-- Definitional unfolding of `gpLSCalBacktracks`. -/
theorem gpLSCalBacktracks_def (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) :
    gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x =
      @dite ℕ (∃ j : ℕ, j ≤ 3 * T ∧ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
          (noisySearchDir Ω α₀ gTilde x) (ρ ^ j))
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 3 * T + 1) := by rfl
/-- `gpLSCalBacktracks ... ≤ 3 * T` holds if and only if some `j ≤ 3 * T` satisfies the relaxed
Armijo condition. -/
theorem gpLSCalBacktracks_le_iff (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) :
    gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x ≤ 3 * T ↔
      ∃ j : ℕ, j ≤ 3 * T ∧ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
        (noisySearchDir Ω α₀ gTilde x) (ρ ^ j) := by
  rw [gpLSCalBacktracks_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (@Nat.find_spec _ (Classical.decPred _) h).1⟩
  · exact ⟨fun hle ↦ by omega, fun hex ↦ absurd hex h⟩
/-- When `β = 1` satisfies the relaxed Armijo condition, `gpLSCalBacktracks` is `0`. -/
theorem gpLSCalBacktracks_eq_zero_of_one {Ω : Set (Euc)} {fTilde : Euc → ℝ}
    {gTilde : Euc → Euc} {ρ c α₀ εA : ℝ} (T : ℕ) {x : Euc}
    (h0 : SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x) 1) :
    gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x = 0 := by
  have hex : ∃ j : ℕ, j ≤ 3 * T ∧ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j) := ⟨0, Nat.zero_le _, by simpa using h0⟩
  rw [gpLSCalBacktracks_def, dite_eq_left hex, @Nat.find_eq_zero _ (Classical.decPred _) hex]
  exact ⟨Nat.zero_le _, by simpa using h0⟩
/-- Unconditional backtrack cap: `gpLSCalBacktracks ... T x ≤ 3 * T + 1`. -/
theorem gpLSCalBacktracks_le (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) :
    gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x ≤ 3 * T + 1 := by
  rw [gpLSCalBacktracks_def]; split_ifs with h
  · exact le_trans (@Nat.find_spec _ (Classical.decPred _) h).1 (Nat.le_succ _)
  · exact le_rfl
/-- Exact behavioral equivalence between `gpLSCalBacktracks` and the capped backtracking
while-condition `¬ SatisfiesRelaxedArmijo ... (ρ ^ j) ∧ ρ ^ (3 * T) ≤ ρ ^ j` for `0 < ρ < 1`. -/
theorem gpLSCalBacktracks_while_characterization (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (c α₀ εA : ℝ) (T : ℕ)
    (x : Euc) :
    let jStar := gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x
    (∀ j < jStar,
      ¬ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
          (noisySearchDir Ω α₀ gTilde x) (ρ ^ j) ∧ ρ ^ (3 * T) ≤ ρ ^ j) ∧
    ¬ (¬ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
          (noisySearchDir Ω α₀ gTilde x) (ρ ^ jStar) ∧ ρ ^ (3 * T) ≤ ρ ^ jStar) := by
  intro jStar
  have hpow_iff : ∀ j : ℕ, ρ ^ (3 * T) ≤ ρ ^ j ↔ j ≤ 3 * T := fun _ ↦
    pow_le_pow_iff_right_of_lt_one₀ hρ0 hρ1
  dsimp only [jStar]; rw [gpLSCalBacktracks_def]; split_ifs with h
  · refine ⟨fun j hj ↦ ?_, fun hbad ↦ hbad.1 (@Nat.find_spec _ (Classical.decPred _) h).2⟩
    have hj_le : j ≤ 3 * T := le_trans hj.le (@Nat.find_spec _ (Classical.decPred _) h).1
    exact ⟨fun hs ↦ @Nat.find_min _ (Classical.decPred _) h j hj ⟨hj_le, hs⟩,
      (hpow_iff j).mpr hj_le⟩
  · refine ⟨fun j hj ↦ ?_, fun hbad ↦ ?_⟩
    · have hj_le : j ≤ 3 * T := Nat.lt_succ_iff.mp hj
      exact ⟨fun hs ↦ h ⟨j, hj_le, hs⟩, (hpow_iff j).mpr hj_le⟩
    · have hle : 3 * T + 1 ≤ 3 * T := (hpow_iff (3 * T + 1)).mp hbad.2; omega
/-- Effective step size `β(x)` produced by `GP-LS-cal`: equals `ρ ^ gpLSCalBacktracks` when
some `j ≤ 3 * T` satisfies the relaxed Armijo condition (so `β ≥ ρ ^ (3 * T)` for `0 < ρ < 1`),
and `0` when all `j ≤ 3 * T` fail (discarding the current step `pTilde`). -/
noncomputable def gpLSCalStepSize (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) : ℝ :=
  if gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x ≤ 3 * T then
    ρ ^ gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x
  else 0
/-- Definitional unfolding of `gpLSCalStepSize`. -/
theorem gpLSCalStepSize_def (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) :
    gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x =
      if gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x ≤ 3 * T then
        ρ ^ gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x
      else 0 := by rfl
/-- When some `j ≤ 3 * T` satisfies the relaxed Armijo condition, `gpLSCalStepSize` equals
`ρ ^ gpLSCalBacktracks` and satisfies the relaxed Armijo condition. -/
theorem gpLSCalStepSize_eq_pow_of_exists {Ω : Set (Euc)} {fTilde : Euc → ℝ}
    {gTilde : Euc → Euc} {ρ c α₀ εA : ℝ} {T : ℕ} {x : Euc}
    (hex : ∃ j : ℕ, j ≤ 3 * T ∧ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) :
    gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x =
      ρ ^ gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x ∧
    SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x)
      (gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x) := by
  have hle := (gpLSCalBacktracks_le_iff Ω fTilde gTilde ρ c α₀ εA T x).mpr hex
  rw [gpLSCalStepSize_def, ite_eq_left hle]
  refine ⟨rfl, ?_⟩
  rw [gpLSCalBacktracks_def, dite_eq_left hex]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).2
/-- When all `j ≤ 3 * T` fail the relaxed Armijo condition, `gpLSCalStepSize` is `0` (the trial
step is discarded). -/
theorem gpLSCalStepSize_eq_zero_of_not_exists {Ω : Set (Euc)} {fTilde : Euc → ℝ}
    {gTilde : Euc → Euc} {ρ c α₀ εA : ℝ} {T : ℕ} {x : Euc}
    (hnone : ∀ j : ℕ, j ≤ 3 * T → ¬ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) :
    gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x = 0 := by
  have hnot : ¬ gpLSCalBacktracks Ω fTilde gTilde ρ c α₀ εA T x ≤ 3 * T := by
    rw [gpLSCalBacktracks_le_iff]; exact fun ⟨j, hj, hs⟩ ↦ hnone j hj hs
  rw [gpLSCalStepSize_def, ite_eq_right hnot]
/-- When `β = 1` satisfies the relaxed Armijo condition, `gpLSCalStepSize` equals `1`. -/
theorem gpLSCalStepSize_eq_one_of_one {Ω : Set (Euc)} {fTilde : Euc → ℝ}
    {gTilde : Euc → Euc} {ρ c α₀ εA : ℝ} (T : ℕ) {x : Euc}
    (h0 : SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x) 1) :
    gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x = 1 := by
  have hb := gpLSCalBacktracks_eq_zero_of_one (ρ := ρ) T h0
  rw [gpLSCalStepSize_def, hb, ite_eq_left (Nat.zero_le _), pow_zero]
/-- At `ρ = 1`, `gpLSCalStepSize` equals `1` when the unit step satisfies the relaxed Armijo
condition, and `0` otherwise (discarding the step). -/
theorem gpLSCalStepSize_one_rho (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) (c α₀ εA : ℝ) (T : ℕ) (x : Euc) :
    gpLSCalStepSize Ω fTilde gTilde 1 c α₀ εA T x =
      @ite ℝ (SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x) 1)
        (Classical.propDecidable _) 1 0 := by
  split_ifs with h0
  · exact gpLSCalStepSize_eq_one_of_one T h0
  · exact gpLSCalStepSize_eq_zero_of_not_exists fun j _ hj ↦ by rw [one_pow] at hj; exact h0 hj
/-- Unconditional bounds `0 ≤ gpLSCalStepSize ≤ 1` for `0 ≤ ρ ≤ 1`. -/
theorem gpLSCalStepSize_nonneg_and_le_one (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (c α₀ εA : ℝ) (T : ℕ)
    (x : Euc) :
    0 ≤ gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x ∧
      gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x ≤ 1 := by
  rw [gpLSCalStepSize_def]; split_ifs
  · exact ⟨pow_nonneg hρ0 _, pow_le_one₀ hρ0 hρ1⟩
  · exact ⟨le_rfl, zero_le_one⟩
/-- Step-size bounds `ρ ^ (3 * T) ≤ gpLSCalStepSize ≤ 1` when an admissible backtracking step
`j ≤ 3 * T` exists and `0 < ρ ≤ 1`. -/
theorem pow_le_gpLSCalStepSize_and_le_one (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (c α₀ εA : ℝ) (T : ℕ)
    (x : Euc)
    (hex : ∃ j : ℕ, j ≤ 3 * T ∧ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) :
    ρ ^ (3 * T) ≤ gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x ∧
      gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x ≤ 1 := by
  have hle := (gpLSCalBacktracks_le_iff Ω fTilde gTilde ρ c α₀ εA T x).mpr hex
  rw [(gpLSCalStepSize_eq_pow_of_exists hex).1]
  exact ⟨pow_le_pow_of_le_one hρ0.le hρ1 hle, pow_le_one₀ hρ0.le hρ1⟩
/-- Single iteration step of `GP-LS-cal`:
`x + gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x • noisySearchDir Ω α₀ gTilde x`, which
leaves `x` unchanged (discarding `pTilde`) when all `j ≤ 3 * T` fail relaxed Armijo. -/
noncomputable def gpLSCalStep (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) : Euc :=
  x + gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x • noisySearchDir Ω α₀ gTilde x
/-- Definitional unfolding of `gpLSCalStep`. -/
theorem gpLSCalStep_def (Ω : Set (Euc)) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) :
    gpLSCalStep Ω fTilde gTilde ρ c α₀ εA T x =
      x + gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x • noisySearchDir Ω α₀ gTilde x := by rfl
/-- Displacement `gpLSCalStep ... x - x` equals `gpLSCalStepSize • noisySearchDir`. -/
@[simp, grind =] theorem gpLSCalStep_sub_self (Ω : Set (Euc)) (fTilde : Euc → ℝ)
    (gTilde : Euc → Euc) (ρ c α₀ εA : ℝ) (T : ℕ) (x : Euc) :
    gpLSCalStep Ω fTilde gTilde ρ c α₀ εA T x - x =
      gpLSCalStepSize Ω fTilde gTilde ρ c α₀ εA T x • noisySearchDir Ω α₀ gTilde x := by
  rw [gpLSCalStep_def]; abel
/-- When all `j ≤ 3 * T` fail the relaxed Armijo condition, `gpLSCalStep` discards the trial step
and leaves `x` unchanged (`gpLSCalStep ... x = x`). -/
theorem gpLSCalStep_eq_self_of_not_exists {Ω : Set (Euc)} {fTilde : Euc → ℝ}
    {gTilde : Euc → Euc} {ρ c α₀ εA : ℝ} {T : ℕ} {x : Euc}
    (hnone : ∀ j : ℕ, j ≤ 3 * T → ¬ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) :
    gpLSCalStep Ω fTilde gTilde ρ c α₀ εA T x = x := by
  rw [gpLSCalStep_def, gpLSCalStepSize_eq_zero_of_not_exists hnone, zero_smul, add_zero]
/-- Feasibility preservation of `gpLSCalStep` for `0 ≤ ρ ≤ 1`. -/
theorem gpLSCalStep_mem {Ω : Set (Euc)} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {fTilde : Euc → ℝ} {gTilde : Euc → Euc} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {c α₀ εA : ℝ} (T : ℕ) {x : Euc} (hx : x ∈ Ω) :
    gpLSCalStep Ω fTilde gTilde ρ c α₀ εA T x ∈ Ω := by
  rw [gpLSCalStep_def, noisySearchDir_eq_projStep]
  have hbds := gpLSCalStepSize_nonneg_and_le_one Ω fTilde gTilde hρ0 hρ1 c α₀ εA T x
  exact add_smul_projStep_mem hclosed hconv hbds.1 hbds.2 α₀ (gTilde x) hx

end Projection

end Papers.arxiv_2401_15007
