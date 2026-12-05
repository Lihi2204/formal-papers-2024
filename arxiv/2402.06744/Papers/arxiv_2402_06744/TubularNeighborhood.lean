module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2402_06744.RandomGeometricGraph

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.ConditionalProbability

/-!
# Tubular Neighborhood Circle Projection and Higher-Dimensional Scaling Obstruction

This module formalizes two geometric and probabilistic extensions of the circle random geometric
graph Kuramoto model from De Vita, Fernández Bonder, and Groisman, *The energy landscape of the
Kuramoto model in random geometric graphs in a circle* (`arXiv:2402.06744`), under standard Lean
axioms:

1. **Tubular neighborhood of the planar unit circle in $\mathbb{R}^d$**: isometric embedding
   `planarCircleEmbed` of `Circle` into `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`), the
   planar unit circle `planarUnitCircle`, its open `r`-thickening
   `circleTubularNeighborhood`, nearest-point metric projection
   `circleTubularPointProj` and angular projection `circleTubularProj`
   onto `AddCircle (2 * Real.pi)`, the `< 3 * r` Euclidean distance bound and open-ball geometric
   graph inclusion, planar $SO(2)$ rotation invariance via `planarRotation`, exact
   pushforward of `MeasureTheory.volume[|circleTubularNeighborhood d r]` to
   `AddCircle.haarAddCircle`, and product i.i.d. measure preservation from
   `tubularSampleMeasure` to `circleSampleMeasure`.
2. **Higher-dimensional scaling-regime obstruction**: for every dimension `d ≥ 2`, no sequence
   `ε : ℕ → ℝ` simultaneously satisfies `n * ε n ^ 2 → 0` and `n * ε n ^ d / Real.log n → +∞`,
   whereas `d = 1` admits power-law witnesses.

## Main declarations

* `planarCircleEmbed`, `planarCircleEmbed_def`,
  `planarCircleEmbed_apply`, `continuous_planarCircleEmbed`,
  `norm_planarCircleEmbed_sub`, `isometry_planarCircleEmbed`.
* `planarUnitCircle`, `planarUnitCircle_def`,
  `mem_planarUnitCircle_iff`,
  `planarUnitCircle_eq_range_planarCircleEmbed`,
  `isCompact_planarUnitCircle`, `isClosed_planarUnitCircle`,
  `planarUnitCircle_nonempty`.
* `circleTubularNeighborhood`, `circleTubularNeighborhood_def`,
  `mem_circleTubularNeighborhood_iff_exists_dist_lt`,
  `mem_circleTubularNeighborhood_iff_infDist_lt`,
  `isOpen_circleTubularNeighborhood`,
  `measurableSet_circleTubularNeighborhood`,
  `isBounded_circleTubularNeighborhood`,
  `volume_circleTubularNeighborhood_pos`,
  `volume_circleTubularNeighborhood_ne_top`.
* `planarComplexCoord`, `planarComplexCoord_def`,
  `circleTubularProj`, `circleTubularProj_def`,
  `circleTubularProj_planarCircleEmbed_toCircle`,
  `measurable_circleTubularProj`, `circleTubularPointProj`,
  `circleTubularPointProj_def`,
  `circleTubularPointProj_planarCircleEmbed`,
  `one_sub_lt_norm_planarComplexCoord`, `planarComplexCoord_ne_zero`,
  `circleTubularPointProj_mem_planarUnitCircle`,
  `dist_circleTubularPointProj_eq_infDist`,
  `dist_circleTubularPointProj_lt`,
  `dist_circleTubularPointProj_le_dist_circleTubularProj`,
  `dist_lt_three_mul_of_dist_circleTubularProj_lt`,
  `openGeometricGraph_circleTubularProj_le`.
* `planarRotation`, `planarRotation_def`,
  `planarRotation_zero`, `measurePreserving_planarRotation_volume`,
  `preimage_planarRotation_planarUnitCircle`,
  `preimage_planarRotation_circleTubularNeighborhood`,
  `circleTubularProj_planarRotation`.
* `isProbabilityMeasure_cond_circleTubularNeighborhood`,
  `measurePreserving_planarRotation_cond`,
  `measurePreserving_circleTubularProj`,
  `tubularSampleMeasure`, `tubularSampleMeasure_def`,
  `tubularSampleMeasure_of_nonpos`,
  `isProbabilityMeasure_tubularSampleMeasure`,
  `isUniform_eval_tubularSampleMeasure`,
  `ae_forall_mem_circleTubularNeighborhood`,
  `measurePreserving_circleTubularProj_tubularSampleMeasure`.
* `not_tendsto_mul_pow_div_log_atTop_of_tendsto_mul_sq_zero`,
  `not_exists_higherDim_scaling_regime`,
  `exists_oneDim_scaling_regime`.

## Source correspondence

* `main_arxiv.tex`:
  - Lines 713–723 (tubular $\varepsilon_n$-neighborhood $C^{\varepsilon_n} \subset \mathbb{R}^d$ of
    the planar unit circle $C$, nearest-point circle projection, `< 3 \varepsilon_n` ambient
    distance bound, and uniform-to-Haar circle random geometric graph reduction):
    `planarCircleEmbed`, `planarUnitCircle`,
    `circleTubularNeighborhood`,
    `mem_circleTubularNeighborhood_iff_infDist_lt`,
    `planarComplexCoord`, `circleTubularProj`,
    `circleTubularPointProj`,
    `dist_circleTubularPointProj_eq_infDist`,
    `dist_lt_three_mul_of_dist_circleTubularProj_lt`,
    `openGeometricGraph_circleTubularProj_le`, `planarRotation`,
    `measurePreserving_circleTubularProj`,
    `tubularSampleMeasure`,
    `measurePreserving_circleTubularProj_tubularSampleMeasure`.
  - Lines 740–766, `\label{bound.below.energy.d}` (incompatibility of $n \varepsilon_n^2 \to 0$ and
    $n \varepsilon_n^d / \log n \to \infty$ for $d \ge 2$):
    `not_tendsto_mul_pow_div_log_atTop_of_tendsto_mul_sq_zero`,
    `not_exists_higherDim_scaling_regime`,
    `exists_oneDim_scaling_regime`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. Planar unit circle and tubular neighborhood in `EuclideanSpace ℝ (Fin d)` -/

namespace Papers.arxiv_2402_06744

open ProbabilityTheory

section PlanarTubular

private lemma fin_eq_zero_or_one_or_two_le {d : ℕ} (hd : 2 ≤ d) (k : Fin d) :
    k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ 2 ≤ k.val := by
  by_cases h0 : k.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : k.val = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (by omega))

/-- Embedding of `Circle` into the `(0, 1)`-coordinate plane of `EuclideanSpace ℝ (Fin d)`, padding
all coordinates of index `≥ 2` by `0`. -/
def planarCircleEmbed (d : ℕ) (z : Circle) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    if k.val = 0 then (z : ℂ).re else if k.val = 1 then (z : ℂ).im else 0

/-- Definitional unfolding of `planarCircleEmbed`. -/
theorem planarCircleEmbed_def (d : ℕ) (z : Circle) :
    planarCircleEmbed d z =
      WithLp.toLp 2 fun k : Fin d ↦
        if k.val = 0 then (z : ℂ).re else if k.val = 1 then (z : ℂ).im else 0 := by rfl

/-- Coordinate evaluation of `planarCircleEmbed`. -/
@[simp, grind =]
theorem planarCircleEmbed_apply (d : ℕ) (z : Circle) (k : Fin d) :
    planarCircleEmbed d z k =
      if k.val = 0 then (z : ℂ).re else if k.val = 1 then (z : ℂ).im else 0 := by rfl

/-- `planarCircleEmbed d` is continuous for every `d : ℕ`. -/
@[fun_prop]
theorem continuous_planarCircleEmbed (d : ℕ) : Continuous (planarCircleEmbed d) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  split_ifs
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val
  · exact continuous_const

/-- Helper splitting `∑ k : Fin d, f k` into indices `0`, `1`, and `{k | 2 ≤ k.val}` (`2 ≤ d`). -/
private lemma sum_fin_split_two {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∑ k : Fin d, f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.val), f k := by
  let e₀ : Fin d := ⟨0, by omega⟩
  let e₁ : Fin d := ⟨1, by omega⟩
  have hdisj : Disjoint ({e₀, e₁} : Finset (Fin d))
      (Finset.univ.filter fun k : Fin d ↦ 2 ≤ k.val) := by
    rw [Finset.disjoint_left]; intro k hk h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases hk with rfl | rfl <;> simp [e₀, e₁] at h2
  have hunion : ({e₀, e₁} : Finset (Fin d)) ∪
      Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.val) = Finset.univ := by
    ext k; refine ⟨fun _ ↦ Finset.mem_univ k, fun _ ↦ ?_⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases fin_eq_zero_or_one_or_two_le hd k with rfl | rfl | hk2
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hk2
  have hne : e₀ ≠ e₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e₀, e₁] at hv; omega
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj, Finset.sum_pair hne]

/-- For `2 ≤ d`, `planarCircleEmbed d` preserves ambient Euclidean norms of
differences. -/
theorem norm_planarCircleEmbed_sub {d : ℕ} (hd : 2 ≤ d) (z w : Circle) :
    ‖planarCircleEmbed d z - planarCircleEmbed d w‖ = ‖(z : ℂ) - (w : ℂ)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, sum_fin_split_two hd]
  have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.val),
      ‖(planarCircleEmbed d z - planarCircleEmbed d w) k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk2 := (Finset.mem_filter.mp hk).2
      simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
  rw [htail, add_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- For `2 ≤ d`, `planarCircleEmbed d` is an isometric embedding of `Circle` into
`EuclideanSpace ℝ (Fin d)`. -/
theorem isometry_planarCircleEmbed {d : ℕ} (hd : 2 ≤ d) : Isometry (planarCircleEmbed d) :=
  Isometry.of_dist_eq fun z w ↦ by
    rw [dist_eq_norm, norm_planarCircleEmbed_sub hd, ← dist_eq_norm]; rfl

/-- The planar unit circle `{(x₀, x₁, 0, …, 0) ∈ ℝ^d : x₀² + x₁² = 1}` in
`EuclideanSpace ℝ (Fin d)` (empty when `d < 2`). -/
def planarUnitCircle (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∃ _ : 2 ≤ d, x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 = 1) ∧
    ∀ k : Fin d, 2 ≤ k.val → x k = 0}

/-- Definitional unfolding of `planarUnitCircle`. -/
theorem planarUnitCircle_def (d : ℕ) :
    planarUnitCircle d =
      {x : EuclideanSpace ℝ (Fin d) |
        (∃ _ : 2 ≤ d, x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 = 1) ∧
          ∀ k : Fin d, 2 ≤ k.val → x k = 0} := by rfl

/-- Coordinate characterization of membership in `planarUnitCircle d` for `2 ≤ d`. -/
@[simp, grind =]
theorem mem_planarUnitCircle_iff {d : ℕ} (hd : 2 ≤ d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ planarUnitCircle d ↔
      x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 = 1 ∧ ∀ k : Fin d, 2 ≤ k.val → x k = 0 :=
  ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hd, h1⟩, h2⟩⟩

private lemma planarUnitCircle_eq_empty_of_lt {d : ℕ} (hd : d < 2) : planarUnitCircle d = ∅ := by
  ext x; simp only [planarUnitCircle_def, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
    not_and]; rintro ⟨hd', _⟩; omega

/-- For `2 ≤ d`, `planarUnitCircle d` coincides with the range of
`planarCircleEmbed d`. -/
theorem planarUnitCircle_eq_range_planarCircleEmbed {d : ℕ} (hd : 2 ≤ d) :
    planarUnitCircle d = Set.range (planarCircleEmbed d) := by
  ext x; rw [mem_planarUnitCircle_iff hd, Set.mem_range]; constructor
  · rintro ⟨hsq, htail⟩
    let w : ℂ := ⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩⟩
    have hw_norm : ‖w‖ = 1 := by
      have hw_sq : ‖w‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [w, sq] using hsq
      nlinarith [norm_nonneg w]
    let z : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
    refine ⟨z, ?_⟩
    ext k; change planarCircleEmbed d z k = x k; rw [planarCircleEmbed_apply]
    rcases fin_eq_zero_or_one_or_two_le hd k with rfl | rfl | hk2
    · simp [z, w]
    · simp [z, w]
    · simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, htail k hk2]
  · rintro ⟨z, rfl⟩
    refine ⟨?_, fun k hk ↦ ?_⟩
    · have hz := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at hz; simpa [sq] using hz
    · simp [planarCircleEmbed_apply, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]

/-- `planarUnitCircle d` is compact in `EuclideanSpace ℝ (Fin d)` for every `d`. -/
theorem isCompact_planarUnitCircle (d : ℕ) : IsCompact (planarUnitCircle d) := by
  by_cases hd : 2 ≤ d
  · rw [planarUnitCircle_eq_range_planarCircleEmbed hd]
    exact isCompact_range (continuous_planarCircleEmbed d)
  · rw [planarUnitCircle_eq_empty_of_lt (lt_of_not_ge hd)]; exact isCompact_empty

/-- `planarUnitCircle d` is closed in `EuclideanSpace ℝ (Fin d)` for every `d`. -/
theorem isClosed_planarUnitCircle (d : ℕ) : IsClosed (planarUnitCircle d) :=
  (isCompact_planarUnitCircle d).isClosed

/-- For `2 ≤ d`, `planarUnitCircle d` is nonempty. -/
theorem planarUnitCircle_nonempty {d : ℕ} (hd : 2 ≤ d) : (planarUnitCircle d).Nonempty := by
  rw [planarUnitCircle_eq_range_planarCircleEmbed hd]; exact Set.range_nonempty _

/-- The open `r`-tubular neighborhood `Metric.thickening r (planarUnitCircle d)` of the planar unit
circle in `EuclideanSpace ℝ (Fin d)`. -/
def circleTubularNeighborhood (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.thickening r (planarUnitCircle d)

/-- Definitional unfolding of `circleTubularNeighborhood`. -/
theorem circleTubularNeighborhood_def (d : ℕ) (r : ℝ) :
    circleTubularNeighborhood d r = Metric.thickening r (planarUnitCircle d) := by rfl

/-- A point belongs to `circleTubularNeighborhood d r` iff it lies within distance
`< r` of some point of `planarUnitCircle d`. -/
theorem mem_circleTubularNeighborhood_iff_exists_dist_lt {d : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ circleTubularNeighborhood d r ↔ ∃ y ∈ planarUnitCircle d, dist x y < r :=
  Metric.mem_thickening_iff

/-- For `2 ≤ d`, a point belongs to `circleTubularNeighborhood d r` iff its metric
infimum distance `Metric.infDist x (planarUnitCircle d)` is strictly less than `r`. -/
@[simp, grind =]
theorem mem_circleTubularNeighborhood_iff_infDist_lt {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ circleTubularNeighborhood d r ↔ Metric.infDist x (planarUnitCircle d) < r :=
  Metric.mem_thickening_iff_infDist_lt (planarUnitCircle_nonempty hd)

/-- `circleTubularNeighborhood d r` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_circleTubularNeighborhood (d : ℕ) (r : ℝ) :
    IsOpen (circleTubularNeighborhood d r) :=
  Metric.isOpen_thickening

/-- `circleTubularNeighborhood d r` is Borel measurable. -/
theorem measurableSet_circleTubularNeighborhood (d : ℕ) (r : ℝ) :
    MeasurableSet (circleTubularNeighborhood d r) :=
  (isOpen_circleTubularNeighborhood d r).measurableSet

/-- `circleTubularNeighborhood d r` is metrically bounded. -/
theorem isBounded_circleTubularNeighborhood (d : ℕ) (r : ℝ) :
    Bornology.IsBounded (circleTubularNeighborhood d r) :=
  (isCompact_planarUnitCircle d).isBounded.thickening

/-- For `2 ≤ d` and `0 < r`, `circleTubularNeighborhood d r` has strictly positive
Lebesgue measure. -/
theorem volume_circleTubularNeighborhood_pos {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    0 < MeasureTheory.volume (circleTubularNeighborhood d r) := by
  obtain ⟨y, hy⟩ := planarUnitCircle_nonempty hd
  refine (isOpen_circleTubularNeighborhood d r).measure_pos MeasureTheory.volume ⟨y, ?_⟩
  exact mem_circleTubularNeighborhood_iff_exists_dist_lt.mpr ⟨y, hy, by simpa using hr⟩

/-- `circleTubularNeighborhood d r` has finite Lebesgue measure for every `d` and
`r`. -/
theorem volume_circleTubularNeighborhood_ne_top (d : ℕ) (r : ℝ) :
    MeasureTheory.volume (circleTubularNeighborhood d r) ≠ ⊤ :=
  (isBounded_circleTubularNeighborhood d r).measure_lt_top.ne

/-! ### 2. Nearest-point circle projection, angular projection, and `< 3 * r` metric bound -/

/-- Extraction of the planar complex coordinate `x₀ + i x₁ : ℂ` of `x : EuclideanSpace ℝ (Fin d)`
for `2 ≤ d` (and `0` when `d < 2`). -/
def planarComplexCoord (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if _ : 2 ≤ d then ⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩⟩ else 0

/-- Definitional unfolding of `planarComplexCoord`. -/
theorem planarComplexCoord_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    planarComplexCoord d x =
      if _ : 2 ≤ d then ⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩⟩ else 0 := by rfl

/-- For `2 ≤ d`, `planarComplexCoord d x` equals `⟨x 0, x 1⟩ : ℂ`. -/
@[simp, grind =]
theorem planarComplexCoord_of_le {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    planarComplexCoord d x = ⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩⟩ := by
  simp [planarComplexCoord_def, hd]

/-- For `d < 2`, `planarComplexCoord d x` vanishes. -/
@[simp, grind =]
theorem planarComplexCoord_of_lt {d : ℕ} (hd : d < 2) (x : EuclideanSpace ℝ (Fin d)) :
    planarComplexCoord d x = 0 := by
  simp [planarComplexCoord_def, not_le.mpr hd]

/-- For `2 ≤ d`, `planarComplexCoord d` is a left inverse to
`planarCircleEmbed d`. -/
@[grind =]
theorem planarComplexCoord_planarCircleEmbed {d : ℕ} (hd : 2 ≤ d) (z : Circle) :
    planarComplexCoord d (planarCircleEmbed d z) = (z : ℂ) := by
  rw [planarComplexCoord_of_le hd]; apply Complex.ext <;> simp

private lemma continuous_planarComplexCoord (d : ℕ) : Continuous (planarComplexCoord d) := by
  by_cases hd : 2 ≤ d
  · have heq : planarComplexCoord d = fun x : EuclideanSpace ℝ (Fin d) ↦
        (x ⟨0, by omega⟩ : ℂ) + (x ⟨1, by omega⟩ : ℂ) * Complex.I := by
      funext x; rw [planarComplexCoord_of_le hd]; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ (⟨0, by omega⟩ : Fin d))).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ (⟨1, by omega⟩ : Fin d))).mul
        continuous_const)
  · rw [show planarComplexCoord d = fun _ ↦ 0 from
      funext (planarComplexCoord_of_lt (lt_of_not_ge hd))]
    exact continuous_const

private lemma arg_coe_exp_eq_coe (t : ℝ) :
    (Complex.arg (Circle.exp t : ℂ) : Real.Angle) = (t : Real.Angle) := by
  have hexp : ((Circle.exp t : Circle) : ℂ) =
      Real.Angle.cos (t : Real.Angle) + Real.Angle.sin (t : Real.Angle) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Real.Angle.cos_coe, ← Real.Angle.sin_coe]
  rw [hexp]; exact Complex.arg_cos_add_sin_mul_I_coe_angle (t : Real.Angle)

/-- Angular projection `x ↦ (Complex.arg (planarComplexCoord d x) : AddCircle (2 * Real.pi))` from
`EuclideanSpace ℝ (Fin d)` onto `AddCircle (2 * Real.pi)`. -/
def circleTubularProj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : AddCircle (2 * Real.pi) :=
  (Complex.arg (planarComplexCoord d x) : AddCircle (2 * Real.pi))

/-- Definitional unfolding of `circleTubularProj`. -/
theorem circleTubularProj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    circleTubularProj d x =
      (Complex.arg (planarComplexCoord d x) : AddCircle (2 * Real.pi)) := by rfl

/-- `circleTubularProj d` is Borel measurable for every `d : ℕ`. -/
@[fun_prop]
theorem measurable_circleTubularProj (d : ℕ) : Measurable (circleTubularProj d) :=
  AddCircle.measurable_mk'.comp
    (Complex.measurable_arg.comp (continuous_planarComplexCoord d).measurable)

/-- Nearest-point projection from `EuclideanSpace ℝ (Fin d)` onto
`planarUnitCircle d`, mapping `x` to
`planarCircleEmbed d (AddCircle.toCircle (circleTubularProj d x))`. -/
def circleTubularPointProj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  planarCircleEmbed d (AddCircle.toCircle (circleTubularProj d x))

/-- Definitional unfolding of `circleTubularPointProj`. -/
theorem circleTubularPointProj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    circleTubularPointProj d x =
      planarCircleEmbed d (AddCircle.toCircle (circleTubularProj d x)) := by rfl

/-- For `2 ≤ d`, `circleTubularProj d` retracts
`planarCircleEmbed d (AddCircle.toCircle θ)` to `θ`. -/
@[simp, grind =]
theorem circleTubularProj_planarCircleEmbed_toCircle {d : ℕ} (hd : 2 ≤ d)
    (θ : AddCircle (2 * Real.pi)) :
    circleTubularProj d (planarCircleEmbed d (AddCircle.toCircle θ)) = θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    rw [toCircle_coe, circleTubularProj_def, planarComplexCoord_planarCircleEmbed hd]
    exact arg_coe_exp_eq_coe t

/-- For `2 ≤ d`, `circleTubularPointProj d` fixes every point in the image of
`planarCircleEmbed d`. -/
@[simp, grind =]
theorem circleTubularPointProj_planarCircleEmbed {d : ℕ} (hd : 2 ≤ d) (z : Circle) :
    circleTubularPointProj d (planarCircleEmbed d z) = planarCircleEmbed d z := by
  rw [circleTubularPointProj_def, circleTubularProj_def,
    planarComplexCoord_planarCircleEmbed hd, toCircle_coe]
  congr 1; ext; rw [Circle.coe_exp]
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

/-- Exact orthogonal decomposition of the squared distance from `x` to `planarCircleEmbed d z`. -/
private lemma dist_planarCircleEmbed_sq {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (z : Circle) :
    dist x (planarCircleEmbed d z) ^ 2 =
      ‖planarComplexCoord d x - (z : ℂ)‖ ^ 2 +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.val), x k ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, sum_fin_split_two hd]
  have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.val),
      ‖(x - planarCircleEmbed d z) k‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.val), x k ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk2 := (Finset.mem_filter.mp hk).2
      simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
  rw [htail, planarComplexCoord_of_le hd, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- For `2 ≤ d` and `x ∈ circleTubularNeighborhood d r`, `1 - r < ‖planarComplexCoord d x‖`. -/
theorem one_sub_lt_norm_planarComplexCoord {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ circleTubularNeighborhood d r) :
    1 - r < ‖planarComplexCoord d x‖ := by
  obtain ⟨y, hy, hdist⟩ := mem_circleTubularNeighborhood_iff_exists_dist_lt.mp hx
  rw [planarUnitCircle_eq_range_planarCircleEmbed hd] at hy
  obtain ⟨z, rfl⟩ := hy
  have hle_sq : ‖planarComplexCoord d x - (z : ℂ)‖ ^ 2 ≤ dist x (planarCircleEmbed d z) ^ 2 := by
    rw [dist_planarCircleEmbed_sq hd]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle : ‖planarComplexCoord d x - (z : ℂ)‖ ≤ dist x (planarCircleEmbed d z) := by
    nlinarith [norm_nonneg (planarComplexCoord d x - (z : ℂ)),
      dist_nonneg (x := x) (y := planarCircleEmbed d z)]
  have htri : 1 - ‖planarComplexCoord d x‖ ≤ ‖planarComplexCoord d x - (z : ℂ)‖ := by
    have h := norm_sub_norm_le (z : ℂ) (planarComplexCoord d x)
    rwa [Circle.norm_coe, norm_sub_rev] at h
  linarith

/-- For `2 ≤ d`, `r ∈ Set.Ioo 0 1`, and `x ∈ circleTubularNeighborhood d r`, the planar complex
coordinate `planarComplexCoord d x` is nonzero. -/
theorem planarComplexCoord_ne_zero {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ circleTubularNeighborhood d r) :
    planarComplexCoord d x ≠ 0 :=
  norm_pos_iff.mp (by linarith [one_sub_lt_norm_planarComplexCoord hd hx, hr.2])

/-- For `2 ≤ d`, `circleTubularPointProj d x` always lies on `planarUnitCircle d`. -/
theorem circleTubularPointProj_mem_planarUnitCircle {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    circleTubularPointProj d x ∈ planarUnitCircle d := by
  rw [planarUnitCircle_eq_range_planarCircleEmbed hd]
  exact ⟨AddCircle.toCircle (circleTubularProj d x), rfl⟩

/-- For `2 ≤ d`, `circleTubularPointProj d x` realizes the exact metric infimum distance from `x`
to `planarUnitCircle d`. -/
theorem dist_circleTubularPointProj_eq_infDist {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    dist x (circleTubularPointProj d x) = Metric.infDist x (planarUnitCircle d) := by
  refine le_antisymm ?_
    (Metric.infDist_le_dist_of_mem (circleTubularPointProj_mem_planarUnitCircle hd x))
  rw [Metric.le_infDist (planarUnitCircle_nonempty hd)]
  intro y hy
  rw [planarUnitCircle_eq_range_planarCircleEmbed hd] at hy
  obtain ⟨z, rfl⟩ := hy
  let c : ℂ := planarComplexCoord d x
  let z₀ : Circle := AddCircle.toCircle (circleTubularProj d x)
  have hz₀_eq : z₀ = Circle.exp (Complex.arg c) := by
    dsimp only [z₀, c, circleTubularProj]; exact toCircle_coe (Complex.arg c)
  have hnorm_z₀ : ‖c - (z₀ : ℂ)‖ = |‖c‖ - 1| := by
    rw [hz₀_eq, Circle.coe_exp]
    have hc_eq : c = (‖c‖ : ℂ) * Complex.exp (Complex.arg c * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I c).symm
    calc
      ‖c - Complex.exp (Complex.arg c * Complex.I)‖
          = ‖(‖c‖ : ℂ) * Complex.exp (Complex.arg c * Complex.I) -
              Complex.exp (Complex.arg c * Complex.I)‖ := by nth_rw 1 [hc_eq]
      _ = ‖(((‖c‖ - 1 : ℝ) : ℂ)) * Complex.exp (Complex.arg c * Complex.I)‖ := by
            congr 1; push_cast; ring
      _ = |‖c‖ - 1| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
              mul_one]
  have hle_z : |‖c‖ - 1| ≤ ‖c - (z : ℂ)‖ := by
    simpa [Circle.norm_coe] using abs_norm_sub_norm_le c (z : ℂ)
  have hsq : dist x (circleTubularPointProj d x) ^ 2 ≤ dist x (planarCircleEmbed d z) ^ 2 := by
    rw [circleTubularPointProj_def, dist_planarCircleEmbed_sq hd, dist_planarCircleEmbed_sq hd]
    change ‖c - (z₀ : ℂ)‖ ^ 2 + _ ≤ ‖c - (z : ℂ)‖ ^ 2 + _; rw [hnorm_z₀]; gcongr
  nlinarith [dist_nonneg (x := x) (y := circleTubularPointProj d x),
    dist_nonneg (x := x) (y := planarCircleEmbed d z)]

/-- For `2 ≤ d` and `x ∈ circleTubularNeighborhood d r`, the distance to
`circleTubularPointProj d x` is strictly less than `r`. -/
theorem dist_circleTubularPointProj_lt {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ circleTubularNeighborhood d r) :
    dist x (circleTubularPointProj d x) < r := by
  rw [dist_circleTubularPointProj_eq_infDist hd]
  exact (mem_circleTubularNeighborhood_iff_infDist_lt hd).mp hx

/-- For `2 ≤ d`, the ambient Euclidean distance between `circleTubularPointProj d x` and
`circleTubularPointProj d y` is bounded above by the circle geodesic distance between
`circleTubularProj d x` and `circleTubularProj d y`. -/
theorem dist_circleTubularPointProj_le_dist_circleTubularProj {d : ℕ} (hd : 2 ≤ d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (circleTubularPointProj d x) (circleTubularPointProj d y) ≤
      dist (circleTubularProj d x) (circleTubularProj d y) := by
  calc
    dist (circleTubularPointProj d x) (circleTubularPointProj d y)
        = dist (AddCircle.toCircle (circleTubularProj d x))
            (AddCircle.toCircle (circleTubularProj d y)) :=
          (isometry_planarCircleEmbed hd).dist_eq _ _
    _ ≤ Circle.geodesicDist (AddCircle.toCircle (circleTubularProj d x))
          (AddCircle.toCircle (circleTubularProj d y)) := Circle.dist_le_geodesicDist _ _
    _ = dist (circleTubularProj d x) (circleTubularProj d y) :=
          geodesicDist_toCircle_eq_dist _ _

/-- **Tubular `< 3 * r` Euclidean distance bound**: for `2 ≤ d` and
`x, y ∈ circleTubularNeighborhood d r`, if
`dist (circleTubularProj d x) (circleTubularProj d y) < r`, then `dist x y < 3 * r`. -/
theorem dist_lt_three_mul_of_dist_circleTubularProj_lt {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ circleTubularNeighborhood d r) (hy : y ∈ circleTubularNeighborhood d r)
    (hproj : dist (circleTubularProj d x) (circleTubularProj d y) < r) :
    dist x y < 3 * r := by
  have hx_lt := dist_circleTubularPointProj_lt hd hx
  have hy_lt := dist_circleTubularPointProj_lt hd hy
  have hmid := (dist_circleTubularPointProj_le_dist_circleTubularProj hd x y).trans_lt hproj
  have h1 := dist_triangle x (circleTubularPointProj d x) y
  have h2 := dist_triangle (circleTubularPointProj d x) (circleTubularPointProj d y) y
  have h3 : dist (circleTubularPointProj d y) y = dist y (circleTubularPointProj d y) :=
    dist_comm _ _
  linarith

/-! ### 3. Planar $SO(2)$ rotation and equivariance -/

private def planarRotFun (d : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if h : 2 ≤ d then
    WithLp.toLp 2 fun k : Fin d ↦
      if k.val = 0 then Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
      else if k.val = 1 then Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
      else x k
  else x

private lemma planarRotFun_neg_comp (d : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    planarRotFun d (-θ) (planarRotFun d θ x) = x := by
  by_cases hd : 2 ≤ d
  · simp only [planarRotFun, hd, ↓reduceDIte, Real.cos_neg, Real.sin_neg]
    ext k; change (if k.val = 0 then _ else if k.val = 1 then _ else _) = x k
    rcases fin_eq_zero_or_one_or_two_le hd k with rfl | rfl | hk2
    · simp only [↓reduceIte, Nat.one_ne_zero]
      linear_combination (x ⟨0, by omega⟩) * Real.sin_sq_add_cos_sq θ
    · simp only [↓reduceIte, Nat.one_ne_zero]
      linear_combination (x ⟨1, by omega⟩) * Real.sin_sq_add_cos_sq θ
    · simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
  · simp [planarRotFun, hd]

private lemma norm_planarRotFun (d : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖planarRotFun d θ x‖ = ‖x‖ := by
  by_cases hd : 2 ≤ d
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_split_two hd,
      sum_fin_split_two hd]
    have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.val),
        ‖planarRotFun d θ x k‖ ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 2 ≤ k.val), ‖x k‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk2 := (Finset.mem_filter.mp hk).2
        simp [planarRotFun, hd, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
    rw [htail]
    simp only [planarRotFun, hd, ↓reduceDIte, WithLp.ofLp_toLp, ↓reduceIte, Nat.one_ne_zero,
      Real.norm_eq_abs, sq_abs]
    linear_combination (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) * Real.sin_sq_add_cos_sq θ
  · simp [planarRotFun, hd]

/-- Planar $SO(2)$ rotation of coordinates `0` and `1` in `EuclideanSpace ℝ (Fin d)` by angle `θ`
(fixing coordinates of index `≥ 2`, and acting as the identity when `d < 2`). -/
def planarRotation (d : ℕ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := planarRotFun d θ
  map_add' x y := by
    by_cases hd : 2 ≤ d
    · ext k; simp only [planarRotFun, hd, ↓reduceDIte, PiLp.add_apply, WithLp.ofLp_toLp]
      split_ifs <;> ring
    · simp [planarRotFun, hd]
  map_smul' c x := by
    by_cases hd : 2 ≤ d
    · ext k; simp only [planarRotFun, hd, ↓reduceDIte, PiLp.smul_apply, WithLp.ofLp_toLp,
        smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring
    · simp [planarRotFun, hd]
  invFun := planarRotFun d (-θ)
  left_inv := planarRotFun_neg_comp d θ
  right_inv x := by simpa using planarRotFun_neg_comp d (-θ) x
  norm_map' := norm_planarRotFun d θ

/-- Explicit coordinate unfolding of `planarRotation`. -/
theorem planarRotation_def (d : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    planarRotation d θ x =
      if h : 2 ≤ d then
        WithLp.toLp 2 fun k : Fin d ↦
          if k.val = 0 then Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
          else if k.val = 1 then Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
          else x k
      else x := by rfl

/-- The inverse of `planarRotation d θ` is `planarRotation d (-θ)`. -/
@[simp, grind =]
theorem planarRotation_symm (d : ℕ) (θ : ℝ) :
    (planarRotation d θ).symm = planarRotation d (-θ) := by ext x k; rfl

/-- Rotation by angle `0` is the identity linear isometry equivalence. -/
@[simp, grind =]
theorem planarRotation_zero (d : ℕ) :
    planarRotation d 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x k; change planarRotation d 0 x k = x k
  by_cases hd : 2 ≤ d
  · rw [planarRotation_def]
    simp only [hd, ↓reduceDIte, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
    change (if k.val = 0 then _ else if k.val = 1 then _ else _) = x k
    rcases fin_eq_zero_or_one_or_two_le hd k with rfl | rfl | hk2
    · simp
    · simp
    · simp [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
  · simp [planarRotation_def, hd]

/-- For `2 ≤ d`, `planarRotation d θ` fixes every coordinate of index `≥ 2`. -/
@[simp, grind =]
theorem planarRotation_apply_of_two_le {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {k : Fin d} (hk : 2 ≤ k.val) :
    planarRotation d θ x k = x k := by
  simp [planarRotation_def, hd, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]

/-- `planarRotation d θ` multiplies `planarComplexCoord d x` by
`Circle.exp θ`. -/
@[simp, grind =]
theorem planarComplexCoord_planarRotation (d : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    planarComplexCoord d (planarRotation d θ x) =
      (Circle.exp θ : ℂ) * planarComplexCoord d x := by
  by_cases hd : 2 ≤ d
  · rw [planarComplexCoord_of_le hd, planarComplexCoord_of_le hd, Circle.coe_exp]
    apply Complex.ext
    · simp [planarRotation_def, hd, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · simp [planarRotation_def, hd, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  · rw [planarComplexCoord_of_lt (lt_of_not_ge hd), planarComplexCoord_of_lt (lt_of_not_ge hd),
      mul_zero]

/-- `planarRotation d θ` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurePreserving_planarRotation_volume (d : ℕ) (θ : ℝ) :
    MeasurePreserving (planarRotation d θ) MeasureTheory.volume MeasureTheory.volume :=
  (planarRotation d θ).measurePreserving

/-- `planarUnitCircle d` is invariant under `planarRotation d θ`. -/
@[simp, grind =]
theorem preimage_planarRotation_planarUnitCircle (d : ℕ) (θ : ℝ) :
    (planarRotation d θ) ⁻¹' planarUnitCircle d = planarUnitCircle d := by
  by_cases hd : 2 ≤ d
  · ext x
    rw [Set.mem_preimage, mem_planarUnitCircle_iff hd, mem_planarUnitCircle_iff hd]
    have hnorm : (planarRotation d θ x ⟨0, by omega⟩) ^ 2 +
        (planarRotation d θ x ⟨1, by omega⟩) ^ 2 =
        x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by
      have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (planarComplexCoord_planarRotation d θ x)
      rw [norm_mul, Circle.norm_coe, one_mul, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, planarComplexCoord_of_le hd, planarComplexCoord_of_le hd,
        Complex.normSq_apply, Complex.normSq_apply] at h
      simpa [sq] using h
    rw [hnorm]
    exact and_congr_right' (forall_congr' fun k ↦ imp_congr_right fun hk ↦
      by rw [planarRotation_apply_of_two_le hd θ x hk])
  · rw [planarUnitCircle_eq_empty_of_lt (lt_of_not_ge hd), Set.preimage_empty]

/-- `circleTubularNeighborhood d r` is invariant under
`planarRotation d θ`. -/
@[simp, grind =]
theorem preimage_planarRotation_circleTubularNeighborhood (d : ℕ) (θ : ℝ) (r : ℝ) :
    (planarRotation d θ) ⁻¹' circleTubularNeighborhood d r = circleTubularNeighborhood d r := by
  ext x
  simp only [Set.mem_preimage, mem_circleTubularNeighborhood_iff_exists_dist_lt]
  constructor
  · rintro ⟨y, hy, hdist⟩
    refine ⟨planarRotation d (-θ) y, ?_, ?_⟩
    · change y ∈ (planarRotation d (-θ)) ⁻¹' planarUnitCircle d
      rwa [preimage_planarRotation_planarUnitCircle]
    · have hy_eq : planarRotation d θ (planarRotation d (-θ) y) = y := by
        rw [← planarRotation_symm]; exact (planarRotation d θ).apply_symm_apply y
      rw [← (planarRotation d θ).isometry.dist_eq x (planarRotation d (-θ) y), hy_eq]
      exact hdist
  · rintro ⟨y, hy, hdist⟩
    refine ⟨planarRotation d θ y, ?_, ?_⟩
    · change y ∈ (planarRotation d θ) ⁻¹' planarUnitCircle d
      rwa [preimage_planarRotation_planarUnitCircle]
    · rwa [(planarRotation d θ).isometry.dist_eq]

/-- **Equivariance of `circleTubularProj`** under `planarRotation`:
whenever `planarComplexCoord d x ≠ 0`, rotating `x` by angle `θ` shifts `circleTubularProj d x` by
`(θ : AddCircle (2 * Real.pi))`. -/
theorem circleTubularProj_planarRotation {d : ℕ} (θ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : planarComplexCoord d x ≠ 0) :
    circleTubularProj d (planarRotation d θ x) =
      (θ : AddCircle (2 * Real.pi)) + circleTubularProj d x := by
  change (Complex.arg (planarComplexCoord d (planarRotation d θ x)) : Real.Angle) =
    (θ : Real.Angle) + (Complex.arg (planarComplexCoord d x) : Real.Angle)
  rw [planarComplexCoord_planarRotation, Complex.arg_mul_coe_angle (Circle.coe_ne_zero _) hx,
    arg_coe_exp_eq_coe]

end PlanarTubular

/-! ### 4. Geometric graph inclusion, Haar pushforward, and higher-dimensional scaling -/

section TubularGraph

open SimpleGraph

open EuclideanSpace

/-- **Tubular-to-Euclidean open geometric graph inclusion**: for `2 ≤ d` and any vertex
configuration `ω : Fin n → EuclideanSpace ℝ (Fin d)` contained in `circleTubularNeighborhood d r`,
every edge in `openGeometricGraph (fun i ↦ circleTubularProj d (ω i)) r` is also an edge in the
ambient Euclidean graph `openGeometricGraph ω (3 * r)`. -/
theorem openGeometricGraph_circleTubularProj_le {d n : ℕ} (hd : 2 ≤ d) {r : ℝ}
    {ω : Fin n → EuclideanSpace ℝ (Fin d)} (hω : ∀ i, ω i ∈ circleTubularNeighborhood d r) :
    openGeometricGraph (fun i : Fin n ↦ circleTubularProj d (ω i)) r ≤
      openGeometricGraph ω (3 * r) := by
  intro i j hadj
  rw [openGeometricGraph_adj] at hadj ⊢
  exact ⟨hadj.1, dist_lt_three_mul_of_dist_circleTubularProj_lt hd (hω i) (hω j) hadj.2⟩

end TubularGraph

section TubularMeasure

open EuclideanSpace

/-- For `2 ≤ d` and `0 < r`, Lebesgue measure conditioned on `circleTubularNeighborhood d r` is a
probability measure. -/
theorem isProbabilityMeasure_cond_circleTubularNeighborhood {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    (hr : 0 < r) :
    IsProbabilityMeasure (MeasureTheory.volume[|circleTubularNeighborhood d r]) :=
  cond_isProbabilityMeasure_of_finite
    (volume_circleTubularNeighborhood_pos hd hr).ne'
    (volume_circleTubularNeighborhood_ne_top d r)

/-- Planar rotation `planarRotation d θ` preserves the uniform conditional Lebesgue measure on
`circleTubularNeighborhood d r`. -/
theorem measurePreserving_planarRotation_cond (d : ℕ) (θ r : ℝ) :
    MeasurePreserving (planarRotation d θ)
      (MeasureTheory.volume[|circleTubularNeighborhood d r])
      (MeasureTheory.volume[|circleTubularNeighborhood d r]) := by
  refine ⟨(planarRotation d θ).continuous.measurable, ?_⟩
  have hmap := map_cond_preimage
    (μ := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))
    (planarRotation d θ).continuous.measurable one_ne_zero ENNReal.one_ne_top
    (fun A hA ↦ by
      rw [one_mul]
      exact (measurePreserving_planarRotation_volume d θ).measure_preimage hA.nullMeasurableSet)
    (measurableSet_circleTubularNeighborhood d r)
  rwa [preimage_planarRotation_circleTubularNeighborhood] at hmap

/-- **Exact uniform-to-Haar circle pushforward**: for `2 ≤ d` and `r ∈ Set.Ioo 0 1`, projecting
the uniform Lebesgue probability measure on `circleTubularNeighborhood d r` via
`circleTubularProj d` yields `AddCircle.haarAddCircle` on `AddCircle (2 * Real.pi)`. -/
theorem measurePreserving_circleTubularProj {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    MeasurePreserving (circleTubularProj d)
      (MeasureTheory.volume[|circleTubularNeighborhood d r])
      AddCircle.haarAddCircle := by
  let S := circleTubularNeighborhood d r
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := MeasureTheory.volume[|S]
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_cond_circleTubularNeighborhood hd hr.1
  have hmeas : Measurable (circleTubularProj d) := measurable_circleTubularProj d
  refine ⟨hmeas, ?_⟩
  let ν : Measure (AddCircle (2 * Real.pi)) := μ.map (circleTubularProj d)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hμ_prob
  have hae_mem : ∀ᵐ x ∂μ, x ∈ S := by
    rw [ae_iff, show {x | ¬ x ∈ S} = Sᶜ from rfl]
    change MeasureTheory.volume[Sᶜ | S] = 0
    rw [cond_apply (measurableSet_circleTubularNeighborhood d r), Set.inter_compl_self,
      measure_empty, mul_zero]
  have hν_inv : ν.IsAddLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    induction g using QuotientAddGroup.induction_on with
    | H θ =>
      have hrot_meas : Measurable (planarRotation d θ) := (planarRotation d θ).continuous.measurable
      calc
        Measure.map (((θ : ℝ) : AddCircle (2 * Real.pi)) + ·) ν
            = μ.map ((((θ : ℝ) : AddCircle (2 * Real.pi)) + ·) ∘ circleTubularProj d) :=
              Measure.map_map (measurable_const_add _) hmeas
        _ = μ.map (circleTubularProj d ∘ planarRotation d θ) := by
              refine Measure.map_congr ?_
              filter_upwards [hae_mem] with x hx
              exact (circleTubularProj_planarRotation θ (planarComplexCoord_ne_zero hd hr hx)).symm
        _ = (μ.map (planarRotation d θ)).map (circleTubularProj d) :=
              (Measure.map_map hmeas hrot_meas).symm
        _ = ν := by rw [(measurePreserving_planarRotation_cond d θ r).map_eq]
  have hsmul : ν =
      Measure.addHaarScalarFactor ν AddCircle.haarAddCircle • AddCircle.haarAddCircle :=
    Measure.isAddInvariant_eq_smul_of_compactSpace ν AddCircle.haarAddCircle
  have hfactor : Measure.addHaarScalarFactor ν AddCircle.haarAddCircle = 1 := by
    have huniv := congrArg (fun m : Measure (AddCircle (2 * Real.pi)) ↦ m Set.univ) hsmul
    rw [measure_univ, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
    exact ENNReal.coe_eq_one.mp huniv.symm
  rw [hfactor, one_smul] at hsmul
  exact hsmul

/-- The i.i.d. uniform product sample measure on `Fin n → EuclideanSpace ℝ (Fin d)` supported on
`circleTubularNeighborhood d r`. -/
def tubularSampleMeasure (d n : ℕ) (r : ℝ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  uniformSampleMeasure (Fin n) (MeasureTheory.volume[|circleTubularNeighborhood d r])

/-- Definitional unfolding of `tubularSampleMeasure`. -/
theorem tubularSampleMeasure_def (d n : ℕ) (r : ℝ) :
    tubularSampleMeasure d n r =
      uniformSampleMeasure (Fin n) (MeasureTheory.volume[|circleTubularNeighborhood d r]) := by
  rfl

/-- For nonpositive radius `r ≤ 0` and positive sample size `0 < n`,
`tubularSampleMeasure d n r` is the zero measure. -/
@[simp, grind =]
theorem tubularSampleMeasure_of_nonpos (d : ℕ) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ≤ 0) :
    tubularSampleMeasure d n r = 0 := by
  have hemp : circleTubularNeighborhood d r = ∅ := by
    rw [circleTubularNeighborhood_def, Metric.thickening_of_nonpos hr]
  rw [tubularSampleMeasure_def, hemp, cond_empty, uniformSampleMeasure_def]
  refine Measure.measure_univ_eq_zero.mp ?_
  simpa using Measure.pi_eval_preimage_null
    (μ := fun _ : Fin n ↦ (0 : Measure (EuclideanSpace ℝ (Fin d))))
    (i := ⟨0, hn⟩) (s := Set.univ) rfl

/-- For `2 ≤ d` and `0 < r`, `tubularSampleMeasure d n r` is a probability
measure. -/
theorem isProbabilityMeasure_tubularSampleMeasure {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    IsProbabilityMeasure (tubularSampleMeasure d n r) := by
  have : IsProbabilityMeasure (MeasureTheory.volume[|circleTubularNeighborhood d r]) :=
    isProbabilityMeasure_cond_circleTubularNeighborhood hd hr
  rw [tubularSampleMeasure_def]; infer_instance

/-- Under `tubularSampleMeasure d n r` (`2 ≤ d`, `0 < r`), each coordinate `ω i`
is uniformly distributed on `circleTubularNeighborhood d r` with respect to Lebesgue measure. -/
theorem isUniform_eval_tubularSampleMeasure {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {r : ℝ} (hr : 0 < r)
    (i : Fin n) :
    MeasureTheory.pdf.IsUniform (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ ω i)
      (circleTubularNeighborhood d r) (tubularSampleMeasure d n r) MeasureTheory.volume := by
  have : IsProbabilityMeasure (MeasureTheory.volume[|circleTubularNeighborhood d r]) :=
    isProbabilityMeasure_cond_circleTubularNeighborhood hd hr
  rw [tubularSampleMeasure_def]
  have hmp := measurePreserving_eval_uniformSampleMeasure
    (MeasureTheory.volume[|circleTubularNeighborhood d r]) i
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

/-- Almost every sample drawn from `tubularSampleMeasure d n r` (`2 ≤ d`, `0 < r`)
has all `n` vertices inside `circleTubularNeighborhood d r`. -/
theorem ae_forall_mem_circleTubularNeighborhood {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    ∀ᵐ ω ∂tubularSampleMeasure d n r, ∀ i : Fin n, ω i ∈ circleTubularNeighborhood d r := by
  have : IsProbabilityMeasure (MeasureTheory.volume[|circleTubularNeighborhood d r]) :=
    isProbabilityMeasure_cond_circleTubularNeighborhood hd hr
  simp_rw [ae_all_iff]; intro i
  have hmp : MeasurePreserving (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ ω i)
      (tubularSampleMeasure d n r) (MeasureTheory.volume[|circleTubularNeighborhood d r]) := by
    rw [tubularSampleMeasure_def]; exact measurePreserving_eval_uniformSampleMeasure _ i
  rw [ae_iff]
  change tubularSampleMeasure d n r
      ((fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ ω i) ⁻¹'
        (circleTubularNeighborhood d r)ᶜ) = 0
  rw [hmp.measure_preimage
      (measurableSet_circleTubularNeighborhood d r).compl.nullMeasurableSet,
    cond_apply (measurableSet_circleTubularNeighborhood d r), Set.inter_compl_self,
    measure_empty, mul_zero]

/-- **Product uniform-to-Haar sample pushforward**: for `2 ≤ d` and `r ∈ Set.Ioo 0 1`,
coordinatewise angular projection `ω ↦ fun i ↦ circleTubularProj d (ω i)` pushes
`tubularSampleMeasure d n r` forward to `circleSampleMeasure n`. -/
theorem measurePreserving_circleTubularProj_tubularSampleMeasure {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    MeasurePreserving
      (fun (ω : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) ↦ circleTubularProj d (ω i))
      (tubularSampleMeasure d n r) (circleSampleMeasure n) := by
  have : IsProbabilityMeasure (MeasureTheory.volume[|circleTubularNeighborhood d r]) :=
    isProbabilityMeasure_cond_circleTubularNeighborhood hd hr.1
  let F : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → AddCircle (2 * Real.pi)) :=
    fun ω i ↦ circleTubularProj d (ω i)
  have hmeas : Measurable F :=
    measurable_pi_iff.mpr fun i ↦ (measurable_circleTubularProj d).comp (measurable_pi_apply i)
  have hproj := measurePreserving_circleTubularProj hd hr
  refine ⟨hmeas, ?_⟩
  rw [tubularSampleMeasure_def, circleSampleMeasure_def, uniformSampleMeasure_def,
    uniformSampleMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    show F ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦ circleTubularProj d ⁻¹' s i) by ext ω; simp [F],
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ hproj.measure_preimage (hs i).nullMeasurableSet

/-! ### 5. Higher-dimensional scaling-regime obstruction -/

/-- **Higher-dimensional scaling-regime incompatibility (pointwise form)**: for every dimension
`2 ≤ d` and sequence `ε : ℕ → ℝ`, if `(n : ℝ) * (ε n) ^ 2 → 0`, then
`(n : ℝ) * (ε n) ^ d / Real.log (n : ℝ)` cannot diverge to `+∞`. -/
theorem not_tendsto_mul_pow_div_log_atTop_of_tendsto_mul_sq_zero {d : ℕ} (hd : 2 ≤ d)
    {ε : ℕ → ℝ} (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 2) atTop (𝓝 0)) :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ d / Real.log (n : ℝ)) atTop atTop := by
  intro hε_log
  have habs_le : ∀ᶠ n : ℕ in atTop, |ε n| ≤ 1 := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_zero_of_regime hε_sq)).eventually (gt_mem_nhds zero_lt_one)] with n hn
    simpa [Real.norm_eq_abs] using hn.le
  have hlog_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hdiv_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (ε n) ^ d / Real.log (n : ℝ) :=
    hε_log.eventually_ge_atTop 1
  have hsq_lt : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (ε n) ^ 2 < 1 :=
    hε_sq.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn_abs, hn_log, hn_div, hn_sq⟩ :=
    (habs_le.and (hlog_ge.and (hdiv_ge.and hsq_lt))).exists
  have hd_ge_one : 1 ≤ (n : ℝ) * (ε n) ^ d := by
    linarith [(le_div_iff₀ (zero_lt_one.trans_le hn_log)).mp hn_div]
  have hpow_le : (ε n) ^ d ≤ (ε n) ^ 2 := by
    calc
      (ε n) ^ d ≤ |(ε n) ^ d| := le_abs_self _
      _ = |ε n| ^ (2 + (d - 2)) := by rw [abs_pow, show 2 + (d - 2) = d by omega]
      _ = |ε n| ^ 2 * |ε n| ^ (d - 2) := pow_add _ 2 (d - 2)
      _ ≤ |ε n| ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hn_abs) (sq_nonneg _)
      _ = (ε n) ^ 2 := by rw [mul_one, sq_abs]
  linarith [mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg (α := ℝ) n)]

/-- **Higher-dimensional scaling-regime obstruction**: for every dimension `2 ≤ d`, there exists no
sequence `ε : ℕ → ℝ` simultaneously satisfying `(n : ℝ) * (ε n) ^ 2 → 0` and
`(n : ℝ) * (ε n) ^ d / Real.log (n : ℝ) → +∞`. -/
theorem not_exists_higherDim_scaling_regime {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ ε : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 2) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ d / Real.log (n : ℝ)) atTop atTop := by
  rintro ⟨ε, hε_sq, hε_log⟩
  exact not_tendsto_mul_pow_div_log_atTop_of_tendsto_mul_sq_zero hd hε_sq hε_log

/-- **Dimension-one sharpness witness (`d = 1`)**: when `d = 1`, the power-law sequence
`n ↦ (n : ℝ) ^ (-3 / 4)` simultaneously satisfies `(n : ℝ) * (ε n) ^ 2 → 0` and
`(n : ℝ) * (ε n) ^ 1 / Real.log (n : ℝ) → +∞`. -/
theorem exists_oneDim_scaling_regime :
    ∃ ε : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 2) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ 1 / Real.log (n : ℝ)) atTop atTop :=
  ⟨fun n ↦ (n : ℝ) ^ (-(3 / 4 : ℝ)), tendsto_mul_rpow_neg_three_quarters_sq_zero,
    by simpa [pow_one] using tendsto_mul_rpow_neg_three_quarters_div_log_atTop⟩

end TubularMeasure

end Papers.arxiv_2402_06744

end

