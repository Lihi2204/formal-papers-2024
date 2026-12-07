module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake A. Soloff, Rina Foygel Barber, Rebecca Willett, "Building a stable classifier with the
inflated argmax", arXiv:2405.14064 (v2), https://arxiv.org/abs/2405.14064. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Algorithmic Stability Framework for Multiclass Classification

Formalizes the multiclass classification stability framework from Sections 1.1, 2, 3.2, 4, and
Appendix B of Soloff, Barber, and Willett (`arXiv:2405.14064v2`).

## Main declarations

- `simplexToEuclidean`, `permuteSimplex`, `permuteEuclidean`: Euclidean embedding and coordinate
  permutations on `Convexity.StdSimplex ℝ (Fin L)` and `EuclideanSpace ℝ (Fin L)`.
- `dropIth`, `bagDataset`: leave-one-out deletion and bag dataset subsampling.
- `argmaxSet`, `marginRegion`, `inflatedArgmax`, `fixedMarginRule`: standard argmax, margin cones
  $R_j^\varepsilon$, the $\varepsilon$-inflated argmax $\argmax^\varepsilon$, and fixed-margin
  selection $s_{\mathrm{margin}}^\varepsilon$.
- `HasSelectionStability`, `HasTailStability`, `IsEpsCompatible`, `twoStageClassifier`,
  `hasSelectionStability_twoStageClassifier`: deterministic stability framework and two-stage
  composition.
- `HasRandSelectionStability`, `HasRandTailStability`, `randTwoStageClassifier`,
  `biRandTwoStageClassifier`, `hasRandSelectionStability_randTwoStageClassifier`,
  `hasRandSelectionStability_biRandTwoStageClassifier`: randomized extensions.
- `empiricalSubsampledInstability`, `empiricalSubsampledConsistency`, `empiricalPrecision`,
  `empiricalSetSize`: evaluation metrics.

## Source correspondence

Source: `arXiv:2405.14064v2` (`src/body.tex`, `src/appendix.tex`).

- Section 1.1 & Section 2 setup: `simplexToEuclidean`, `permuteSimplex`, `permuteEuclidean`,
  `dropIth`, `bagDataset`, `argmaxSet`, `twoStageClassifier`.
- Definition 1 (`def:inflated-argmax`): `marginRegion`, `inflatedArgmax`.
- Definition 2 (`def:selection-stability`): `HasSelectionStability`,
  `hasSelectionStability_def`.
- Definition 3 (`def:stability-weights`): `HasTailStability`, `hasTailStability_def`.
- Definition 4 (`def:compatibility`): `IsEpsCompatible`, `isEpsCompatible_def`.
- Proposition 5 (`prop:stability_plus_compatibility`):
  `hasSelectionStability_twoStageClassifier`.
- Section 3.2 & Appendix D.1: `fixedMarginRule`, `IsPermInvariantRule`, `ContainsArgmax`.
- Appendix B: `HasRandSelectionStability`, `HasRandTailStability`,
  `hasRandSelectionStability_const_iff`, `hasRandTailStability_const_iff`,
  `hasRandSelectionStability_randTwoStageClassifier`,
  `hasRandSelectionStability_biRandTwoStageClassifier`.
- Section 4: `empiricalSubsampledInstability`, `empiricalSubsampledConsistency`,
  `empiricalPrecision`, `empiricalSetSize`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2405_14064

/-! ### Probability simplex embedding and coordinate permutations -/

section SimplexEmbedding

variable {L : ℕ}

/-- Embeds a probability vector `w : Convexity.StdSimplex ℝ (Fin L)` into Euclidean space
`EuclideanSpace ℝ (Fin L)`. -/
@[expose] noncomputable def simplexToEuclidean (w : Convexity.StdSimplex ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 (w.weights : Fin L → ℝ)

/-- Unfolding formula for `simplexToEuclidean`. -/
theorem simplexToEuclidean_def (w : Convexity.StdSimplex ℝ (Fin L)) :
    simplexToEuclidean w = WithLp.toLp 2 (w.weights : Fin L → ℝ) :=
  rfl

/-- Coordinate evaluation of `simplexToEuclidean`. -/
@[simp]
theorem simplexToEuclidean_apply (w : Convexity.StdSimplex ℝ (Fin L)) (j : Fin L) :
    simplexToEuclidean w j = w.weights j :=
  rfl

/-- `simplexToEuclidean` is injective. -/
theorem simplexToEuclidean_injective :
    Function.Injective (simplexToEuclidean (L := L)) := by
  intro v w h
  ext j
  exact congr_fun (congrArg WithLp.ofLp h) j

/-- Every point in the probability simplex has squared Euclidean norm at most `1`. -/
theorem norm_sq_simplexToEuclidean_le (w : Convexity.StdSimplex ℝ (Fin L)) :
    ‖simplexToEuclidean w‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ j : Fin L, (simplexToEuclidean w j) ^ 2
      = ∑ j : Fin L, (w.weights j) ^ 2 := by simp
    _ ≤ ∑ j : Fin L, w.weights j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact sq_le (w.weights_nonneg j) (w.weights_apply_le_one j)
    _ = 1 := w.total_of_fintype

/-- Every point in the probability simplex over `L ≥ 1` classes has squared Euclidean norm at
least `1 / L`. -/
theorem one_div_le_norm_sq_simplexToEuclidean [NeZero L]
    (w : Convexity.StdSimplex ℝ (Fin L)) :
    (1 : ℝ) / (L : ℝ) ≤ ‖simplexToEuclidean w‖ ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hcs : (∑ j : Fin L, (1 : ℝ) * w.weights j) ^ 2 ≤
      (∑ _j : Fin L, (1 : ℝ) ^ 2) * ∑ j : Fin L, (w.weights j) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ w.weights j)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, w.total_of_fintype] at hcs
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [simplexToEuclidean_apply]
  rw [div_le_iff₀ hL, mul_comm]
  exact hcs

/-- Permutes the coordinates of a simplex point `w` by `σ : Equiv.Perm (Fin L)` so that the
`j`-th coordinate becomes `w.weights (σ j)`. -/
@[expose] noncomputable def permuteSimplex (σ : Equiv.Perm (Fin L))
    (w : Convexity.StdSimplex ℝ (Fin L)) : Convexity.StdSimplex ℝ (Fin L) :=
  w.map σ.symm

/-- Unfolding formula for `permuteSimplex`. -/
theorem permuteSimplex_def (σ : Equiv.Perm (Fin L)) (w : Convexity.StdSimplex ℝ (Fin L)) :
    permuteSimplex σ w = w.map σ.symm :=
  rfl

/-- Coordinate evaluation of `permuteSimplex`. -/
@[simp]
theorem permuteSimplex_apply (σ : Equiv.Perm (Fin L))
    (w : Convexity.StdSimplex ℝ (Fin L)) (j : Fin L) :
    (permuteSimplex σ w).weights j = w.weights (σ j) := by
  rw [permuteSimplex_def, Convexity.StdSimplex.weights_map,
    Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]

/-- Permutes the coordinates of a vector in `EuclideanSpace ℝ (Fin L)` by `σ`. -/
@[expose] noncomputable def permuteEuclidean (σ : Equiv.Perm (Fin L))
    (w : EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 (fun j ↦ w (σ j))

/-- Unfolding formula for `permuteEuclidean`. -/
theorem permuteEuclidean_def (σ : Equiv.Perm (Fin L)) (w : EuclideanSpace ℝ (Fin L)) :
    permuteEuclidean σ w = WithLp.toLp 2 (fun j ↦ w (σ j)) :=
  rfl

/-- Coordinate evaluation of `permuteEuclidean`. -/
@[simp]
theorem permuteEuclidean_apply (σ : Equiv.Perm (Fin L))
    (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    permuteEuclidean σ w j = w (σ j) :=
  rfl

/-- Coordinate permutation on `EuclideanSpace ℝ (Fin L)` is an isometry. -/
theorem isometry_permuteEuclidean (σ : Equiv.Perm (Fin L)) :
    Isometry (permuteEuclidean σ) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  simp only [permuteEuclidean_apply]
  exact Equiv.sum_comp σ fun j ↦ dist (u j) (v j) ^ 2

/-- `simplexToEuclidean` intertwines `permuteSimplex` and `permuteEuclidean`. -/
@[simp]
theorem simplexToEuclidean_permuteSimplex (σ : Equiv.Perm (Fin L))
    (w : Convexity.StdSimplex ℝ (Fin L)) :
    simplexToEuclidean (permuteSimplex σ w) = permuteEuclidean σ (simplexToEuclidean w) := by
  ext j
  simp

end SimplexEmbedding

/-! ### Leave-one-out datasets and bag subsampling -/

section Datasets

/-- Index embedding `Fin (n - 1) ↪ Fin n` skipping index `i : Fin n`. -/
@[expose] def dropIthEmb {n : ℕ} (i : Fin n) : Fin (n - 1) ↪ Fin n :=
  have h : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos i).ne')
  ((Fin.cast h.symm i).succAboveEmb).trans (Fin.castOrderIso h).toEmbedding

/-- `dropIthEmb i` never hits `i`. -/
theorem dropIthEmb_ne {n : ℕ} (i : Fin n) (k : Fin (n - 1)) :
    dropIthEmb i k ≠ i := by
  have h : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos i).ne')
  intro hk
  have hk' : (Fin.cast h.symm i).succAbove k = Fin.cast h.symm i := by
    apply (Fin.castOrderIso h).injective
    simpa [dropIthEmb] using hk
  exact (Fin.cast h.symm i).succAbove_ne k hk'

/-- Every index `j ≠ i` lies in the range of `dropIthEmb i`. -/
theorem exists_dropIthEmb_eq_of_ne {n : ℕ} {i j : Fin n} (hij : j ≠ i) :
    ∃ k : Fin (n - 1), dropIthEmb i k = j := by
  have h : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hne : Fin.cast h.symm j ≠ Fin.cast h.symm i := fun hEq ↦
    hij ((Fin.castOrderIso h.symm).injective hEq)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  refine ⟨k, ?_⟩
  apply (Fin.castOrderIso h.symm).injective
  simpa [dropIthEmb] using hk

/-- Leave-one-out dataset $\mathcal{D}^{\setminus i}$ obtained by removing the $i$-th entry of
$\mathcal{D}$. -/
@[expose] def dropIth {n : ℕ} {α : Type*} (D : Fin n → α) (i : Fin n) : Fin (n - 1) → α :=
  fun k ↦ D (dropIthEmb i k)

/-- Unfolding formula for `dropIth`. -/
theorem dropIth_def {n : ℕ} {α : Type*} (D : Fin n → α) (i : Fin n) :
    dropIth D i = fun k ↦ D (dropIthEmb i k) :=
  rfl

/-- Pointwise evaluation of `dropIth`. -/
@[simp]
theorem dropIth_apply {n : ℕ} {α : Type*} (D : Fin n → α) (i : Fin n) (k : Fin (n - 1)) :
    dropIth D i k = D (dropIthEmb i k) :=
  rfl

/-- At successor sample size `n + 1`, `dropIth` coincides with `Fin.removeNth`. -/
theorem dropIth_succ_eq_removeNth {n : ℕ} {α : Type*} (D : Fin (n + 1) → α) (i : Fin (n + 1)) :
    dropIth D i = i.removeNth D := by
  ext k
  rfl

/-- Subsampled dataset $\mathcal{D}^r = ((X_{r_k}, Y_{r_k}))_{k \in [m]}$ determined by a bag
index map $r : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$. -/
@[expose] def bagDataset {n m : ℕ} {α : Type*} (D : Fin n → α) (r : Fin m → Fin n) : Fin m → α :=
  fun k ↦ D (r k)

/-- Unfolding formula for `bagDataset`. -/
theorem bagDataset_def {n m : ℕ} {α : Type*} (D : Fin n → α) (r : Fin m → Fin n) :
    bagDataset D r = fun k ↦ D (r k) :=
  rfl

/-- Pointwise evaluation of `bagDataset`. -/
@[simp]
theorem bagDataset_apply {n m : ℕ} {α : Type*} (D : Fin n → α) (r : Fin m → Fin n) (k : Fin m) :
    bagDataset D r k = D (r k) :=
  rfl

/-- Subsampling from `dropIth D i` along `r` equals subsampling from `D` along
`dropIthEmb i ∘ r`. -/
@[simp]
theorem bagDataset_dropIth {n m : ℕ} {α : Type*} (D : Fin n → α) (i : Fin n)
    (r : Fin m → Fin (n - 1)) :
    bagDataset (dropIth D i) r = bagDataset D (dropIthEmb i ∘ r) :=
  rfl

end Datasets

/-! ### Selection rules, inflated argmax, and fixed-margin selection -/

section SelectionRules

variable {L : ℕ}

/-- The set $\argmax(w) = \{j \in [L] : \forall \ell \in [L], w_\ell \le w_j\}$ of all maximizing
indices of $w \in \mathbb{R}^L$. -/
@[expose] def argmaxSet (w : EuclideanSpace ℝ (Fin L)) : Set (Fin L) :=
  {j | ∀ ℓ, w ℓ ≤ w j}

/-- Unfolding formula for `argmaxSet`. -/
theorem argmaxSet_def (w : EuclideanSpace ℝ (Fin L)) :
    argmaxSet w = {j | ∀ ℓ, w ℓ ≤ w j} :=
  rfl

/-- Membership characterization for `argmaxSet`. -/
@[simp]
theorem mem_argmaxSet_iff (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    j ∈ argmaxSet w ↔ ∀ ℓ, w ℓ ≤ w j :=
  Iff.rfl

/-- For `L ≥ 1`, every vector $w \in \mathbb{R}^L$ has a nonempty `argmaxSet`. -/
theorem argmaxSet_nonempty [NeZero L] (w : EuclideanSpace ℝ (Fin L)) :
    (argmaxSet w).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  exact ⟨j, fun ℓ ↦ hj ℓ (Finset.mem_univ ℓ)⟩

/-- Action of a coordinate permutation `σ` on `argmaxSet`. -/
theorem permuteEuclidean_mem_argmaxSet_iff (σ : Equiv.Perm (Fin L))
    (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    j ∈ argmaxSet (permuteEuclidean σ w) ↔ σ j ∈ argmaxSet w := by
  simp only [mem_argmaxSet_iff, permuteEuclidean_apply]
  exact ⟨fun h ℓ ↦ by simpa using h (σ.symm ℓ), fun h ℓ ↦ h (σ ℓ)⟩

/-- The margin cone $R_j^\varepsilon = \{v \in \mathbb{R}^L : \forall \ell \neq j,
v_j \ge v_\ell + \varepsilon / \sqrt{2}\}$ where coordinate $j$ leads all other coordinates by at
least $\varepsilon / \sqrt{2}$. -/
@[expose] def marginRegion (ε : ℝ) (j : Fin L) : Set (EuclideanSpace ℝ (Fin L)) :=
  {v | ∀ ℓ, ℓ ≠ j → v ℓ + ε / Real.sqrt 2 ≤ v j}

/-- Unfolding formula for `marginRegion`. -/
theorem marginRegion_def (ε : ℝ) (j : Fin L) :
    marginRegion ε j = {v | ∀ ℓ, ℓ ≠ j → v ℓ + ε / Real.sqrt 2 ≤ v j} :=
  rfl

/-- Membership characterization for `marginRegion`. -/
@[simp]
theorem mem_marginRegion_iff (ε : ℝ) (j : Fin L) (v : EuclideanSpace ℝ (Fin L)) :
    v ∈ marginRegion ε j ↔ ∀ ℓ, ℓ ≠ j → v ℓ + ε / Real.sqrt 2 ≤ v j :=
  Iff.rfl

/-- Every margin cone `marginRegion ε j` is nonempty. -/
theorem marginRegion_nonempty (ε : ℝ) (j : Fin L) :
    (marginRegion ε j).Nonempty := by
  classical
  refine ⟨WithLp.toLp 2 (fun ℓ ↦ if ℓ = j then ε / Real.sqrt 2 else 0), ?_⟩
  intro ℓ hℓ
  simp [hℓ]

/-- Every margin cone `marginRegion ε j` is convex. -/
theorem convex_marginRegion (ε : ℝ) (j : Fin L) :
    Convex ℝ (marginRegion ε j) := by
  intro u hu v hv a b ha hb hab ℓ hℓ
  have hu' := hu ℓ hℓ
  have hv' := hv ℓ hℓ
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    a * u ℓ + b * v ℓ + ε / Real.sqrt 2
      = a * u ℓ + b * v ℓ + (a + b) * (ε / Real.sqrt 2) := by rw [hab, one_mul]
    _ = a * (u ℓ + ε / Real.sqrt 2) + b * (v ℓ + ε / Real.sqrt 2) := by ring
    _ ≤ a * u j + b * v j :=
        add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)

/-- Every margin cone `marginRegion ε j` is closed in `EuclideanSpace ℝ (Fin L)`. -/
theorem isClosed_marginRegion (ε : ℝ) (j : Fin L) :
    IsClosed (marginRegion ε j) := by
  have hcont : ∀ ℓ : Fin L, Continuous fun v : EuclideanSpace ℝ (Fin L) ↦
      v ℓ + ε / Real.sqrt 2 := fun ℓ ↦ (PiLp.continuous_apply 2 _ ℓ).add continuous_const
  have heq : marginRegion ε j =
      ⋂ (ℓ : Fin L) (_ : ℓ ≠ j),
        {v : EuclideanSpace ℝ (Fin L) | v ℓ + ε / Real.sqrt 2 ≤ v j} := by
    ext v
    simp
  rw [heq]
  refine isClosed_iInter fun ℓ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (hcont ℓ) (PiLp.continuous_apply 2 _ j)

/-- Action of a coordinate permutation `σ` on `marginRegion`. -/
theorem permuteEuclidean_mem_marginRegion_iff (ε : ℝ) (σ : Equiv.Perm (Fin L)) (j : Fin L)
    (v : EuclideanSpace ℝ (Fin L)) :
    permuteEuclidean σ v ∈ marginRegion ε j ↔ v ∈ marginRegion ε (σ j) := by
  constructor
  · intro hv ℓ hℓ
    have h1 := hv (σ.symm ℓ) (fun hEq ↦ hℓ (by rw [← hEq, Equiv.apply_symm_apply]))
    simpa using h1
  · intro hv ℓ hℓ
    exact hv (σ ℓ) (σ.injective.ne hℓ)

/-- The $\varepsilon$-inflated argmax selection rule
$\argmax^\varepsilon(w) = \{j \in [L] : \mathrm{dist}(w, R_j^\varepsilon) < \varepsilon\}$. -/
@[expose] noncomputable def inflatedArgmax (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) : Set (Fin L) :=
  {j | Metric.infDist w (marginRegion ε j) < ε}

/-- Unfolding formula for `inflatedArgmax`. -/
theorem inflatedArgmax_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    inflatedArgmax ε w = {j | Metric.infDist w (marginRegion ε j) < ε} :=
  rfl

/-- Membership in `inflatedArgmax ε w` holds iff there exists $v \in R_j^\varepsilon$ with
$\|w - v\| < \varepsilon$. -/
@[simp]
theorem mem_inflatedArgmax_iff (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    j ∈ inflatedArgmax ε w ↔ ∃ v ∈ marginRegion ε j, dist w v < ε :=
  Metric.infDist_lt_iff (marginRegion_nonempty ε j)

/-- The fixed-margin selection rule
$s_{\mathrm{margin}}^\varepsilon(w) =
\{j \in [L] : w_j > \max_\ell w_\ell - \varepsilon/\sqrt{2}\}$,
written without empty-supremum conventions as
$\{j \in [L] : \forall \ell, w_\ell - \varepsilon/\sqrt{2} < w_j\}$. -/
@[expose] def fixedMarginRule (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) : Set (Fin L) :=
  {j | ∀ ℓ, w ℓ - ε / Real.sqrt 2 < w j}

/-- Unfolding formula for `fixedMarginRule`. -/
theorem fixedMarginRule_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    fixedMarginRule ε w = {j | ∀ ℓ, w ℓ - ε / Real.sqrt 2 < w j} :=
  rfl

/-- Membership characterization for `fixedMarginRule`. -/
@[simp]
theorem mem_fixedMarginRule_iff (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    j ∈ fixedMarginRule ε w ↔ ∀ ℓ, w ℓ - ε / Real.sqrt 2 < w j :=
  Iff.rfl

/-- Permutation invariance of a selection rule $s : \Delta_{L-1} \to \mathcal{P}([L])$. -/
def IsPermInvariantRule (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin L)) (w : Convexity.StdSimplex ℝ (Fin L)) (j : Fin L),
    j ∈ s (permuteSimplex σ w) ↔ σ j ∈ s w

/-- Unfolding formula for `IsPermInvariantRule`. -/
theorem isPermInvariantRule_def (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L)) :
    IsPermInvariantRule s ↔
      ∀ (σ : Equiv.Perm (Fin L)) (w : Convexity.StdSimplex ℝ (Fin L)) (j : Fin L),
        j ∈ s (permuteSimplex σ w) ↔ σ j ∈ s w :=
  Iff.rfl

/-- Property that a selection rule $s : \Delta_{L-1} \to \mathcal{P}([L])$ always contains
$\argmax(w)$. -/
def ContainsArgmax (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L)) : Prop :=
  ∀ w : Convexity.StdSimplex ℝ (Fin L), argmaxSet (simplexToEuclidean w) ⊆ s w

/-- Unfolding formula for `ContainsArgmax`. -/
theorem containsArgmax_def (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L)) :
    ContainsArgmax s ↔
      ∀ w : Convexity.StdSimplex ℝ (Fin L), argmaxSet (simplexToEuclidean w) ⊆ s w :=
  Iff.rfl

end SelectionRules

/-! ### Stability definitions and two-stage composition -/

section StabilityDefinitions

/-- A classification algorithm $\mathcal{C}$ has selection stability $\delta$ at sample size
$n$ if for every dataset $\mathcal{D}$ of size $n$ and every test point $x \in \mathcal{X}$,
$\frac{1}{n} \sum_{i=1}^n \mathbf{1}\{\mathcal{C}(\mathcal{D}, x) \cap
\mathcal{C}(\mathcal{D}^{\setminus i}, x) = \varnothing\} \le \delta$. -/
noncomputable def HasSelectionStability {𝒳 : Type*} {L : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L)) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × Fin L) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      (if C n D x ∩ C (n - 1) (dropIth D i) x = ∅ then (1 : ℝ) else 0) ≤ δ

/-- Unfolding formula for `HasSelectionStability`. -/
theorem hasSelectionStability_def {𝒳 : Type*} {L : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L)) (n : ℕ) (δ : ℝ) :
    HasSelectionStability C n δ ↔
      ∀ (D : Fin n → 𝒳 × Fin L) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (if C n D x ∩ C (n - 1) (dropIth D i) x = ∅ then (1 : ℝ) else 0) ≤ δ :=
  Iff.rfl

/-- A learning algorithm $\mathcal{A}$ has tail stability $(\varepsilon, \delta)$ at sample size
$n$ if for every dataset $\mathcal{D}$ of size $n$ and every test point $x \in \mathcal{X}$,
$\frac{1}{n} \sum_{i=1}^n \mathbf{1}\{\|\mathcal{A}(\mathcal{D})(x) -
\mathcal{A}(\mathcal{D}^{\setminus i})(x)\| \ge \varepsilon\} \le \delta$. -/
noncomputable def HasTailStability {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × Fin L) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      (if ε ≤ dist (simplexToEuclidean (A n D x))
          (simplexToEuclidean (A (n - 1) (dropIth D i) x))
        then (1 : ℝ) else 0) ≤ δ

/-- Unfolding formula for `HasTailStability`. -/
theorem hasTailStability_def {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (n : ℕ) (ε δ : ℝ) :
    HasTailStability A n ε δ ↔
      ∀ (D : Fin n → 𝒳 × Fin L) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (if ε ≤ dist (simplexToEuclidean (A n D x))
              (simplexToEuclidean (A (n - 1) (dropIth D i) x))
            then (1 : ℝ) else 0) ≤ δ :=
  Iff.rfl

/-- A selection rule $s : \Delta_{L-1} \to \mathcal{P}([L])$ is $\varepsilon$-compatible if
$\|v - w\| < \varepsilon \implies s(v) \cap s(w) \neq \varnothing$ for all
$v, w \in \Delta_{L-1}$. -/
def IsEpsCompatible {L : ℕ} (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L))
    (ε : ℝ) : Prop :=
  ∀ v w : Convexity.StdSimplex ℝ (Fin L),
    dist (simplexToEuclidean v) (simplexToEuclidean w) < ε → (s v ∩ s w).Nonempty

/-- Unfolding formula for `IsEpsCompatible`. -/
theorem isEpsCompatible_def {L : ℕ} (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L))
    (ε : ℝ) :
    IsEpsCompatible s ε ↔
      ∀ v w : Convexity.StdSimplex ℝ (Fin L),
        dist (simplexToEuclidean v) (simplexToEuclidean w) < ε → (s v ∩ s w).Nonempty :=
  Iff.rfl

/-- Two-stage classification algorithm $(s \circ \mathcal{A})(\mathcal{D}, x) =
s(\mathcal{A}(\mathcal{D})(x))$. -/
@[expose] def twoStageClassifier {𝒳 : Type*} {L : ℕ}
    (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L))
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) (D : Fin m → 𝒳 × Fin L) (x : 𝒳) : Set (Fin L) :=
  s (A m D x)

/-- Pointwise evaluation of `twoStageClassifier`. -/
@[simp]
theorem twoStageClassifier_apply {𝒳 : Type*} {L : ℕ}
    (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L))
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) (D : Fin m → 𝒳 × Fin L) (x : 𝒳) :
    twoStageClassifier s A m D x = s (A m D x) :=
  rfl

/-- Pairing a learning algorithm $\mathcal{A}$ having tail stability $(\varepsilon, \delta)$ at
sample size $n$ with an $\varepsilon$-compatible selection rule $s$ yields a two-stage
classification algorithm $s \circ \mathcal{A}$ with selection stability $\delta$ at sample size
$n$. -/
theorem hasSelectionStability_twoStageClassifier {𝒳 : Type*} {L : ℕ}
    {s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L)}
    {A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L)}
    {n : ℕ} {ε δ : ℝ} (hA : HasTailStability A n ε δ) (hs : IsEpsCompatible s ε) :
    HasSelectionStability (twoStageClassifier s A) n δ := by
  classical
  rw [hasSelectionStability_def]
  intro D x
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
    (hA D x)
  by_cases hEmpty : twoStageClassifier s A n D x ∩
      twoStageClassifier s A (n - 1) (dropIth D i) x = ∅
  · have hDist : ε ≤ dist (simplexToEuclidean (A n D x))
        (simplexToEuclidean (A (n - 1) (dropIth D i) x)) := by
      by_contra! hLt
      obtain ⟨y, hy⟩ := hs (A n D x) (A (n - 1) (dropIth D i) x) hLt
      have hy' : y ∈ twoStageClassifier s A n D x ∩
          twoStageClassifier s A (n - 1) (dropIth D i) x := hy
      rw [hEmpty] at hy'
      exact hy'
    simp only [twoStageClassifier_apply] at hEmpty ⊢
    simp [hEmpty, hDist]
  · simp only [twoStageClassifier_apply] at hEmpty ⊢
    simp only [hEmpty, ↓reduceIte]
    split_ifs <;> norm_num

/-! ### Randomized algorithms and stability (Appendix B) -/

/-- A randomized classification algorithm $\mathcal{C}(\mathcal{D}, x; \omega)$ has selection
stability $\delta$ at sample size $n$ under seed law $P$ if for every dataset $\mathcal{D}$ of
size $n$ and every test point $x \in \mathcal{X}$,
$\frac{1}{n} \sum_{i=1}^n P\{\mathcal{C}(\mathcal{D}, x; \omega) \cap
\mathcal{C}(\mathcal{D}^{\setminus i}, x; \omega) = \varnothing\} \le \delta$. -/
noncomputable def HasRandSelectionStability {𝒳 Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L : ℕ} (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Set (Fin L))
    (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × Fin L) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      P.real {ω | C n D x ω ∩ C (n - 1) (dropIth D i) x ω = ∅} ≤ δ

/-- Unfolding formula for `HasRandSelectionStability`. -/
theorem hasRandSelectionStability_def {𝒳 Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L : ℕ} (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Set (Fin L))
    (n : ℕ) (δ : ℝ) :
    HasRandSelectionStability P C n δ ↔
      ∀ (D : Fin n → 𝒳 × Fin L) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          P.real {ω | C n D x ω ∩ C (n - 1) (dropIth D i) x ω = ∅} ≤ δ :=
  Iff.rfl

/-- A randomized learning algorithm $\mathcal{A}(\mathcal{D}; \xi)$ has tail stability
$(\varepsilon, \delta)$ at sample size $n$ under seed law $P$ if for every dataset $\mathcal{D}$
of size $n$ and every test point $x \in \mathcal{X}$,
$\frac{1}{n} \sum_{i=1}^n P\{\|\mathcal{A}(\mathcal{D}; \xi)(x) -
\mathcal{A}(\mathcal{D}^{\setminus i}; \xi)(x)\| \ge \varepsilon\} \le \delta$. -/
noncomputable def HasRandTailStability {𝒳 Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L : ℕ} (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × Fin L) (x : 𝒳),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      P.real {ω | ε ≤ dist (simplexToEuclidean (A n D x ω))
        (simplexToEuclidean (A (n - 1) (dropIth D i) x ω))} ≤ δ

/-- Unfolding formula for `HasRandTailStability`. -/
theorem hasRandTailStability_def {𝒳 Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L : ℕ} (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (n : ℕ) (ε δ : ℝ) :
    HasRandTailStability P A n ε δ ↔
      ∀ (D : Fin n → 𝒳 × Fin L) (x : 𝒳),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          P.real {ω | ε ≤ dist (simplexToEuclidean (A n D x ω))
            (simplexToEuclidean (A (n - 1) (dropIth D i) x ω))} ≤ δ :=
  Iff.rfl

/-- A deterministic classification algorithm viewed as seed-independent has randomized selection
stability under any probability measure `P` iff it has deterministic selection stability. -/
theorem hasRandSelectionStability_const_iff {𝒳 Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L)) (n : ℕ) (δ : ℝ) :
    HasRandSelectionStability P (fun m D x _ ↦ C m D x) n δ ↔ HasSelectionStability C n δ := by
  classical
  simp only [hasRandSelectionStability_def, hasSelectionStability_def]
  refine forall₂_congr fun D x ↦ ?_
  have hterm : ∀ i : Fin n,
      P.real {ω : Ω | C n D x ∩ C (n - 1) (dropIth D i) x = ∅} =
        if C n D x ∩ C (n - 1) (dropIth D i) x = ∅ then (1 : ℝ) else 0 := by
    intro i
    split_ifs with h
    · simp only [h, Set.ofPred_true, probReal_univ]
    · simp only [h, Set.ofPred_false, measureReal_empty]
  simp_rw [hterm]

/-- A deterministic learning algorithm viewed as seed-independent has randomized tail stability
under any probability measure `P` iff it has deterministic tail stability. -/
theorem hasRandTailStability_const_iff {𝒳 Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (n : ℕ) (ε δ : ℝ) :
    HasRandTailStability P (fun m D x _ ↦ A m D x) n ε δ ↔ HasTailStability A n ε δ := by
  classical
  simp only [hasRandTailStability_def, hasTailStability_def]
  refine forall₂_congr fun D x ↦ ?_
  have hterm : ∀ i : Fin n,
      P.real {ω : Ω | ε ≤ dist (simplexToEuclidean (A n D x))
          (simplexToEuclidean (A (n - 1) (dropIth D i) x))} =
        if ε ≤ dist (simplexToEuclidean (A n D x))
            (simplexToEuclidean (A (n - 1) (dropIth D i) x))
          then (1 : ℝ) else 0 := by
    intro i
    split_ifs with h
    · simp only [h, Set.ofPred_true, probReal_univ]
    · simp only [h, Set.ofPred_false, measureReal_empty]
  simp_rw [hterm]

/-- Two-stage randomized classification algorithm combining a randomized learning algorithm
$\mathcal{A}(\mathcal{D}; \xi)$ with a deterministic selection rule $s$. -/
@[expose] def randTwoStageClassifier {𝒳 Ω : Type*} {L : ℕ}
    (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L))
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) (D : Fin m → 𝒳 × Fin L) (x : 𝒳) (ω : Ω) : Set (Fin L) :=
  s (A m D x ω)

/-- Pointwise evaluation of `randTwoStageClassifier`. -/
@[simp]
theorem randTwoStageClassifier_apply {𝒳 Ω : Type*} {L : ℕ}
    (s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L))
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) (D : Fin m → 𝒳 × Fin L) (x : 𝒳) (ω : Ω) :
    randTwoStageClassifier s A m D x ω = s (A m D x ω) :=
  rfl

/-- Two-stage randomized classification algorithm with independent seeds $(\xi, \zeta)$ for
a randomized learning algorithm $\mathcal{A}(\mathcal{D}; \xi)$ and a randomized selection rule
$s(w; \zeta)$. -/
@[expose] def biRandTwoStageClassifier {𝒳 Ω₁ Ω₂ : Type*} {L : ℕ}
    (s : Convexity.StdSimplex ℝ (Fin L) → Ω₂ → Set (Fin L))
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω₁ → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) (D : Fin m → 𝒳 × Fin L) (x : 𝒳) (ω : Ω₁ × Ω₂) : Set (Fin L) :=
  s (A m D x ω.1) ω.2

/-- Pointwise evaluation of `biRandTwoStageClassifier`. -/
@[simp]
theorem biRandTwoStageClassifier_apply {𝒳 Ω₁ Ω₂ : Type*} {L : ℕ}
    (s : Convexity.StdSimplex ℝ (Fin L) → Ω₂ → Set (Fin L))
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω₁ → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) (D : Fin m → 𝒳 × Fin L) (x : 𝒳) (ω : Ω₁ × Ω₂) :
    biRandTwoStageClassifier s A m D x ω = s (A m D x ω.1) ω.2 :=
  rfl

/-- If a randomized learning algorithm $\mathcal{A}$ has tail stability $(\varepsilon, \delta)$
under seed law $P$ and $s$ is $\varepsilon$-compatible, then $s \circ \mathcal{A}$ has randomized
selection stability $\delta$ under $P$. -/
theorem hasRandSelectionStability_randTwoStageClassifier {𝒳 Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {L : ℕ}
    {s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L)}
    {A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω → Convexity.StdSimplex ℝ (Fin L)}
    {n : ℕ} {ε δ : ℝ} (hA : HasRandTailStability P A n ε δ) (hs : IsEpsCompatible s ε) :
    HasRandSelectionStability P (randTwoStageClassifier s A) n δ := by
  rw [hasRandSelectionStability_def]
  intro D x
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
    (hA D x)
  have hSub : {ω | randTwoStageClassifier s A n D x ω ∩
      randTwoStageClassifier s A (n - 1) (dropIth D i) x ω = ∅} ⊆
      {ω | ε ≤ dist (simplexToEuclidean (A n D x ω))
        (simplexToEuclidean (A (n - 1) (dropIth D i) x ω))} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hLt
    obtain ⟨y, hy⟩ := hs (A n D x ω) (A (n - 1) (dropIth D i) x ω) hLt
    have hy' : y ∈ randTwoStageClassifier s A n D x ω ∩
        randTwoStageClassifier s A (n - 1) (dropIth D i) x ω := hy
    rw [hω] at hy'
    exact hy'
  exact measureReal_mono hSub (measure_ne_top P _)

/-- Product-seed randomized composition: if $\mathcal{A}(\cdot; \xi)$ has tail stability
$(\varepsilon, \delta)$ under $P_1$ (with measurable Euclidean outputs) and $s(\cdot; \zeta)$ is
$\varepsilon$-compatible for every seed $\zeta \in \Omega_2$, then
$(s \circ \mathcal{A})(\mathcal{D}, x; \xi, \zeta)$ has selection stability $\delta$ under
$P_1 \otimes P_2$. -/
theorem hasRandSelectionStability_biRandTwoStageClassifier
    {𝒳 Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsFiniteMeasure P₁] [IsProbabilityMeasure P₂] {L : ℕ}
    {s : Convexity.StdSimplex ℝ (Fin L) → Ω₂ → Set (Fin L)}
    {A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Ω₁ → Convexity.StdSimplex ℝ (Fin L)}
    (hMeas : ∀ m (D : Fin m → 𝒳 × Fin L) (x : 𝒳),
      Measurable fun ξ ↦ simplexToEuclidean (A m D x ξ))
    {n : ℕ} {ε δ : ℝ} (hA : HasRandTailStability P₁ A n ε δ)
    (hs : ∀ ζ : Ω₂, IsEpsCompatible (fun w ↦ s w ζ) ε) :
    HasRandSelectionStability (P₁.prod P₂) (biRandTwoStageClassifier s A) n δ := by
  rw [hasRandSelectionStability_def]
  intro D x
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
    (hA D x)
  let E : Set Ω₁ := {ξ | ε ≤ dist (simplexToEuclidean (A n D x ξ))
    (simplexToEuclidean (A (n - 1) (dropIth D i) x ξ))}
  have hEm : MeasurableSet E :=
    measurableSet_le measurable_const ((hMeas n D x).dist (hMeas (n - 1) (dropIth D i) x))
  have hSub : {ω : Ω₁ × Ω₂ | biRandTwoStageClassifier s A n D x ω ∩
      biRandTwoStageClassifier s A (n - 1) (dropIth D i) x ω = ∅} ⊆ E ×ˢ Set.univ := by
    rintro ⟨ξ, ζ⟩ hω
    refine ⟨?_, Set.mem_univ ζ⟩
    rw [Set.mem_ofPred_eq]
    by_contra! hLt
    obtain ⟨y, hy⟩ := hs ζ (A n D x ξ) (A (n - 1) (dropIth D i) x ξ) hLt
    have hy' : y ∈ biRandTwoStageClassifier s A n D x (ξ, ζ) ∩
        biRandTwoStageClassifier s A (n - 1) (dropIth D i) x (ξ, ζ) := hy
    rw [Set.mem_ofPred_eq] at hω
    rw [hω] at hy'
    exact hy'
  have hProd : (P₁.prod P₂) (E ×ˢ Set.univ) = P₁ E := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  calc
    (P₁.prod P₂).real {ω : Ω₁ × Ω₂ | biRandTwoStageClassifier s A n D x ω ∩
        biRandTwoStageClassifier s A (n - 1) (dropIth D i) x ω = ∅}
      ≤ (P₁.prod P₂).real (E ×ˢ Set.univ) :=
          measureReal_mono hSub (measure_ne_top (P₁.prod P₂) _)
    _ = P₁.real E := by rw [measureReal_def, hProd, ← measureReal_def]

end StabilityDefinitions

/-! ### Empirical evaluation metrics (Section 4) -/

section EvaluationMetrics

/-- Empirical subsampled leave-one-out instability $\delta_j$ (Eq. (4), `eqn:MNIST_delta_j`)
over sampled leave-one-out indices $i_1, \dots, i_K \in [n]$ at test point $\tilde{x}$:
$\frac{1}{K} \sum_{k=1}^K \mathbf{1}\{\mathcal{C}(\mathcal{D}, \tilde{x}) \cap
\mathcal{C}(\mathcal{D}^{\setminus i_k}, \tilde{x}) = \varnothing\}$. -/
@[expose] noncomputable def empiricalSubsampledInstability {𝒳 : Type*} {L n K : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L))
    (D : Fin n → 𝒳 × Fin L) (idx : Fin K → Fin n) (x : 𝒳) : ℝ :=
  let _ : DecidablePred fun k : Fin K ↦
      C n D x ∩ C (n - 1) (dropIth D (idx k)) x = ∅ :=
    Classical.decPred _
  (K : ℝ)⁻¹ * ∑ k : Fin K,
    if C n D x ∩ C (n - 1) (dropIth D (idx k)) x = ∅ then (1 : ℝ) else 0

/-- Unfolding formula for `empiricalSubsampledInstability`. -/
theorem empiricalSubsampledInstability_def {𝒳 : Type*} {L n K : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L))
    (D : Fin n → 𝒳 × Fin L) (idx : Fin K → Fin n) (x : 𝒳) :
    empiricalSubsampledInstability C D idx x =
      let _ : DecidablePred fun k : Fin K ↦
          C n D x ∩ C (n - 1) (dropIth D (idx k)) x = ∅ :=
        Classical.decPred _
      (K : ℝ)⁻¹ * ∑ k : Fin K,
        if C n D x ∩ C (n - 1) (dropIth D (idx k)) x = ∅ then (1 : ℝ) else 0 :=
  rfl

/-- Empirical subsampled instability lies in `[0, 1]`. -/
theorem empiricalSubsampledInstability_mem_Icc {𝒳 : Type*} {L n K : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L))
    (D : Fin n → 𝒳 × Fin L) (idx : Fin K → Fin n) (x : 𝒳) :
    empiricalSubsampledInstability C D idx x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [empiricalSubsampledInstability_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num)
  · rw [empiricalSubsampledInstability_def]
    by_cases hK : K = 0
    · subst hK; simp
    · have hpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      rw [inv_mul_le_one₀ hpos]
      calc
        ∑ k : Fin K, (if C n D x ∩ C (n - 1) (dropIth D (idx k)) x = ∅
            then (1 : ℝ) else 0)
          ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
        _ = K := by simp

/-- Empirical subsampled leave-one-out consistency rate $1 - \delta_j$ (complement of Eq. (4)
instability $\delta_j$) over sampled leave-one-out indices $i_1, \dots, i_K \in [n]$ at test
point $\tilde{x}$:
$\frac{1}{K} \sum_{k=1}^K \mathbf{1}\{\mathcal{C}(\mathcal{D}, \tilde{x}) \cap
\mathcal{C}(\mathcal{D}^{\setminus i_k}, \tilde{x}) \neq \varnothing\}$. -/
@[expose] noncomputable def empiricalSubsampledConsistency {𝒳 : Type*} {L n K : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L))
    (D : Fin n → 𝒳 × Fin L) (idx : Fin K → Fin n) (x : 𝒳) : ℝ :=
  let _ : DecidablePred fun k : Fin K ↦
      (C n D x ∩ C (n - 1) (dropIth D (idx k)) x).Nonempty :=
    Classical.decPred _
  (K : ℝ)⁻¹ * ∑ k : Fin K,
    if (C n D x ∩ C (n - 1) (dropIth D (idx k)) x).Nonempty then (1 : ℝ) else 0

/-- Unfolding formula for `empiricalSubsampledConsistency`. -/
theorem empiricalSubsampledConsistency_def {𝒳 : Type*} {L n K : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L))
    (D : Fin n → 𝒳 × Fin L) (idx : Fin K → Fin n) (x : 𝒳) :
    empiricalSubsampledConsistency C D idx x =
      let _ : DecidablePred fun k : Fin K ↦
          (C n D x ∩ C (n - 1) (dropIth D (idx k)) x).Nonempty :=
        Classical.decPred _
      (K : ℝ)⁻¹ * ∑ k : Fin K,
        if (C n D x ∩ C (n - 1) (dropIth D (idx k)) x).Nonempty then (1 : ℝ) else 0 :=
  rfl

/-- Empirical subsampled consistency lies in `[0, 1]`. -/
theorem empiricalSubsampledConsistency_mem_Icc {𝒳 : Type*} {L n K : ℕ}
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L))
    (D : Fin n → 𝒳 × Fin L) (idx : Fin K → Fin n) (x : 𝒳) :
    empiricalSubsampledConsistency C D idx x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [empiricalSubsampledConsistency_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num)
  · rw [empiricalSubsampledConsistency_def]
    by_cases hK : K = 0
    · subst hK; simp
    · have hpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      rw [inv_mul_le_one₀ hpos]
      calc
        ∑ k : Fin K, (if (C n D x ∩ C (n - 1) (dropIth D (idx k)) x).Nonempty
            then (1 : ℝ) else 0)
          ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
        _ = K := by simp

/-- For `K ≥ 1`, empirical subsampled instability and consistency sum to `1`. -/
theorem empiricalSubsampledInstability_add_consistency {𝒳 : Type*} {L n K : ℕ} [NeZero K]
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L))
    (D : Fin n → 𝒳 × Fin L) (idx : Fin K → Fin n) (x : 𝒳) :
    empiricalSubsampledInstability C D idx x + empiricalSubsampledConsistency C D idx x = 1 := by
  rw [empiricalSubsampledInstability_def, empiricalSubsampledConsistency_def, ← mul_add,
    ← Finset.sum_add_distrib]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  calc
    (K : ℝ)⁻¹ * ∑ k : Fin K, _
      = (K : ℝ)⁻¹ * ∑ _k : Fin K, (1 : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h : (C n D x ∩ C (n - 1) (dropIth D (idx k)) x).Nonempty
          · have hne : C n D x ∩ C (n - 1) (dropIth D (idx k)) x ≠ ∅ :=
              Set.nonempty_iff_ne_empty.mp h
            simp [hne, h]
          · have he : C n D x ∩ C (n - 1) (dropIth D (idx k)) x = ∅ :=
              Set.not_nonempty_iff_eq_empty.mp h
            simp [he]
    _ = (K : ℝ)⁻¹ * K := by simp
    _ = 1 := inv_mul_cancel₀ hK

/-- For `K ≥ 1`, empirical subsampled instability $\delta_j$ equals `1` minus empirical
subsampled consistency. -/
theorem empiricalSubsampledInstability_eq_one_sub_consistency {𝒳 : Type*} {L n K : ℕ} [NeZero K]
    (C : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Set (Fin L))
    (D : Fin n → 𝒳 × Fin L) (idx : Fin K → Fin n) (x : 𝒳) :
    empiricalSubsampledInstability C D idx x =
      1 - empiricalSubsampledConsistency C D idx x := by
  linarith [empiricalSubsampledInstability_add_consistency C D idx x]

/-- Average correct-singleton frequency $\beta_{\mathrm{correct\text{-}single}} =
\frac{1}{N} \sum_{j=1}^N \mathbf{1}\{\hat{S}(\tilde{X}_j) = \{\tilde{Y}_j\}\}$ on a test
sample of size $N$ (Eq. (6), `eq:metrics`). -/
@[expose] noncomputable def empiricalPrecision {𝒳 : Type*} {L N : ℕ}
    (pred : 𝒳 → Set (Fin L)) (testData : Fin N → 𝒳 × Fin L) : ℝ :=
  let _ : DecidablePred fun j : Fin N ↦ pred (testData j).1 = {(testData j).2} :=
    Classical.decPred _
  (N : ℝ)⁻¹ * ∑ j : Fin N,
    if pred (testData j).1 = {(testData j).2} then (1 : ℝ) else 0

/-- Unfolding formula for `empiricalPrecision`. -/
theorem empiricalPrecision_def {𝒳 : Type*} {L N : ℕ}
    (pred : 𝒳 → Set (Fin L)) (testData : Fin N → 𝒳 × Fin L) :
    empiricalPrecision pred testData =
      let _ : DecidablePred fun j : Fin N ↦ pred (testData j).1 = {(testData j).2} :=
        Classical.decPred _
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        if pred (testData j).1 = {(testData j).2} then (1 : ℝ) else 0 :=
  rfl

/-- Empirical precision lies in `[0, 1]`. -/
theorem empiricalPrecision_mem_Icc {𝒳 : Type*} {L N : ℕ}
    (pred : 𝒳 → Set (Fin L)) (testData : Fin N → 𝒳 × Fin L) :
    empiricalPrecision pred testData ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [empiricalPrecision_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num)
  · rw [empiricalPrecision_def]
    by_cases hN : N = 0
    · subst hN; simp
    · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [inv_mul_le_one₀ hpos]
      calc
        ∑ j : Fin N, (if pred (testData j).1 = {(testData j).2} then (1 : ℝ) else 0)
          ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
        _ = N := by simp

/-- Average candidate set size $\beta_{\mathrm{set\text{-}size}} = \frac{1}{N} \sum_{j=1}^N
|\hat{S}(\tilde{X}_j)|$ for a set-valued classifier on a test sample of size $N$
(Eq. (6), `eq:metrics`). -/
@[expose] noncomputable def empiricalSetSize {𝒳 : Type*} {L N : ℕ}
    (pred : 𝒳 → Set (Fin L)) (testData : Fin N → 𝒳 × Fin L) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N,
    (let _ : DecidablePred fun ℓ : Fin L ↦ ℓ ∈ pred (testData j).1 := Classical.decPred _
     ((Finset.univ.filter fun ℓ : Fin L ↦ ℓ ∈ pred (testData j).1).card : ℝ))

/-- Unfolding formula for `empiricalSetSize`. -/
theorem empiricalSetSize_def {𝒳 : Type*} {L N : ℕ}
    (pred : 𝒳 → Set (Fin L)) (testData : Fin N → 𝒳 × Fin L) :
    empiricalSetSize pred testData =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        (let _ : DecidablePred fun ℓ : Fin L ↦ ℓ ∈ pred (testData j).1 := Classical.decPred _
         ((Finset.univ.filter fun ℓ : Fin L ↦ ℓ ∈ pred (testData j).1).card : ℝ)) :=
  rfl

/-- Whenever a set-valued classifier produces nonempty candidate sets and $N \ge 1$, its average
set size $\beta_{\mathrm{set\text{-}size}}$ is at least `1`. -/
theorem one_le_empiricalSetSize {𝒳 : Type*} {L N : ℕ} [NeZero N]
    (pred : 𝒳 → Set (Fin L)) (hNonempty : ∀ x, (pred x).Nonempty)
    (testData : Fin N → 𝒳 × Fin L) :
    1 ≤ empiricalSetSize pred testData := by
  classical
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [empiricalSetSize_def, one_le_inv_mul₀ hpos]
  calc
    (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
    _ ≤ ∑ j : Fin N,
          ((Finset.univ.filter fun ℓ : Fin L ↦ ℓ ∈ pred (testData j).1).card : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        obtain ⟨ℓ, hℓ⟩ := hNonempty (testData j).1
        have hcard : 0 < (Finset.univ.filter fun ℓ' : Fin L ↦ ℓ' ∈ pred (testData j).1).card :=
          Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ⟩⟩
        exact_mod_cast hcard

end EvaluationMetrics

end Papers.arxiv_2405_14064
