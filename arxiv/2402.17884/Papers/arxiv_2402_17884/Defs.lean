module

/- Source paper attribution (adapted work):
   Adapted from: Luis Chiner Carrillo, "Generalized Loci on Real Inner Product Vector Spaces",
   arXiv:2402.17884v1, https://arxiv.org/abs/2402.17884v1.
   Copyright (c) 2024 Luis Chiner Carrillo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Generalized Loci in Real Inner Product Spaces: Definitions and Basic Properties

This module defines generalized loci determined by real linear combinations of distances to
finitely many focal points in an arbitrary real normed space (in particular, any real inner
product space), establishes their basic algebraic properties (translation, non-negative scaling,
zero-weight-sum behavior, and classical conic/sphere/bisector characterizations), constructs
explicit counterexamples showing that a generalized locus need not be a linear subspace, and
provides signed-weight partial-sum splitting lemmas used for focal norm bounds.

## Main declarations

* `Papers.arxiv_2402_17884.linearWeight`: weighted linear combination `∑ i, α i * r i` of real
  inputs.
* `Papers.arxiv_2402_17884.linearWeight_const_norm_eq_zero_iff` and
  `Papers.arxiv_2402_17884.linearWeight_const_smul_norm_eq_zero`: vanishing criterion for constant
  norm inputs and invariance under scalar multiplication when `∑ i, α i = 0`.
* `Papers.arxiv_2402_17884.focalNormSum`: focal norm combination `∑ i, α i * ‖z - x i‖`.
* `Papers.arxiv_2402_17884.focalNormSum_add_eq_translate` and
  `Papers.arxiv_2402_17884.focalNormSum_smul_of_nonneg`: translation and non-negative scaling
  identities for `focalNormSum`.
* `Papers.arxiv_2402_17884.generalizedLocus`: the locus `{z : V | focalNormSum α x z = c}`.
* `Papers.arxiv_2402_17884.zero_mem_generalizedLocus_iff`,
  `Papers.arxiv_2402_17884.add_mem_generalizedLocus_iff_translate`, and
  `Papers.arxiv_2402_17884.smul_mem_generalizedLocus_of_nonneg`: membership criteria under zero,
  translation, and non-negative scaling.
* `Papers.arxiv_2402_17884.generalizedLocus_circle_eq_sphere`,
  `Papers.arxiv_2402_17884.mem_generalizedLocus_perpBisector_iff`,
  `Papers.arxiv_2402_17884.mem_generalizedLocus_ellipse_iff`, and
  `Papers.arxiv_2402_17884.mem_generalizedLocus_hyperbola_iff`: specializations to spheres,
  perpendicular bisectors, ellipses, and hyperbolas.
* `Papers.arxiv_2402_17884.exists_zero_not_mem_generalizedLocus` and
  `Papers.arxiv_2402_17884.exists_zero_mem_generalizedLocus_not_add_closed`: counterexamples in
  `EuclideanSpace ℝ (Fin 2)` showing that a generalized locus need not contain `0` and, even when
  it contains `0`, need not be closed under vector addition.
* `Papers.arxiv_2402_17884.posWeightSum`, `Papers.arxiv_2402_17884.negWeightSum`,
  `Papers.arxiv_2402_17884.posWeightSum_eq_sum_filter`,
  `Papers.arxiv_2402_17884.negWeightSum_eq_sum_filter`,
  `Papers.arxiv_2402_17884.posWeightSum_add_negWeightSum`,
  `Papers.arxiv_2402_17884.posWeightSum_add_negWeightSum_le_linearWeight`, and
  `Papers.arxiv_2402_17884.linearWeight_le_posWeightSum_add_negWeightSum`: signed-weight partial
  sums and pointwise-bounded weighted-sum inequalities.

## Source correspondence

Formalizes material from Luis Chiner Carrillo, *Generalized Loci on Real Inner Product Vector
Spaces* (`arXiv:2402.17884v1`, `main.tex`):

* Section 2: `linearWeight`, `focalNormSum`, `generalizedLocus`,
  `generalizedLocus_circle_eq_sphere`, `mem_generalizedLocus_perpBisector_iff`,
  `mem_generalizedLocus_ellipse_iff`, `mem_generalizedLocus_hyperbola_iff`.
* Section 3.1 (basic subspace observations): `zero_mem_generalizedLocus_iff`,
  `exists_zero_not_mem_generalizedLocus`, `exists_zero_mem_generalizedLocus_not_add_closed`.
* Section 3.1.1 (case `∑ i, α i = 0` and focus translation):
  `linearWeight_const_norm_eq_zero_iff`, `linearWeight_const_smul_norm_eq_zero`,
  `focalNormSum_add_eq_translate`, `add_mem_generalizedLocus_iff_translate`.
* Section 3.2 (scaling of loci by a non-negative scalar in the proof of Theorem 15):
  `focalNormSum_smul_of_nonneg`, `smul_mem_generalizedLocus_of_nonneg`.
* Section 4.2 (classical loci equations): `mem_generalizedLocus_perpBisector_iff`,
  `generalizedLocus_circle_eq_sphere`, `mem_generalizedLocus_ellipse_iff`,
  `mem_generalizedLocus_hyperbola_iff`.
-/

namespace Papers.arxiv_2402_17884

public section

/-! ### Linear Weight Combinations -/

/-- Weighted linear combination `∑ i, α i * r i` of a finite family of real inputs `r` with real
coefficients `α`. -/
def linearWeight {n : ℕ} (α r : Fin n → ℝ) : ℝ :=
  ∑ i, α i * r i

/-- Definitional unfolding of `linearWeight`. -/
theorem linearWeight_def {n : ℕ} (α r : Fin n → ℝ) :
    linearWeight α r = ∑ i, α i * r i := by
  rfl

@[simp]
theorem linearWeight_zero {n : ℕ} (α : Fin n → ℝ) :
    linearWeight α 0 = 0 := by
  simp [linearWeight_def]

@[simp]
theorem linearWeight_const {n : ℕ} (α : Fin n → ℝ) (t : ℝ) :
    linearWeight α (fun _ ↦ t) = (∑ i, α i) * t := by
  rw [linearWeight_def, Finset.sum_mul]

@[simp]
theorem linearWeight_add {n : ℕ} (α r₁ r₂ : Fin n → ℝ) :
    linearWeight α (r₁ + r₂) = linearWeight α r₁ + linearWeight α r₂ := by
  simp [linearWeight_def, mul_add, Finset.sum_add_distrib]

@[simp]
theorem linearWeight_smul {n : ℕ} (α : Fin n → ℝ) (k : ℝ) (r : Fin n → ℝ) :
    linearWeight α (k • r) = k * linearWeight α r := by
  simp only [linearWeight_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
theorem linearWeight_sub {n : ℕ} (α r₁ r₂ : Fin n → ℝ) :
    linearWeight α (r₁ - r₂) = linearWeight α r₁ - linearWeight α r₂ := by
  simp [linearWeight_def, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem linearWeight_neg {n : ℕ} (α r : Fin n → ℝ) :
    linearWeight α (-r) = -linearWeight α r := by
  simp [linearWeight_def, Finset.sum_neg_distrib]

@[simp]
theorem linearWeight_single {n : ℕ} (α : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    linearWeight α (Pi.single i t) = α i * t := by
  classical
  rw [linearWeight_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

section NormedGroup

variable {V : Type*} [NormedAddCommGroup V]

/-- For a vector `y` in a normed additive commutative group, the weighted combination of identical
inputs `‖y‖` vanishes if and only if either `y = 0` or the weights sum to `0`. -/
theorem linearWeight_const_norm_eq_zero_iff {n : ℕ} (α : Fin n → ℝ) (y : V) :
    linearWeight α (fun _ ↦ ‖y‖) = 0 ↔ y = 0 ∨ ∑ i, α i = 0 := by
  rw [linearWeight_const, mul_eq_zero, norm_eq_zero, or_comm]

/-! ### Focal Norm Sums and Generalized Loci -/

/-- Weighted sum of distances from a point `z` to a finite family of focal points `x` in a normed
additive commutative group: `∑ i, α i * ‖z - x i‖`. -/
noncomputable def focalNormSum {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) (z : V) : ℝ :=
  linearWeight α (fun i ↦ ‖z - x i‖)

/-- Definitional unfolding of `focalNormSum` in terms of `linearWeight`. -/
theorem focalNormSum_def {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) (z : V) :
    focalNormSum α x z = linearWeight α (fun i ↦ ‖z - x i‖) := by
  rfl

/-- Expansion of `focalNormSum` as a finite sum `∑ i, α i * ‖z - x i‖`. -/
theorem focalNormSum_eq_sum {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) (z : V) :
    focalNormSum α x z = ∑ i, α i * ‖z - x i‖ := by
  rfl

@[simp]
theorem focalNormSum_zero {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) :
    focalNormSum α x 0 = ∑ i, α i * ‖x i‖ := by
  simp [focalNormSum_eq_sum]

/-- Evaluating `focalNormSum` at a translated point `z + y` equals evaluating `focalNormSum` at `y`
with focal points translated to `x i - z`. -/
theorem focalNormSum_add_eq_translate {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) (z y : V) :
    focalNormSum α x (z + y) = focalNormSum α (fun i ↦ x i - z) y := by
  simp only [focalNormSum_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  abel

/-- The generalized locus determined by weights `α`, focal points `x`, and level `c`:
`{z : V | focalNormSum α x z = c}`. -/
def generalizedLocus {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) : Set V :=
  {z : V | focalNormSum α x z = c}

/-- Definitional unfolding of `generalizedLocus`. -/
theorem generalizedLocus_def {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) :
    generalizedLocus α x c = {z : V | focalNormSum α x z = c} := by
  rfl

@[simp]
theorem mem_generalizedLocus_iff {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ} {z : V} :
    z ∈ generalizedLocus α x c ↔ focalNormSum α x z = c := by
  rfl

/-- The origin belongs to `generalizedLocus α x c` if and only if `∑ i, α i * ‖x i‖ = c`. -/
theorem zero_mem_generalizedLocus_iff {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) (c : ℝ) :
    (0 : V) ∈ generalizedLocus α x c ↔ ∑ i, α i * ‖x i‖ = c := by
  rw [mem_generalizedLocus_iff, focalNormSum_zero]

/-- A translated point `z + y` lies in `generalizedLocus α x c` if and only if `y` lies in the
locus with focal points translated to `x i - z`. -/
theorem add_mem_generalizedLocus_iff_translate {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    (c : ℝ) (z y : V) :
    z + y ∈ generalizedLocus α x c ↔ y ∈ generalizedLocus α (fun i ↦ x i - z) c := by
  rw [mem_generalizedLocus_iff, mem_generalizedLocus_iff, focalNormSum_add_eq_translate]

/-! ### Classical Loci Characterizations -/

/-- A single-focus generalized locus with weight `1`, focus `x₀`, and level `r` coincides with the
metric sphere `Metric.sphere x₀ r`. -/
theorem generalizedLocus_circle_eq_sphere (x₀ : V) (r : ℝ) :
    generalizedLocus ![1] ![x₀] r = Metric.sphere x₀ r := by
  ext z
  simp [mem_generalizedLocus_iff, focalNormSum_eq_sum]

/-- The two-focus generalized locus with weights `![1, -1]` and level `0` is the perpendicular
bisector `{z : V | ‖z - x₁‖ = ‖z - x₂‖}`. -/
theorem mem_generalizedLocus_perpBisector_iff (x₁ x₂ z : V) :
    z ∈ generalizedLocus ![1, -1] ![x₁, x₂] 0 ↔ ‖z - x₁‖ = ‖z - x₂‖ := by
  simp [mem_generalizedLocus_iff, focalNormSum_eq_sum, Fin.sum_univ_two, add_neg_eq_zero]

/-- The two-focus generalized locus with weights `![1, 1]` and level `2 * a` is the ellipse
`{z : V | ‖z - x₁‖ + ‖z - x₂‖ = 2 * a}`. -/
theorem mem_generalizedLocus_ellipse_iff (x₁ x₂ z : V) (a : ℝ) :
    z ∈ generalizedLocus ![1, 1] ![x₁, x₂] (2 * a) ↔ ‖z - x₁‖ + ‖z - x₂‖ = 2 * a := by
  simp [mem_generalizedLocus_iff, focalNormSum_eq_sum, Fin.sum_univ_two]

/-- The two-focus generalized locus with weights `![1, -1]` and level `2 * a` is the hyperbola
branch `{z : V | ‖z - x₁‖ - ‖z - x₂‖ = 2 * a}`. -/
theorem mem_generalizedLocus_hyperbola_iff (x₁ x₂ z : V) (a : ℝ) :
    z ∈ generalizedLocus ![1, -1] ![x₁, x₂] (2 * a) ↔ ‖z - x₁‖ - ‖z - x₂‖ = 2 * a := by
  simp [mem_generalizedLocus_iff, focalNormSum_eq_sum, Fin.sum_univ_two, sub_eq_add_neg]

end NormedGroup

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the weights sum to `0`, then the weighted combination of identical inputs `‖k • y‖` vanishes
for every real scalar `k` and every vector `y`. -/
theorem linearWeight_const_smul_norm_eq_zero {n : ℕ} {α : Fin n → ℝ}
    (hα : ∑ i, α i = 0) (y : V) :
    ∀ k : ℝ, linearWeight α (fun _ ↦ ‖k • y‖) = 0 := fun k ↦ by
  rw [linearWeight_const, hα, zero_mul]

/-- Non-negative scaling of both the focal points and evaluation point scales `focalNormSum` by the
same factor. -/
theorem focalNormSum_smul_of_nonneg {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V) (z : V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    focalNormSum α (fun i ↦ γ • x i) (γ • z) = γ * focalNormSum α x z := by
  simp only [focalNormSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hγ]
  ring

/-- Non-negative scaling maps `generalizedLocus α x c` into the locus with scaled foci `γ • x i`
and scaled level `γ * c`. -/
theorem smul_mem_generalizedLocus_of_nonneg {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c γ : ℝ} {z : V} (hγ : 0 ≤ γ) (hz : z ∈ generalizedLocus α x c) :
    γ • z ∈ generalizedLocus α (fun i ↦ γ • x i) (γ * c) := by
  rw [mem_generalizedLocus_iff, focalNormSum_smul_of_nonneg α x z hγ,
    mem_generalizedLocus_iff.mp hz]

end NormedSpace

/-! ### Non-Subspace Counterexamples -/

/-- A generalized locus in `EuclideanSpace ℝ (Fin 2)` need not contain the origin `0`. -/
theorem exists_zero_not_mem_generalizedLocus :
    ∃ (n : ℕ) (α : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ generalizedLocus α x c := by
  refine ⟨1, ![1], ![0], 1, ?_⟩
  rw [zero_mem_generalizedLocus_iff]
  simp

/-- Even when a generalized locus in `EuclideanSpace ℝ (Fin 2)` contains the origin `0`, it need
not be closed under vector addition. -/
theorem exists_zero_mem_generalizedLocus_not_add_closed :
    ∃ (n : ℕ) (α : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
      (v w : EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ generalizedLocus α x c ∧
      v ∈ generalizedLocus α x c ∧
      w ∈ generalizedLocus α x c ∧
      v + w ∉ generalizedLocus α x c := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  refine ⟨1, ![1], ![e₀], 1, e₀ + e₀, e₀ + e₀, ?_, ?_, ?_, ?_⟩
  · rw [zero_mem_generalizedLocus_iff]
    simpa using he₀
  · rw [mem_generalizedLocus_iff, focalNormSum_eq_sum]
    simpa [add_sub_cancel_right] using he₀
  · rw [mem_generalizedLocus_iff, focalNormSum_eq_sum]
    simpa [add_sub_cancel_right] using he₀
  · rw [mem_generalizedLocus_iff, focalNormSum_eq_sum]
    have hnorm : ‖(e₀ + e₀) + (e₀ + e₀) - e₀‖ = 3 := by
      have hvec : (e₀ + e₀) + (e₀ + e₀) - e₀ = (3 : ℝ) • e₀ := by
        module
      rw [hvec, norm_smul, he₀]
      norm_num
    simp [hnorm]

/-! ### Signed-Weight Partial Sums -/

/-- Sum of positive-weight contributions `∑ i, max (α i) 0 * f i`. -/
def posWeightSum {n : ℕ} (α f : Fin n → ℝ) : ℝ :=
  ∑ i, max (α i) 0 * f i

/-- Sum of negative-weight contributions `∑ i, min (α i) 0 * f i`. -/
def negWeightSum {n : ℕ} (α f : Fin n → ℝ) : ℝ :=
  ∑ i, min (α i) 0 * f i

/-- Definitional unfolding of `posWeightSum`. -/
theorem posWeightSum_def {n : ℕ} (α f : Fin n → ℝ) :
    posWeightSum α f = ∑ i, max (α i) 0 * f i := by
  rfl

/-- Definitional unfolding of `negWeightSum`. -/
theorem negWeightSum_def {n : ℕ} (α f : Fin n → ℝ) :
    negWeightSum α f = ∑ i, min (α i) 0 * f i := by
  rfl

/-- `posWeightSum α f` coincides with the filtered sum over indices with strictly positive weight
`0 < α i`. -/
theorem posWeightSum_eq_sum_filter {n : ℕ} (α f : Fin n → ℝ)
    [DecidablePred (fun i ↦ 0 < α i)] :
    posWeightSum α f = ∑ j ∈ Finset.univ.filter (fun i ↦ 0 < α i), α j * f j := by
  rw [posWeightSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : 0 < α i
  · simp [h, max_eq_left h.le]
  · simp [h, max_eq_right (le_of_not_gt h)]

/-- `negWeightSum α f` coincides with the filtered sum over indices with strictly negative weight
`α i < 0`. -/
theorem negWeightSum_eq_sum_filter {n : ℕ} (α f : Fin n → ℝ)
    [DecidablePred (fun i ↦ α i < 0)] :
    negWeightSum α f = ∑ k ∈ Finset.univ.filter (fun k ↦ α k < 0), α k * f k := by
  rw [negWeightSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : α i < 0
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (le_of_not_gt h)]

/-- Splitting a weighted linear combination into its positive-weight and negative-weight parts. -/
theorem posWeightSum_add_negWeightSum {n : ℕ} (α f : Fin n → ℝ) :
    posWeightSum α f + negWeightSum α f = linearWeight α f := by
  rw [posWeightSum_def, negWeightSum_def, linearWeight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_mul, max_add_min, add_zero]

/-- Pointwise lower and upper bounds `lo i ≤ f i ≤ hi i` yield a lower bound on `linearWeight α f`
via positive-weight sums on `lo` and negative-weight sums on `hi`. -/
theorem posWeightSum_add_negWeightSum_le_linearWeight {n : ℕ} {α lo hi f : Fin n → ℝ}
    (hlo : ∀ i, lo i ≤ f i) (hhi : ∀ i, f i ≤ hi i) :
    posWeightSum α lo + negWeightSum α hi ≤ linearWeight α f := by
  rw [← posWeightSum_add_negWeightSum α f]
  refine add_le_add ?_ ?_
  · rw [posWeightSum_def, posWeightSum_def]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlo i) (le_max_right _ _)
  · rw [negWeightSum_def, negWeightSum_def]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_left (hhi i) (min_le_right _ _)

/-- Pointwise lower and upper bounds `lo i ≤ f i ≤ hi i` yield an upper bound on `linearWeight α f`
via positive-weight sums on `hi` and negative-weight sums on `lo`. -/
theorem linearWeight_le_posWeightSum_add_negWeightSum {n : ℕ} {α lo hi f : Fin n → ℝ}
    (hlo : ∀ i, lo i ≤ f i) (hhi : ∀ i, f i ≤ hi i) :
    linearWeight α f ≤ posWeightSum α hi + negWeightSum α lo := by
  rw [← posWeightSum_add_negWeightSum α f]
  refine add_le_add ?_ ?_
  · rw [posWeightSum_def, posWeightSum_def]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hhi i) (le_max_right _ _)
  · rw [negWeightSum_def, negWeightSum_def]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_left (hlo i) (min_le_right _ _)

end

end Papers.arxiv_2402_17884
