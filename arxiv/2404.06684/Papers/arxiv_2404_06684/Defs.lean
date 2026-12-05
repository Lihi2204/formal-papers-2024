module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Anthony Weston, "Beyond trees:
   the metric geometry of subsets of weighted Hamming cubes", arXiv:2404.06684 (v2),
   https://arxiv.org/abs/2404.06684, DOI: https://doi.org/10.1007/s00010-025-01254-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import PaperLib.Topology.MetricSpace.NegativeType.PolygonalEquality
public import PaperLib.Topology.MetricSpace.NegativeType.QuadraticMConstant

/-!
# Weighted Hamming Cubes, Reflections, Gram Matrices, and the Natural S-Embedding

This module establishes the foundational geometric and linear-algebraic definitions and identities
for Ian Doust and Anthony Weston, *Beyond trees: the metric geometry of subsets of weighted
Hamming cubes*, `arXiv:2404.06684v2`, proved under standard Lean axioms:

1. **Positive weight lists and weighted/unweighted Hamming cubes**: `IsPosWeight`,
   `weightedHammingCube`, `hammingCube`, coordinate extraction `unweightVec`, and the diagonal
   linear isomorphism `weightEquiv` preserving `AffineIndependent` and
   `Metric.affineDepSubmodule`.
2. **Coordinate reflections**: the involutive `ℓ¹` isometry `coordReflect` (bundled as an affine
   equivalence `coordReflectAffineEquiv` and subset isometry `coordReflectImageEquiv`), preserving
   `weightedHammingCube`, `AffineIndependent`, `Metric.affineDepSubmodule`, `vectorSpan`
   dimension, and `Metric.distMatrix`, and translating any cube vertex to the origin.
3. **Weighted inner product, Gram matrices, and row matrices**: `weightedInner`, `normVec`,
   `weightedGramMatrix`, `rowMatrix`, `unweightedRowMatrix`, and `unweightedGramMatrix`, together
   with the polarization identity `dist x y = ‖x‖ + ‖y‖ - 2 * weightedInner w x y` and diagonal
   matrix factorizations.
4. **Natural `S`-embedding and circumsphere**: `naturalSEmbedding`, `naturalSEmbeddingEquiv`,
   `halfSqrtCenter`, and `sembeddingAffineHull`, proving that `naturalSEmbedding w` restricts to
   an `S`-embedding on subsets of `weightedHammingCube w` and maps `weightedHammingCube w` into
   the Euclidean sphere centered at `halfSqrtCenter w` of squared radius `(1 / 4) * ∑ k, w k`.

## Main declarations

* `Papers.«arxiv-2404.06684».IsPosWeight`, `Papers.«arxiv-2404.06684».weightedHammingCube`,
  `Papers.«arxiv-2404.06684».hammingCube`, `Papers.«arxiv-2404.06684».unweightVec`,
  `Papers.«arxiv-2404.06684».weightEquiv`
* `Papers.«arxiv-2404.06684».coordReflect`, `Papers.«arxiv-2404.06684».coordReflectAffineEquiv`,
  `Papers.«arxiv-2404.06684».coordReflectImageEquiv`,
  `Papers.«arxiv-2404.06684».coordReflect_support_self`
* `Papers.«arxiv-2404.06684».weightedInner`, `Papers.«arxiv-2404.06684».normVec`,
  `Papers.«arxiv-2404.06684».weightedGramMatrix`, `Papers.«arxiv-2404.06684».rowMatrix`,
  `Papers.«arxiv-2404.06684».unweightedRowMatrix`,
  `Papers.«arxiv-2404.06684».unweightedGramMatrix`,
  `Papers.«arxiv-2404.06684».dist_eq_norm_add_norm_sub_two_mul_weightedInner`
* `Papers.«arxiv-2404.06684».naturalSEmbedding`,
  `Papers.«arxiv-2404.06684».naturalSEmbeddingEquiv`,
  `Papers.«arxiv-2404.06684».halfSqrtCenter`,
  `Papers.«arxiv-2404.06684».sembeddingAffineHull`,
  `Papers.«arxiv-2404.06684».isSqrtEmbedding_naturalSEmbedding_of_subset`,
  `Papers.«arxiv-2404.06684».norm_naturalSEmbedding_sub_halfSqrtCenter_sq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.06684v2`):
* Section 1 (`main.tex` lines 188–193): `IsPosWeight`, `weightedHammingCube`.
* Section 3 (`\label{S:HammingCubes}`, `main.tex` lines 546–566, 624–639): `hammingCube`,
  `unweightVec`, `weightEquiv`, `coordReflect`, `weightedInner`, `normVec`, `weightedGramMatrix`,
  `rowMatrix`, `unweightedRowMatrix`, `unweightedGramMatrix`, and their algebraic/matrix
  factorizations.
* Section 5 (`\label{S:M-const}`, `main.tex` lines 762–794): `naturalSEmbedding`,
  `naturalSEmbeddingEquiv`, `halfSqrtCenter`, `sembeddingAffineHull`, and circumsphere radius
  identities.
-/

public section

namespace Papers.arxiv_2404_06684

open scoped Matrix

private lemma vectorSpan_image_affineMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (f : V₁ →ᵃ[ℝ] V₂) (X : Set V₁) :
    vectorSpan ℝ (f '' X) = (vectorSpan ℝ X).map f.linear := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1; ext w; simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by simpa only [vsub_eq_sub] using f.linear_apply_vsub a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩,
      by simpa only [vsub_eq_sub] using (f.linear_apply_vsub a b).symm⟩

private lemma affineDepSubmodule_linearEquiv_comp {ι V₁ V₂ : Type*} [Fintype ι]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (e : V₁ ≃ₗ[ℝ] V₂) (x : ι → V₁) :
    Metric.affineDepSubmodule (e ∘ x) = Metric.affineDepSubmodule x := by
  ext ξ; simp only [Metric.mem_affineDepSubmodule, Function.comp_apply]
  refine and_congr_right fun _ ↦ ?_
  have hmap : (∑ i, ξ.ofLp i • e (x i)) = e (∑ i, ξ.ofLp i • x i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (e.map_smul (ξ.ofLp i) (x i)).symm
  rw [hmap, LinearEquiv.map_eq_zero_iff]

/-! ### 1. Positive weight lists and weighted/unweighted Hamming cubes -/

/-- A weight vector `w : Fin n → ℝ` is strictly positive if `0 < w k` for every coordinate `k`. -/
def IsPosWeight {n : ℕ} (w : Fin n → ℝ) : Prop := ∀ k : Fin n, 0 < w k

theorem isPosWeight_def {n : ℕ} (w : Fin n → ℝ) : IsPosWeight w ↔ ∀ k : Fin n, 0 < w k := by rfl
@[simp, grind =] theorem isPosWeight_iff {n : ℕ} {w : Fin n → ℝ} :
    IsPosWeight w ↔ ∀ k : Fin n, 0 < w k := by rfl

/-- Coordinatewise positivity of `w` under `IsPosWeight w`. -/
theorem IsPosWeight.pos {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) (k : Fin n) : 0 < w k := hw k

/-- Coordinatewise nonnegativity of `w` under `IsPosWeight w`. -/
theorem IsPosWeight.nonneg {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) (k : Fin n) : 0 ≤ w k :=
  (hw k).le

/-- Every coordinate of a positive weight vector is nonzero. -/
theorem IsPosWeight.ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) (k : Fin n) : w k ≠ 0 :=
  (hw k).ne'

/-- Every coordinate inverse `(w k)⁻¹` is positive when `IsPosWeight w`. -/
theorem IsPosWeight.inv_pos {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) (k : Fin n) :
    0 < (w k)⁻¹ := by have := hw k; positivity

/-- Every coordinate square root `√(w k)` is positive when `IsPosWeight w`. -/
theorem IsPosWeight.sqrt_pos {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) (k : Fin n) :
    0 < Real.sqrt (w k) := Real.sqrt_pos.mpr (hw k)

/-- Every coordinate square root `√(w k)` is nonzero when `IsPosWeight w`. -/
theorem IsPosWeight.sqrt_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) (k : Fin n) :
    Real.sqrt (w k) ≠ 0 := (hw.sqrt_pos k).ne'

/-- Coordinatewise square roots of a positive weight vector form a positive weight vector. -/
theorem IsPosWeight.sqrt {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    IsPosWeight (fun k ↦ Real.sqrt (w k)) := fun k ↦ hw.sqrt_pos k

/-- Total weight sum `∑ k, w k` is nonnegative under `IsPosWeight w`. -/
theorem IsPosWeight.sum_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    0 ≤ ∑ k : Fin n, w k := Finset.sum_nonneg fun k _ ↦ hw.nonneg k

/-- Total weight sum `∑ k, w k` is strictly positive when `IsPosWeight w` and `1 ≤ n`. -/
theorem IsPosWeight.sum_pos {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) (hn : 1 ≤ n) :
    0 < ∑ k : Fin n, w k :=
  let k₀ : Fin n := ⟨0, by omega⟩
  lt_of_lt_of_le (hw k₀) (Finset.single_le_sum (fun k _ ↦ hw.nonneg k) (Finset.mem_univ k₀))

/-- Product of all weights `∏ k, w k` is strictly positive under `IsPosWeight w`. -/
theorem IsPosWeight.prod_pos {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    0 < ∏ k : Fin n, w k := Finset.prod_pos fun k _ ↦ hw k

/-- Product of all weights `∏ k, w k` is nonzero under `IsPosWeight w`. -/
theorem IsPosWeight.prod_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    (∏ k : Fin n, w k) ≠ 0 := hw.prod_pos.ne'

/-- The unit weight vector `fun _ : Fin n ↦ 1` satisfies `IsPosWeight`. -/
theorem isPosWeight_one (n : ℕ) : IsPosWeight (fun _ : Fin n ↦ (1 : ℝ)) := fun _ ↦ one_pos

/-- The weighted Hamming cube `H_W = ∏_{k=1}^n {0, w_k}` inside `(ℝ^n, ‖·‖₁)`. -/
def weightedHammingCube {n : ℕ} (w : Fin n → ℝ) : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  {x | ∀ k : Fin n, x k = 0 ∨ x k = w k}

theorem weightedHammingCube_def {n : ℕ} (w : Fin n → ℝ) :
    weightedHammingCube w = {x | ∀ k : Fin n, x k = 0 ∨ x k = w k} := by rfl
@[simp, grind =] theorem mem_weightedHammingCube {n : ℕ} {w : Fin n → ℝ}
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} :
    x ∈ weightedHammingCube w ↔ ∀ k : Fin n, x k = 0 ∨ x k = w k := by rfl
/-- The origin belongs to `weightedHammingCube w`. -/
theorem zero_mem_weightedHammingCube {n : ℕ} (w : Fin n → ℝ) :
    (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) ∈ weightedHammingCube w := fun _ ↦ Or.inl rfl

/-- The all-weights vertex `WithLp.toLp 1 w` belongs to `weightedHammingCube w`. -/
theorem toLp_mem_weightedHammingCube {n : ℕ} (w : Fin n → ℝ) :
    WithLp.toLp 1 w ∈ weightedHammingCube w := fun _ ↦ Or.inr rfl

/-- Every weighted Hamming cube is nonempty. -/
theorem weightedHammingCube_nonempty {n : ℕ} (w : Fin n → ℝ) :
    (weightedHammingCube w).Nonempty := ⟨0, zero_mem_weightedHammingCube w⟩

/-- Coordinates of elements of `weightedHammingCube w` are nonnegative when `IsPosWeight w`. -/
theorem coord_nonneg_of_mem_weightedHammingCube {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) (k : Fin n) : 0 ≤ x k := by
  rcases mem_weightedHammingCube.mp hx k with hk | hk
  · exact hk.ge
  · exact hk ▸ hw.nonneg k

/-- Coordinates of elements of `weightedHammingCube w` are at most `w k` when `IsPosWeight w`. -/
theorem coord_le_of_mem_weightedHammingCube {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) (k : Fin n) :
    x k ≤ w k := by
  rcases mem_weightedHammingCube.mp hx k with hk | hk
  · exact hk ▸ hw.nonneg k
  · exact hk.le

/-- For `x ∈ weightedHammingCube w` with `IsPosWeight w`, `‖x‖ = ∑ k, x k`. -/
theorem norm_eq_sum_of_mem_weightedHammingCube {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) :
    ‖x‖ = ∑ k : Fin n, x k := by
  rw [PiLp.norm_eq_of_L1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (coord_nonneg_of_mem_weightedHammingCube hw hx k)]

/-- The weighted Hamming cube `weightedHammingCube w` is finite. -/
theorem finite_weightedHammingCube {n : ℕ} (w : Fin n → ℝ) : (weightedHammingCube w).Finite := by
  classical
  refine (Set.finite_range
    (fun b : Fin n → Bool ↦ WithLp.toLp 1 (fun k ↦ if b k then w k else 0))).subset fun x hx ↦ ?_
  refine ⟨fun k ↦ decide (x k = w k), ?_⟩
  ext k; rcases mem_weightedHammingCube.mp hx k with hk | hk
  · simp only [hk]; split_ifs with h
    · exact (of_decide_eq_true h).symm
    · rfl
  · simp [hk]

/-- Every subset of `weightedHammingCube w` is finite. -/
theorem finite_of_subset_weightedHammingCube {n : ℕ} {w : Fin n → ℝ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) : X.Finite :=
  (finite_weightedHammingCube w).subset hX

/-- The unweighted Hamming cube `H_n = {0, 1}^n` inside `(ℝ^n, ‖·‖₁)`. -/
def hammingCube (n : ℕ) : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  weightedHammingCube (fun _ : Fin n ↦ 1)

theorem hammingCube_def (n : ℕ) :
    hammingCube n = weightedHammingCube (fun _ : Fin n ↦ 1) := by rfl
@[simp, grind =] theorem mem_hammingCube {n : ℕ} {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} :
    x ∈ hammingCube n ↔ ∀ k : Fin n, x k = 0 ∨ x k = 1 := by rfl
/-- The origin belongs to `hammingCube n`. -/
theorem zero_mem_hammingCube (n : ℕ) : (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) ∈ hammingCube n :=
  zero_mem_weightedHammingCube _

/-- The unweighted Hamming cube `hammingCube n` is finite. -/
theorem finite_hammingCube (n : ℕ) : (hammingCube n).Finite := finite_weightedHammingCube _

/-- Binary idempotence `(x k)^2 = x k` for `x ∈ hammingCube n`. -/
theorem sq_coord_of_mem_hammingCube {n : ℕ} {x : PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hx : x ∈ hammingCube n) (k : Fin n) : (x k) ^ 2 = x k := by
  rcases mem_hammingCube.mp hx k with hk | hk <;> simp [hk]

/-- Binary absolute-difference identity `|x k - y k| = x k + y k - 2 * x k * y k` on
`hammingCube n`. -/
theorem abs_sub_coord_of_mem_hammingCube {n : ℕ} {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hx : x ∈ hammingCube n) (hy : y ∈ hammingCube n) (k : Fin n) :
    |x k - y k| = x k + y k - 2 * x k * y k := by
  rcases mem_hammingCube.mp hx k with hxk | hxk <;>
    rcases mem_hammingCube.mp hy k with hyk | hyk <;> norm_num [hxk, hyk]

/-- Inverse diagonal weight rescaling `x̂_k = w_k⁻¹ x_k` on `(ℝ^n, ‖·‖₁)`. -/
noncomputable def unweightVec {n : ℕ} (w : Fin n → ℝ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) : PiLp 1 (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp 1 (fun k ↦ (w k)⁻¹ * x k)

theorem unweightVec_def {n : ℕ} (w : Fin n → ℝ) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    unweightVec w x = WithLp.toLp 1 (fun k ↦ (w k)⁻¹ * x k) := by rfl
@[simp, grind =] theorem unweightVec_apply {n : ℕ} (w : Fin n → ℝ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) : unweightVec w x k = (w k)⁻¹ * x k := by rfl
@[simp] theorem unweightVec_zero {n : ℕ} (w : Fin n → ℝ) : unweightVec w 0 = 0 := by ext k; simp
@[simp] theorem unweightVec_add {n : ℕ} (w : Fin n → ℝ) (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    unweightVec w (x + y) = unweightVec w x + unweightVec w y := by ext k; simp [mul_add]
@[simp] theorem unweightVec_sub {n : ℕ} (w : Fin n → ℝ) (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    unweightVec w (x - y) = unweightVec w x - unweightVec w y := by ext k; simp [mul_sub]
@[simp] theorem unweightVec_smul {n : ℕ} (w : Fin n → ℝ) (c : ℝ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    unweightVec w (c • x) = c • unweightVec w x := by ext k; simp [mul_left_comm]

/-- Diagonal linear equivalence `W = diag(w_1, …, w_n)` on `(ℝ^n, ‖·‖₁)` for a positive weight
vector `w`, with inverse `unweightVec w`. -/
noncomputable def weightEquiv {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ₗ[ℝ] PiLp 1 (fun _ : Fin n ↦ ℝ) where
  toFun y := WithLp.toLp 1 (fun k ↦ w k * y k)
  map_add' a b := by ext k; simp [mul_add]
  map_smul' c a := by ext k; simp [mul_left_comm]
  invFun := unweightVec w
  left_inv y := by ext k; simp [inv_mul_cancel_left₀ (hw.ne_zero k)]
  right_inv x := by ext k; simp [mul_inv_cancel_left₀ (hw.ne_zero k)]

theorem weightEquiv_def {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    weightEquiv hw y = WithLp.toLp 1 (fun k ↦ w k * y k) := by rfl
@[simp, grind =] theorem weightEquiv_apply {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (y : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) : weightEquiv hw y k = w k * y k := by rfl
theorem weightEquiv_symm_eq_unweightVec {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) : (weightEquiv hw).symm x = unweightVec w x := by rfl
@[simp, grind =] theorem weightEquiv_symm_apply {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) :
    (weightEquiv hw).symm x k = (w k)⁻¹ * x k := by rfl

/-- Coordinate reconstruction `w k * unweightVec w x k = x k` when `IsPosWeight w`. -/
theorem mul_unweightVec_coord {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) : w k * unweightVec w x k = x k := by
  simp [mul_inv_cancel_left₀ (hw.ne_zero k)]

/-- Coordinate decomposition `x k = w k * unweightVec w x k` when `IsPosWeight w`. -/
theorem coord_eq_mul_unweightVec {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) : x k = w k * unweightVec w x k :=
  (mul_unweightVec_coord hw x k).symm

/-- `weightEquiv hw` is a left inverse to `unweightVec w`. -/
theorem weightEquiv_unweightVec {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) : weightEquiv hw (unweightVec w x) = x :=
  (weightEquiv hw).apply_symm_apply x

/-- `unweightVec w` is a left inverse to `weightEquiv hw`. -/
theorem unweightVec_weightEquiv {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (y : PiLp 1 (fun _ : Fin n ↦ ℝ)) : unweightVec w (weightEquiv hw y) = y :=
  (weightEquiv hw).symm_apply_apply y

/-- For `hw : IsPosWeight w`, `x ∈ weightedHammingCube w ↔ unweightVec w x ∈ hammingCube n`. -/
theorem mem_weightedHammingCube_iff_unweightVec_mem_hammingCube {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} :
    x ∈ weightedHammingCube w ↔ unweightVec w x ∈ hammingCube n := by
  simp only [mem_weightedHammingCube, mem_hammingCube, unweightVec_apply]
  refine forall_congr' fun k ↦ ?_
  have hne := hw.ne_zero k
  refine ⟨?_, ?_⟩
  · rintro (hk | hk)
    · exact Or.inl (by simp [hk])
    · exact Or.inr (by simp [hk, inv_mul_cancel₀ hne])
  · rintro (hk | hk)
    · exact Or.inl (by simpa [mul_inv_cancel_left₀ hne] using congrArg (w k * ·) hk)
    · exact Or.inr (by simpa [mul_inv_cancel_left₀ hne] using congrArg (w k * ·) hk)

/-- Equivalence `x ∈ weightedHammingCube w ↔ (weightEquiv hw).symm x ∈ hammingCube n`. -/
theorem mem_weightedHammingCube_iff_symm_mem_hammingCube {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} :
    x ∈ weightedHammingCube w ↔ (weightEquiv hw).symm x ∈ hammingCube n :=
  mem_weightedHammingCube_iff_unweightVec_mem_hammingCube hw

/-- Applying `unweightVec w` maps `weightedHammingCube w` into `hammingCube n`. -/
theorem unweightVec_mem_hammingCube {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) :
    unweightVec w x ∈ hammingCube n :=
  (mem_weightedHammingCube_iff_unweightVec_mem_hammingCube hw).mp hx

theorem weightEquiv_mem_weightedHammingCube_iff {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {y : PiLp 1 (fun _ : Fin n ↦ ℝ)} :
    weightEquiv hw y ∈ weightedHammingCube w ↔ y ∈ hammingCube n := by
  rw [mem_weightedHammingCube_iff_symm_mem_hammingCube hw, LinearEquiv.symm_apply_apply]

@[simp] theorem image_weightEquiv_hammingCube {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    weightEquiv hw '' hammingCube n = weightedHammingCube w := by
  ext x; simp only [Set.mem_image]
  refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (weightEquiv_mem_weightedHammingCube_iff hw).mpr hy, fun hx ↦
    ⟨(weightEquiv hw).symm x, (mem_weightedHammingCube_iff_symm_mem_hammingCube hw).mp hx,
      (weightEquiv hw).apply_symm_apply x⟩⟩

@[simp] theorem image_weightEquiv_symm_weightedHammingCube {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) : (weightEquiv hw).symm '' weightedHammingCube w = hammingCube n := by
  ext y; simp only [Set.mem_image]
  refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (mem_weightedHammingCube_iff_symm_mem_hammingCube hw).mp hx,
    fun hy ↦ ⟨weightEquiv hw y, (weightEquiv_mem_weightedHammingCube_iff hw).mpr hy,
      (weightEquiv hw).symm_apply_apply y⟩⟩

/-- Each coordinate of `unweightVec w x` is `0` or `1` on `weightedHammingCube w`. -/
theorem unweightVec_coord_eq_zero_or_one {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) (k : Fin n) :
    unweightVec w x k = 0 ∨ unweightVec w x k = 1 :=
  mem_hammingCube.mp (unweightVec_mem_hammingCube hw hx) k

/-- Coordinatewise idempotence `(unweightVec w x k)^2 = unweightVec w x k` on
`weightedHammingCube w`. -/
theorem unweightVec_coord_sq {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) (k : Fin n) :
    (unweightVec w x k) ^ 2 = unweightVec w x k :=
  sq_coord_of_mem_hammingCube (unweightVec_mem_hammingCube hw hx) k

/-- Coordinatewise binary absolute-difference identity for `unweightVec w` on
`weightedHammingCube w`. -/
theorem abs_unweightVec_sub_coord {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w)
    (hy : y ∈ weightedHammingCube w) (k : Fin n) :
    |unweightVec w x k - unweightVec w y k| =
      unweightVec w x k + unweightVec w y k - 2 * unweightVec w x k * unweightVec w y k :=
  abs_sub_coord_of_mem_hammingCube (unweightVec_mem_hammingCube hw hx)
    (unweightVec_mem_hammingCube hw hy) k

/-- `ℓ¹` distance expressed in terms of `unweightVec w` coordinates for positive weights `w`. -/
theorem dist_eq_sum_weight_mul_abs_unweightVec {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    dist x y = ∑ k : Fin n, w k * |unweightVec w x k - unweightVec w y k| := by
  rw [PiLp.dist_eq_of_L1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.dist_eq, coord_eq_mul_unweightVec hw x k, coord_eq_mul_unweightVec hw y k,
    ← mul_sub, abs_mul, abs_of_pos (hw k)]

/-- `unweightVec w` preserves `AffineIndependent ℝ` on point families when `IsPosWeight w`. -/
theorem affineIndependent_unweightVec_comp_iff {n : ℕ} {ι : Type*} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    AffineIndependent ℝ (unweightVec w ∘ x) ↔ AffineIndependent ℝ x :=
  (weightEquiv hw).symm.toAffineEquiv.affineIndependent_iff

/-- `unweightVec w` preserves `AffineIndependent ℝ` on subsets when `IsPosWeight w`. -/
theorem affineIndependent_image_weightEquiv_symm_iff {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    AffineIndependent ℝ ((↑) : ((weightEquiv hw).symm '' X) → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      AffineIndependent ℝ ((↑) : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
  rw [← affineIndependent_equiv (Equiv.Set.image (weightEquiv hw).symm X
    (weightEquiv hw).symm.injective)]
  exact (weightEquiv hw).symm.toAffineEquiv.affineIndependent_iff

/-- `unweightVec w` preserves the affine-dependence kernel `Metric.affineDepSubmodule`. -/
theorem affineDepSubmodule_unweightVec_comp {n : ℕ} {ι : Type*} [Fintype ι] {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    Metric.affineDepSubmodule (unweightVec w ∘ x) = Metric.affineDepSubmodule x :=
  affineDepSubmodule_linearEquiv_comp (weightEquiv hw).symm x

/-! ### 2. Coordinate reflections -/

private noncomputable def coordSignEquiv {n : ℕ} (S : Set (Fin n)) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ₗ[ℝ] PiLp 1 (fun _ : Fin n ↦ ℝ) where
  toFun v := WithLp.toLp 1 (fun k ↦ @ite ℝ (k ∈ S) (Classical.dec (k ∈ S)) (-v k) (v k))
  map_add' u v := by classical ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    classical ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  invFun v := WithLp.toLp 1 (fun k ↦ @ite ℝ (k ∈ S) (Classical.dec (k ∈ S)) (-v k) (v k))
  left_inv v := by classical ext k; dsimp only; split_ifs <;> ring
  right_inv v := by classical ext k; dsimp only; split_ifs <;> ring

/-- Coordinate reflection on `(ℝ^n, ‖·‖₁)` across `S : Set (Fin n)`, replacing `x k` by
`w k - x k` for `k ∈ S` and fixing `x k` for `k ∉ S`. -/
noncomputable def coordReflect {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ᵢ PiLp 1 (fun _ : Fin n ↦ ℝ) where
  toFun x := WithLp.toLp 1 (fun k ↦ @ite ℝ (k ∈ S) (Classical.dec (k ∈ S)) (w k - x k) (x k))
  invFun x := WithLp.toLp 1 (fun k ↦ @ite ℝ (k ∈ S) (Classical.dec (k ∈ S)) (w k - x k) (x k))
  left_inv x := by classical ext k; dsimp only; split_ifs <;> ring
  right_inv x := by classical ext k; dsimp only; split_ifs <;> ring
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    classical
    rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Real.dist_eq]; split_ifs
    · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    · rfl

theorem coordReflect_def {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) :
    coordReflect w S x k = @ite ℝ (k ∈ S) (Classical.dec (k ∈ S)) (w k - x k) (x k) := by rfl
@[simp, grind =] theorem coordReflect_apply_of_mem {n : ℕ} (w : Fin n → ℝ) {S : Set (Fin n)}
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) {k : Fin n} (hk : k ∈ S) :
    coordReflect w S x k = w k - x k := by simp [coordReflect_def, hk]
@[simp, grind =] theorem coordReflect_apply_of_notMem {n : ℕ} (w : Fin n → ℝ) {S : Set (Fin n)}
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) {k : Fin n} (hk : k ∉ S) :
    coordReflect w S x k = x k := by simp [coordReflect_def, hk]
@[simp, grind =] theorem coordReflect_apply {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    [DecidablePred (· ∈ S)] (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) :
    coordReflect w S x k = if k ∈ S then w k - x k else x k := by
  by_cases hk : k ∈ S <;> simp [hk]
@[simp] theorem coordReflect_symm {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) :
    (coordReflect w S).symm = coordReflect w S := by rfl
@[simp] theorem coordReflect_involutive {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) : coordReflect w S (coordReflect w S x) = x :=
  (coordReflect w S).symm_apply_apply x
@[simp] theorem dist_coordReflect {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    dist (coordReflect w S x) (coordReflect w S y) = dist x y := (coordReflect w S).dist_eq x y

/-- `coordReflect w S` bundled as an `ℝ`-affine equivalence on `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
noncomputable def coordReflectAffineEquiv {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ᵃ[ℝ] PiLp 1 (fun _ : Fin n ↦ ℝ) where
  toEquiv := (coordReflect w S).toEquiv
  linear := coordSignEquiv S
  map_vadd' p v := by
    classical ext k; by_cases hk : k ∈ S
    · simp [coordReflect_apply_of_mem _ _ hk, coordSignEquiv, hk]; ring
    · simp [coordReflect_apply_of_notMem _ _ hk, coordSignEquiv, hk]

theorem coordReflectAffineEquiv_def {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    coordReflectAffineEquiv w S x = coordReflect w S x := by rfl
@[simp] theorem coe_coordReflectAffineEquiv {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) :
    ⇑(coordReflectAffineEquiv w S) = ⇑(coordReflect w S) := by rfl
@[simp] theorem coordReflectAffineEquiv_symm {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) :
    (coordReflectAffineEquiv w S).symm = coordReflectAffineEquiv w S := by ext x; rfl

/-- Difference of reflected vectors equals the linear part applied to their difference. -/
theorem coordReflect_sub_coordReflect {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    coordReflect w S x - coordReflect w S y = (coordReflectAffineEquiv w S).linear (x - y) := by
  simpa only [AffineEquiv.coe_toAffineMap, AffineEquiv.linear_toAffineMap, LinearEquiv.coe_coe,
    coe_coordReflectAffineEquiv, vsub_eq_sub] using
    ((coordReflectAffineEquiv w S).toAffineMap.linear_apply_vsub x y).symm

@[grind =] theorem coordReflect_mem_weightedHammingCube_iff {n : ℕ} (w : Fin n → ℝ)
    (S : Set (Fin n)) {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} :
    coordReflect w S x ∈ weightedHammingCube w ↔ x ∈ weightedHammingCube w := by
  simp only [mem_weightedHammingCube]; refine forall_congr' fun k ↦ ?_
  by_cases hk : k ∈ S
  · rw [coordReflect_apply_of_mem w x hk]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h
      · exact Or.inr (sub_eq_zero.mp h).symm
      · exact Or.inl (by linarith)
    · rcases h with h | h <;> simp [h]
  · rw [coordReflect_apply_of_notMem w x hk]

@[simp] theorem image_coordReflect_weightedHammingCube {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) :
    coordReflect w S '' weightedHammingCube w = weightedHammingCube w := by
  ext x; simp only [Set.mem_image]
  refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (coordReflect_mem_weightedHammingCube_iff w S).mpr hy, fun hx ↦
    ⟨coordReflect w S x, (coordReflect_mem_weightedHammingCube_iff w S).mpr hx,
      coordReflect_involutive w S x⟩⟩

/-- `coordReflect w S` maps any subset of `weightedHammingCube w` into `weightedHammingCube w`. -/
theorem image_coordReflect_subset_weightedHammingCube {n : ℕ} {w : Fin n → ℝ} (S : Set (Fin n))
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) :
    coordReflect w S '' X ⊆ weightedHammingCube w := by
  rintro _ ⟨x, hx, rfl⟩; exact (coordReflect_mem_weightedHammingCube_iff w S).mpr (hX hx)

/-- Reflecting across `{k | x₀ k ≠ 0}` sends any vertex `x₀ ∈ weightedHammingCube w` to `0`. -/
@[simp] theorem coordReflect_support_self {n : ℕ} {w : Fin n → ℝ}
    {x₀ : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx₀ : x₀ ∈ weightedHammingCube w) :
    coordReflect w {k | x₀ k ≠ 0} x₀ = 0 := by
  ext k; by_cases hk : x₀ k = 0
  · have hnot : k ∉ {j : Fin n | x₀ j ≠ 0} := by simp [hk]
    rw [coordReflect_apply_of_notMem w x₀ hnot, hk, PiLp.zero_apply]
  · rw [coordReflect_apply_of_mem w x₀ hk, PiLp.zero_apply]
    exact (mem_weightedHammingCube.mp hx₀ k).resolve_left hk ▸ sub_self (w k)

@[simp] theorem affineIndependent_coordReflect_comp_iff {n : ℕ} {ι : Type*} (w : Fin n → ℝ)
    (S : Set (Fin n)) (x : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    AffineIndependent ℝ (coordReflect w S ∘ x) ↔ AffineIndependent ℝ x :=
  (coordReflectAffineEquiv w S).affineIndependent_iff

/-- `coordReflect w S` preserves the affine-dependence kernel `Metric.affineDepSubmodule`. -/
theorem affineDepSubmodule_coordReflect_comp {n : ℕ} {ι : Type*} [Fintype ι] (w : Fin n → ℝ)
    (S : Set (Fin n)) (x : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    Metric.affineDepSubmodule (coordReflect w S ∘ x) = Metric.affineDepSubmodule x := by
  ext ξ; simp only [Metric.mem_affineDepSubmodule, Function.comp_apply]
  refine and_congr_right fun hsum ↦ ?_
  have hlin : ∀ i, coordReflect w S (x i) =
      (coordReflectAffineEquiv w S).linear (x i) + coordReflect w S 0 := fun i ↦ by
    have h := coordReflect_sub_coordReflect w S (x i) 0
    rw [sub_zero] at h; exact eq_add_of_sub_eq h
  have hexpand : (∑ i, ξ.ofLp i • coordReflect w S (x i)) =
      (coordReflectAffineEquiv w S).linear (∑ i, ξ.ofLp i • x i) := by
    simp_rw [hlin, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, zero_smul, add_zero]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦
      ((coordReflectAffineEquiv w S).linear.map_smul (ξ.ofLp i) (x i)).symm
  rw [hexpand, LinearEquiv.map_eq_zero_iff]

/-- `vectorSpan ℝ` transforms by the linear part of `coordReflectAffineEquiv w S`. -/
theorem vectorSpan_image_coordReflect {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    vectorSpan ℝ (coordReflect w S '' X) =
      (vectorSpan ℝ X).map (coordReflectAffineEquiv w S).linear.toLinearMap :=
  vectorSpan_image_affineMap (coordReflectAffineEquiv w S).toAffineMap X

@[simp] theorem finrank_vectorSpan_image_coordReflect {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    Module.finrank ℝ (vectorSpan ℝ (coordReflect w S '' X)) =
      Module.finrank ℝ (vectorSpan ℝ X) := by
  rw [vectorSpan_image_coordReflect, LinearEquiv.finrank_map_eq]

@[simp] theorem finrank_span_sub_coordReflect {n : ℕ} {ι : Type*} (w : Fin n → ℝ)
    (S : Set (Fin n)) (x : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)) (i₀ : ι) :
    Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i ↦ coordReflect w S (x i) - coordReflect w S (x i₀))) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ x i - x i₀)) := by
  have hrange : (Set.range fun i ↦ coordReflect w S (x i) - coordReflect w S (x i₀)) =
      (coordReflectAffineEquiv w S).linear.toLinearMap ''
        (Set.range fun i ↦ x i - x i₀) := by
    ext v; simp only [Set.mem_range, Set.mem_image, coordReflect_sub_coordReflect,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨x i - x i₀, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hv⟩ ↦ ⟨i, hv⟩⟩
  rw [hrange, ← Submodule.map_span, LinearEquiv.finrank_map_eq]

@[simp] theorem finrank_span_succ_sub_zero_coordReflect {n m : ℕ} (w : Fin n → ℝ)
    (S : Set (Fin n)) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i : Fin m ↦ coordReflect w S (x i.succ) - coordReflect w S (x 0))) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ x i.succ - x 0)) := by
  have hrange : (Set.range fun i : Fin m ↦
        coordReflect w S (x i.succ) - coordReflect w S (x 0)) =
      (coordReflectAffineEquiv w S).linear.toLinearMap ''
        (Set.range fun i : Fin m ↦ x i.succ - x 0) := by
    ext v; simp only [Set.mem_range, Set.mem_image, coordReflect_sub_coordReflect,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨x i.succ - x 0, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hv⟩ ↦ ⟨i, hv⟩⟩
  rw [hrange, ← Submodule.map_span, LinearEquiv.finrank_map_eq]

/-- Isometric equivalence `X ≃ᵢ (coordReflect w S '' X)` induced by `coordReflect w S`. -/
noncomputable def coordReflectImageEquiv {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) : X ≃ᵢ (coordReflect w S '' X) where
  toEquiv := Equiv.Set.image (coordReflect w S) X (coordReflect w S).injective
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ (coordReflect w S).dist_eq a.1 b.1

theorem coordReflectImageEquiv_def {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) (p : X) :
    (coordReflectImageEquiv w S X p).1 = coordReflect w S p.1 := by rfl
@[simp, grind =] theorem coordReflectImageEquiv_coe_apply {n : ℕ} (w : Fin n → ℝ)
    (S : Set (Fin n)) (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) (p : X) :
    ((coordReflectImageEquiv w S X p : coordReflect w S '' X) :
      PiLp 1 (fun _ : Fin n ↦ ℝ)) = coordReflect w S p.1 := by rfl
/-- Coordinate reflection preserves the distance matrix up to `coordReflectImageEquiv`. -/
theorem distMatrix_coordReflectImageEquiv {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n))
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    (Metric.distMatrix (coordReflect w S '' X)).submatrix
      (coordReflectImageEquiv w S X) (coordReflectImageEquiv w S X) = Metric.distMatrix X := by
  ext a b; simp only [Matrix.submatrix_apply, Metric.distMatrix_apply]
  exact (coordReflectImageEquiv w S X).dist_eq a b

/-! ### 3. Weighted inner product, Gram matrices, and row matrices -/

/-- The `W⁻¹`-weighted bilinear pairing `⟨x, y⟩_W = ∑ k, (w k)⁻¹ * x k * y k` on `(ℝ^n, ‖·‖₁)`. -/
noncomputable def weightedInner {n : ℕ} (w : Fin n → ℝ)
    (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) : ℝ := ∑ k : Fin n, (w k)⁻¹ * x k * y k

theorem weightedInner_def {n : ℕ} (w : Fin n → ℝ) (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    weightedInner w x y = ∑ k : Fin n, (w k)⁻¹ * x k * y k := by rfl
theorem weightedInner_comm {n : ℕ} (w : Fin n → ℝ) (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    weightedInner w x y = weightedInner w y x := Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem weightedInner_zero_left {n : ℕ} (w : Fin n → ℝ)
    (y : PiLp 1 (fun _ : Fin n ↦ ℝ)) : weightedInner w 0 y = 0 := by simp [weightedInner_def]
@[simp] theorem weightedInner_zero_right {n : ℕ} (w : Fin n → ℝ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) : weightedInner w x 0 = 0 := by simp [weightedInner_def]

/-- For positive weights `w`, `weightedInner w x y = ∑ k, w k * unweightVec w x k *
unweightVec w y k`. -/
theorem weightedInner_eq_sum_unweightVec {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    weightedInner w x y = ∑ k : Fin n, w k * unweightVec w x k * unweightVec w y k := by
  rw [weightedInner_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [unweightVec_apply]; have hne := hw.ne_zero k; field_simp

/-- On `weightedHammingCube w` with `IsPosWeight w`, `weightedInner w x x = ‖x‖`. -/
theorem weightedInner_self_eq_norm {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) :
    weightedInner w x x = ‖x‖ := by
  rw [weightedInner_eq_sum_unweightVec hw, norm_eq_sum_of_mem_weightedHammingCube hw hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    w k * unweightVec w x k * unweightVec w x k = w k * (unweightVec w x k) ^ 2 := by ring
    _ = w k * unweightVec w x k := by rw [unweightVec_coord_sq hw hx k]
    _ = x k := mul_unweightVec_coord hw x k

/-- Polarization identity `dist x y = ‖x‖ + ‖y‖ - 2 * weightedInner w x y` on
`weightedHammingCube w` for positive weights `w`. -/
theorem dist_eq_norm_add_norm_sub_two_mul_weightedInner {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hx : x ∈ weightedHammingCube w) (hy : y ∈ weightedHammingCube w) :
    dist x y = ‖x‖ + ‖y‖ - 2 * weightedInner w x y := by
  rw [dist_eq_sum_weight_mul_abs_unweightVec hw x y,
    norm_eq_sum_of_mem_weightedHammingCube hw hx,
    norm_eq_sum_of_mem_weightedHammingCube hw hy,
    weightedInner_eq_sum_unweightVec hw x y, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [abs_unweightVec_sub_coord hw hx hy k, coord_eq_mul_unweightVec hw x k,
    coord_eq_mul_unweightVec hw y k]; ring

/-- The vector `u_X = (‖x_1‖₁, …, ‖x_m‖₁)` of `ℓ¹` norms of `x 1, …, x m`. -/
noncomputable def normVec {n m : ℕ}
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) : Fin m → ℝ := fun i ↦ ‖x i.succ‖

theorem normVec_def {n m : ℕ} (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    normVec x = fun i ↦ ‖x i.succ‖ := by rfl
@[simp, grind =] theorem normVec_apply {n m : ℕ} (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ))
    (i : Fin m) : normVec x i = ‖x i.succ‖ := by rfl

/-- The `m × m` weighted Gram matrix `G_W = (⟨x_{i+1}, x_{j+1}⟩_W)_{i,j}`. -/
noncomputable def weightedGramMatrix {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ weightedInner w (x i.succ) (x j.succ)

theorem weightedGramMatrix_def {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    weightedGramMatrix w x = Matrix.of fun i j ↦ weightedInner w (x i.succ) (x j.succ) := by rfl
@[simp, grind =] theorem weightedGramMatrix_apply {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) (i j : Fin m) :
    weightedGramMatrix w x i j = weightedInner w (x i.succ) (x j.succ) := by rfl
theorem isSymm_weightedGramMatrix {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) : (weightedGramMatrix w x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ weightedInner_comm w (x j.succ) (x i.succ)
@[simp] theorem weightedGramMatrix_transpose {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (weightedGramMatrix w x)ᵀ = weightedGramMatrix w x := isSymm_weightedGramMatrix w x

/-- The `m × n` row matrix `B` whose `i`-th row is `x (i.succ)`. -/
def rowMatrix {n m : ℕ}
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i k ↦ x i.succ k

theorem rowMatrix_def {n m : ℕ} (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    rowMatrix x = Matrix.of fun i k ↦ x i.succ k := by rfl
@[simp, grind =] theorem rowMatrix_apply {n m : ℕ} (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ))
    (i : Fin m) (k : Fin n) : rowMatrix x i k = x i.succ k := by rfl

/-- The `m × n` binary row matrix `B̂` whose `i`-th row is `unweightVec w (x i.succ)`. -/
noncomputable def unweightedRowMatrix {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i k ↦ unweightVec w (x i.succ) k

theorem unweightedRowMatrix_def {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    unweightedRowMatrix w x = Matrix.of fun i k ↦ unweightVec w (x i.succ) k := by rfl
@[simp, grind =] theorem unweightedRowMatrix_apply {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) (i : Fin m) (k : Fin n) :
    unweightedRowMatrix w x i k = unweightVec w (x i.succ) k := by rfl
theorem unweightedRowMatrix_eq_rowMatrix_comp {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    unweightedRowMatrix w x = rowMatrix (unweightVec w ∘ x) := by rfl

/-- The `m × m` unweighted Gram matrix `Ĝ` with `(i, j)` entry
`∑ k, unweightVec w (x i.succ) k * unweightVec w (x j.succ) k`. -/
noncomputable def unweightedGramMatrix {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin n, unweightVec w (x i.succ) k * unweightVec w (x j.succ) k

theorem unweightedGramMatrix_def {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    unweightedGramMatrix w x = Matrix.of fun i j ↦
      ∑ k : Fin n, unweightVec w (x i.succ) k * unweightVec w (x j.succ) k := by rfl
@[simp, grind =] theorem unweightedGramMatrix_apply {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) (i j : Fin m) :
    unweightedGramMatrix w x i j =
      ∑ k : Fin n, unweightVec w (x i.succ) k * unweightVec w (x j.succ) k := by rfl
@[simp] theorem unweightedGramMatrix_transpose {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    (unweightedGramMatrix w x)ᵀ = unweightedGramMatrix w x := by
  ext i j; simp only [Matrix.transpose_apply, unweightedGramMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Diagonal row-matrix factorization `B = B̂ W` for positive weights `w`. -/
theorem rowMatrix_eq_unweightedRowMatrix_mul_diagonal {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    rowMatrix x = unweightedRowMatrix w x * Matrix.diagonal w := by
  ext i k; rw [Matrix.mul_diagonal, rowMatrix_apply, unweightedRowMatrix_apply, mul_comm]
  exact (mul_unweightVec_coord hw (x i.succ) k).symm

/-- Weighted Gram factorization `G_W = B W⁻¹ Bᵀ`. -/
theorem weightedGramMatrix_eq_rowMatrix_mul_diagonal_inv_mul_transpose {n m : ℕ}
    (w : Fin n → ℝ) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    weightedGramMatrix w x =
      rowMatrix x * Matrix.diagonal (fun k ↦ (w k)⁻¹) * (rowMatrix x)ᵀ := by
  ext i j; rw [weightedGramMatrix_apply, weightedInner_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, rowMatrix_apply, rowMatrix_apply]; ring

/-- Symmetric square-root factorization `G_W = (B W^{-1/2}) (B W^{-1/2})ᵀ` for positive weights
`w`. -/
theorem weightedGramMatrix_eq_rowMatrix_mul_inv_sqrt_transpose {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    weightedGramMatrix w x =
      (rowMatrix x * Matrix.diagonal (fun k ↦ (Real.sqrt (w k))⁻¹)) *
        (rowMatrix x * Matrix.diagonal (fun k ↦ (Real.sqrt (w k))⁻¹))ᵀ := by
  ext i j; rw [weightedGramMatrix_apply, weightedInner_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, rowMatrix_apply,
    rowMatrix_apply]
  have hsq : (Real.sqrt (w k))⁻¹ * (Real.sqrt (w k))⁻¹ = (w k)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hw.nonneg k)]
  calc
    (w k)⁻¹ * x i.succ k * x j.succ k
      = ((Real.sqrt (w k))⁻¹ * (Real.sqrt (w k))⁻¹) * x i.succ k * x j.succ k := by rw [hsq]
    _ = x i.succ k * (Real.sqrt (w k))⁻¹ * (x j.succ k * (Real.sqrt (w k))⁻¹) := by ring

/-- Unweighted row factorization `G_W = B̂ W B̂ᵀ` for positive weights `w`. -/
theorem weightedGramMatrix_eq_unweightedRowMatrix_mul_diagonal_mul_transpose {n m : ℕ}
    {w : Fin n → ℝ} (hw : IsPosWeight w) (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    weightedGramMatrix w x =
      unweightedRowMatrix w x * Matrix.diagonal w * (unweightedRowMatrix w x)ᵀ := by
  ext i j; rw [weightedGramMatrix_apply, weightedInner_eq_sum_unweightVec hw, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, unweightedRowMatrix_apply,
    unweightedRowMatrix_apply]; ring

/-- Unweighted Gram factorization `Ĝ = B̂ B̂ᵀ`. -/
theorem unweightedGramMatrix_eq_mul_transpose {n m : ℕ} (w : Fin n → ℝ)
    (x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    unweightedGramMatrix w x = unweightedRowMatrix w x * (unweightedRowMatrix w x)ᵀ := by
  ext i j; simp [Matrix.mul_apply]

/-- Identity `normVec x = rowMatrix x *ᵥ 1` for vertices in `weightedHammingCube w`. -/
theorem normVec_eq_rowMatrix_mulVec_one {n m : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hx : ∀ i, x i ∈ weightedHammingCube w) : normVec x = rowMatrix x *ᵥ 1 := by
  ext i
  rw [normVec_apply, norm_eq_sum_of_mem_weightedHammingCube hw (hx i.succ), Matrix.mulVec,
    dotProduct]; simp

/-! ### 4. Natural S-embedding and circumsphere of the weighted Hamming cube -/

/-- The natural linear map `ι_w : (ℝ^n, ‖·‖₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` given coordinatewise
by `x ↦ ((√(w k))⁻¹ * x k)_k`. -/
noncomputable def naturalSEmbedding {n : ℕ} (w : Fin n → ℝ) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun k ↦ (Real.sqrt (w k))⁻¹ * x k)
  map_add' x y := by ext k; simp [mul_add]
  map_smul' c x := by ext k; simp [mul_left_comm]

theorem naturalSEmbedding_def {n : ℕ} (w : Fin n → ℝ) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    naturalSEmbedding w x = WithLp.toLp 2 (fun k ↦ (Real.sqrt (w k))⁻¹ * x k) := by rfl
@[simp, grind =] theorem naturalSEmbedding_apply {n : ℕ} (w : Fin n → ℝ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) :
    naturalSEmbedding w x k = (Real.sqrt (w k))⁻¹ * x k := by rfl

/-- When `IsPosWeight w`, `naturalSEmbedding w` is an `ℝ`-linear isomorphism onto
`EuclideanSpace ℝ (Fin n)` with inverse `y ↦ (√(w k) * y k)_k`. -/
noncomputable def naturalSEmbeddingEquiv {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  __ := naturalSEmbedding w
  invFun y := WithLp.toLp 1 (fun k ↦ Real.sqrt (w k) * y k)
  left_inv x := by ext k; simp [mul_inv_cancel_left₀ (hw.sqrt_ne_zero k)]
  right_inv y := by ext k; simp [inv_mul_cancel_left₀ (hw.sqrt_ne_zero k)]

theorem naturalSEmbeddingEquiv_def {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) : naturalSEmbeddingEquiv hw x = naturalSEmbedding w x := by
  rfl
@[simp] theorem coe_naturalSEmbeddingEquiv {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    ⇑(naturalSEmbeddingEquiv hw) = ⇑(naturalSEmbedding w) := by rfl
@[simp] theorem naturalSEmbeddingEquiv_toLinearMap {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    (naturalSEmbeddingEquiv hw).toLinearMap = naturalSEmbedding w := by rfl
@[simp, grind =] theorem naturalSEmbeddingEquiv_symm_apply {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (naturalSEmbeddingEquiv hw).symm y k = Real.sqrt (w k) * y k := by rfl
theorem naturalSEmbedding_injective {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    Function.Injective (naturalSEmbedding w) := (naturalSEmbeddingEquiv hw).injective
theorem naturalSEmbedding_surjective {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    Function.Surjective (naturalSEmbedding w) := (naturalSEmbeddingEquiv hw).surjective
theorem naturalSEmbedding_eq_zero_iff {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} : naturalSEmbedding w x = 0 ↔ x = 0 :=
  (naturalSEmbeddingEquiv hw).map_eq_zero_iff

/-- `naturalSEmbedding w` preserves `AffineIndependent ℝ` when `IsPosWeight w`. -/
theorem affineIndependent_naturalSEmbedding_comp_iff {n : ℕ} {ι : Type*} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    AffineIndependent ℝ (naturalSEmbedding w ∘ x) ↔ AffineIndependent ℝ x :=
  (naturalSEmbeddingEquiv hw).toAffineEquiv.affineIndependent_iff

/-- `naturalSEmbedding w` preserves `Metric.affineDepSubmodule` when `IsPosWeight w`. -/
theorem affineDepSubmodule_naturalSEmbedding_comp {n : ℕ} {ι : Type*} [Fintype ι]
    {w : Fin n → ℝ} (hw : IsPosWeight w) (x : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    Metric.affineDepSubmodule (naturalSEmbedding w ∘ x) = Metric.affineDepSubmodule x :=
  affineDepSubmodule_linearEquiv_comp (naturalSEmbeddingEquiv hw) x

/-- Coordinate representation `naturalSEmbedding w x k = √(w k) * unweightVec w x k` when
`IsPosWeight w`. -/
theorem naturalSEmbedding_apply_eq_sqrt_mul_unweightVec {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) (x : PiLp 1 (fun _ : Fin n ↦ ℝ)) (k : Fin n) :
    naturalSEmbedding w x k = Real.sqrt (w k) * unweightVec w x k := by
  rw [naturalSEmbedding_apply, unweightVec_apply]
  have hsq : w k = Real.sqrt (w k) * Real.sqrt (w k) := (Real.mul_self_sqrt (hw.nonneg k)).symm
  calc
    (Real.sqrt (w k))⁻¹ * x k
      = (Real.sqrt (w k))⁻¹ * (w k * ((w k)⁻¹ * x k)) := by
          rw [mul_inv_cancel_left₀ (hw.ne_zero k)]
    _ = (Real.sqrt (w k))⁻¹ * (Real.sqrt (w k) * (Real.sqrt (w k) * ((w k)⁻¹ * x k))) := by
          rw [← mul_assoc (Real.sqrt (w k)), ← hsq]
    _ = Real.sqrt (w k) * ((w k)⁻¹ * x k) := inv_mul_cancel_left₀ (hw.sqrt_ne_zero k) _

/-- Euclidean inner product of `naturalSEmbedding w` images equals `weightedInner w`. -/
theorem inner_naturalSEmbedding {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    inner ℝ (naturalSEmbedding w x) (naturalSEmbedding w y) = weightedInner w x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, weightedInner_def, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.star_apply, star_trivial, naturalSEmbedding_def]
  have hsq : (Real.sqrt (w k))⁻¹ * (Real.sqrt (w k))⁻¹ = (w k)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hw.nonneg k)]
  calc
    ((WithLp.toLp 2 fun j ↦ (Real.sqrt (w j))⁻¹ * y j).ofLp k) *
        ((WithLp.toLp 2 fun j ↦ (Real.sqrt (w j))⁻¹ * x j).ofLp k)
      = ((Real.sqrt (w k))⁻¹ * (Real.sqrt (w k))⁻¹) * x k * y k := by dsimp only; ring
    _ = (w k)⁻¹ * x k * y k := by rw [hsq]

/-- Squared Euclidean distance identity `‖ι_w x - ι_w y‖² = dist x y` on `weightedHammingCube w`
for positive weights `w`. -/
theorem norm_naturalSEmbedding_sub_sq {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w)
    (hy : y ∈ weightedHammingCube w) :
    ‖naturalSEmbedding w x - naturalSEmbedding w y‖ ^ 2 = dist x y := by
  rw [EuclideanSpace.real_norm_sq_eq, dist_eq_sum_weight_mul_abs_unweightVec hw x y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, naturalSEmbedding_apply_eq_sqrt_mul_unweightVec hw x k,
    naturalSEmbedding_apply_eq_sqrt_mul_unweightVec hw y k, ← mul_sub, mul_pow,
    Real.sq_sqrt (hw.nonneg k)]
  congr 1
  calc
    (unweightVec w x k - unweightVec w y k) ^ 2
      = (unweightVec w x k) ^ 2 + (unweightVec w y k) ^ 2 -
          2 * unweightVec w x k * unweightVec w y k := by ring
    _ = unweightVec w x k + unweightVec w y k -
          2 * unweightVec w x k * unweightVec w y k := by
        rw [unweightVec_coord_sq hw hx k, unweightVec_coord_sq hw hy k]
    _ = |unweightVec w x k - unweightVec w y k| := (abs_unweightVec_sub_coord hw hx hy k).symm

/-- `S`-embedding norm identity `‖ι_w x - ι_w y‖ = (dist x y)^(1/2)` on
`weightedHammingCube w`. -/
theorem norm_naturalSEmbedding_sub {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w)
    (hy : y ∈ weightedHammingCube w) :
    ‖naturalSEmbedding w x - naturalSEmbedding w y‖ = dist x y ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← norm_naturalSEmbedding_sub_sq hw hx hy,
    Real.sqrt_sq (norm_nonneg _)]

/-- `naturalSEmbedding w` restricts to an `S`-embedding on any `X ⊆ weightedHammingCube w`. -/
theorem isSqrtEmbedding_naturalSEmbedding_of_subset {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) :
    Metric.IsSqrtEmbedding (fun p : X ↦ naturalSEmbedding w p.1) :=
  Metric.isSqrtEmbedding_iff_norm_sub_sq.mpr fun p q ↦
    norm_naturalSEmbedding_sub_sq hw (hX p.2) (hX q.2)

/-- `naturalSEmbedding w` restricts to an `S`-embedding on `weightedHammingCube w`. -/
theorem isSqrtEmbedding_naturalSEmbedding_weightedHammingCube {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) :
    Metric.IsSqrtEmbedding (fun p : weightedHammingCube w ↦ naturalSEmbedding w p.1) :=
  isSqrtEmbedding_naturalSEmbedding_of_subset hw Set.Subset.rfl

/-- The circumsphere center `h = (1 / 2) (√w_1, …, √w_n)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def halfSqrtCenter {n : ℕ} (w : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k ↦ (1 / 2 : ℝ) * Real.sqrt (w k))

theorem halfSqrtCenter_def {n : ℕ} (w : Fin n → ℝ) :
    halfSqrtCenter w = WithLp.toLp 2 (fun k ↦ (1 / 2 : ℝ) * Real.sqrt (w k)) := by rfl
@[simp, grind =] theorem halfSqrtCenter_apply {n : ℕ} (w : Fin n → ℝ) (k : Fin n) :
    halfSqrtCenter w k = (1 / 2 : ℝ) * Real.sqrt (w k) := by rfl

/-- Squared Euclidean norm of `halfSqrtCenter w` equals `(1 / 4) * ∑ k, w k`. -/
theorem norm_halfSqrtCenter_sq {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    ‖halfSqrtCenter w‖ ^ 2 = (1 / 4 : ℝ) * ∑ k : Fin n, w k := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [halfSqrtCenter_apply, mul_pow, Real.sq_sqrt (hw.nonneg k)]; norm_num

/-- The affine hull `Z_X = affineSpan ℝ (naturalSEmbedding w '' X)` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sembeddingAffineHull {n : ℕ} (w : Fin n → ℝ)
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  affineSpan ℝ (naturalSEmbedding w '' X)

theorem sembeddingAffineHull_def {n : ℕ} (w : Fin n → ℝ)
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    sembeddingAffineHull w X = affineSpan ℝ (naturalSEmbedding w '' X) := by rfl
@[simp, grind =] theorem mem_sembeddingAffineHull_iff {n : ℕ} {w : Fin n → ℝ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sembeddingAffineHull w X ↔ z ∈ affineSpan ℝ (naturalSEmbedding w '' X) := by rfl

/-- Every point `x ∈ X` maps into `sembeddingAffineHull w X` under `naturalSEmbedding w`. -/
theorem naturalSEmbedding_mem_sembeddingAffineHull {n : ℕ} (w : Fin n → ℝ)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ X) :
    naturalSEmbedding w x ∈ sembeddingAffineHull w X := subset_affineSpan ℝ _ ⟨x, hx, rfl⟩

/-- When `X` is nonempty, `sembeddingAffineHull w X` is nonempty. -/
theorem sembeddingAffineHull_nonempty {n : ℕ} (w : Fin n → ℝ)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X.Nonempty) :
    (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  exact ⟨naturalSEmbedding w x, naturalSEmbedding_mem_sembeddingAffineHull w hx⟩

/-- For positive weights `w`, `(sembeddingAffineHull w X).direction` has dimension equal to
`Module.finrank ℝ (vectorSpan ℝ X)`. -/
theorem finrank_direction_sembeddingAffineHull {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    Module.finrank ℝ (sembeddingAffineHull w X).direction =
      Module.finrank ℝ (vectorSpan ℝ X) := by
  rw [sembeddingAffineHull_def, direction_affineSpan]
  have heq : vectorSpan ℝ (naturalSEmbedding w '' X) =
      (vectorSpan ℝ X).map (naturalSEmbeddingEquiv hw).toLinearMap :=
    vectorSpan_image_affineMap (naturalSEmbeddingEquiv hw).toAffineMap X
  rw [heq, LinearEquiv.finrank_map_eq]

/-- Every embedded vertex of `weightedHammingCube w` lies at squared Euclidean distance
`(1 / 4) * ∑ k, w k` from `halfSqrtCenter w`. -/
theorem norm_naturalSEmbedding_sub_halfSqrtCenter_sq {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) :
    ‖naturalSEmbedding w x - halfSqrtCenter w‖ ^ 2 = (1 / 4 : ℝ) * ∑ k : Fin n, w k := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, naturalSEmbedding_apply_eq_sqrt_mul_unweightVec hw x k,
    halfSqrtCenter_apply]
  rcases unweightVec_coord_eq_zero_or_one hw hx k with hk | hk
  · rw [hk, mul_zero, zero_sub, neg_sq, mul_pow, Real.sq_sqrt (hw.nonneg k)]; norm_num
  · rw [hk, mul_one]
    have hsub : Real.sqrt (w k) - (1 / 2 : ℝ) * Real.sqrt (w k) =
        (1 / 2 : ℝ) * Real.sqrt (w k) := by ring
    rw [hsub, mul_pow, Real.sq_sqrt (hw.nonneg k)]; norm_num

/-- Every embedded vertex of `weightedHammingCube w` lies at Euclidean distance
`√((1 / 4) * ∑ k, w k)` from `halfSqrtCenter w`. -/
theorem norm_naturalSEmbedding_sub_halfSqrtCenter {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) :
    ‖naturalSEmbedding w x - halfSqrtCenter w‖ =
      Real.sqrt ((1 / 4 : ℝ) * ∑ k : Fin n, w k) := by
  rw [← norm_naturalSEmbedding_sub_halfSqrtCenter_sq hw hx, Real.sqrt_sq (norm_nonneg _)]

/-- Metric distance `dist (naturalSEmbedding w x) (halfSqrtCenter w) = √((1 / 4) * ∑ k, w k)`
for `x ∈ weightedHammingCube w`. -/
theorem dist_naturalSEmbedding_halfSqrtCenter {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ weightedHammingCube w) :
    dist (naturalSEmbedding w x) (halfSqrtCenter w) =
      Real.sqrt ((1 / 4 : ℝ) * ∑ k : Fin n, w k) := by
  rw [dist_eq_norm, norm_naturalSEmbedding_sub_halfSqrtCenter hw hx]

end Papers.arxiv_2404_06684
