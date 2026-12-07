module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "A note on Erd\H{o}s's
   mysterious remark", arXiv:2412.05190 (v2), https://arxiv.org/abs/2412.05190v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DistanceSet.Isosceles
public import PaperLib.Geometry.Euclidean.DistinctTriangles
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Isosceles Point Sets and Canonical Configurations

Core definitions and symmetry invariants for Zoltán Kovács, *A note on Erdős's mysterious remark*
(`arXiv:2412.05190v2`, Sections 1--5):

* **Planar coordinates**: `pt x y` constructs a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)` with
  squared-distance evaluation lemmas.
* **Triple isosceles polynomial and predicates**: `tripleIsoscelesPoly u v w` is the degree-$6$
  Pythagorean product
  $(\|u - v\|^2 - \|v - w\|^2)(\|v - w\|^2 - \|w - u\|^2)(\|w - u\|^2 - \|u - v\|^2)$
  from Section 2; `IsIsoscelesTriple` and `IsIsoscelesSet` abbreviate `Set.IsIsoscelesTriple` and
  `Set.IsIsoscelesSet` from `PaperLib.Geometry.Euclidean.DistanceSet.Isosceles`.
* **Similarity invariance and WLOG normalization**: invariance of `IsIsoscelesSet` under
  `Set.AreSimilar` and `Set.AreCongruent`, plus `exists_similar_normalized_pair` mapping any two
  distinct points of a planar set to `(-1, 0)` and `(1, 0)` by a similarity.
* **Canonical configurations**: `diceFiveSet` (the $\dice{5}$ configuration), `regularPentagonSet`
  (vertices of `Polygon.regular 5 0 1 0`), and `regularPentagonWithCenterSet` (vertices of a
  regular pentagon together with its center).

## Main declarations

* `Papers.arxiv_2412_05190.pt`
* `Papers.arxiv_2412_05190.tripleIsoscelesPoly`, `Papers.arxiv_2412_05190.IsIsoscelesTriple`,
  `Papers.arxiv_2412_05190.IsIsoscelesSet`
* `Papers.arxiv_2412_05190.IsIsoscelesSet.of_areSimilar`,
  `Papers.arxiv_2412_05190.exists_similar_normalized_pair`
* `Papers.arxiv_2412_05190.diceFiveSet`, `Papers.arxiv_2412_05190.regularPentagonVertex`,
  `Papers.arxiv_2412_05190.regularPentagonSet`,
  `Papers.arxiv_2412_05190.isRegularPolygonVertexSet_regularPentagonSet`,
  `Papers.arxiv_2412_05190.regularPentagonSet_ncard`,
  `Papers.arxiv_2412_05190.regularPentagonWithCenterSet`

## Source correspondence

* `Erdos91.tex`, Section 1 (lines 19--21), Section 2 (lines 34--46),
  Section 3.1 (lines 157--177), Section 4 (lines 180--188), and Section 5 (lines 258--272).

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2412_05190

/-! ### Planar Points and Squared Distance Formula -/

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Definitional unfolding of `pt`. -/
theorem pt_def (x y : ℝ) : pt x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] :=
  rfl

/-- The first coordinate of `pt x y` is `x`. -/
@[simp]
theorem pt_zero (x y : ℝ) : pt x y 0 = x :=
  rfl

/-- The second coordinate of `pt x y` is `y`. -/
@[simp]
theorem pt_one (x y : ℝ) : pt x y 1 = y :=
  rfl

/-- Coordinate characterization of equality in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_pt_self (p : EuclideanSpace ℝ (Fin 2)) : p = pt (p 0) (p 1) := by
  ext i
  fin_cases i <;> rfl

/-- Injectivity of `pt`. -/
@[simp]
theorem pt_inj {x₁ y₁ x₂ y₂ : ℝ} : pt x₁ y₁ = pt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Squared Euclidean norm of `pt x y` is `x ^ 2 + y ^ 2`. -/
@[simp]
theorem norm_pt_sq (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean distance between `pt x₁ y₁` and `pt x₂ y₂`. -/
@[simp]
theorem dist_pt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean distance between arbitrary points `u, v` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_sq_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  conv_lhs => rw [eq_pt_self u, eq_pt_self v]
  rw [dist_pt_sq]

/-! ### Triple Isosceles Polynomial and Isosceles Point Sets -/

/-- The degree-$6$ Pythagorean triple polynomial
$(\|u - v\|^2 - \|v - w\|^2)(\|v - w\|^2 - \|w - u\|^2)(\|w - u\|^2 - \|u - v\|^2)$
encoding that the triangle formed by `u, v, w` is isosceles. -/
noncomputable def tripleIsoscelesPoly (u v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (dist u v ^ 2 - dist v w ^ 2) * (dist v w ^ 2 - dist w u ^ 2) *
    (dist w u ^ 2 - dist u v ^ 2)

/-- Definitional unfolding of `tripleIsoscelesPoly`. -/
theorem tripleIsoscelesPoly_def (u v w : EuclideanSpace ℝ (Fin 2)) :
    tripleIsoscelesPoly u v w =
      (dist u v ^ 2 - dist v w ^ 2) * (dist v w ^ 2 - dist w u ^ 2) *
        (dist w u ^ 2 - dist u v ^ 2) :=
  rfl

/-- Evaluation formula for `tripleIsoscelesPoly`. -/
theorem tripleIsoscelesPoly_apply (u v w : EuclideanSpace ℝ (Fin 2)) :
    tripleIsoscelesPoly u v w =
      (dist u v ^ 2 - dist v w ^ 2) * (dist v w ^ 2 - dist w u ^ 2) *
        (dist w u ^ 2 - dist u v ^ 2) :=
  rfl

/-- Three points `u, v, w` in the plane form an isosceles triple (`Set.IsIsoscelesTriple`). -/
abbrev IsIsoscelesTriple (u v w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Set.IsIsoscelesTriple u v w

/-- Polynomial characterization of `IsIsoscelesTriple` (`tripleIsoscelesPoly u v w = 0`). -/
theorem isIsoscelesTriple_def (u v w : EuclideanSpace ℝ (Fin 2)) :
    IsIsoscelesTriple u v w ↔ tripleIsoscelesPoly u v w = 0 := by
  dsimp only [IsIsoscelesTriple]
  rw [Set.isIsoscelesTriple_iff_sq, tripleIsoscelesPoly_apply]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- Disjunctive squared-distance characterization of `IsIsoscelesTriple`. -/
theorem isIsoscelesTriple_iff_or (u v w : EuclideanSpace ℝ (Fin 2)) :
    IsIsoscelesTriple u v w ↔
      dist u v ^ 2 = dist v w ^ 2 ∨ dist v w ^ 2 = dist w u ^ 2 ∨ dist w u ^ 2 = dist u v ^ 2 :=
  Set.isIsoscelesTriple_iff_sq u v w

/-- Polynomial characterization of `IsIsoscelesTriple`. -/
theorem isIsoscelesTriple_iff_tripleIsoscelesPoly_eq_zero
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    IsIsoscelesTriple u v w ↔ tripleIsoscelesPoly u v w = 0 :=
  isIsoscelesTriple_def u v w

/-- `IsIsoscelesTriple` is invariant under swapping the first two vertices. -/
theorem IsIsoscelesTriple.swap_left {u v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsIsoscelesTriple u v w) : IsIsoscelesTriple v u w :=
  Set.IsIsoscelesTriple.swap_left h

/-- `IsIsoscelesTriple` is invariant under cyclic permutation of vertices. -/
theorem IsIsoscelesTriple.rotate {u v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsIsoscelesTriple u v w) : IsIsoscelesTriple v w u :=
  Set.IsIsoscelesTriple.rotate h

/-- `IsIsoscelesTriple` is invariant under swapping the second and third vertices. -/
theorem IsIsoscelesTriple.swap_right {u v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsIsoscelesTriple u v w) : IsIsoscelesTriple u w v :=
  Set.IsIsoscelesTriple.swap_right h

/-- A subset `S` of the Euclidean plane is an isosceles point set (`Set.IsIsoscelesSet`) if every
triple of pairwise distinct points in `S` satisfies `IsIsoscelesTriple`. -/
abbrev IsIsoscelesSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Set.IsIsoscelesSet S

/-- Definitional unfolding of `IsIsoscelesSet`. -/
theorem isIsoscelesSet_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsIsoscelesSet S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S →
        u ≠ v → u ≠ w → v ≠ w → IsIsoscelesTriple u v w :=
  Set.isIsoscelesSet_def S

/-- Any subset of an isosceles point set is an isosceles point set. -/
theorem IsIsoscelesSet.subset {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : IsIsoscelesSet T) (hST : S ⊆ T) : IsIsoscelesSet S :=
  Set.IsIsoscelesSet.subset hT hST

/-- `IsIsoscelesSet` is invariant under similarity (`Set.AreSimilar`). -/
theorem IsIsoscelesSet.of_areSimilar {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hsim : S.AreSimilar T) (hS : IsIsoscelesSet S) : IsIsoscelesSet T :=
  Set.IsIsoscelesSet.of_areSimilar hsim hS

/-- `IsIsoscelesSet` is invariant under congruence (`Set.AreCongruent`). -/
theorem IsIsoscelesSet.of_areCongruent {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hcong : S.AreCongruent T) (hS : IsIsoscelesSet S) : IsIsoscelesSet T :=
  Set.IsIsoscelesSet.of_areCongruent hcong hS

/-! ### Normalization of Two Distinct Points to `(-1, 0)` and `(1, 0)` -/

private lemma coord_sub_sq_add_ne_zero {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hne : u₁ ≠ u₂) :
    (u₂ 0 - u₁ 0) ^ 2 + (u₂ 1 - u₁ 1) ^ 2 ≠ 0 := by
  intro h0
  apply hne
  have h00 : u₂ 0 - u₁ 0 = 0 := by
    nlinarith [sq_nonneg (u₂ 0 - u₁ 0), sq_nonneg (u₂ 1 - u₁ 1)]
  have h11 : u₂ 1 - u₁ 1 = 0 := by
    nlinarith [sq_nonneg (u₂ 0 - u₁ 0), sq_nonneg (u₂ 1 - u₁ 1)]
  rw [eq_pt_self u₁, eq_pt_self u₂, pt_inj]
  exact ⟨by linarith, by linarith⟩

/-- Explicit similarity map sending `u₁` to `pt (-1) 0` and `u₂` to `pt 1 0`. -/
private noncomputable def normalizePairMap (u₁ u₂ p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let a := u₂ 0 - u₁ 0
  let b := u₂ 1 - u₁ 1
  let d2 := a ^ 2 + b ^ 2
  let dx := p 0 - (u₁ 0 + u₂ 0) / 2
  let dy := p 1 - (u₁ 1 + u₂ 1) / 2
  pt (2 * (a * dx + b * dy) / d2) (2 * (-b * dx + a * dy) / d2)

/-- Explicit inverse of `normalizePairMap u₁ u₂`. -/
private noncomputable def normalizePairInv (u₁ u₂ q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let a := u₂ 0 - u₁ 0
  let b := u₂ 1 - u₁ 1
  pt ((u₁ 0 + u₂ 0) / 2 + (a * q 0 - b * q 1) / 2)
    ((u₁ 1 + u₂ 1) / 2 + (b * q 0 + a * q 1) / 2)

private lemma normalizePairMap_left {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hne : u₁ ≠ u₂) :
    normalizePairMap u₁ u₂ u₁ = pt (-1) 0 := by
  have hd2 := coord_sub_sq_add_ne_zero hne
  simp only [normalizePairMap, pt_inj]
  constructor <;> (field_simp [hd2]; ring)

private lemma normalizePairMap_right {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hne : u₁ ≠ u₂) :
    normalizePairMap u₁ u₂ u₂ = pt 1 0 := by
  have hd2 := coord_sub_sq_add_ne_zero hne
  simp only [normalizePairMap, pt_inj]
  constructor <;> (field_simp [hd2]; ring)

private lemma normalizePairMap_inv {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hne : u₁ ≠ u₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    normalizePairInv u₁ u₂ (normalizePairMap u₁ u₂ p) = p := by
  have hd2 := coord_sub_sq_add_ne_zero hne
  conv_rhs => rw [eq_pt_self p]
  simp only [normalizePairInv, normalizePairMap, pt_zero, pt_one, pt_inj]
  constructor <;> (field_simp [hd2]; ring)

private lemma dist_normalizePairMap_sq {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hne : u₁ ≠ u₂)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (normalizePairMap u₁ u₂ p) (normalizePairMap u₁ u₂ q) ^ 2 =
      (4 / dist u₁ u₂ ^ 2) * dist p q ^ 2 := by
  have hdpos : 0 < dist u₁ u₂ ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
  have hd_eq : dist u₁ u₂ ^ 2 = (u₂ 0 - u₁ 0) ^ 2 + (u₂ 1 - u₁ 1) ^ 2 := by
    rw [dist_comm, dist_sq_eq_coord]
  have hd2 : (u₂ 0 - u₁ 0) ^ 2 + (u₂ 1 - u₁ 1) ^ 2 ≠ 0 := hd_eq ▸ hdpos.ne'
  rw [hd_eq, dist_sq_eq_coord p q]
  simp only [normalizePairMap, dist_pt_sq]
  field_simp [hd2]
  ring

/-- Any planar set `S` containing two distinct points `u₁ ≠ u₂` is similar (`Set.AreSimilar`) to a
set `S'` containing `(-1, 0)` and `(1, 0)` (Section 2, WLOG normalization). -/
theorem exists_similar_normalized_pair {S : Set (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hne : u₁ ≠ u₂) :
    ∃ S' : Set (EuclideanSpace ℝ (Fin 2)),
      S.AreSimilar S' ∧ pt (-1) 0 ∈ S' ∧ pt 1 0 ∈ S' := by
  let f := normalizePairMap u₁ u₂
  have hinj : Function.Injective f := fun p q h ↦ by
    have h' := congrArg (normalizePairInv u₁ u₂) h
    rwa [normalizePairMap_inv hne, normalizePairMap_inv hne] at h'
  refine ⟨f '' S, ?_, ⟨u₁, hu₁, normalizePairMap_left hne⟩, ⟨u₂, hu₂, normalizePairMap_right hne⟩⟩
  let r : NNReal := ⟨dist u₁ u₂ / 2, by positivity⟩
  have hr : r ≠ 0 := Subtype.coe_ne_coe.mp (by
    change dist u₁ u₂ / 2 ≠ 0
    exact div_ne_zero (dist_ne_zero.mpr hne) two_ne_zero)
  refine ⟨Equiv.Set.image f S hinj, r, hr, fun x y ↦ ?_⟩
  change edist (x : EuclideanSpace ℝ (Fin 2)) y = (r : ENNReal) * edist (f x) (f y)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]
  congr 1
  have hsq := dist_normalizePairMap_sq hne (x : EuclideanSpace ℝ (Fin 2)) y
  have hdpos : 0 < dist u₁ u₂ := dist_pos.mpr hne
  have hnonneg1 : 0 ≤ dist (x : EuclideanSpace ℝ (Fin 2)) y := dist_nonneg
  have hnonneg2 : 0 ≤ (r : ℝ) * dist (f x) (f y) := by positivity
  have hr_sq : (r : ℝ) ^ 2 * (4 / dist u₁ u₂ ^ 2) = 1 := by
    change (dist u₁ u₂ / 2) ^ 2 * (4 / dist u₁ u₂ ^ 2) = 1
    field_simp [hdpos.ne']
    norm_num
  nlinarith [sq_nonneg (dist (x : EuclideanSpace ℝ (Fin 2)) y - (r : ℝ) * dist (f x) (f y))]

/-! ### Canonical Target Configurations -/

/-- The $\dice{5}$ configuration $\{(-1, 0), (1, 0), (0, 0), (0, 1), (0, -1)\}$ in $\mathbb{R}^2$
(Section 3.1 and Section 4). -/
noncomputable def diceFiveSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {pt (-1) 0, pt 1 0, pt 0 0, pt 0 1, pt 0 (-1)}

/-- Definitional unfolding of `diceFiveSet`. -/
theorem diceFiveSet_def :
    diceFiveSet = {pt (-1) 0, pt 1 0, pt 0 0, pt 0 1, pt 0 (-1)} :=
  rfl

/-- `diceFiveSet` is finite of cardinality `5`. -/
theorem diceFiveSet_finite : diceFiveSet.Finite := by
  simp [diceFiveSet]

/-- `diceFiveSet` has cardinality `5`. -/
theorem diceFiveSet_ncard : diceFiveSet.ncard = 5 := by
  unfold diceFiveSet
  rw [ncard_insert_of_notMem (by simp [pt_inj]; norm_num),
    ncard_insert_of_notMem (by simp [pt_inj]),
    ncard_insert_of_notMem (by simp [pt_inj]),
    ncard_insert_of_notMem (by simp [pt_inj]; norm_num), ncard_singleton]

/-- The $k$-th vertex $(\cos(2\pi k / 5), \sin(2\pi k / 5))$ of the canonical unit regular
pentagon `Polygon.regular 5 0 1 0` centered at the origin in $\mathbb{R}^2$. -/
noncomputable abbrev regularPentagonVertex (k : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  Polygon.regular 5 0 1 0 k

/-- Coordinate formula $(\cos(2\pi k / 5), \sin(2\pi k / 5))$ for `regularPentagonVertex k`. -/
theorem regularPentagonVertex_def (k : Fin 5) :
    regularPentagonVertex k =
      pt (Real.cos (2 * Real.pi * (k : ℝ) / 5)) (Real.sin (2 * Real.pi * (k : ℝ) / 5)) := by
  ext i
  fin_cases i <;> simp [regularPentagonVertex, Polygon.regular_apply]

/-- Every vertex of the unit regular pentagon lies at Euclidean distance `1` from the origin. -/
theorem norm_regularPentagonVertex_sq (k : Fin 5) : ‖regularPentagonVertex k‖ ^ 2 = 1 := by
  rw [regularPentagonVertex_def, norm_pt_sq, Real.cos_sq_add_sin_sq]

/-- The set of the `5` vertices of the canonical unit regular pentagon `Polygon.regular 5 0 1 0`. -/
noncomputable abbrev regularPentagonSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Polygon.regular 5 0 1 0).vertexSet

/-- Definitional unfolding of `regularPentagonSet` as `Set.range regularPentagonVertex`. -/
theorem regularPentagonSet_def : regularPentagonSet = Set.range regularPentagonVertex :=
  rfl

/-- `regularPentagonSet` is finite. -/
theorem regularPentagonSet_finite : regularPentagonSet.Finite :=
  (Polygon.regular 5 0 1 0).finite_vertexSet

/-- `regularPentagonSet` is a regular `5`-gon vertex set (`IsRegularPolygonVertexSet 5`). -/
theorem isRegularPolygonVertexSet_regularPentagonSet :
    EuclideanGeometry.IsRegularPolygonVertexSet 5 regularPentagonSet :=
  (EuclideanGeometry.isRegularPolygonVertexSet_iff_exists_regular (by decide)).mpr
    ⟨0, 1, 0, zero_lt_one, rfl⟩

/-- The regular pentagon `regularPentagonSet` has cardinality `5`. -/
theorem regularPentagonSet_ncard : regularPentagonSet.ncard = 5 :=
  EuclideanGeometry.ncard_vertexSet_regular (by decide) 0 zero_lt_one 0

/-- The origin `pt 0 0` does not belong to `regularPentagonSet`. -/
theorem pt_zero_notMem_regularPentagonSet : pt 0 0 ∉ regularPentagonSet := by
  rintro ⟨k, hk⟩
  have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) hk
  rw [norm_regularPentagonVertex_sq, norm_pt_sq] at h
  norm_num at h

/-- The set of `6` points consisting of the `5` vertices of the unit regular pentagon together
with its center `pt 0 0`. -/
noncomputable def regularPentagonWithCenterSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  insert (pt 0 0) regularPentagonSet

/-- Definitional unfolding of `regularPentagonWithCenterSet`. -/
theorem regularPentagonWithCenterSet_def :
    regularPentagonWithCenterSet = insert (pt 0 0) regularPentagonSet :=
  rfl

/-- `regularPentagonWithCenterSet` is finite. -/
theorem regularPentagonWithCenterSet_finite : regularPentagonWithCenterSet.Finite :=
  regularPentagonSet_finite.insert _

end Papers.arxiv_2412_05190
