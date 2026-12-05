module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, "Kemeny's constant and the
   Lemoine point of a simplex", arXiv:2405.20300, https://arxiv.org/abs/2405.20300. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Euclidean Simplex Centers, Distance Quadratic Forms, and the Lemoine Point

This module develops the Euclidean geometry of full-dimensional simplices indexed by a finite type
$X$ in a real inner product space $E$ via `AffineBasis X ℝ E`, together with canonical bridges to
`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d`, under standard Lean axioms:

- **Barycentric coordinates, simplex hulls, and facets**: unit-sum barycentric coordinate maps
  `baryCoords`, closed simplex hulls `simplexHull` and interior characterization by strictly
  positive coordinates, opposite facet hulls `facetHull`, opposite facet hyperplanes
  `facetHyperplane`, and distance monotonicity between facet hulls and facet hyperplanes.
- **Squared-distance quadratic form and centered Gram uniqueness**: the Fiedler--Cayley--Menger
  identity expressing $\|u_X\|^2$ for zero-sum weights and $\|a - q\|^2$ in terms of pairwise
  squared vertex distances $-\frac{1}{2} \sum_{x, y} d(b_x, b_y)^2 (\hat{a}_x - \hat{q}_x)
  (\hat{a}_y - \hat{q}_y)$, together with uniqueness of the centered vertex Gram matrix from
  pairwise squared edge lengths.
- **Circumcenter, circumradius, and Cayley--Menger coordinate equations**: existence and global
  uniqueness of `basisCircumcenter` and `basisCircumradius`, injectivity of the squared-distance
  matrix on nontrivial simplices, characterization of circumcenter barycentric coordinates by
  $\sum_y d(b_x, b_y)^2 \hat{\gamma}(y) = 2 R^2$, and the circumcenter power identity
  $R^2 - \|\gamma - q\|^2 = \frac{1}{2} \sum_{x, y} d(b_x, b_y)^2 \hat{q}(x) \hat{q}(y)$.
- **Geometric Lemoine point**: facet altitudes `facetHeight`, exact point-to-facet-hyperplane
  distance $|\hat{p}(x)| h_x$, unique minimization of total squared distance to the opposite facet
  hyperplanes by `basisLemoinePoint`, explicit inverse-squared-altitude barycentric coordinates,
  and strict interiority in `simplexHull`.
- **Reindexing and `Affine.Simplex` bridges**: invariance under vertex equivalences $X \simeq X'$
  and compatibility of `simplexToAffineBasis` and `simplexLemoinePoint` with
  `Affine.Simplex.circumcenter`, `Affine.Simplex.circumradius`, `Affine.Simplex.closedSimplex`,
  `Affine.Simplex.openSimplex`, and `Affine.Simplex.faceOpposite`.

## Main declarations

- `Papers.arxiv_2405_20300.baryCoords`, `Papers.arxiv_2405_20300.simplexHull`,
  `Papers.arxiv_2405_20300.facetHull`, `Papers.arxiv_2405_20300.facetHyperplane`
- `Papers.arxiv_2405_20300.norm_sum_smul_sq_eq_neg_half_sum_dist_sq`,
  `Papers.arxiv_2405_20300.dist_sq_eq_neg_half_sum_dist_sq`,
  `Papers.arxiv_2405_20300.basisCentroid`,
  `Papers.arxiv_2405_20300.inner_sub_basisCentroid_eq_of_dist_sq_eq`
- `Papers.arxiv_2405_20300.basisCircumsphere`, `Papers.arxiv_2405_20300.basisCircumcenter`,
  `Papers.arxiv_2405_20300.basisCircumradius`,
  `Papers.arxiv_2405_20300.sum_dist_sq_mul_baryCoords_basisCircumcenter`,
  `Papers.arxiv_2405_20300.eq_baryCoords_basisCircumcenter_iff_sum_dist_sq`,
  `Papers.arxiv_2405_20300.basisCircumradius_sq_sub_norm_basisCircumcenter_sub_sq`
- `Papers.arxiv_2405_20300.facetHeight`,
  `Papers.arxiv_2405_20300.infDist_facetHyperplane_eq_abs_baryCoords_mul_facetHeight`,
  `Papers.arxiv_2405_20300.existsUnique_min_sum_infDist_facetHyperplane_sq`,
  `Papers.arxiv_2405_20300.basisLemoinePoint`,
  `Papers.arxiv_2405_20300.baryCoords_basisLemoinePoint`,
  `Papers.arxiv_2405_20300.basisLemoinePoint_mem_interior_simplexHull`
- `Papers.arxiv_2405_20300.simplexToAffineBasis`,
  `Papers.arxiv_2405_20300.simplexLemoinePoint`

## Source correspondence

- `main.tex` (`arXiv:2405.20300`):
  - Section 3: Euclidean simplex realization, centered vertex
    Gram matrix, and `Affine.Simplex` / `AffineBasis` bridges.
  - Section 4:
    - Barycentric coordinates and simplex interiority (`baryCoords`, `simplexHull`,
      `mem_simplexHull_iff_baryCoords_nonneg`, `mem_interior_simplexHull_iff_baryCoords_pos`).
    - Point-to-facet distance:
      `facetHeight`, `infDist_facetHyperplane_eq_abs_baryCoords_mul_facetHeight`,
      `infDist_facetHyperplane_le_infDist_facetHull`.
    - Squared-distance quadratic form:
      `norm_sum_smul_sq_eq_neg_half_sum_dist_sq`, `dist_sq_eq_neg_half_sum_dist_sq`,
      `norm_sub_sq_eq_neg_half_sum_dist_sq`.
    - Circumcenter and Lemoine point characterizations:
      `basisCircumcenter`, `basisCircumradius`,
      `sum_dist_sq_mul_baryCoords_basisCircumcenter`,
      `eq_baryCoords_basisCircumcenter_iff_sum_dist_sq`,
      `existsUnique_min_sum_infDist_facetHyperplane_sq`, `basisLemoinePoint`,
      `baryCoords_basisLemoinePoint`, `basisLemoinePoint_mem_interior_simplexHull`.
    - Circumcenter quadratic power identity:
      `basisCircumradius_sq_sub_norm_basisCircumcenter_sub_sq`,
      `basisCircumradius_sq_sub_dist_basisCircumcenter_sq`.

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace Topology

namespace Papers.arxiv_2405_20300

/-! ### 1. Barycentric coordinates, simplex hull, and facets -/

section BaryCoordsAndHulls

variable {X X' E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any real inner product space admitting an affine basis indexed by a finite type is
finite-dimensional. -/
private theorem finiteDimensional_of_affineBasis [Finite X] (b : AffineBasis X ℝ E) :
    FiniteDimensional ℝ E := by
  cases nonempty_fintype X
  classical
  have : Nonempty X := b.nonempty
  exact Module.Finite.of_basis (b.basisOf (Classical.arbitrary X))

/-- If the index type of an affine basis is a subsingleton, then the ambient space is a
subsingleton. -/
private theorem subsingleton_space_of_subsingleton [Subsingleton X] (b : AffineBasis X ℝ E) :
    Subsingleton E := by
  have hrange : (Set.range b).Subsingleton := by
    rw [← Set.image_univ]
    exact Set.Subsingleton.image Set.subsingleton_of_subsingleton b
  exact AffineSubspace.subsingleton_of_subsingleton_span_eq_top hrange b.tot

/-- The barycentric coordinate tuple $\hat{p} \colon X \to \mathbb{R}$ of a point $p \in E$ with
respect to an affine basis $b$. -/
noncomputable def baryCoords (b : AffineBasis X ℝ E) (p : E) : X → ℝ :=
  fun x ↦ b.coord x p

/-- Definitional unfolding of `baryCoords`. -/
theorem baryCoords_def (b : AffineBasis X ℝ E) (p : E) :
    baryCoords b p = fun x ↦ b.coord x p := by
  rfl

/-- Evaluation of `baryCoords` at a vertex index $x \in X$ equals `b.coord x p`. -/
@[grind =]
theorem baryCoords_apply (b : AffineBasis X ℝ E) (p : E) (x : X) :
    baryCoords b p x = b.coord x p := by
  rfl

/-- Every barycentric coordinate functional `fun p ↦ baryCoords b p x` is continuous on $E$ when
$X$ is finite. -/
private theorem continuous_baryCoords_eval [Finite X] (b : AffineBasis X ℝ E) (x : X) :
    Continuous (fun p : E ↦ baryCoords b p x) := by
  have : FiniteDimensional ℝ E := finiteDimensional_of_affineBasis b
  have hlin : Continuous (b.coord x).linear :=
    LinearMap.continuous_of_finiteDimensional (b.coord x).linear
  have hdecomp : (fun p : E ↦ baryCoords b p x) =
      fun p : E ↦ (b.coord x).linear (p - b x) + b.coord x (b x) := by
    ext p
    simpa [baryCoords, vsub_eq_sub, vadd_eq_add] using
      (b.coord x).map_vadd (b x) (p - b x)
  rw [hdecomp]
  exact (hlin.comp (continuous_id.sub continuous_const)).add continuous_const

/-- The barycentric coordinates of any point $p \in E$ sum to $1$. -/
@[simp, grind =]
theorem sum_baryCoords [Fintype X] (b : AffineBasis X ℝ E) (p : E) :
    ∑ x : X, baryCoords b p x = 1 :=
  b.sum_coord_apply_eq_one p

/-- Any point $p \in E$ is recovered as the barycentric linear combination of the vertices of $b$.
-/
@[simp]
theorem sum_baryCoords_smul [Fintype X] (b : AffineBasis X ℝ E) (p : E) :
    ∑ x : X, baryCoords b p x • b x = p :=
  b.linear_combination_coord_eq_self p

/-- The $x$-th barycentric coordinate of vertex $b(x)$ is $1$. -/
@[simp, grind =]
theorem baryCoords_vertex_self (b : AffineBasis X ℝ E) (x : X) :
    baryCoords b (b x) x = 1 :=
  b.coord_apply_eq x

/-- For distinct indices $x \neq y$, the $y$-th barycentric coordinate of vertex $b(x)$ is $0$. -/
theorem baryCoords_vertex_of_ne (b : AffineBasis X ℝ E) {x y : X} (h : x ≠ y) :
    baryCoords b (b x) y = 0 :=
  b.coord_apply_ne h.symm

/-- Kronecker-delta formula for the barycentric coordinates of a vertex $b(x)$. -/
theorem baryCoords_vertex [DecidableEq X] (b : AffineBasis X ℝ E) (x y : X) :
    baryCoords b (b x) y = if x = y then 1 else 0 := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · simp [h, baryCoords_vertex_of_ne b h]

/-- Uniqueness characterization of `baryCoords`: a weight function $w \colon X \to \mathbb{R}$
sums to $1$ and combines the vertices of $b$ to $p$ if and only if $w = \mathrm{baryCoords}\,b\,p$.
-/
theorem eq_baryCoords_iff [Fintype X] (b : AffineBasis X ℝ E) {p : E} {w : X → ℝ} :
    (∑ x : X, w x = 1 ∧ ∑ x : X, w x • b x = p) ↔ w = baryCoords b p := by
  refine ⟨fun ⟨hw, hp⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hp
    ext x
    have hcomb : ∑ y : X, w y • b y = Finset.univ.affineCombination ℝ b w :=
      (Finset.univ.affineCombination_eq_linear_combination b w hw).symm
    rw [baryCoords_apply, hcomb, b.coord_apply_combination_of_mem (Finset.mem_univ x) hw]
  · subst h
    exact ⟨sum_baryCoords b p, sum_baryCoords_smul b p⟩

/-- Difference of barycentric coordinates expressed via the linear part of `b.coord x`. -/
theorem baryCoords_sub (b : AffineBasis X ℝ E) (a q : E) (x : X) :
    baryCoords b a x - baryCoords b q x = (b.coord x).linear (a - q) := by
  simpa [baryCoords, vsub_eq_sub] using ((b.coord x).linear_apply_vsub a q).symm

/-- The coordinate difference $\hat{a} - \hat{q}$ between any two points has zero sum. -/
theorem sum_baryCoords_sub [Fintype X] (b : AffineBasis X ℝ E) (a q : E) :
    ∑ x : X, (baryCoords b a x - baryCoords b q x) = 0 := by
  rw [Finset.sum_sub_distrib, sum_baryCoords, sum_baryCoords, sub_self]

/-- The displacement $a - q$ between two points is the linear combination of the vertices weighted
by $\hat{a} - \hat{q}$. -/
theorem sum_baryCoords_sub_smul [Fintype X] (b : AffineBasis X ℝ E) (a q : E) :
    ∑ x : X, (baryCoords b a x - baryCoords b q x) • b x = a - q := by
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, sum_baryCoords_smul, sum_baryCoords_smul]

/-- The closed simplex hull $\mathrm{conv}(\mathrm{range}\,b) \subseteq E$ of an affine basis $b$.
-/
def simplexHull (b : AffineBasis X ℝ E) : Set E :=
  convexHull ℝ (Set.range b)

/-- Definitional unfolding of `simplexHull`. -/
theorem simplexHull_def (b : AffineBasis X ℝ E) :
    simplexHull b = convexHull ℝ (Set.range b) := by
  rfl

/-- Every vertex $b(x)$ belongs to `simplexHull b`. -/
@[simp, grind ←]
theorem vertex_mem_simplexHull (b : AffineBasis X ℝ E) (x : X) :
    b x ∈ simplexHull b :=
  subset_convexHull ℝ _ (Set.mem_range_self x)

/-- A point $p \in E$ belongs to the closed simplex `simplexHull b` if and only if all of its
barycentric coordinates are nonnegative. -/
theorem mem_simplexHull_iff_baryCoords_nonneg [Finite X] (b : AffineBasis X ℝ E) {p : E} :
    p ∈ simplexHull b ↔ ∀ x : X, 0 ≤ baryCoords b p x := by
  cases nonempty_fintype X
  refine ⟨fun hp ↦ ?_, fun hnonneg ↦ ?_⟩
  · have hconv : Convex ℝ {q : E | ∀ x : X, 0 ≤ baryCoords b q x} := by
      have hset : {q : E | ∀ x : X, 0 ≤ baryCoords b q x} =
          ⋂ x : X, (b.coord x) ⁻¹' Set.Ici (0 : ℝ) := by
        ext q
        simp [baryCoords]
      rw [hset]
      exact convex_iInter fun x ↦ (convex_Ici 0).affine_preimage (b.coord x)
    have hsub : Set.range b ⊆ {q : E | ∀ x : X, 0 ≤ baryCoords b q x} := by
      rintro _ ⟨y, rfl⟩ x
      classical
      rw [baryCoords_vertex]
      split_ifs <;> norm_num
    exact convexHull_min hsub hconv hp
  · rw [← sum_baryCoords_smul b p]
    exact (convex_convexHull ℝ (Set.range b)).sum_mem
      (fun x _ ↦ hnonneg x) (sum_baryCoords b p)
      (fun x _ ↦ subset_convexHull ℝ _ (Set.mem_range_self x))

/-- A point $p \in E$ lies in the topological interior of `simplexHull b` if and only if all of its
barycentric coordinates are strictly positive. -/
theorem mem_interior_simplexHull_iff_baryCoords_pos [Finite X] (b : AffineBasis X ℝ E) {p : E} :
    p ∈ interior (simplexHull b) ↔ ∀ x : X, 0 < baryCoords b p x := by
  refine ⟨fun hp x ↦ ?_, fun hpos ↦ ?_⟩
  · rcases subsingleton_or_nontrivial X with hsub | hnontriv
    · have h1 : baryCoords b p x = 1 := by simp [baryCoords]
      linarith
    · obtain ⟨y, hyx⟩ := exists_ne x
      let g : ℝ → E := fun t ↦ t • (b y - b x) + p
      have hg_cont : Continuous g := by fun_prop
      have hg0 : (0 : ℝ) ∈ g ⁻¹' interior (simplexHull b) := by
        simpa [g] using hp
      have hnhds : g ⁻¹' interior (simplexHull b) ∈ 𝓝 (0 : ℝ) :=
        (isOpen_interior.preimage hg_cont).mem_nhds hg0
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        linarith
      have hgt : g (ε / 2) ∈ simplexHull b := interior_subset (hball ht_mem)
      have hcoord_nonneg : 0 ≤ baryCoords b (g (ε / 2)) x :=
        (mem_simplexHull_iff_baryCoords_nonneg b).mp hgt x
      have hcoord_eq : baryCoords b (g (ε / 2)) x = baryCoords b p x - ε / 2 := by
        have hvadd : g (ε / 2) = (ε / 2) • (b y -ᵥ b x) +ᵥ p := by
          simp [g, vsub_eq_sub, vadd_eq_add]
        rw [baryCoords_apply, hvadd, (b.coord x).map_vadd, map_smul,
          AffineMap.linear_apply_vsub, b.coord_apply_ne hyx.symm, b.coord_apply_eq]
        simp [baryCoords, vsub_eq_sub, vadd_eq_add]
        ring
      linarith
  · let U : Set E := ⋂ x : X, {q : E | 0 < baryCoords b q x}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun x ↦ isOpen_Ioi.preimage (continuous_baryCoords_eval b x)
    have hU_sub : U ⊆ simplexHull b := fun q hq ↦
      (mem_simplexHull_iff_baryCoords_nonneg b).mpr fun x ↦ (Set.mem_iInter.mp hq x).le
    exact interior_maximal hU_sub hU_open (Set.mem_iInter.mpr hpos)

/-- The closed facet hull $\mathrm{conv}\{b(y) : y \neq x\}$ opposite vertex $x$. -/
def facetHull (b : AffineBasis X ℝ E) (x : X) : Set E :=
  convexHull ℝ (b '' {x}ᶜ)

/-- Definitional unfolding of `facetHull`. -/
theorem facetHull_def (b : AffineBasis X ℝ E) (x : X) :
    facetHull b x = convexHull ℝ (b '' {x}ᶜ) := by
  rfl

/-- The affine hyperplane spanned by the vertices opposite vertex $x$. -/
def facetHyperplane (b : AffineBasis X ℝ E) (x : X) : AffineSubspace ℝ E :=
  affineSpan ℝ (b '' {x}ᶜ)

/-- Definitional unfolding of `facetHyperplane`. -/
theorem facetHyperplane_def (b : AffineBasis X ℝ E) (x : X) :
    facetHyperplane b x = affineSpan ℝ (b '' {x}ᶜ) := by
  rfl

/-- Every opposite facet hull is contained in its supporting facet hyperplane. -/
theorem facetHull_subset_facetHyperplane (b : AffineBasis X ℝ E) (x : X) :
    facetHull b x ⊆ (facetHyperplane b x : Set E) :=
  convexHull_min (subset_affineSpan ℝ (b '' {x}ᶜ)) (facetHyperplane b x).convex

/-- On a nontrivial index set, every opposite facet hull is nonempty. -/
theorem facetHull_nonempty [Nontrivial X] (b : AffineBasis X ℝ E) (x : X) :
    (facetHull b x).Nonempty := by
  obtain ⟨y, hy⟩ := exists_ne x
  exact ⟨b y, subset_convexHull ℝ _ ⟨y, hy, rfl⟩⟩

/-- On a nontrivial index set, every opposite facet hyperplane is nonempty. -/
theorem facetHyperplane_nonempty [Nontrivial X] (b : AffineBasis X ℝ E) (x : X) :
    (facetHyperplane b x : Set E).Nonempty :=
  (facetHull_nonempty b x).mono (facetHull_subset_facetHyperplane b x)

/-- Vertex $b(x)$ never lies in the opposite facet hyperplane `facetHyperplane b x`. -/
theorem vertex_notMem_facetHyperplane (b : AffineBasis X ℝ E) (x : X) :
    b x ∉ facetHyperplane b x := by
  rw [facetHyperplane_def, b.ind.mem_affineSpan_iff]
  simp

/-- The distance from any point $p \in E$ to the opposite facet hyperplane is at most its distance
to the opposite facet hull. -/
theorem infDist_facetHyperplane_le_infDist_facetHull [Nontrivial X] (b : AffineBasis X ℝ E)
    (x : X) (p : E) :
    Metric.infDist p (facetHyperplane b x : Set E) ≤ Metric.infDist p (facetHull b x) :=
  Metric.infDist_le_infDist_of_subset (facetHull_subset_facetHyperplane b x)
    (facetHull_nonempty b x)

end BaryCoordsAndHulls

/-! ### 2. Squared-distance quadratic form and centered Gram uniqueness -/

section DistanceQuadraticForm

variable {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For any zero-sum weight vector $u \colon X \to \mathbb{R}$, the squared Euclidean norm of
$\sum_x u_x b(x)$ equals $-\frac{1}{2} \sum_{x, y} d(b(x), b(y))^2 u_x u_y$. -/
theorem norm_sum_smul_sq_eq_neg_half_sum_dist_sq (b : AffineBasis X ℝ E) {u : X → ℝ}
    (hu : ∑ x : X, u x = 0) :
    ‖∑ x : X, u x • b x‖ ^ 2 =
      -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X, dist (b x) (b y) ^ 2 * u x * u y := by
  have hnorm : ‖∑ x : X, u x • b x‖ ^ 2 =
      ∑ x : X, ∑ y : X, u x * u y * ⟪b x, b y⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hdist : ∀ x y : X, dist (b x) (b y) ^ 2 * u x * u y =
      ‖b x‖ ^ 2 * u x * u y + ‖b y‖ ^ 2 * u x * u y - 2 * (u x * u y * ⟪b x, b y⟫) := by
    intro x y
    rw [dist_eq_norm, norm_sub_sq_real]
    ring
  simp_rw [hdist, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ x : X, ∑ y : X, ‖b x‖ ^ 2 * u x * u y) = 0 := by
    have : (∑ x : X, ∑ y : X, ‖b x‖ ^ 2 * u x * u y) =
        (∑ x : X, ‖b x‖ ^ 2 * u x) * ∑ y : X, u y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    rw [this, hu, mul_zero]
  have h2 : (∑ x : X, ∑ y : X, ‖b y‖ ^ 2 * u x * u y) = 0 := by
    have : (∑ x : X, ∑ y : X, ‖b y‖ ^ 2 * u x * u y) =
        (∑ x : X, u x) * ∑ y : X, ‖b y‖ ^ 2 * u y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [this, hu, zero_mul]
  have h3 : (∑ x : X, ∑ y : X, 2 * (u x * u y * ⟪b x, b y⟫)) =
      2 * ∑ x : X, ∑ y : X, u x * u y * ⟪b x, b y⟫ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1, h2, h3, hnorm]
  ring

/-- Squared norm $\|a - q\|^2$ between two points expressed as a quadratic form in their
barycentric coordinate differences weighted by squared vertex distances. -/
theorem norm_sub_sq_eq_neg_half_sum_dist_sq (b : AffineBasis X ℝ E) (a q : E) :
    ‖a - q‖ ^ 2 = -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
      dist (b x) (b y) ^ 2 * (baryCoords b a x - baryCoords b q x) *
        (baryCoords b a y - baryCoords b q y) := by
  rw [← sum_baryCoords_sub_smul b a q]
  exact norm_sum_smul_sq_eq_neg_half_sum_dist_sq b (sum_baryCoords_sub b a q)

/-- Squared Euclidean distance $d(a, q)^2$ between two points expressed as a quadratic form in
their barycentric coordinate differences weighted by squared vertex distances. -/
theorem dist_sq_eq_neg_half_sum_dist_sq (b : AffineBasis X ℝ E) (a q : E) :
    dist a q ^ 2 = -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
      dist (b x) (b y) ^ 2 * (baryCoords b a x - baryCoords b q x) *
        (baryCoords b a y - baryCoords b q y) := by
  rw [dist_eq_norm]
  exact norm_sub_sq_eq_neg_half_sum_dist_sq b a q

/-- The geometric centroid $|X|^{-1} \sum_{z \in X} b(z)$ of the vertices of an affine basis $b$.
-/
noncomputable def basisCentroid (b : AffineBasis X ℝ E) : E :=
  (Fintype.card X : ℝ)⁻¹ • ∑ z : X, b z

/-- Definitional unfolding of `basisCentroid`. -/
theorem basisCentroid_def (b : AffineBasis X ℝ E) :
    basisCentroid b = (Fintype.card X : ℝ)⁻¹ • ∑ z : X, b z := by
  rfl

/-- Shifting the vertices of $b$ by `basisCentroid b` produces a zero-sum family of vectors. -/
theorem sum_sub_basisCentroid_eq_zero (b : AffineBasis X ℝ E) :
    ∑ x : X, (b x - basisCentroid b) = 0 := by
  have : Nonempty X := b.nonempty
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, basisCentroid_def, smul_inv_smul₀ hcard, sub_self]

/-- Each barycentric coordinate of `basisCentroid b` equals $|X|^{-1}$. -/
@[simp, grind =]
theorem baryCoords_basisCentroid (b : AffineBasis X ℝ E) (x : X) :
    baryCoords b (basisCentroid b) x = (Fintype.card X : ℝ)⁻¹ := by
  have : Nonempty X := b.nonempty
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : (∑ _z : X, (Fintype.card X : ℝ)⁻¹) = 1 ∧
      (∑ z : X, (Fintype.card X : ℝ)⁻¹ • b z) = basisCentroid b := by
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]
    · rw [← Finset.smul_sum, basisCentroid_def]
  exact congr_fun ((eq_baryCoords_iff b).mp hw).symm x

/-- Polarization formula recovering the inner products of any zero-sum family of vectors solely
from its pairwise squared distances. -/
private theorem inner_eq_of_sum_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Nonempty X] {u : X → F} (hu : ∑ z : X, u z = 0) (x y : X) :
    ⟪u x, u y⟫ = (1 / 2 : ℝ) *
      ((Fintype.card X : ℝ)⁻¹ * (∑ z : X, ‖u x - u z‖ ^ 2) +
        (Fintype.card X : ℝ)⁻¹ * (∑ z : X, ‖u y - u z‖ ^ 2) -
        (Fintype.card X : ℝ)⁻¹ ^ 2 * (∑ z : X, ∑ w : X, ‖u z - u w‖ ^ 2) -
        ‖u x - u y‖ ^ 2) := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow : ∀ a : X, (∑ z : X, ‖u a - u z‖ ^ 2) =
      (Fintype.card X : ℝ) * ‖u a‖ ^ 2 + ∑ z : X, ‖u z‖ ^ 2 := by
    intro a
    have hinner0 : (∑ z : X, ⟪u a, u z⟫) = 0 := by
      rw [← inner_sum, hu, inner_zero_right]
    have hexp : ∀ z : X, ‖u a - u z‖ ^ 2 = ‖u a‖ ^ 2 - 2 * ⟪u a, u z⟫ + ‖u z‖ ^ 2 :=
      fun z ↦ norm_sub_sq_real (u a) (u z)
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hinner0,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have htot : (∑ z : X, ‖u z‖ ^ 2) =
      (2 : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ * ∑ z : X, ∑ w : X, ‖u z - u w‖ ^ 2 := by
    have hsum2 : (∑ z : X, ∑ w : X, ‖u z - u w‖ ^ 2) =
        (2 * (Fintype.card X : ℝ)) * ∑ z : X, ‖u z‖ ^ 2 := by
      simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    have h2n : (2 : ℝ) * (Fintype.card X : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hn
    have hinv : (∑ z : X, ‖u z‖ ^ 2) =
        (2 * (Fintype.card X : ℝ))⁻¹ * ∑ z : X, ∑ w : X, ‖u z - u w‖ ^ 2 :=
      (eq_inv_mul_iff_mul_eq₀ h2n).mpr hsum2.symm
    rw [hinv, mul_inv, mul_comm (2 : ℝ)⁻¹]
  have hnorm : ∀ a : X, ‖u a‖ ^ 2 =
      (Fintype.card X : ℝ)⁻¹ * ((∑ z : X, ‖u a - u z‖ ^ 2) - ∑ z : X, ‖u z‖ ^ 2) := by
    intro a
    refine (eq_inv_mul_iff_mul_eq₀ hn).mpr ?_
    linarith [hrow a]
  have hpol : ⟪u x, u y⟫ = (1 / 2 : ℝ) * (‖u x‖ ^ 2 + ‖u y‖ ^ 2 - ‖u x - u y‖ ^ 2) := by
    linarith [norm_sub_sq_real (u x) (u y)]
  rw [hpol, hnorm x, hnorm y, htot]
  ring

/-- Centered Gram uniqueness: if a zero-sum family $v \colon X \to F$ in any real inner product
space $F$ has the same pairwise squared distances $\|v_x - v_y\|^2 = d(b(x), b(y))^2$ as an affine
basis $b$, then $\langle b(x) - \overline{b}, b(y) - \overline{b}\rangle = \langle v_x, v_y\rangle$
for all $x, y \in X$. -/
theorem inner_sub_basisCentroid_eq_of_dist_sq_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : AffineBasis X ℝ E) {v : X → F}
    (hv : ∑ z : X, v z = 0) (hd : ∀ x y : X, dist (b x) (b y) ^ 2 = ‖v x - v y‖ ^ 2)
    (x y : X) :
    ⟪b x - basisCentroid b, b y - basisCentroid b⟫ = ⟪v x, v y⟫ := by
  have : Nonempty X := b.nonempty
  have hd' : ∀ z w : X, ‖(b z - basisCentroid b) - (b w - basisCentroid b)‖ ^ 2 =
      ‖v z - v w‖ ^ 2 := by
    intro z w
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hd]
  rw [inner_eq_of_sum_eq_zero (sum_sub_basisCentroid_eq_zero b) x y,
    inner_eq_of_sum_eq_zero hv x y]
  simp_rw [hd']

end DistanceQuadraticForm

/-! ### 3. Circumcenter, circumradius, and Cayley--Menger coordinate equations -/

section Circumcenter

variable {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unique circumscribed sphere passing through all vertices of an affine basis $b$. -/
noncomputable def basisCircumsphere (b : AffineBasis X ℝ E) : EuclideanGeometry.Sphere E :=
  (have : Nonempty X := b.nonempty; b.ind.existsUnique_dist_eq).choose

/-- Definitional unfolding of `basisCircumsphere`. -/
theorem basisCircumsphere_def (b : AffineBasis X ℝ E) :
    basisCircumsphere b =
      (have : Nonempty X := b.nonempty; b.ind.existsUnique_dist_eq).choose := by
  rfl

/-- The circumcenter $\gamma \in E$ of an affine basis $b$. -/
noncomputable def basisCircumcenter (b : AffineBasis X ℝ E) : E :=
  (basisCircumsphere b).center

/-- Definitional unfolding of `basisCircumcenter`. -/
theorem basisCircumcenter_def (b : AffineBasis X ℝ E) :
    basisCircumcenter b = (basisCircumsphere b).center := by
  rfl

/-- The circumradius $R \in \mathbb{R}$ of an affine basis $b$. -/
noncomputable def basisCircumradius (b : AffineBasis X ℝ E) : ℝ :=
  (basisCircumsphere b).radius

/-- Definitional unfolding of `basisCircumradius`. -/
theorem basisCircumradius_def (b : AffineBasis X ℝ E) :
    basisCircumradius b = (basisCircumsphere b).radius := by
  rfl

/-- The center of `basisCircumsphere b` is `basisCircumcenter b`. -/
@[simp, grind =]
theorem basisCircumsphere_center (b : AffineBasis X ℝ E) :
    (basisCircumsphere b).center = basisCircumcenter b := by
  rfl

/-- The radius of `basisCircumsphere b` is `basisCircumradius b`. -/
@[simp, grind =]
theorem basisCircumsphere_radius (b : AffineBasis X ℝ E) :
    (basisCircumsphere b).radius = basisCircumradius b := by
  rfl

private theorem basisCircumsphere_spec (b : AffineBasis X ℝ E) :
    ((basisCircumsphere b).center ∈ affineSpan ℝ (Set.range b) ∧
        Set.range b ⊆ (basisCircumsphere b : Set E)) ∧
      ∀ cs : EuclideanGeometry.Sphere E,
        cs.center ∈ affineSpan ℝ (Set.range b) ∧ Set.range b ⊆ (cs : Set E) →
          cs = basisCircumsphere b := by
  have : Nonempty X := b.nonempty
  exact b.ind.existsUnique_dist_eq.choose_spec

/-- Every vertex $b(x)$ has distance `basisCircumradius b` from `basisCircumcenter b`. -/
@[simp, grind =]
theorem dist_vertex_basisCircumcenter (b : AffineBasis X ℝ E) (x : X) :
    dist (b x) (basisCircumcenter b) = basisCircumradius b :=
  EuclideanGeometry.dist_of_mem_subset_sphere (Set.mem_range_self x)
    (basisCircumsphere_spec b).1.2

/-- Symmetric form of `dist_vertex_basisCircumcenter`. -/
@[simp, grind =]
theorem dist_basisCircumcenter_vertex (b : AffineBasis X ℝ E) (x : X) :
    dist (basisCircumcenter b) (b x) = basisCircumradius b := by
  rw [dist_comm, dist_vertex_basisCircumcenter]

/-- Every vertex $b(x)$ satisfies $\|b(x) - \gamma\| = R$. -/
@[simp, grind =]
theorem norm_vertex_sub_basisCircumcenter (b : AffineBasis X ℝ E) (x : X) :
    ‖b x - basisCircumcenter b‖ = basisCircumradius b := by
  rw [← dist_eq_norm, dist_vertex_basisCircumcenter]

/-- Symmetric norm form $\|\gamma - b(x)\| = R$. -/
@[simp, grind =]
theorem norm_basisCircumcenter_sub_vertex (b : AffineBasis X ℝ E) (x : X) :
    ‖basisCircumcenter b - b x‖ = basisCircumradius b := by
  rw [← dist_eq_norm, dist_basisCircumcenter_vertex]

/-- The circumradius of any affine basis is nonnegative. -/
theorem basisCircumradius_nonneg (b : AffineBasis X ℝ E) :
    0 ≤ basisCircumradius b := by
  have x := b.nonempty.some
  exact dist_vertex_basisCircumcenter b x ▸ dist_nonneg

/-- On a nontrivial index set ($|X| \ge 2$), the circumradius of an affine basis is strictly
positive. -/
theorem basisCircumradius_pos [Nontrivial X] (b : AffineBasis X ℝ E) :
    0 < basisCircumradius b := by
  refine lt_of_le_of_ne (basisCircumradius_nonneg b) ?_
  intro h0
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hx : dist (b x) (basisCircumcenter b) = 0 := by
    rw [dist_vertex_basisCircumcenter, ← h0]
  have hy : dist (b y) (basisCircumcenter b) = 0 := by
    rw [dist_vertex_basisCircumcenter, ← h0]
  exact hxy (b.ind.injective ((dist_eq_zero.mp hx).trans (dist_eq_zero.mp hy).symm))

/-- Global uniqueness of the circumcenter in $E$: if all vertices of $b$ lie at equal distance $r$
from $p \in E$, then $p = \mathrm{basisCircumcenter}\,b$. -/
theorem eq_basisCircumcenter_of_dist_eq (b : AffineBasis X ℝ E) {p : E} {r : ℝ}
    (hr : ∀ x : X, dist (b x) p = r) :
    p = basisCircumcenter b := by
  have hp : p ∈ affineSpan ℝ (Set.range b) := by
    rw [b.tot]
    exact AffineSubspace.mem_top ℝ E p
  have hsub : Set.range b ⊆ (⟨p, r⟩ : EuclideanGeometry.Sphere E) := by
    rintro _ ⟨x, rfl⟩
    exact hr x
  have hcs := (basisCircumsphere_spec b).2 ⟨p, r⟩ ⟨hp, hsub⟩
  exact congrArg EuclideanGeometry.Sphere.center hcs

/-- Global uniqueness of the circumradius in $E$: if all vertices of $b$ lie at equal distance $r$
from $p \in E$, then $r = \mathrm{basisCircumradius}\,b$. -/
theorem eq_basisCircumradius_of_dist_eq (b : AffineBasis X ℝ E) {p : E} {r : ℝ}
    (hr : ∀ x : X, dist (b x) p = r) :
    r = basisCircumradius b := by
  have hp : p ∈ affineSpan ℝ (Set.range b) := by
    rw [b.tot]
    exact AffineSubspace.mem_top ℝ E p
  have hsub : Set.range b ⊆ (⟨p, r⟩ : EuclideanGeometry.Sphere E) := by
    rintro _ ⟨x, rfl⟩
    exact hr x
  have hcs := (basisCircumsphere_spec b).2 ⟨p, r⟩ ⟨hp, hsub⟩
  exact congrArg EuclideanGeometry.Sphere.radius hcs

omit [Fintype X] in
/-- There exists a unique pair $(\gamma, R) \in E \times \mathbb{R}$ such that every vertex of $b$
lies at distance $R$ from $\gamma$. -/
theorem existsUnique_circumcenter_circumradius [Finite X] (b : AffineBasis X ℝ E) :
    ∃! pr : E × ℝ, ∀ x : X, dist (b x) pr.1 = pr.2 := by
  cases nonempty_fintype X
  refine ⟨⟨basisCircumcenter b, basisCircumradius b⟩, dist_vertex_basisCircumcenter b, ?_⟩
  rintro ⟨p, r⟩ hr
  exact Prod.ext (eq_basisCircumcenter_of_dist_eq b hr) (eq_basisCircumradius_of_dist_eq b hr)

/-- Cayley--Menger coordinate equations for the circumcenter: for every vertex index $x \in X$,
$\sum_{y \in X} d(b(x), b(y))^2 \hat{\gamma}(y) = 2 R^2$. -/
theorem sum_dist_sq_mul_baryCoords_basisCircumcenter (b : AffineBasis X ℝ E) (x : X) :
    ∑ y : X, dist (b x) (b y) ^ 2 * baryCoords b (basisCircumcenter b) y =
      2 * basisCircumradius b ^ 2 := by
  classical
  let γ := basisCircumcenter b
  let R := basisCircumradius b
  set S : ℝ := ∑ z : X, ∑ y : X, dist (b z) (b y) ^ 2 * baryCoords b γ z * baryCoords b γ y
  have hrow : ∀ a : X, ∑ y : X, dist (b a) (b y) ^ 2 * baryCoords b γ y =
      R ^ 2 + (1 / 2 : ℝ) * S := by
    intro a
    have hq := dist_sq_eq_neg_half_sum_dist_sq b (b a) γ
    rw [dist_vertex_basisCircumcenter] at hq
    have hexp : ∀ z y : X,
        dist (b z) (b y) ^ 2 * (baryCoords b (b a) z - baryCoords b γ z) *
            (baryCoords b (b a) y - baryCoords b γ y) =
          dist (b z) (b y) ^ 2 * baryCoords b (b a) z * baryCoords b (b a) y -
            dist (b z) (b y) ^ 2 * baryCoords b (b a) z * baryCoords b γ y -
            dist (b z) (b y) ^ 2 * baryCoords b γ z * baryCoords b (b a) y +
            dist (b z) (b y) ^ 2 * baryCoords b γ z * baryCoords b γ y := by
      intro z y
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hq
    have h00 : (∑ z : X, ∑ y : X,
        dist (b z) (b y) ^ 2 * baryCoords b (b a) z * baryCoords b (b a) y) = 0 := by
      simp_rw [baryCoords_vertex]
      simp
    have h10 : (∑ z : X, ∑ y : X,
        dist (b z) (b y) ^ 2 * baryCoords b (b a) z * baryCoords b γ y) =
        ∑ y : X, dist (b a) (b y) ^ 2 * baryCoords b γ y := by
      simp_rw [baryCoords_vertex]
      simp
    have h01 : (∑ z : X, ∑ y : X,
        dist (b z) (b y) ^ 2 * baryCoords b γ z * baryCoords b (b a) y) =
        ∑ y : X, dist (b a) (b y) ^ 2 * baryCoords b γ y := by
      simp_rw [baryCoords_vertex]
      simp [dist_comm]
    rw [h00, h10, h01] at hq
    linarith
  have hS : S = 2 * R ^ 2 := by
    have hsum : S = ∑ a : X, baryCoords b γ a *
        (∑ y : X, dist (b a) (b y) ^ 2 * baryCoords b γ y) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hrow, ← Finset.sum_mul, sum_baryCoords, one_mul] at hsum
    linarith
  rw [hrow x, hS]
  ring

/-- Quadratic form evaluation of the squared-distance matrix at the circumcenter coordinates:
$\sum_{x, y \in X} d(b(x), b(y))^2 \hat{\gamma}(x) \hat{\gamma}(y) = 2 R^2$. -/
theorem sum_sum_dist_sq_mul_baryCoords_basisCircumcenter (b : AffineBasis X ℝ E) :
    ∑ x : X, ∑ y : X, dist (b x) (b y) ^ 2 *
      baryCoords b (basisCircumcenter b) x * baryCoords b (basisCircumcenter b) y =
      2 * basisCircumradius b ^ 2 := by
  have h : ∀ x : X, (∑ y : X, dist (b x) (b y) ^ 2 *
      baryCoords b (basisCircumcenter b) x * baryCoords b (basisCircumcenter b) y) =
      baryCoords b (basisCircumcenter b) x * (2 * basisCircumradius b ^ 2) := by
    intro x
    rw [← sum_dist_sq_mul_baryCoords_basisCircumcenter b x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [h, ← Finset.sum_mul, sum_baryCoords, one_mul]

/-- Nonsingularity of the Euclidean squared-distance matrix of a nontrivial simplex: if
$\sum_{y \in X} d(b(x), b(y))^2 u_y = 0$ for all $x \in X$, then $u = 0$. -/
theorem eq_zero_of_forall_sum_dist_sq_mul_eq_zero [Nontrivial X] (b : AffineBasis X ℝ E)
    {u : X → ℝ} (hu : ∀ x : X, ∑ y : X, dist (b x) (b y) ^ 2 * u y = 0) :
    u = 0 := by
  have hR : 0 < basisCircumradius b := basisCircumradius_pos b
  have h2R : 2 * basisCircumradius b ^ 2 ≠ 0 := by positivity
  have hu_sum : ∑ y : X, u y = 0 := by
    have h0 : ∑ x : X, baryCoords b (basisCircumcenter b) x *
        (∑ y : X, dist (b x) (b y) ^ 2 * u y) = 0 := by
      simp_rw [hu, mul_zero, Finset.sum_const_zero]
    have hswap : (∑ x : X, baryCoords b (basisCircumcenter b) x *
        (∑ y : X, dist (b x) (b y) ^ 2 * u y)) =
        (2 * basisCircumradius b ^ 2) * ∑ y : X, u y := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ y : X,
          (∑ x : X, baryCoords b (basisCircumcenter b) x * (dist (b x) (b y) ^ 2 * u y)) =
            (∑ x : X, dist (b y) (b x) ^ 2 * baryCoords b (basisCircumcenter b) x) * u y := by
        intro y
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [dist_comm]
        ring
      simp_rw [hinner, sum_dist_sq_mul_baryCoords_basisCircumcenter]
    rw [hswap] at h0
    exact (mul_eq_zero.mp h0).resolve_left h2R
  have hvec0 : ∑ x : X, u x • b x = 0 := by
    have hsq := norm_sum_smul_sq_eq_neg_half_sum_dist_sq b hu_sum
    have hquad0 : (∑ x : X, ∑ y : X, dist (b x) (b y) ^ 2 * u x * u y) = 0 := by
      have hrow : ∀ x : X, (∑ y : X, dist (b x) (b y) ^ 2 * u x * u y) =
          u x * ∑ y : X, dist (b x) (b y) ^ 2 * u y := by
        intro x
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [hrow, hu, mul_zero, Finset.sum_const_zero]
    rw [hquad0, mul_zero, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hsq
  have heq : (fun x : X ↦ baryCoords b 0 x + u x) = baryCoords b 0 := by
    refine (eq_baryCoords_iff b).mp ⟨?_, ?_⟩
    · rw [Finset.sum_add_distrib, sum_baryCoords, hu_sum, add_zero]
    · simp_rw [add_smul]
      rw [Finset.sum_add_distrib, sum_baryCoords_smul, hvec0, add_zero]
  ext x
  simp only [Pi.zero_apply]
  have hx : baryCoords b 0 x + u x = baryCoords b 0 x := congr_fun heq x
  linarith

/-- On a nontrivial simplex, the linear system $\sum_{y \in X} d(b(x), b(y))^2 w_y = 2 R^2$
uniquely characterizes the barycentric coordinates of the circumcenter. -/
theorem eq_baryCoords_basisCircumcenter_iff_sum_dist_sq [Nontrivial X] (b : AffineBasis X ℝ E)
    {w : X → ℝ} :
    (∀ x : X, ∑ y : X, dist (b x) (b y) ^ 2 * w y = 2 * basisCircumradius b ^ 2) ↔
      w = baryCoords b (basisCircumcenter b) := by
  refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
  · have hdiff : (fun y : X ↦ w y - baryCoords b (basisCircumcenter b) y) = 0 := by
      refine eq_zero_of_forall_sum_dist_sq_mul_eq_zero b fun x ↦ ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib, hw x,
        sum_dist_sq_mul_baryCoords_basisCircumcenter b x, sub_self]
    ext y
    have hy : w y - baryCoords b (basisCircumcenter b) y = 0 := congr_fun hdiff y
    linarith
  · subst h
    exact sum_dist_sq_mul_baryCoords_basisCircumcenter b

/-- Circumcenter power identity in norm form: for every point $q \in E$,
$R^2 - \|\gamma - q\|^2 = \frac{1}{2} \sum_{x, y \in X} d(b(x), b(y))^2 \hat{q}(x) \hat{q}(y)$. -/
theorem basisCircumradius_sq_sub_norm_basisCircumcenter_sub_sq (b : AffineBasis X ℝ E) (q : E) :
    basisCircumradius b ^ 2 - ‖basisCircumcenter b - q‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
        dist (b x) (b y) ^ 2 * baryCoords b q x * baryCoords b q y := by
  rw [norm_sub_rev, norm_sub_sq_eq_neg_half_sum_dist_sq b q (basisCircumcenter b)]
  have hexp : ∀ x y : X,
      dist (b x) (b y) ^ 2 * (baryCoords b q x - baryCoords b (basisCircumcenter b) x) *
          (baryCoords b q y - baryCoords b (basisCircumcenter b) y) =
        dist (b x) (b y) ^ 2 * baryCoords b q x * baryCoords b q y -
          dist (b x) (b y) ^ 2 * baryCoords b q x * baryCoords b (basisCircumcenter b) y -
          dist (b x) (b y) ^ 2 * baryCoords b (basisCircumcenter b) x * baryCoords b q y +
          dist (b x) (b y) ^ 2 * baryCoords b (basisCircumcenter b) x *
            baryCoords b (basisCircumcenter b) y := by
    intro x y
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ x : X, ∑ y : X,
      dist (b x) (b y) ^ 2 * baryCoords b q x * baryCoords b (basisCircumcenter b) y) =
      2 * basisCircumradius b ^ 2 := by
    have hrow : ∀ x : X,
        (∑ y : X, dist (b x) (b y) ^ 2 * baryCoords b q x *
            baryCoords b (basisCircumcenter b) y) =
          baryCoords b q x * ∑ y : X, dist (b x) (b y) ^ 2 *
            baryCoords b (basisCircumcenter b) y := by
      intro x
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hrow, sum_dist_sq_mul_baryCoords_basisCircumcenter, ← Finset.sum_mul,
      sum_baryCoords, one_mul]
  have h2 : (∑ x : X, ∑ y : X,
      dist (b x) (b y) ^ 2 * baryCoords b (basisCircumcenter b) x * baryCoords b q y) =
      2 * basisCircumradius b ^ 2 := by
    rw [Finset.sum_comm]
    have hswap : ∀ y x : X,
        dist (b x) (b y) ^ 2 * baryCoords b (basisCircumcenter b) x * baryCoords b q y =
          dist (b y) (b x) ^ 2 * baryCoords b q y * baryCoords b (basisCircumcenter b) x := by
      intro y x
      rw [dist_comm]
      ring
    simp_rw [hswap]
    exact h1
  have h3 := sum_sum_dist_sq_mul_baryCoords_basisCircumcenter b
  rw [h1, h2, h3]
  ring

/-- Circumcenter power identity in metric distance form: for every point $q \in E$,
$R^2 - d(\gamma, q)^2 = \frac{1}{2} \sum_{x, y \in X} d(b(x), b(y))^2 \hat{q}(x) \hat{q}(y)$. -/
theorem basisCircumradius_sq_sub_dist_basisCircumcenter_sq (b : AffineBasis X ℝ E) (q : E) :
    basisCircumradius b ^ 2 - dist (basisCircumcenter b) q ^ 2 =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
        dist (b x) (b y) ^ 2 * baryCoords b q x * baryCoords b q y := by
  rw [dist_eq_norm]
  exact basisCircumradius_sq_sub_norm_basisCircumcenter_sub_sq b q

end Circumcenter

/-! ### 4. Geometric Lemoine point of a simplex -/

section LemoinePoint

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The altitude $h_x$ of vertex $b(x)$ above its opposite facet hyperplane `facetHyperplane b x`.
-/
noncomputable def facetHeight (b : AffineBasis X ℝ E) (x : X) : ℝ :=
  Metric.infDist (b x) (facetHyperplane b x : Set E)

/-- Definitional unfolding of `facetHeight`. -/
theorem facetHeight_def (b : AffineBasis X ℝ E) (x : X) :
    facetHeight b x = Metric.infDist (b x) (facetHyperplane b x : Set E) := by
  rfl

private theorem infDist_facetHyperplane_eq_norm_starProjection [FiniteDimensional ℝ E]
    (b : AffineBasis X ℝ E) {x y₀ : X} (hy₀ : y₀ ≠ x) (p : E) :
    Metric.infDist p (facetHyperplane b x : Set E) =
      ‖(facetHyperplane b x).directionᗮ.starProjection (p - b y₀)‖ := by
  set H := facetHyperplane b x
  have hy₀_mem : b y₀ ∈ H := subset_affineSpan ℝ _ ⟨y₀, hy₀, rfl⟩
  have himg : (· - b y₀) '' (H : Set E) = (H.direction : Set E) := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hq hy₀_mem
    · intro hv
      refine ⟨v + b y₀, ?_, add_sub_cancel_right v (b y₀)⟩
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hy₀_mem
  have hiso : Isometry (fun q : E ↦ q - b y₀) :=
    Isometry.of_dist_eq fun a c ↦ by simp [dist_eq_norm]
  rw [← Metric.infDist_image hiso, himg,
    ← H.direction.dist_starProjection_eq_infDist (p - b y₀), dist_eq_norm,
    ← Submodule.starProjection_orthogonal_val]

/-- Every facet altitude $h_x$ of a nontrivial finite-dimensional simplex is strictly positive. -/
theorem facetHeight_pos [Finite X] [Nontrivial X] (b : AffineBasis X ℝ E) (x : X) :
    0 < facetHeight b x := by
  have : FiniteDimensional ℝ E := finiteDimensional_of_affineBasis b
  obtain ⟨y₀, hy₀⟩ := exists_ne x
  rw [facetHeight_def, infDist_facetHyperplane_eq_norm_starProjection b hy₀ (b x), norm_pos_iff]
  intro h0
  rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff] at h0
  have hy₀_mem : b y₀ ∈ facetHyperplane b x := subset_affineSpan ℝ _ ⟨y₀, hy₀, rfl⟩
  have hbx_mem : b x ∈ facetHyperplane b x := by
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction h0 hy₀_mem
  exact vertex_notMem_facetHyperplane b x hbx_mem

/-- Exact point-to-facet-hyperplane distance formula: for every point $p \in E$ and vertex index
$x \in X$, $d(p, H_x) = |\hat{p}(x)| \cdot h_x$. -/
theorem infDist_facetHyperplane_eq_abs_baryCoords_mul_facetHeight [Finite X] [Nontrivial X]
    (b : AffineBasis X ℝ E) (x : X) (p : E) :
    Metric.infDist p (facetHyperplane b x : Set E) = |baryCoords b p x| * facetHeight b x := by
  cases nonempty_fintype X
  classical
  have : FiniteDimensional ℝ E := finiteDimensional_of_affineBasis b
  obtain ⟨y₀, hy₀⟩ := exists_ne x
  rw [infDist_facetHyperplane_eq_norm_starProjection b hy₀ p, facetHeight_def,
    infDist_facetHyperplane_eq_norm_starProjection b hy₀ (b x)]
  set H := facetHyperplane b x
  have hy₀_mem : b y₀ ∈ H := subset_affineSpan ℝ _ ⟨y₀, hy₀, rfl⟩
  have hsub : p - b y₀ = ∑ z : X, baryCoords b p z • (b z - b y₀) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, sum_baryCoords_smul, ← Finset.sum_smul,
      sum_baryCoords, one_smul]
  have hvanish : ∀ z : X, z ≠ x → H.directionᗮ.starProjection (b z - b y₀) = 0 := by
    intro z hzx
    have hbz_mem : b z ∈ H := subset_affineSpan ℝ _ ⟨z, hzx, rfl⟩
    have hdir : b z - b y₀ ∈ H.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hbz_mem hy₀_mem
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hdir,
      sub_self]
  have hproj : H.directionᗮ.starProjection (p - b y₀) =
      baryCoords b p x • H.directionᗮ.starProjection (b x - b y₀) := by
    rw [hsub, map_sum]
    have hterm : ∀ z : X, H.directionᗮ.starProjection (baryCoords b p z • (b z - b y₀)) =
        if z = x then baryCoords b p x • H.directionᗮ.starProjection (b x - b y₀) else 0 := by
      intro z
      rw [map_smul]
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hzx, hvanish z hzx]
    simp_rw [hterm]
    simp
  rw [hproj, norm_smul, Real.norm_eq_abs]

/-- Squared distance from $p \in E$ to the opposite facet hyperplane $H_x$:
$d(p, H_x)^2 = \hat{p}(x)^2 h_x^2$. -/
theorem infDist_facetHyperplane_sq_eq_baryCoords_sq_mul_facetHeight_sq [Finite X] [Nontrivial X]
    (b : AffineBasis X ℝ E) (x : X) (p : E) :
    Metric.infDist p (facetHyperplane b x : Set E) ^ 2 =
      baryCoords b p x ^ 2 * facetHeight b x ^ 2 := by
  rw [infDist_facetHyperplane_eq_abs_baryCoords_mul_facetHeight, mul_pow, sq_abs]

/-- Auxiliary explicit inverse-squared-altitude weight formula for the Lemoine point. -/
private noncomputable def lemoineWeights [Fintype X] (b : AffineBasis X ℝ E) : X → ℝ :=
  fun x ↦ (facetHeight b x ^ 2)⁻¹ / ∑ y : X, (facetHeight b y ^ 2)⁻¹

private theorem sum_inv_facetHeight_sq_pos [Fintype X] [Nontrivial X] (b : AffineBasis X ℝ E) :
    0 < ∑ y : X, (facetHeight b y ^ 2)⁻¹ := by
  have : Nonempty X := b.nonempty
  refine Finset.sum_pos (fun y _ ↦ ?_) Finset.univ_nonempty
  exact inv_pos.mpr (pow_pos (facetHeight_pos b y) 2)

private theorem sum_lemoineWeights_eq_one [Fintype X] [Nontrivial X] (b : AffineBasis X ℝ E) :
    ∑ x : X, lemoineWeights b x = 1 := by
  simp only [lemoineWeights, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_inv_facetHeight_sq_pos b).ne'

/-- Quadratic completion for total squared distance to the opposite facet hyperplanes around the
inverse-squared-altitude barycentric combination. -/
private theorem sum_infDist_sq_sub_lemoine [Fintype X] [Nontrivial X] (b : AffineBasis X ℝ E)
    (q : E) :
    (∑ x : X, Metric.infDist q (facetHyperplane b x : Set E) ^ 2) -
        (∑ y : X, (facetHeight b y ^ 2)⁻¹)⁻¹ =
      ∑ x : X, (baryCoords b q x - lemoineWeights b x) ^ 2 * facetHeight b x ^ 2 := by
  let Z : ℝ := ∑ y : X, (facetHeight b y ^ 2)⁻¹
  have hwZ : ∀ x : X, lemoineWeights b x * facetHeight b x ^ 2 = Z⁻¹ := by
    intro x
    have hx : facetHeight b x ^ 2 ≠ 0 := pow_ne_zero 2 (facetHeight_pos b x).ne'
    rw [lemoineWeights, div_eq_mul_inv, mul_right_comm, inv_mul_cancel₀ hx, one_mul]
  have hexp : ∀ x : X,
      (baryCoords b q x - lemoineWeights b x) ^ 2 * facetHeight b x ^ 2 =
        baryCoords b q x ^ 2 * facetHeight b x ^ 2 -
          2 * Z⁻¹ * baryCoords b q x + Z⁻¹ * lemoineWeights b x := by
    intro x
    have hwx := hwZ x
    calc
      (baryCoords b q x - lemoineWeights b x) ^ 2 * facetHeight b x ^ 2
        = baryCoords b q x ^ 2 * facetHeight b x ^ 2 -
            2 * baryCoords b q x * (lemoineWeights b x * facetHeight b x ^ 2) +
            lemoineWeights b x * (lemoineWeights b x * facetHeight b x ^ 2) := by ring
      _ = baryCoords b q x ^ 2 * facetHeight b x ^ 2 -
            2 * Z⁻¹ * baryCoords b q x + Z⁻¹ * lemoineWeights b x := by
          rw [hwx]
          ring
  simp_rw [infDist_facetHyperplane_sq_eq_baryCoords_sq_mul_facetHeight_sq, hexp,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_baryCoords, sum_lemoineWeights_eq_one]
  ring

/-- Existence and uniqueness of the Lemoine point minimizing the sum of squared distances to all
opposite facet hyperplanes of a nontrivial simplex. -/
theorem existsUnique_min_sum_infDist_facetHyperplane_sq [Fintype X] [Nontrivial X]
    (b : AffineBasis X ℝ E) :
    ∃! ℓ : E, ∀ q : E,
      ∑ x : X, Metric.infDist ℓ (facetHyperplane b x : Set E) ^ 2 ≤
        ∑ x : X, Metric.infDist q (facetHyperplane b x : Set E) ^ 2 := by
  let ℓ₀ : E := ∑ x : X, lemoineWeights b x • b x
  have hℓ₀_coords : baryCoords b ℓ₀ = lemoineWeights b :=
    ((eq_baryCoords_iff b).mp ⟨sum_lemoineWeights_eq_one b, rfl⟩).symm
  have hℓ₀_val : (∑ x : X, Metric.infDist ℓ₀ (facetHyperplane b x : Set E) ^ 2) =
      (∑ y : X, (facetHeight b y ^ 2)⁻¹)⁻¹ := by
    have hsub := sum_infDist_sq_sub_lemoine b ℓ₀
    simp_rw [hℓ₀_coords, sub_self, zero_pow two_ne_zero, zero_mul, Finset.sum_const_zero] at hsub
    linarith
  refine ⟨ℓ₀, fun q ↦ ?_, fun ℓ' hℓ' ↦ ?_⟩
  · have hsub := sum_infDist_sq_sub_lemoine b q
    have hnonneg : 0 ≤ ∑ x : X,
        (baryCoords b q x - lemoineWeights b x) ^ 2 * facetHeight b x ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [hℓ₀_val]
  · have hle : ∑ x : X, Metric.infDist ℓ' (facetHyperplane b x : Set E) ^ 2 ≤
        (∑ y : X, (facetHeight b y ^ 2)⁻¹)⁻¹ :=
      hℓ₀_val ▸ hℓ' ℓ₀
    have hsub := sum_infDist_sq_sub_lemoine b ℓ'
    have hnonneg : ∀ x ∈ (Finset.univ : Finset X),
        0 ≤ (baryCoords b ℓ' x - lemoineWeights b x) ^ 2 * facetHeight b x ^ 2 :=
      fun x _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsum0 : ∑ x : X,
        (baryCoords b ℓ' x - lemoineWeights b x) ^ 2 * facetHeight b x ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hnonneg)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    refine b.ext_elem fun x ↦ ?_
    have hx0 := hall0 x (Finset.mem_univ x)
    have hpos : facetHeight b x ^ 2 ≠ 0 := pow_ne_zero 2 (facetHeight_pos b x).ne'
    have hsq0 : (baryCoords b ℓ' x - lemoineWeights b x) ^ 2 = 0 :=
      (mul_eq_zero.mp hx0).resolve_right hpos
    have hcoord : baryCoords b ℓ' x = lemoineWeights b x :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact hcoord.trans (congr_fun hℓ₀_coords x).symm

/-- The geometric Lemoine point $\ell \in E$ of an affine basis $b$, defined as the unique point
minimizing the total squared distance to the opposite facet hyperplanes (and equal to the unique
vertex when $|X| = 1$). -/
noncomputable def basisLemoinePoint [Fintype X] (b : AffineBasis X ℝ E) : E := by
  classical
  exact if h : Nontrivial X then
    (existsUnique_min_sum_infDist_facetHyperplane_sq b).choose
  else
    b b.nonempty.some

/-- Definitional unfolding of `basisLemoinePoint`. -/
theorem basisLemoinePoint_def [Fintype X] (b : AffineBasis X ℝ E) :
    basisLemoinePoint b = by
      classical
      exact if h : Nontrivial X then
        (existsUnique_min_sum_infDist_facetHyperplane_sq b).choose
      else
        b b.nonempty.some := by
  rfl

/-- `basisLemoinePoint b` minimizes total squared distance to the opposite facet hyperplanes among
all points $q \in E$. -/
theorem sum_infDist_facetHyperplane_sq_basisLemoinePoint_le [Fintype X]
    (b : AffineBasis X ℝ E) (q : E) :
    ∑ x : X, Metric.infDist (basisLemoinePoint b) (facetHyperplane b x : Set E) ^ 2 ≤
      ∑ x : X, Metric.infDist q (facetHyperplane b x : Set E) ^ 2 := by
  classical
  rw [basisLemoinePoint_def]
  split_ifs with h
  · exact (existsUnique_min_sum_infDist_facetHyperplane_sq b).choose_spec.1 q
  · rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton E := subsingleton_space_of_subsingleton b
    rw [Subsingleton.elim (b b.nonempty.some) q]

/-- Global uniqueness of `basisLemoinePoint b` as the minimizer of total squared distance to the
opposite facet hyperplanes. -/
theorem eq_basisLemoinePoint_of_forall_sum_infDist_facetHyperplane_sq_le [Fintype X]
    (b : AffineBasis X ℝ E) {ℓ : E}
    (hℓ : ∀ q : E,
      ∑ x : X, Metric.infDist ℓ (facetHyperplane b x : Set E) ^ 2 ≤
        ∑ x : X, Metric.infDist q (facetHyperplane b x : Set E) ^ 2) :
    ℓ = basisLemoinePoint b := by
  classical
  rw [basisLemoinePoint_def]
  split_ifs with h
  · exact (existsUnique_min_sum_infDist_facetHyperplane_sq b).choose_spec.2 ℓ hℓ
  · rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton E := subsingleton_space_of_subsingleton b
    exact Subsingleton.elim _ _

/-- Explicit barycentric coordinates of the Lemoine point in terms of inverse squared facet
altitudes: $\hat{\ell}(x) = h_x^{-2} / \sum_{y \in X} h_y^{-2}$. -/
@[simp, grind =]
theorem baryCoords_basisLemoinePoint [Fintype X] [Nontrivial X] (b : AffineBasis X ℝ E)
    (x : X) :
    baryCoords b (basisLemoinePoint b) x =
      (facetHeight b x ^ 2)⁻¹ / ∑ y : X, (facetHeight b y ^ 2)⁻¹ := by
  let ℓ₀ : E := ∑ z : X, lemoineWeights b z • b z
  have hℓ₀_coords : baryCoords b ℓ₀ = lemoineWeights b :=
    ((eq_baryCoords_iff b).mp ⟨sum_lemoineWeights_eq_one b, rfl⟩).symm
  have hℓ₀_val : (∑ z : X, Metric.infDist ℓ₀ (facetHyperplane b z : Set E) ^ 2) =
      (∑ y : X, (facetHeight b y ^ 2)⁻¹)⁻¹ := by
    have hsub := sum_infDist_sq_sub_lemoine b ℓ₀
    simp_rw [hℓ₀_coords, sub_self, zero_pow two_ne_zero, zero_mul, Finset.sum_const_zero] at hsub
    linarith
  have hℓ₀_min : ∀ q : E,
      ∑ z : X, Metric.infDist ℓ₀ (facetHyperplane b z : Set E) ^ 2 ≤
        ∑ z : X, Metric.infDist q (facetHyperplane b z : Set E) ^ 2 := by
    intro q
    have hsub := sum_infDist_sq_sub_lemoine b q
    have hnonneg : 0 ≤ ∑ z : X,
        (baryCoords b q z - lemoineWeights b z) ^ 2 * facetHeight b z ^ 2 :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [hℓ₀_val]
  have heq : ℓ₀ = basisLemoinePoint b :=
    eq_basisLemoinePoint_of_forall_sum_infDist_facetHyperplane_sq_le b hℓ₀_min
  rw [← heq, hℓ₀_coords]
  rfl

/-- Minimum value of the total squared distance to the opposite facet hyperplanes, attained at
`basisLemoinePoint b`. -/
theorem sum_infDist_facetHyperplane_sq_basisLemoinePoint [Fintype X] [Nontrivial X]
    (b : AffineBasis X ℝ E) :
    ∑ x : X, Metric.infDist (basisLemoinePoint b) (facetHyperplane b x : Set E) ^ 2 =
      (∑ y : X, (facetHeight b y ^ 2)⁻¹)⁻¹ := by
  have hsub := sum_infDist_sq_sub_lemoine b (basisLemoinePoint b)
  have hcoords : ∀ x : X, baryCoords b (basisLemoinePoint b) x = lemoineWeights b x :=
    baryCoords_basisLemoinePoint b
  simp_rw [hcoords, sub_self, zero_pow two_ne_zero, zero_mul, Finset.sum_const_zero] at hsub
  linarith

/-- The Lemoine point of any simplex always lies strictly inside `interior (simplexHull b)`. -/
theorem basisLemoinePoint_mem_interior_simplexHull [Fintype X] (b : AffineBasis X ℝ E) :
    basisLemoinePoint b ∈ interior (simplexHull b) := by
  rw [mem_interior_simplexHull_iff_baryCoords_pos]
  intro x
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have h1 : baryCoords b (basisLemoinePoint b) x = 1 := by simp [baryCoords]
    linarith
  · rw [baryCoords_basisLemoinePoint]
    exact div_pos (inv_pos.mpr (pow_pos (facetHeight_pos b x) 2))
      (sum_inv_facetHeight_sq_pos b)

/-- The Lemoine point of any simplex belongs to the closed hull `simplexHull b`. -/
theorem basisLemoinePoint_mem_simplexHull [Fintype X] (b : AffineBasis X ℝ E) :
    basisLemoinePoint b ∈ simplexHull b :=
  interior_subset (basisLemoinePoint_mem_interior_simplexHull b)

end LemoinePoint

/-! ### 5. Reindexing and canonical bridges to `Affine.Simplex` -/

section ReindexAndSimplexBridges

variable {X X' E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem image_reindex_compl (b : AffineBasis X ℝ E) (e : X ≃ X') (x' : X') :
    (b.reindex e) '' ({x'}ᶜ : Set X') = b '' ({e.symm x'}ᶜ : Set X) := by
  ext p
  constructor
  · rintro ⟨y', hy', rfl⟩
    refine ⟨e.symm y', ?_, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy' ⊢
    exact fun h ↦ hy' (e.symm.injective h)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e y, ?_, by simp⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
    exact fun h ↦ hy (by rw [← e.symm_apply_apply y, h])

/-- Reindexing an affine basis along $e \colon X \simeq X'$ permutes `baryCoords` by $e^{-1}$. -/
@[simp, grind =]
theorem baryCoords_reindex (b : AffineBasis X ℝ E) (e : X ≃ X') (p : E) (x' : X') :
    baryCoords (b.reindex e) p x' = baryCoords b p (e.symm x') := by
  simp [baryCoords]

/-- Reindexing an affine basis preserves `simplexHull`. -/
@[simp, grind =]
theorem simplexHull_reindex (b : AffineBasis X ℝ E) (e : X ≃ X') :
    simplexHull (b.reindex e) = simplexHull b := by
  rw [simplexHull_def, AffineBasis.coe_reindex, e.symm.surjective.range_comp, ← simplexHull_def]

/-- Reindexing an affine basis maps `facetHull` at $x'$ to `facetHull` at $e^{-1}(x')$. -/
@[simp, grind =]
theorem facetHull_reindex (b : AffineBasis X ℝ E) (e : X ≃ X') (x' : X') :
    facetHull (b.reindex e) x' = facetHull b (e.symm x') := by
  rw [facetHull_def, image_reindex_compl, ← facetHull_def]

/-- Reindexing an affine basis maps `facetHyperplane` at $x'$ to `facetHyperplane` at $e^{-1}(x')$.
-/
@[simp, grind =]
theorem facetHyperplane_reindex (b : AffineBasis X ℝ E) (e : X ≃ X') (x' : X') :
    facetHyperplane (b.reindex e) x' = facetHyperplane b (e.symm x') := by
  rw [facetHyperplane_def, image_reindex_compl, ← facetHyperplane_def]

/-- Reindexing an affine basis maps `facetHeight` at $x'$ to `facetHeight` at $e^{-1}(x')$. -/
@[simp, grind =]
theorem facetHeight_reindex (b : AffineBasis X ℝ E) (e : X ≃ X') (x' : X') :
    facetHeight (b.reindex e) x' = facetHeight b (e.symm x') := by
  rw [facetHeight_def, AffineBasis.reindex_apply, facetHyperplane_reindex, ← facetHeight_def]

/-- Reindexing an affine basis preserves `basisCentroid`. -/
@[simp, grind =]
theorem basisCentroid_reindex [Fintype X] [Fintype X'] (b : AffineBasis X ℝ E) (e : X ≃ X') :
    basisCentroid (b.reindex e) = basisCentroid b := by
  rw [basisCentroid_def, basisCentroid_def, Fintype.card_congr e.symm]
  congr 1
  exact e.symm.sum_comp b

/-- Reindexing an affine basis preserves `basisCircumcenter`. -/
@[simp, grind =]
theorem basisCircumcenter_reindex [Fintype X] [Fintype X'] (b : AffineBasis X ℝ E) (e : X ≃ X') :
    basisCircumcenter (b.reindex e) = basisCircumcenter b :=
  (eq_basisCircumcenter_of_dist_eq (b.reindex e)
    (fun x' ↦ dist_vertex_basisCircumcenter b (e.symm x'))).symm

/-- Reindexing an affine basis preserves `basisCircumradius`. -/
@[simp, grind =]
theorem basisCircumradius_reindex [Fintype X] [Fintype X'] (b : AffineBasis X ℝ E) (e : X ≃ X') :
    basisCircumradius (b.reindex e) = basisCircumradius b :=
  (eq_basisCircumradius_of_dist_eq (b.reindex e) (p := basisCircumcenter b)
    (fun x' ↦ dist_vertex_basisCircumcenter b (e.symm x'))).symm

/-- Reindexing an affine basis preserves `basisLemoinePoint`. -/
@[simp, grind =]
theorem basisLemoinePoint_reindex [Fintype X] [Fintype X'] (b : AffineBasis X ℝ E) (e : X ≃ X') :
    basisLemoinePoint (b.reindex e) = basisLemoinePoint b := by
  symm
  refine eq_basisLemoinePoint_of_forall_sum_infDist_facetHyperplane_sq_le (b.reindex e) fun q ↦ ?_
  have hsum : ∀ p : E,
      (∑ x' : X', Metric.infDist p (facetHyperplane (b.reindex e) x' : Set E) ^ 2) =
        ∑ x : X, Metric.infDist p (facetHyperplane b x : Set E) ^ 2 := by
    intro p
    simp_rw [facetHyperplane_reindex]
    exact e.symm.sum_comp (fun x ↦ Metric.infDist p (facetHyperplane b x : Set E) ^ 2)
  rw [hsum, hsum]
  exact sum_infDist_facetHyperplane_sq_basisLemoinePoint_le b q

/-- Canonical conversion of a full-dimensional Euclidean $d$-simplex
`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d` into an `AffineBasis` of $\mathbb{R}^d$. -/
noncomputable def simplexToAffineBasis {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) where
  toFun := S.points
  ind' := S.independent
  tot' := by
    have hcard : Fintype.card (Fin (d + 1)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 := by
      simp
    have hdir : (affineSpan ℝ (Set.range S.points)).direction = ⊤ := by
      rw [direction_affineSpan]
      exact S.independent.vectorSpan_eq_top_of_card_eq_finrank_add_one hcard
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨S.points 0, subset_affineSpan ℝ _ (Set.mem_range_self 0)⟩).mp hdir

/-- Definitional unfolding of `simplexToAffineBasis` on functions. -/
theorem coe_simplexToAffineBasis {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ⇑(simplexToAffineBasis S) = S.points := by
  rfl

/-- Applying `simplexToAffineBasis S` to vertex index $i$ recovers `S.points i`. -/
@[simp, grind =]
theorem simplexToAffineBasis_apply {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexToAffineBasis S i = S.points i := by
  rfl

/-- The geometric Lemoine point of a Euclidean $d$-simplex $S$ in $\mathbb{R}^d$. -/
noncomputable def simplexLemoinePoint {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) :=
  basisLemoinePoint (simplexToAffineBasis S)

/-- Definitional unfolding of `simplexLemoinePoint`. -/
theorem simplexLemoinePoint_def {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexLemoinePoint S = basisLemoinePoint (simplexToAffineBasis S) := by
  rfl

/-- Compatibility of `basisCircumcenter` with `Affine.Simplex.circumcenter`. -/
@[simp, grind =]
theorem basisCircumcenter_simplexToAffineBasis {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    basisCircumcenter (simplexToAffineBasis S) = S.circumcenter :=
  (eq_basisCircumcenter_of_dist_eq (simplexToAffineBasis S)
    (fun i ↦ S.dist_circumcenter_eq_circumradius i)).symm

/-- Compatibility of `basisCircumradius` with `Affine.Simplex.circumradius`. -/
@[simp, grind =]
theorem basisCircumradius_simplexToAffineBasis {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    basisCircumradius (simplexToAffineBasis S) = S.circumradius :=
  (eq_basisCircumradius_of_dist_eq (simplexToAffineBasis S)
    (fun i ↦ S.dist_circumcenter_eq_circumradius i)).symm

/-- Compatibility of `simplexHull` with `Affine.Simplex.closedSimplex`. -/
@[simp, grind =]
theorem simplexHull_simplexToAffineBasis {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexHull (simplexToAffineBasis S) = S.closedSimplex := by
  rw [simplexHull_def, coe_simplexToAffineBasis, S.closedSimplex_def]

/-- Compatibility of `interior (simplexHull ...)` with `Affine.Simplex.openSimplex`. -/
theorem interior_simplexHull_simplexToAffineBasis {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    interior (simplexHull (simplexToAffineBasis S)) = S.openSimplex := by
  rw [simplexHull_simplexToAffineBasis, S.openSimplex_def]

/-- Compatibility of `facetHull` with the closed hull of `Affine.Simplex.faceOpposite`. -/
@[simp, grind =]
theorem facetHull_simplexToAffineBasis {d : ℕ} [NeZero d]
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    facetHull (simplexToAffineBasis S) i = (S.faceOpposite i).closedSimplex := by
  rw [facetHull_def, coe_simplexToAffineBasis, S.faceOpposite_closedSimplex, S.faceSet_def]
  simp

/-- Compatibility of `facetHyperplane` with the affine span of `Affine.Simplex.faceOpposite`. -/
@[simp, grind =]
theorem facetHyperplane_simplexToAffineBasis {d : ℕ} [NeZero d]
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    facetHyperplane (simplexToAffineBasis S) i =
      affineSpan ℝ (Set.range (S.faceOpposite i).points) := by
  rw [facetHyperplane_def, coe_simplexToAffineBasis, S.range_faceOpposite_points]

/-- Reindexing a Euclidean $d$-simplex commutes with `simplexToAffineBasis`. -/
@[simp, grind =]
theorem simplexToAffineBasis_reindex {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Fin (d + 1) ≃ Fin (d + 1)) :
    simplexToAffineBasis (S.reindex e) = (simplexToAffineBasis S).reindex e := by
  ext i
  simp

/-- Reindexing a Euclidean $d$-simplex preserves `simplexLemoinePoint`. -/
@[simp, grind =]
theorem simplexLemoinePoint_reindex {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Fin (d + 1) ≃ Fin (d + 1)) :
    simplexLemoinePoint (S.reindex e) = simplexLemoinePoint S := by
  rw [simplexLemoinePoint_def, simplexToAffineBasis_reindex, basisLemoinePoint_reindex,
    ← simplexLemoinePoint_def]

/-- The Lemoine point of any Euclidean $d$-simplex lies in `Affine.Simplex.openSimplex`. -/
theorem simplexLemoinePoint_mem_openSimplex {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexLemoinePoint S ∈ S.openSimplex := by
  rw [← interior_simplexHull_simplexToAffineBasis, simplexLemoinePoint_def]
  exact basisLemoinePoint_mem_interior_simplexHull (simplexToAffineBasis S)

end ReindexAndSimplexBridges

end Papers.arxiv_2405_20300
