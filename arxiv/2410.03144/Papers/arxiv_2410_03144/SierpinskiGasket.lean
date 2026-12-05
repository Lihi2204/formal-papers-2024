module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Continuum

/-!
# Sierpiński Gasket as a Post-Critically Finite Self-Similar Set

This module formalizes the geometric, topological, symbolic, and dimensional properties of the
planar Sierpiński Gasket iterated function system in Lean with standard axioms, providing the
concrete post-critically finite self-similar domain and cell-overlap infrastructure required for
fractal interpolation functions on the Sierpiński Gasket.

Given three vertices $v : \mathrm{Fin}\,3 \to \mathbb{R}^2$ of an equilateral triangle in
`EuclideanSpace ℝ (Fin 2)` and the three homothety contractions $l_i(x) = \frac{1}{2}(x + v_i)$,
we establish affine independence and positive open-simplex Lebesgue measure, the nonempty compact
connected attractor `sierpinskiGasket` and symbolic coding map `sierpinskiCodingMap`, Kigami's
post-critically finite structure with boundary $V_0 = \{v_0, v_1, v_2\}$, uniform level-$k$ cell
overlap bounds, and exact Hausdorff, lower box-counting, and upper box-counting dimensions
$\frac{\log 3}{\log 2}$.

## Main declarations

- `Papers.«arxiv-2410.03144».IsEquilateralTriangle`,
  `Papers.«arxiv-2410.03144».stdEquilateralVertices`,
  `Papers.«arxiv-2410.03144».isEquilateralTriangle_stdEquilateralVertices`,
  `Papers.«arxiv-2410.03144».IsEquilateralTriangle.affineIndependent`,
  `Papers.«arxiv-2410.03144».IsEquilateralTriangle.interior_convexHull_nonempty`,
  `Papers.«arxiv-2410.03144».IsEquilateralTriangle.volume_interior_convexHull_pos`.
- `Papers.«arxiv-2410.03144».sierpinskiMap`,
  `Papers.«arxiv-2410.03144».isContractingSimilarity_sierpinskiMap`,
  `Papers.«arxiv-2410.03144».isHyperbolicIFSWith_sierpinskiMap`,
  `Papers.«arxiv-2410.03144».sierpinskiGasketCompacts`,
  `Papers.«arxiv-2410.03144».sierpinskiGasket`,
  `Papers.«arxiv-2410.03144».sierpinskiCodingMap`,
  `Papers.«arxiv-2410.03144».isCodingMap_sierpinskiCodingMap`.
- `Papers.«arxiv-2410.03144».isCompact_sierpinskiGasket`,
  `Papers.«arxiv-2410.03144».nonempty_sierpinskiGasket`,
  `Papers.«arxiv-2410.03144».vertex_mem_sierpinskiGasket`,
  `Papers.«arxiv-2410.03144».sierpinskiGasket_subset_convexHull`,
  `Papers.«arxiv-2410.03144».diam_sierpinskiGasket`,
  `Papers.«arxiv-2410.03144».diam_sierpinskiGasket_pos`,
  `Papers.«arxiv-2410.03144».isConnected_sierpinskiGasket`.
- `Papers.«arxiv-2410.03144».image_convexHull_inter_eq_singleton`,
  `Papers.«arxiv-2410.03144».image_sierpinskiGasket_inter_eq_singleton`,
  `Papers.«arxiv-2410.03144».sierpinskiCodingMap_eq_vertex_iff`,
  `Papers.«arxiv-2410.03144».postCriticalSet_sierpinskiGasket_eq`,
  `Papers.«arxiv-2410.03144».isPcfIFS_sierpinskiMap`,
  `Papers.«arxiv-2410.03144».ifsBoundary_sierpinskiGasket_eq`,
  `Papers.«arxiv-2410.03144».midpoint_mem_ifsVertexSet_one_sierpinskiGasket`.
- `Papers.«arxiv-2410.03144».satisfiesOSC_sierpinskiMap`,
  `Papers.«arxiv-2410.03144».exists_sierpinskiCell_overlap_bound`,
  `Papers.«arxiv-2410.03144».dimH_sierpinskiGasket`,
  `Papers.«arxiv-2410.03144».lowerBoxDim_sierpinskiGasket`,
  `Papers.«arxiv-2410.03144».upperBoxDim_sierpinskiGasket`.

## Source correspondence

Corresponds to `arXiv:2410.03144v1` (`boxdimfifa.tex`):
- Section 3, Remark 3.3 (lines 258–261): Sierpiński Gasket iterated function system
  $l_i(x) = \frac{1}{2}(x + k_i)$ on $(\mathbb{R}^2, \|\cdot\|_2)$, post-critically finite
  self-similar structure, and boundary $V_0 = \{k_1, k_2, k_3\}$.
- Section 4, Theorem 4.3 prerequisites (lines 506–538): level-$n$ vertex sets $V_n$, midpoint
  collinearity witnesses in $V_n$, bounded overlap between equilateral level-$k$ cells and metric
  balls/boxes, and exact baseline dimension $\dim_{\mathrm{H}}(\mathrm{SG}) =
  \dim_{\mathrm{B}}(\mathrm{SG}) = \frac{\log 3}{\log 2}$.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_03144

/-! ### Section 1: Equilateral Triangles and Affine Barycentric Geometry -/

/-- Three points $v : \mathrm{Fin}\,3 \to \mathbb{R}^2$ in the Euclidean plane form an equilateral
triangle if there exists a positive side length $s > 0$ such that $\mathrm{dist}(v_i, v_j) = s$
for all $i \ne j$. -/
def IsEquilateralTriangle (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ s : ℝ, 0 < s ∧ Pairwise fun i j ↦ dist (v i) (v j) = s

/-- Definitional unfolding of `IsEquilateralTriangle`. -/
lemma isEquilateralTriangle_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsEquilateralTriangle v = (∃ s : ℝ, 0 < s ∧ Pairwise fun i j ↦ dist (v i) (v j) = s) := rfl

/-- Logical characterization of `IsEquilateralTriangle`. -/
@[simp, grind =]
lemma isEquilateralTriangle_iff {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} :
    IsEquilateralTriangle v ↔ ∃ s : ℝ, 0 < s ∧ Pairwise fun i j ↦ dist (v i) (v j) = s := Iff.rfl

/-- Distinct vertices of an equilateral triangle lie at strictly positive distance. -/
theorem IsEquilateralTriangle.dist_pos_of_ne {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {i j : Fin 3} (hij : i ≠ j) :
    0 < dist (v i) (v j) := by
  rcases hv with ⟨s, hs, hp⟩; exact (hp hij).symm ▸ hs

/-- All pairs of distinct vertices of an equilateral triangle have equal distance. -/
theorem IsEquilateralTriangle.dist_eq_dist {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l) :
    dist (v i) (v j) = dist (v k) (v l) := by
  rcases hv with ⟨_, _, hp⟩; exact (hp hij).trans (hp hkl).symm

/-- The vertex assignment of an equilateral triangle is injective. -/
theorem IsEquilateralTriangle.injective {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) : Function.Injective v := fun _ _ hij ↦ by
  by_contra hne; exact (hv.dist_pos_of_ne hne).ne' (by simp [hij])

/-- The standard unit equilateral triangle in $\mathbb{R}^2$ with vertices $(0, 0)$, $(1, 0)$, and
$(1/2, \sqrt{3}/2)$. -/
noncomputable def stdEquilateralVertices : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]

/-- Definitional unfolding of `stdEquilateralVertices`. -/
lemma stdEquilateralVertices_def :
    stdEquilateralVertices = fun i : Fin 3 ↦ match i with
      | 0 => WithLp.toLp 2 ![0, 0]
      | 1 => WithLp.toLp 2 ![1, 0]
      | 2 => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := rfl

/-- Evaluation of `stdEquilateralVertices` at vertex $0$. -/
@[simp, grind =]
lemma stdEquilateralVertices_zero : stdEquilateralVertices 0 = WithLp.toLp 2 ![0, 0] := rfl

/-- Evaluation of `stdEquilateralVertices` at vertex $1$. -/
@[simp, grind =]
lemma stdEquilateralVertices_one : stdEquilateralVertices 1 = WithLp.toLp 2 ![1, 0] := rfl

/-- Evaluation of `stdEquilateralVertices` at vertex $2$. -/
@[simp, grind =]
lemma stdEquilateralVertices_two :
    stdEquilateralVertices 2 = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := rfl

/-- Distinct vertices of `stdEquilateralVertices` lie at Euclidean distance $1$. -/
theorem dist_stdEquilateralVertices_of_ne {i j : Fin 3} (hij : i ≠ j) :
    dist (stdEquilateralVertices i) (stdEquilateralVertices j) = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals simp [Real.dist_eq]
  all_goals ring_nf; simp only [sq_abs, hsq]; norm_num

/-- `stdEquilateralVertices` forms an equilateral triangle of side length $1$. -/
theorem isEquilateralTriangle_stdEquilateralVertices :
    IsEquilateralTriangle stdEquilateralVertices :=
  ⟨1, one_pos, fun _ _ hij ↦ dist_stdEquilateralVertices_of_ne hij⟩

/-- The three vertices of any planar equilateral triangle are affinely independent over
$\mathbb{R}$. -/
theorem IsEquilateralTriangle.affineIndependent {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) : AffineIndependent ℝ v := by
  rcases hv with ⟨s, hs, hp⟩
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsub
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w v hw (v 0),
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at hsub
  rw [Fin.sum_univ_three] at hw
  simp only [vsub_self, smul_zero, zero_add, vsub_eq_sub] at hsub
  set u₁ : EuclideanSpace ℝ (Fin 2) := v 1 - v 0
  set u₂ : EuclideanSpace ℝ (Fin 2) := v 2 - v 0
  have hu₁ : ‖u₁‖ = s := by simpa [u₁, dist_eq_norm] using hp (by decide : (1 : Fin 3) ≠ 0)
  have hu₂ : ‖u₂‖ = s := by simpa [u₂, dist_eq_norm] using hp (by decide : (2 : Fin 3) ≠ 0)
  have hu₁₂ : ‖u₁ - u₂‖ = s := by
    rw [show u₁ - u₂ = v 1 - v 2 by simp [u₁, u₂], ← dist_eq_norm]
    exact hp (by decide : (1 : Fin 3) ≠ 2)
  have hinner : 2 * @inner ℝ _ _ u₁ u₂ = s ^ 2 := by
    have hpol := norm_sub_sq_real u₁ u₂; rw [hu₁₂, hu₁, hu₂] at hpol; linarith
  have hnorm0 : ‖w 1 • u₁ + w 2 • u₂‖ ^ 2 = 0 := by simp [hsub]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, hu₁, hu₂, real_inner_smul_left, real_inner_smul_right] at hnorm0
  have hquad : s ^ 2 * ((w 1 + w 2 / 2) ^ 2 + 3 / 4 * w 2 ^ 2) = 0 := by
    nlinarith [hinner, hnorm0]
  have hsum_sq : (w 1 + w 2 / 2) ^ 2 + 3 / 4 * w 2 ^ 2 = 0 :=
    (mul_eq_zero.mp hquad).resolve_left (pow_ne_zero 2 hs.ne')
  have hw2 : w 2 = 0 := by nlinarith
  have hw1 : w 1 = 0 := by nlinarith
  have hw0 : w 0 = 0 := by linarith
  intro i; fin_cases i <;> assumption

private noncomputable def equilateralAffineBasis {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun := v
  ind' := hv.affineIndependent
  tot' := by
    have hne : (affineSpan ℝ (Set.range v) : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
      ⟨v 0, subset_affineSpan ℝ (Set.range v) (mem_range_self 0)⟩
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, direction_affineSpan]
    exact hv.affineIndependent.vectorSpan_eq_top_of_card_eq_finrank_add_one (by simp)

/-- The interior of the convex hull of an equilateral triangle is nonempty. -/
theorem IsEquilateralTriangle.interior_convexHull_nonempty {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) : (interior (convexHull ℝ (Set.range v))).Nonempty :=
  ⟨_, (equilateralAffineBasis hv).centroid_mem_interior_convexHull⟩

/-- The interior of the convex hull of an equilateral triangle has strictly positive planar
Lebesgue measure. -/
theorem IsEquilateralTriangle.volume_interior_convexHull_pos {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    0 < MeasureTheory.volume (interior (convexHull ℝ (Set.range v))) :=
  pos_iff_ne_zero.mpr <|
    isOpen_interior.measure_ne_zero MeasureTheory.volume hv.interior_convexHull_nonempty

/-- The interior of the convex hull of any three planar points has finite planar Lebesgue
measure. -/
theorem volume_interior_convexHull_lt_top (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume (interior (convexHull ℝ (Set.range v))) < ⊤ :=
  (((Set.finite_range v).isCompact_convexHull ℝ).isBounded.subset interior_subset).measure_lt_top

/-! ### Section 2: Sierpiński Gasket Iterated Function System and Coding Map -/

/-- The $i$-th contraction similarity $l_i(x) = \frac{1}{2}(x + v_i)$ of the Sierpiński Gasket
iterated function system associated with vertices $v : \mathrm{Fin}\,3 \to \mathbb{R}^2$. -/
noncomputable def sierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (x + v i)

/-- Definitional unfolding of `sierpinskiMap`. -/
lemma sierpinskiMap_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    sierpinskiMap v = fun i x ↦ (1 / 2 : ℝ) • (x + v i) := rfl

/-- Pointwise evaluation of `sierpinskiMap`. -/
@[simp, grind =]
lemma sierpinskiMap_apply (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiMap v i x = (1 / 2 : ℝ) • (x + v i) := rfl

/-- Each branch `sierpinskiMap v i` fixes the corresponding vertex `v i`. -/
@[simp high, grind =]
theorem sierpinskiMap_vertex_self (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    sierpinskiMap v i (v i) = v i := by
  rw [sierpinskiMap_apply, ← two_smul ℝ (v i), smul_smul]; norm_num

/-- Symmetry of vertex midpoints: $l_i(v_j) = l_j(v_i) = \frac{1}{2}(v_i + v_j)$. -/
theorem sierpinskiMap_vertex_comm (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    sierpinskiMap v i (v j) = sierpinskiMap v j (v i) := by simp [add_comm]

private lemma sierpinskiMap_eq_lineMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiMap v i x = AffineMap.lineMap x (v i) (1 / 2 : ℝ) := by
  rw [AffineMap.lineMap_apply_module, sierpinskiMap_apply]; module

private lemma sierpinskiMap_eq_homothety (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    sierpinskiMap v i = ⇑(AffineMap.homothety (v i) (1 / 2 : ℝ)) := by
  funext x
  rw [sierpinskiMap_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- Each branch `sierpinskiMap v i` is a contracting similarity on $\mathbb{R}^2$ with ratio
$1/2$. -/
theorem isContractingSimilarity_sierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    Dynamics.IsContractingSimilarity (1 / 2) (sierpinskiMap v i) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, sierpinskiMap_apply, sierpinskiMap_apply, ← smul_sub,
    add_sub_add_right_eq_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- The Sierpiński Gasket iterated function system is hyperbolic with contraction factor $1/2$. -/
theorem isHyperbolicIFSWith_sierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Dynamics.IsHyperbolicIFSWith (1 / 2) (sierpinskiMap v) := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(isContractingSimilarity_sierpinskiMap v i).dist_eq x y]; push_cast; exact le_rfl

/-- The Sierpiński Gasket iterated function system is hyperbolic. -/
theorem isHyperbolicIFS_sierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Dynamics.IsHyperbolicIFS (sierpinskiMap v) :=
  (isHyperbolicIFSWith_sierpinskiMap v).isHyperbolicIFS

/-- Every branch of `sierpinskiMap v` is injective. -/
theorem isInjectiveIFS_sierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Dynamics.IsInjectiveIFS (sierpinskiMap v) := fun i x y hxy ↦ by
  have hdist := (isContractingSimilarity_sierpinskiMap v i).dist_eq x y
  rw [hxy, dist_self] at hdist; exact dist_eq_zero.mp (by linarith)

/-- Exact distance scaling under finite-word compositions of `sierpinskiMap v`. -/
theorem dist_wordMap_sierpinskiMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (w : Dynamics.Word (Fin 3)) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (Dynamics.wordMap (sierpinskiMap v) w x) (Dynamics.wordMap (sierpinskiMap v) w y) =
      (1 / 2 : ℝ) ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply, Function.comp_apply,
      (isContractingSimilarity_sierpinskiMap v i).dist_eq, ih, List.length_cons, pow_succ']
    ring

/-- The unique nonempty compact attractor of `sierpinskiMap v` in
`TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def sierpinskiGasketCompacts (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  (isHyperbolicIFSWith_sierpinskiMap v).attractor

/-- Definitional unfolding of `sierpinskiGasketCompacts`. -/
lemma sierpinskiGasketCompacts_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    sierpinskiGasketCompacts v = (isHyperbolicIFSWith_sierpinskiMap v).attractor := rfl

/-- The Sierpiński Gasket $K \subseteq \mathbb{R}^2$ associated with vertices $v$, defined as the
underlying subset of `sierpinskiGasketCompacts v`. -/
noncomputable def sierpinskiGasket (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (sierpinskiGasketCompacts v : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `sierpinskiGasket`. -/
lemma sierpinskiGasket_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    sierpinskiGasket v = (sierpinskiGasketCompacts v : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- Coercion of `sierpinskiGasketCompacts v` to `Set` is `sierpinskiGasket v`. -/
@[simp, grind =]
lemma coe_sierpinskiGasketCompacts (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (sierpinskiGasketCompacts v : Set (EuclideanSpace ℝ (Fin 2))) = sierpinskiGasket v := rfl

/-- Self-similarity identity $K = \bigcup_{i = 0}^2 l_i(K)$ for `sierpinskiGasket v`. -/
theorem iUnion_image_sierpinskiGasket (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (⋃ i : Fin 3, sierpinskiMap v i '' sierpinskiGasket v) = sierpinskiGasket v := by
  simp [sierpinskiGasket_def, sierpinskiGasketCompacts_def,
    Dynamics.IsHyperbolicIFSWith.attractor_eq,
    Dynamics.iUnion_image_attractor (isHyperbolicIFS_sierpinskiMap v)]

/-- Each branch image of `sierpinskiGasket v` is contained in `sierpinskiGasket v`. -/
theorem image_sierpinskiGasket_subset (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    sierpinskiMap v i '' sierpinskiGasket v ⊆ sierpinskiGasket v :=
  (subset_iUnion (fun j ↦ sierpinskiMap v j '' sierpinskiGasket v) i).trans
    (iUnion_image_sierpinskiGasket v).subset

/-- `sierpinskiGasket v` is compact. -/
theorem isCompact_sierpinskiGasket (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsCompact (sierpinskiGasket v) := (sierpinskiGasketCompacts v).isCompact

/-- `CompactSpace` instance on `sierpinskiGasket v` induced by `isCompact_sierpinskiGasket`. -/
instance instCompactSpaceSierpinskiGasket (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    CompactSpace (sierpinskiGasket v) :=
  isCompact_iff_compactSpace.mp (isCompact_sierpinskiGasket v)

/-- `sierpinskiGasket v` is closed. -/
theorem isClosed_sierpinskiGasket (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsClosed (sierpinskiGasket v) := (isCompact_sierpinskiGasket v).isClosed

/-- `sierpinskiGasket v` is nonempty. -/
theorem nonempty_sierpinskiGasket (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (sierpinskiGasket v).Nonempty := (sierpinskiGasketCompacts v).nonempty

/-- Every vertex $v_i$ belongs to `sierpinskiGasket v`. -/
theorem vertex_mem_sierpinskiGasket (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    v i ∈ sierpinskiGasket v := by
  obtain ⟨x₀, hx₀⟩ := nonempty_sierpinskiGasket v
  have hmem : ∀ n : ℕ, (sierpinskiMap v i)^[n] x₀ ∈ sierpinskiGasket v := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact image_sierpinskiGasket_subset v i ⟨_, ih, rfl⟩
  have hcontr : ContractingWith (1 / 2) (sierpinskiMap v i) :=
    (isHyperbolicIFSWith_sierpinskiMap v).contractingWith i
  have hfp : hcontr.fixedPoint (sierpinskiMap v i) = v i :=
    (hcontr.fixedPoint_unique (sierpinskiMap_vertex_self v i)).symm
  exact (isClosed_sierpinskiGasket v).mem_of_tendsto
    (hfp ▸ hcontr.tendsto_iterate_fixedPoint x₀) (Eventually.of_forall hmem)

/-- Symbolic coding map $\pi_v : (\mathbb{N} \to \mathrm{Fin}\,3) \to \mathbb{R}^2$ for the
Sierpiński Gasket, given by $\pi_v(\omega) = \lim_{n \to \infty} l_{[\omega]_n}(v_0)$. -/
noncomputable def sierpinskiCodingMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (ω : ℕ → Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦
    Dynamics.wordMap (sierpinskiMap v) (Dynamics.seqRestrict ω n) (v 0)

/-- Definitional unfolding of `sierpinskiCodingMap`. -/
lemma sierpinskiCodingMap_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ω : ℕ → Fin 3) :
    sierpinskiCodingMap v ω = Filter.limUnder Filter.atTop fun n : ℕ ↦
      Dynamics.wordMap (sierpinskiMap v) (Dynamics.seqRestrict ω n) (v 0) := rfl

/-- `sierpinskiCodingMap v` is the unique symbolic coding map onto `sierpinskiGasket v`. -/
theorem isCodingMap_sierpinskiCodingMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Dynamics.IsCodingMap (sierpinskiMap v) (sierpinskiGasket v) (sierpinskiCodingMap v) := by
  obtain ⟨π, hπ, _⟩ := Dynamics.existsUnique_codingMap (isHyperbolicIFSWith_sierpinskiMap v)
  change Dynamics.IsCodingMap (sierpinskiMap v) (sierpinskiGasket v) π at hπ
  have htend : ∀ ω : ℕ → Fin 3,
      Tendsto (fun n : ℕ ↦ Dynamics.wordMap (sierpinskiMap v) (Dynamics.seqRestrict ω n) (v 0))
        atTop (𝓝 (π ω)) := fun ω ↦ by
    refine tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (by simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).mul_const (Metric.diam (sierpinskiGasket v)))
    have hbdd := (Dynamics.isCompact_ifsCell (isHyperbolicIFSWith_sierpinskiMap v).continuous
      (isCompact_sierpinskiGasket v) (Dynamics.seqRestrict ω n)).isBounded
    have hd := Dynamics.diam_ifsCell_le (isHyperbolicIFSWith_sierpinskiMap v)
      (isCompact_sierpinskiGasket v).isBounded (Dynamics.seqRestrict ω n)
    rw [Dynamics.length_seqRestrict] at hd; push_cast at hd
    exact (Metric.dist_le_diam_of_mem hbdd ⟨v 0, vertex_mem_sierpinskiGasket v 0, rfl⟩
      (hπ.mem_ifsCell_seqRestrict ω n)).trans hd
  exact (funext fun ω ↦ (htend ω).limUnder_eq : sierpinskiCodingMap v = π) ▸ hπ

/-! ### Section 3: Convex Hull Containment, Connectedness, and Diameter -/

private lemma mapsTo_sierpinskiMap_convexHull (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    MapsTo (sierpinskiMap v i) (convexHull ℝ (Set.range v)) (convexHull ℝ (Set.range v)) :=
  fun _ hx ↦ by
    rw [sierpinskiMap_apply, smul_add]
    exact (convex_convexHull ℝ (Set.range v)) hx (subset_convexHull ℝ _ ⟨i, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)

/-- The Sierpiński Gasket is contained in the convex hull of its three vertices. -/
theorem sierpinskiGasket_subset_convexHull (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    sierpinskiGasket v ⊆ convexHull ℝ (Set.range v) := by
  rw [sierpinskiGasket_def, sierpinskiGasketCompacts_def, Dynamics.IsHyperbolicIFSWith.attractor_eq]
  exact Dynamics.attractor_subset_of_mapsTo (isHyperbolicIFS_sierpinskiMap v)
    ((Set.finite_range v).isClosed_convexHull ℝ) ⟨v 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
    (mapsTo_sierpinskiMap_convexHull v)

/-- The Sierpiński Gasket `sierpinskiGasket v` is connected. -/
theorem isConnected_sierpinskiGasket (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsConnected (sierpinskiGasket v) := by
  let hhyp := isHyperbolicIFS_sierpinskiMap v
  let B₀ : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨convexHull ℝ (Set.range v), (Set.finite_range v).isCompact_convexHull ℝ⟩,
      ⟨v 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩⟩
  let F := Dynamics.hutchinsonOp (sierpinskiMap v) hhyp.continuous
  let B : ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) := fun n ↦ F^[n] B₀
  have hB1_le : B 1 ≤ B 0 := Dynamics.hutchinsonOp_le_of_mapsTo (sierpinskiMap v)
    hhyp.continuous (mapsTo_sierpinskiMap_convexHull v)
  have hB_anti : Antitone B := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [B]
    rw [Function.iterate_succ_apply]
    exact (Dynamics.mono_hutchinsonOp (sierpinskiMap v) hhyp.continuous).iterate n hB1_le
  have hB_succ : ∀ n : ℕ, B (n + 1) = F (B n) := fun n ↦ Function.iterate_succ_apply' F n B₀
  have hv_mem : ∀ (n : ℕ) (i : Fin 3), v i ∈ (B n : Set (EuclideanSpace ℝ (Fin 2))) := fun n ↦ by
    induction n with
    | zero => exact fun i ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
    | succ n ih =>
      intro i; rw [hB_succ n, Dynamics.coe_hutchinsonOp]
      exact mem_iUnion.mpr ⟨i, v i, ih i, sierpinskiMap_vertex_self v i⟩
  have hpre : ∀ n : ℕ, IsPreconnected (B n : Set (EuclideanSpace ℝ (Fin 2))) := fun n ↦ by
    induction n with
    | zero => exact (convex_convexHull ℝ (Set.range v)).isPreconnected
    | succ n ih =>
      rw [hB_succ n, Dynamics.coe_hutchinsonOp]
      let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
        fun i ↦ sierpinskiMap v i '' (B n : Set (EuclideanSpace ℝ (Fin 2)))
      have hA : ∀ i, IsPreconnected (A i) := fun i ↦ ih.image _ (hhyp.continuous i).continuousOn
      have h01 : IsPreconnected (A 0 ∪ A 1) :=
        IsPreconnected.union (sierpinskiMap v 0 (v 1))
          (mem_image_of_mem _ (hv_mem n 1))
          (sierpinskiMap_vertex_comm v 0 1 ▸ mem_image_of_mem _ (hv_mem n 0))
          (hA 0) (hA 1)
      have h012 : IsPreconnected ((A 0 ∪ A 1) ∪ A 2) :=
        IsPreconnected.union (sierpinskiMap v 0 (v 2))
          (Or.inl (mem_image_of_mem _ (hv_mem n 2)))
          (sierpinskiMap_vertex_comm v 0 2 ▸ mem_image_of_mem _ (hv_mem n 0))
          h01 (hA 2)
      have hunion : (⋃ i : Fin 3, A i) = (A 0 ∪ A 1) ∪ A 2 := by
        ext x; simp only [mem_iUnion, mem_union]
        exact ⟨fun ⟨i, hi⟩ ↦ by
            fin_cases i <;> [exact Or.inl (Or.inl hi); exact Or.inl (Or.inr hi); exact Or.inr hi],
          by rintro ((h0 | h1) | h2) <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨2, h2⟩]⟩
      exact hunion ▸ h012
  have hattr_eq : (hhyp.attractor : Set (EuclideanSpace ℝ (Fin 2))) = sierpinskiGasket v := by
    rw [sierpinskiGasket_def, sierpinskiGasketCompacts_def,
      Dynamics.IsHyperbolicIFSWith.attractor_eq]
  have hiInter_eq : (⋂ n : ℕ, (B n : Set (EuclideanSpace ℝ (Fin 2)))) = sierpinskiGasket v := by
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ mem_iInter.mpr fun n ↦ ?_)
    · rw [mem_iff_infEDist_zero_of_closed (isClosed_sierpinskiGasket v)]
      have htend0 : Tendsto (fun n ↦ edist (B n) hhyp.attractor) atTop (𝓝 0) :=
        ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
          (EMetric.tendsto_nhds.mp (Dynamics.tendsto_iterate_hutchinsonOp hhyp B₀) ε hε).mono
            fun _ hn ↦ hn.le
      refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun n ↦ ?_) zero_le
      rw [← hattr_eq, NonemptyCompacts.edist_eq]
      exact infEDist_le_hausdorffEDist_of_mem (mem_iInter.mp hx n)
    · have hfix : F^[n] hhyp.attractor = hhyp.attractor :=
        Function.IsFixedPt.iterate (Dynamics.hutchinsonOp_attractor hhyp) n
      have hle_n : (hhyp.attractor : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          (B n : Set (EuclideanSpace ℝ (Fin 2))) := hfix ▸
        (Dynamics.mono_hutchinsonOp (sierpinskiMap v) hhyp.continuous).iterate n
          (Dynamics.attractor_le_of_hutchinsonOp_le hhyp hB1_le)
      exact hle_n (hattr_eq.symm ▸ hx)
  exact hiInter_eq ▸ TauCeti.isConnected_iInter_of_directed hB_anti.directed_ge
    (fun n ↦ (B n).nonempty) (fun n ↦ (B n).isCompact) hpre

private lemma dist_le_of_mem_convexHull_equilateral {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (Set.range v)) (hy : y ∈ convexHull ℝ (Set.range v)) :
    dist x y ≤ dist (v 0) (v 1) := by
  have hv_le : ∀ i j : Fin 3, dist (v i) (v j) ≤ dist (v 0) (v 1) := fun i j ↦ by
    by_cases hij : i = j; · subst hij; simp
    · exact (hv.dist_eq_dist hij (by decide)).le
  have hsub_v : ∀ j : Fin 3, convexHull ℝ (Set.range v) ⊆ closedBall (v j) (dist (v 0) (v 1)) :=
    fun j ↦ convexHull_min (by rintro _ ⟨i, rfl⟩; exact mem_closedBall.mpr (hv_le i j))
      (convex_closedBall (v j) _)
  have hsub_x : convexHull ℝ (Set.range v) ⊆ closedBall x (dist (v 0) (v 1)) :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; rw [mem_closedBall, dist_comm]; exact hsub_v j hx)
      (convex_closedBall x _)
  rw [dist_comm]; exact mem_closedBall.mp (hsub_x hy)

/-- The diameter of `convexHull ℝ (Set.range v)` for an equilateral triangle equals its side
length $\mathrm{dist}(v_0, v_1)$. -/
theorem diam_convexHull_equilateral {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    Metric.diam (convexHull ℝ (Set.range v)) = dist (v 0) (v 1) :=
  le_antisymm
    (Metric.diam_le_of_forall_dist_le dist_nonneg fun _ hx _ hy ↦
      dist_le_of_mem_convexHull_equilateral hv hx hy)
    (Metric.dist_le_diam_of_mem ((Set.finite_range v).isCompact_convexHull ℝ).isBounded
      (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨1, rfl⟩))

/-- The diameter of `sierpinskiGasket v` for an equilateral triangle equals its side length
$\mathrm{dist}(v_0, v_1)$. -/
theorem diam_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    Metric.diam (sierpinskiGasket v) = dist (v 0) (v 1) :=
  le_antisymm
    ((Metric.diam_mono (sierpinskiGasket_subset_convexHull v)
      ((Set.finite_range v).isCompact_convexHull ℝ).isBounded).trans_eq
      (diam_convexHull_equilateral hv))
    (Metric.dist_le_diam_of_mem (isCompact_sierpinskiGasket v).isBounded
      (vertex_mem_sierpinskiGasket v 0) (vertex_mem_sierpinskiGasket v 1))

/-- The diameter of `sierpinskiGasket v` for an equilateral triangle is strictly positive. -/
theorem diam_sierpinskiGasket_pos {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) : 0 < Metric.diam (sierpinskiGasket v) :=
  (diam_sierpinskiGasket hv).symm ▸ hv.dist_pos_of_ne (by decide)

/-- Exact diameter scaling of every symbolic cell $K_w$ of `sierpinskiGasket v`. -/
theorem diam_ifsCell_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (w : Dynamics.Word (Fin 3)) :
    Metric.diam (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w) =
      (1 / 2 : ℝ) ^ w.length * Metric.diam (sierpinskiGasket v) := by
  refine le_antisymm ?_ ?_
  · have hd := Dynamics.diam_ifsCell_le (isHyperbolicIFSWith_sierpinskiMap v)
      (isCompact_sierpinskiGasket v).isBounded w
    push_cast at hd; exact hd
  · rw [diam_sierpinskiGasket hv, ← dist_wordMap_sierpinskiMap v w (v 0) (v 1)]
    exact Metric.dist_le_diam_of_mem
      (Dynamics.isCompact_ifsCell (isHyperbolicIFSWith_sierpinskiMap v).continuous
        (isCompact_sierpinskiGasket v) w).isBounded
      ⟨v 0, vertex_mem_sierpinskiGasket v 0, rfl⟩ ⟨v 1, vertex_mem_sierpinskiGasket v 1, rfl⟩

/-! ### Section 4: Kigami Post-Critically Finite Structure and Boundary -/

private lemma coord_sierpinskiMap {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (m j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    (equilateralAffineBasis hv).coord m (sierpinskiMap v j x) =
      (1 / 2 : ℝ) * (equilateralAffineBasis hv).coord m x + if m = j then 1 / 2 else 0 := by
  let b := equilateralAffineBasis hv
  rw [sierpinskiMap_eq_lineMap, show v j = b j from rfl, AffineMap.apply_lineMap,
    b.coord_apply m j, AffineMap.lineMap_apply_module]
  split_ifs <;> ring

private lemma coord_sierpinskiMap_self {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    (equilateralAffineBasis hv).coord j (sierpinskiMap v j x) =
      (1 / 2 : ℝ) * (equilateralAffineBasis hv).coord j x + 1 / 2 := by
  rw [coord_sierpinskiMap]; simp

private lemma coord_sierpinskiMap_of_ne {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {m j : Fin 3} (hmj : m ≠ j) (x : EuclideanSpace ℝ (Fin 2)) :
    (equilateralAffineBasis hv).coord m (sierpinskiMap v j x) =
      (1 / 2 : ℝ) * (equilateralAffineBasis hv).coord m x := by
  rw [coord_sierpinskiMap]; simp [hmj]

private lemma coord_bounds_of_mem_convexHull {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (Set.range v)) (m : Fin 3) :
    0 ≤ (equilateralAffineBasis hv).coord m x ∧ (equilateralAffineBasis hv).coord m x ≤ 1 := by
  let b := equilateralAffineBasis hv
  have hnn : ∀ i : Fin 3, 0 ≤ b.coord i x := by
    have hx' : x ∈ convexHull ℝ (Set.range b) := hx
    rwa [b.convexHull_eq_nonneg_coord] at hx'
  exact ⟨hnn m, (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ m)).trans_eq
    (b.sum_coord_apply_eq_one x)⟩

private lemma eq_vertex_of_mem_convexHull_of_coord_eq_one {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (Set.range v)) {j : Fin 3}
    (hj : (equilateralAffineBasis hv).coord j x = 1) : x = v j := by
  let b := equilateralAffineBasis hv
  refine b.ext_elem fun m ↦ ?_
  rw [show v j = b j from rfl, b.coord_apply m j]
  by_cases hmj : m = j
  · subst hmj; simp only [↓reduceIte]; exact hj
  · simp only [hmj, ↓reduceIte]
    have hnn : ∀ i : Fin 3, 0 ≤ b.coord i x :=
      fun i ↦ (coord_bounds_of_mem_convexHull hv hx i).1
    have hpair : ({m, j} : Finset (Fin 3)).sum (fun i ↦ b.coord i x) ≤ ∑ i, b.coord i x :=
      Finset.sum_le_univ_sum_of_nonneg hnn
    rw [Finset.sum_pair hmj, b.sum_coord_apply_eq_one x] at hpair
    linarith [hnn m]

/-- Distinct branch images of `convexHull ℝ (Set.range v)` under `sierpinskiMap v` intersect in the
unique edge midpoint $\frac{1}{2}(v_i + v_j)$. -/
theorem image_convexHull_inter_eq_singleton {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {i j : Fin 3} (hij : i ≠ j) :
    sierpinskiMap v i '' convexHull ℝ (Set.range v) ∩
      sierpinskiMap v j '' convexHull ℝ (Set.range v) = {(1 / 2 : ℝ) • (v i + v j)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨⟨v j, subset_convexHull ℝ _ ⟨j, rfl⟩, by simp [add_comm]⟩,
      ⟨v i, subset_convexHull ℝ _ ⟨i, rfl⟩, by simp⟩⟩)
  rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
  have hcj_x := coord_sierpinskiMap_of_ne hv hij.symm x
  have hcj_y := coord_sierpinskiMap_self hv j y
  rw [hyx] at hcj_y
  have hbx_j := coord_bounds_of_mem_convexHull hv hx j
  have hby_j := coord_bounds_of_mem_convexHull hv hy j
  have hxj1 : (equilateralAffineBasis hv).coord j x = 1 := by linarith
  rw [eq_vertex_of_mem_convexHull_of_coord_eq_one hv hx hxj1, sierpinskiMap_apply, add_comm]
  exact mem_singleton _

/-- Distinct $1$-cells of `sierpinskiGasket v` intersect in the unique edge midpoint
$\frac{1}{2}(v_i + v_j)$. -/
theorem image_sierpinskiGasket_inter_eq_singleton {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {i j : Fin 3} (hij : i ≠ j) :
    sierpinskiMap v i '' sierpinskiGasket v ∩ sierpinskiMap v j '' sierpinskiGasket v =
      {(1 / 2 : ℝ) • (v i + v j)} :=
  Subset.antisymm
    ((inter_subset_inter (image_mono (sierpinskiGasket_subset_convexHull v))
      (image_mono (sierpinskiGasket_subset_convexHull v))).trans
      (image_convexHull_inter_eq_singleton hv hij).subset)
    (singleton_subset_iff.mpr
      ⟨⟨v j, vertex_mem_sierpinskiGasket v j, by simp [add_comm]⟩,
        ⟨v i, vertex_mem_sierpinskiGasket v i, by simp⟩⟩)

/-- Each vertex $v_k$ of an equilateral Sierpiński Gasket has the unique constant symbolic code
$\omega \equiv k$. -/
theorem sierpinskiCodingMap_eq_vertex_iff {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (ω : ℕ → Fin 3) (k : Fin 3) :
    sierpinskiCodingMap v ω = v k ↔ ω = fun _ ↦ k := by
  have hπ := isCodingMap_sierpinskiCodingMap v
  constructor
  · intro hω
    have hstep : ∀ τ : ℕ → Fin 3, sierpinskiCodingMap v τ = v k →
        τ 0 = k ∧ sierpinskiCodingMap v (Dynamics.seqShift τ) = v k := fun τ hτ ↦ by
      have hprep : sierpinskiCodingMap v τ =
          sierpinskiMap v (τ 0) (sierpinskiCodingMap v (Dynamics.seqShift τ)) := by
        rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
      set y := sierpinskiCodingMap v (Dynamics.seqShift τ)
      have hy_conv := sierpinskiGasket_subset_convexHull v
        (hπ.mem_attractor (Dynamics.seqShift τ))
      have hy_bd := coord_bounds_of_mem_convexHull hv hy_conv k
      have hk0 : k = τ 0 := by
        by_contra hne
        have hc := coord_sierpinskiMap_of_ne hv hne y
        rw [← hprep, hτ, show v k = (equilateralAffineBasis hv) k from rfl,
          (equilateralAffineBasis hv).coord_apply_eq] at hc
        linarith
      have hc := coord_sierpinskiMap_self hv k y
      rw [hk0, ← hprep, hτ, ← hk0, show v k = (equilateralAffineBasis hv) k from rfl,
        (equilateralAffineBasis hv).coord_apply_eq] at hc
      exact ⟨hk0.symm, eq_vertex_of_mem_convexHull_of_coord_eq_one hv hy_conv (by linarith)⟩
    have hiter : ∀ n : ℕ, sierpinskiCodingMap v (Dynamics.seqShift^[n] ω) = v k := fun n ↦ by
      induction n with
      | zero => simpa using hω
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hstep _ ih).2
    funext n
    simpa [Dynamics.seqShift_iterate] using (hstep (Dynamics.seqShift^[n] ω) (hiter n)).1
  · rintro rfl
    have hfix : sierpinskiMap v k (sierpinskiCodingMap v (fun _ ↦ k)) =
        sierpinskiCodingMap v (fun _ ↦ k) := by
      rw [← hπ.map_seqPrepend]; congr 1; funext n; cases n <;> rfl
    have hcontr := (isHyperbolicIFSWith_sierpinskiMap v).contractingWith k
    exact (hcontr.fixedPoint_unique hfix).trans
      (hcontr.fixedPoint_unique (sierpinskiMap_vertex_self v k)).symm

/-- Exact evaluation of Kigami's post-critical set for the Sierpiński Gasket: the three constant
infinite sequences $0^\infty$, $1^\infty$, and $2^\infty$. -/
theorem postCriticalSet_sierpinskiGasket_eq {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    Dynamics.postCriticalSet (sierpinskiMap v) (sierpinskiGasket v) (sierpinskiCodingMap v) =
      {fun _ ↦ (0 : Fin 3), fun _ ↦ 1, fun _ ↦ 2} := by
  have hπ := isCodingMap_sierpinskiCodingMap v
  ext ω
  simp only [Dynamics.mem_postCriticalSet_iff, Dynamics.mem_criticalSet_iff,
    Dynamics.mem_criticalOverlap_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨m, τ, ⟨i, j, hij, hτi, hτj⟩, rfl⟩
    have hmid : sierpinskiCodingMap v τ = (1 / 2 : ℝ) • (v i + v j) :=
      mem_singleton_iff.mp ((image_sierpinskiGasket_inter_eq_singleton hv hij) ▸ ⟨hτi, hτj⟩)
    have hprep : sierpinskiCodingMap v τ =
        sierpinskiMap v (τ 0) (sierpinskiCodingMap v (Dynamics.seqShift τ)) := by
      rw [← hπ.map_seqPrepend, Dynamics.seqPrepend_zero_seqShift]
    set y := sierpinskiCodingMap v (Dynamics.seqShift τ)
    have hy_conv := sierpinskiGasket_subset_convexHull v
      (hπ.mem_attractor (Dynamics.seqShift τ))
    have hτ0_mem : τ 0 = i ∨ τ 0 = j := by
      by_contra hnot; push Not at hnot
      have hc1 := coord_sierpinskiMap_self hv (τ 0) y
      rw [← hprep, hmid, ← sierpinskiMap_apply v j (v i),
        coord_sierpinskiMap_of_ne hv hnot.2 (v i),
        show v i = (equilateralAffineBasis hv) i from rfl,
        (equilateralAffineBasis hv).coord_apply_ne hnot.1] at hc1
      linarith [(coord_bounds_of_mem_convexHull hv hy_conv (τ 0)).1]
    have hshift_const : ∃ k : Fin 3, Dynamics.seqShift τ = fun _ ↦ k := by
      rcases hτ0_mem with h0i | h0j
      · refine ⟨j, (sierpinskiCodingMap_eq_vertex_iff hv _ j).mp ?_⟩
        apply isInjectiveIFS_sierpinskiMap v i
        rw [← h0i, ← hprep, hmid, h0i, sierpinskiMap_apply, add_comm]
      · refine ⟨i, (sierpinskiCodingMap_eq_vertex_iff hv _ i).mp ?_⟩
        apply isInjectiveIFS_sierpinskiMap v j
        rw [← h0j, ← hprep, hmid, h0j, sierpinskiMap_apply]
    rcases hshift_const with ⟨k, hk⟩
    have hiter : Dynamics.seqShift^[m + 1] τ = fun _ ↦ k := by
      funext n; rw [Dynamics.seqShift_iterate]
      simpa [Dynamics.seqShift_apply, Nat.add_assoc] using congr_fun hk (n + m)
    rw [hiter]; fin_cases k <;> simp
  · intro hω
    have hex : ∃ k : Fin 3, ω = fun _ ↦ k := by
      rcases hω with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    rcases hex with ⟨k, rfl⟩
    let i : Fin 3 := k + 1
    have hik : i ≠ k := by fin_cases k <;> decide
    let τ : ℕ → Fin 3 := Dynamics.seqPrepend i (fun _ ↦ k)
    have hτ_eq : sierpinskiCodingMap v τ = (1 / 2 : ℝ) • (v i + v k) := by
      rw [hπ.map_seqPrepend, (sierpinskiCodingMap_eq_vertex_iff hv _ k).mpr rfl,
        sierpinskiMap_apply, add_comm]
    exact ⟨0, τ, ⟨i, k, hik, ⟨v k, vertex_mem_sierpinskiGasket v k,
        by rw [hτ_eq, sierpinskiMap_apply, add_comm]⟩,
      ⟨v i, vertex_mem_sierpinskiGasket v i, by rw [hτ_eq, sierpinskiMap_apply]⟩⟩, rfl⟩

/-- The Sierpiński Gasket iterated function system is post-critically finite with contraction
factor $1/2$. -/
theorem isPcfIFS_sierpinskiMap {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    Dynamics.IsPcfIFS (1 / 2) (sierpinskiMap v) (sierpinskiGasket v) (sierpinskiCodingMap v) :=
  ⟨isHyperbolicIFSWith_sierpinskiMap v, isInjectiveIFS_sierpinskiMap v,
    isCodingMap_sierpinskiCodingMap v, by
      rw [postCriticalSet_sierpinskiGasket_eq hv]; exact Set.toFinite _⟩

/-- Kigami's boundary $V_0 = \pi(\mathcal{P})$ of the Sierpiński Gasket equals the vertex set
`Set.range v` ($\{v_0, v_1, v_2\}$). -/
theorem ifsBoundary_sierpinskiGasket_eq {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    Dynamics.ifsBoundary (sierpinskiMap v) (sierpinskiGasket v) (sierpinskiCodingMap v) =
      Set.range v := by
  rw [Dynamics.ifsBoundary_def, postCriticalSet_sierpinskiGasket_eq hv]
  ext x; simp only [mem_image, mem_insert_iff, mem_singleton_iff, mem_range]
  constructor
  · rintro ⟨ω, rfl | rfl | rfl, rfl⟩
    · exact ⟨0, ((sierpinskiCodingMap_eq_vertex_iff hv _ 0).mpr rfl).symm⟩
    · exact ⟨1, ((sierpinskiCodingMap_eq_vertex_iff hv _ 1).mpr rfl).symm⟩
    · exact ⟨2, ((sierpinskiCodingMap_eq_vertex_iff hv _ 2).mpr rfl).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨fun _ ↦ k, by fin_cases k <;> simp, (sierpinskiCodingMap_eq_vertex_iff hv _ k).mpr rfl⟩

/-- Every vertex $v_i$ belongs to every finite-level Kigami vertex set $V_n$ of the Sierpiński
Gasket. -/
theorem vertex_mem_ifsVertexSet_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (n : ℕ) (i : Fin 3) :
    v i ∈ Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v)
      (sierpinskiCodingMap v) n :=
  Dynamics.monotone_ifsVertexSet (isCodingMap_sierpinskiCodingMap v) (Nat.zero_le n)
    (by rw [Dynamics.ifsVertexSet_zero, ifsBoundary_sierpinskiGasket_eq hv]; exact ⟨i, rfl⟩)

/-- Every edge midpoint $\frac{1}{2}(v_i + v_j)$ belongs to the level-$1$ Kigami vertex set $V_1$
of the Sierpiński Gasket. -/
theorem midpoint_mem_ifsVertexSet_one_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (i j : Fin 3) :
    (1 / 2 : ℝ) • (v i + v j) ∈
      Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v) (sierpinskiCodingMap v) 1 := by
  rw [Dynamics.ifsVertexSet_succ, Dynamics.ifsVertexSet_zero, ifsBoundary_sierpinskiGasket_eq hv]
  exact mem_iUnion.mpr ⟨i, v j, ⟨j, rfl⟩, by simp [add_comm]⟩

/-- Every edge midpoint $\frac{1}{2}(v_i + v_j)$ belongs to $V_n$ for every $n \ge 1$. -/
theorem midpoint_mem_ifsVertexSet_of_pos_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {n : ℕ} (hn : 1 ≤ n) (i j : Fin 3) :
    (1 / 2 : ℝ) • (v i + v j) ∈
      Dynamics.ifsVertexSet (sierpinskiMap v) (sierpinskiGasket v) (sierpinskiCodingMap v) n :=
  Dynamics.monotone_ifsVertexSet (isCodingMap_sierpinskiCodingMap v) hn
    (midpoint_mem_ifsVertexSet_one_sierpinskiGasket hv i j)

/-! ### Section 5: Open Set Condition, Bounded Cell Overlap, and Exact Fractal Dimensions -/

private lemma image_interior_convexHull_subset {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (i : Fin 3) :
    sierpinskiMap v i '' interior (convexHull ℝ (Set.range v)) ⊆
      interior (convexHull ℝ (Set.range v)) := by
  have hint : interior (convexHull ℝ (Set.range v)) =
      {x | ∀ m : Fin 3, 0 < (equilateralAffineBasis hv).coord m x} :=
    (equilateralAffineBasis hv).interior_convexHull
  rw [hint]
  rintro _ ⟨x, hx, rfl⟩ m
  rw [coord_sierpinskiMap hv m i x]
  have hxm : 0 < (equilateralAffineBasis hv).coord m x := hx m
  split_ifs <;> linarith

private lemma disjoint_image_interior_convexHull {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (sierpinskiMap v i '' interior (convexHull ℝ (Set.range v)))
      (sierpinskiMap v j '' interior (convexHull ℝ (Set.range v))) := by
  let b := equilateralAffineBasis hv
  have hint : interior (convexHull ℝ (Set.range v)) = {x | ∀ m : Fin 3, 0 < b.coord m x} :=
    b.interior_convexHull
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxi : 0 < b.coord i x := by rw [hint] at hx; exact hx i
  have hyj : 0 < b.coord j y := by rw [hint] at hy; exact hy j
  have hy_nn : ∀ m : Fin 3, 0 ≤ b.coord m y := fun m ↦ (by rw [hint] at hy; exact (hy m).le)
  have hpair : ({i, j} : Finset (Fin 3)).sum (fun m ↦ b.coord m y) ≤ ∑ m, b.coord m y :=
    Finset.sum_le_univ_sum_of_nonneg hy_nn
  rw [Finset.sum_pair hij, b.sum_coord_apply_eq_one y] at hpair
  have hc1 := coord_sierpinskiMap_self hv i x
  have hc2 := coord_sierpinskiMap_of_ne hv hij y
  rw [hyx] at hc2
  linarith

/-- The Sierpiński Gasket iterated function system satisfies Hutchinson's Open Set Condition,
witnessed by `interior (convexHull ℝ (Set.range v))`. -/
theorem satisfiesOSC_sierpinskiMap {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) : Dynamics.SatisfiesOSC (sierpinskiMap v) :=
  ⟨interior (convexHull ℝ (Set.range v)), isOpen_interior,
    ((Set.finite_range v).isCompact_convexHull ℝ).isBounded.subset interior_subset,
    hv.interior_convexHull_nonempty, image_interior_convexHull_subset hv,
    fun _ _ hij ↦ disjoint_image_interior_convexHull hv hij⟩

private lemma wordMap_image_interior_subset {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (w : Dynamics.Word (Fin 3)) :
    Dynamics.wordMap (sierpinskiMap v) w '' interior (convexHull ℝ (Set.range v)) ⊆
      interior (convexHull ℝ (Set.range v)) := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, image_comp]
    exact (image_mono ih).trans (image_interior_convexHull_subset hv i)

private lemma disjoint_wordMap_interior_of_ne {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) {w₁ w₂ : Dynamics.Word (Fin 3)}
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint (Dynamics.wordMap (sierpinskiMap v) w₁ '' interior (convexHull ℝ (Set.range v)))
      (Dynamics.wordMap (sierpinskiMap v) w₂ '' interior (convexHull ℝ (Set.range v))) := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
  | cons a u₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b u₂ =>
      rw [Dynamics.wordMap_cons, Dynamics.wordMap_cons, image_comp, image_comp]
      by_cases hab : a = b
      · subst hab
        exact Set.disjoint_image_of_injective (isInjectiveIFS_sierpinskiMap v a)
          (ih (Nat.succ.inj hlen) fun h ↦ hne (congr_arg (a :: ·) h))
      · exact (disjoint_image_interior_convexHull hv hab).mono
          (image_mono (wordMap_image_interior_subset hv u₁))
          (image_mono (wordMap_image_interior_subset hv u₂))

private lemma isOpen_wordMap_sierpinskiMap_image (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (w : Dynamics.Word (Fin 3)) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (Dynamics.wordMap (sierpinskiMap v) w '' U) := by
  induction w with
  | nil => simpa using hU
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, image_comp, sierpinskiMap_eq_homothety]
    exact AffineMap.homothety_isOpenMap (v i) (1 / 2 : ℝ) (by norm_num) _ ih

private lemma volume_wordMap_sierpinskiMap_image (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (w : Dynamics.Word (Fin 3)) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume (Dynamics.wordMap (sierpinskiMap v) w '' s) =
      (ENNReal.ofReal (1 / 4 : ℝ)) ^ w.length * MeasureTheory.volume s := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, image_comp, sierpinskiMap_eq_homothety,
      Measure.addHaar_image_homothety, ih, List.length_cons, pow_succ', mul_assoc]
    congr 2; simp; norm_num

/-- **Uniform Finset cell-overlap bound on the Sierpiński Gasket**: for any $c \in \mathbb{R}$,
there exists $M \ge 1$ such that at every resolution $k \in \mathbb{N}$ and center
$x \in \mathbb{R}^2$, any finite family $S$ of length-$k$ words whose cells $K_w$ meet the closed
metric ball of radius $c \cdot \mathrm{diam}(K) / 2^k$ has cardinality $|S| \le M$. -/
theorem exists_sierpinskiCell_overlap_finset_bound {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (c : ℝ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2))
      (S : Finset (Dynamics.Word (Fin 3))),
      (∀ w ∈ S, w.length = k ∧
        (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w ∩
          Metric.closedBall x
            (c * (Metric.diam (sierpinskiGasket v) / (2 : ℝ) ^ k))).Nonempty) →
      S.card ≤ M := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := interior (convexHull ℝ (Set.range v))
  let D : ℝ := Metric.diam (sierpinskiGasket v)
  have hU_pos : 0 < MeasureTheory.volume U := hv.volume_interior_convexHull_pos
  have hU_top : MeasureTheory.volume U ≠ ⊤ := (volume_interior_convexHull_lt_top v).ne
  let Bvol : ℝ≥0∞ := MeasureTheory.volume
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((c + 1) * D))
  have hBvol_top : Bvol ≠ ⊤ := isBounded_closedBall.measure_lt_top.ne
  let M : ℕ := max 1 ⌈Bvol.toReal / (MeasureTheory.volume U).toReal⌉₊
  refine ⟨M, le_max_left _ _, fun k x S hS ↦ ?_⟩
  let R : ℝ := ((1 / 2 : ℝ) ^ k) * ((c + 1) * D)
  have hsub_ball : ∀ w ∈ S,
      Dynamics.wordMap (sierpinskiMap v) w '' U ⊆ Metric.closedBall x R := by
    intro w hw y hy
    rcases hy with ⟨u, huU, rfl⟩
    obtain ⟨hwk, z, hzw, hzx⟩ := hS w hw
    rcases hzw with ⟨q, hqK, rfl⟩
    have huq : dist u q ≤ D :=
      (dist_le_of_mem_convexHull_equilateral hv (interior_subset huU)
        (sierpinskiGasket_subset_convexHull v hqK)).trans_eq (diam_sierpinskiGasket hv).symm
    have hyz : dist (Dynamics.wordMap (sierpinskiMap v) w u)
        (Dynamics.wordMap (sierpinskiMap v) w q) ≤ (1 / 2 : ℝ) ^ k * D := by
      rw [dist_wordMap_sierpinskiMap, hwk]; exact mul_le_mul_of_nonneg_left huq (by positivity)
    rw [mem_closedBall]
    have hpow : D / (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * D := by rw [one_div, inv_pow, div_eq_inv_mul]
    have hzx' := mem_closedBall.mp hzx
    have htri := dist_triangle (Dynamics.wordMap (sierpinskiMap v) w u)
      (Dynamics.wordMap (sierpinskiMap v) w q) x
    dsimp [R]; rw [hpow] at hzx'; linarith
  have hdisj : Set.PairwiseDisjoint (S : Set (Dynamics.Word (Fin 3)))
      (fun w ↦ Dynamics.wordMap (sierpinskiMap v) w '' U) := fun w₁ hw₁ w₂ hw₂ hne ↦
    disjoint_wordMap_interior_of_ne hv ((hS w₁ hw₁).1.trans (hS w₂ hw₂).1.symm) hne
  have hsum_eq : MeasureTheory.volume (⋃ w ∈ S, Dynamics.wordMap (sierpinskiMap v) w '' U) =
      (S.card : ℝ≥0∞) * ((ENNReal.ofReal (1 / 4 : ℝ)) ^ k * MeasureTheory.volume U) := by
    rw [measure_biUnion_finset hdisj fun w _ ↦
      (isOpen_wordMap_sierpinskiMap_image v w isOpen_interior).measurableSet,
      Finset.sum_congr rfl fun w hw ↦ by
        rw [volume_wordMap_sierpinskiMap_image, (hS w hw).1],
      Finset.sum_const, nsmul_eq_mul]
  have hsq : (((1 / 2 : ℝ) ^ k) ^ 2) = (1 / 4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hball_vol : MeasureTheory.volume (Metric.closedBall x R) =
      (ENNReal.ofReal (1 / 4 : ℝ)) ^ k * Bvol := by
    dsimp [R, Bvol]
    rw [Measure.addHaar_closedBall_mul_of_pos MeasureTheory.volume x (by positivity :
      (0 : ℝ) < (1 / 2 : ℝ) ^ k), finrank_euclideanSpace_fin, hsq, ENNReal.ofReal_pow (by norm_num)]
  have hineq : ((ENNReal.ofReal (1 / 4 : ℝ)) ^ k) * ((S.card : ℝ≥0∞) * MeasureTheory.volume U) ≤
      (ENNReal.ofReal (1 / 4 : ℝ)) ^ k * Bvol := by
    rw [← mul_assoc, mul_comm _ (S.card : ℝ≥0∞), mul_assoc, ← hsum_eq, ← hball_vol]
    exact measure_mono (iUnion₂_subset hsub_ball)
  have hcard_mul : (S.card : ℝ≥0∞) * MeasureTheory.volume U ≤ Bvol :=
    (ENNReal.mul_le_mul_iff_right
      (pow_ne_zero k (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp hineq
  have hreal : (S.card : ℝ) * (MeasureTheory.volume U).toReal ≤ Bvol.toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hBvol_top hcard_mul
  have hdiv : (S.card : ℝ) ≤ Bvol.toReal / (MeasureTheory.volume U).toReal :=
    (le_div_iff₀ (ENNReal.toReal_pos hU_pos.ne' hU_top)).mpr hreal
  exact ((Nat.cast_le (α := ℝ)).mp (hdiv.trans (Nat.le_ceil _))).trans (le_max_right _ _)

/-- **Uniform cell-overlap bound on the Sierpiński Gasket**: for any $c \in \mathbb{R}$, there
exists an integer $M \ge 1$ such that at every resolution $k \in \mathbb{N}$ and center
$x \in \mathbb{R}^2$, at most $M$ level-$k$ cells $K_w$ ($|w| = k$) intersect the closed metric
ball of radius $c \cdot \mathrm{diam}(K) / 2^k$. -/
theorem exists_sierpinskiCell_overlap_bound {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (c : ℝ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      (@Finset.filter _ (fun w ↦
        (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w ∩
          Metric.closedBall x
            (c * (Metric.diam (sierpinskiGasket v) / (2 : ℝ) ^ k))).Nonempty)
        (Classical.decPred _) (Dynamics.wordsOfLengthFinset (Fin 3) k)).card ≤ M := by
  obtain ⟨M, hM1, hM⟩ := exists_sierpinskiCell_overlap_finset_bound hv c
  refine ⟨M, hM1, fun k x ↦ hM k x _ fun w hw ↦ ?_⟩
  let _ := Classical.decPred fun u : Dynamics.Word (Fin 3) ↦
    (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) u ∩
      Metric.closedBall x (c * (Metric.diam (sierpinskiGasket v) / (2 : ℝ) ^ k))).Nonempty
  exact ⟨Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_filter.mp hw).1,
    (Finset.mem_filter.mp hw).2⟩

/-- `Set.ncard` formulation of `exists_sierpinskiCell_overlap_bound`. -/
theorem exists_sierpinskiCell_ncard_overlap_bound {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) (c : ℝ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      ({w : Dynamics.Word (Fin 3) | w.length = k ∧
        (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w ∩
          Metric.closedBall x
            (c * (Metric.diam (sierpinskiGasket v) / (2 : ℝ) ^ k))).Nonempty}).ncard ≤ M := by
  classical
  obtain ⟨M, hM1, hM⟩ := exists_sierpinskiCell_overlap_finset_bound hv c
  refine ⟨M, hM1, fun k x ↦ ?_⟩
  let S : Finset (Dynamics.Word (Fin 3)) :=
    {w ∈ Dynamics.wordsOfLengthFinset (Fin 3) k |
      (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w ∩
        Metric.closedBall x (c * (Metric.diam (sierpinskiGasket v) / (2 : ℝ) ^ k))).Nonempty}
  have hEq : {w : Dynamics.Word (Fin 3) | w.length = k ∧
      (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w ∩
        Metric.closedBall x (c * (Metric.diam (sierpinskiGasket v) / (2 : ℝ) ^ k))).Nonempty} =
      (S : Set (Dynamics.Word (Fin 3))) := by
    ext w; simp [S]
  rw [hEq, Set.ncard_coe_finset]
  exact hM k x S fun w hw ↦
    ⟨Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_filter.mp hw).1,
      (Finset.mem_filter.mp hw).2⟩

private lemma two_rpow_log_three_div_log_two : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (by norm_num)]

private lemma pow_two_floor_log_bounds {x : ℝ} (hx : 1 < x) :
    (2 : ℝ) ^ ⌊Real.log x / Real.log 2⌋₊ ≤ x ∧
      x < (2 : ℝ) ^ (⌊Real.log x / Real.log 2⌋₊ + 1) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hk_le : (k : ℝ) ≤ Real.log x / Real.log 2 :=
    Nat.floor_le (div_pos (Real.log_pos hx) hlog2).le
  have hk_lt : Real.log x / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  change (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1)
  constructor
  · rw [← Real.exp_log (pow_pos two_pos k), ← Real.exp_log hx0, Real.log_pow]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hk_le)
  · rw [← Real.exp_log hx0, ← Real.exp_log (pow_pos two_pos (k + 1)), Real.log_pow]
    push_cast
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hk_lt)

private lemma coveringNumber_sierpinskiGasket_le_three_pow
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (k : ℕ) {ε : ℝ≥0}
    (hε : Metric.diam (sierpinskiGasket v) / (2 : ℝ) ^ k ≤ (ε : ℝ)) :
    Metric.coveringNumber ε (sierpinskiGasket v) ≤ (3 ^ k : ℕ) := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Dynamics.wordsOfLengthFinset (Fin 3) k).image
      fun w ↦ Dynamics.wordMap (sierpinskiMap v) w (v 0)
  have hF_sub : (F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ sierpinskiGasket v := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w, _, rfl⟩
    exact Dynamics.ifsCell_subset_of_mapsTo (image_sierpinskiGasket_subset v) w
      ⟨v 0, vertex_mem_sierpinskiGasket v 0, rfl⟩
  have hcov : Metric.IsCover ε (sierpinskiGasket v) (F : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    have hdecomp := Dynamics.attractor_eq_iUnion_ifsCell (iUnion_image_sierpinskiGasket v).symm k
    rcases mem_iUnion₂.mp (hdecomp ▸ hx) with ⟨w, hw, hxw⟩
    have hwk : w.length = k := Dynamics.mem_wordsOfLength_iff.mp hw
    refine mem_iUnion₂.mpr ⟨Dynamics.wordMap (sierpinskiMap v) w (v 0),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Dynamics.mem_wordsOfLengthFinset_iff.mpr hwk)), ?_⟩
    rw [mem_closedBall]
    calc dist x (Dynamics.wordMap (sierpinskiMap v) w (v 0))
        ≤ Metric.diam (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w) :=
          Metric.dist_le_diam_of_mem
            (Dynamics.isCompact_ifsCell (isHyperbolicIFSWith_sierpinskiMap v).continuous
              (isCompact_sierpinskiGasket v) w).isBounded
            hxw ⟨v 0, vertex_mem_sierpinskiGasket v 0, rfl⟩
      _ ≤ Metric.diam (sierpinskiGasket v) / (2 : ℝ) ^ k := by
          have hd := Dynamics.diam_ifsCell_le (isHyperbolicIFSWith_sierpinskiMap v)
            (isCompact_sierpinskiGasket v).isBounded w
          rw [hwk] at hd; push_cast at hd
          rwa [one_div, inv_pow, ← div_eq_inv_mul] at hd
      _ ≤ (ε : ℝ) := hε
  calc Metric.coveringNumber ε (sierpinskiGasket v)
      ≤ (F : Set (EuclideanSpace ℝ (Fin 2))).encard := hcov.coveringNumber_le_encard hF_sub
    _ = (F.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard F
    _ ≤ ((Dynamics.wordsOfLengthFinset (Fin 3) k).card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ = (3 ^ k : ℕ) := by simp

/-- Uniform box scaling of `sierpinskiGasket v` at exponent $\frac{\log 3}{\log 2}$. -/
theorem hasBoxScaling_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    ∃ C : ℝ≥0,
      Metric.HasBoxScaling C (Real.toNNReal (Real.log 3 / Real.log 2)) (sierpinskiGasket v) := by
  let s_real : ℝ := Real.log 3 / Real.log 2
  have hs_pos : 0 < s_real := div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)
  let s : ℝ≥0 := Real.toNNReal s_real
  let D : ℝ := Metric.diam (sierpinskiGasket v)
  have hD_pos : 0 < D := diam_sierpinskiGasket_pos hv
  let C : ℝ≥0 := Real.toNNReal (3 * (D + 1) ^ s_real)
  refine ⟨C, (isCompact_sierpinskiGasket v).isBounded, fun ε hε0 hε1 ↦ ?_⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε0
  rcases le_or_gt D (ε : ℝ) with hD_le | hε_lt_D
  · have hcov0 := coveringNumber_sierpinskiGasket_le_three_pow 0 (by simpa using hD_le)
    have h1_le_C : (1 : ℝ≥0) ≤ C := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
      linarith [Real.one_le_rpow (show (1 : ℝ) ≤ D + 1 by linarith) hs_pos.le]
    have h1_le_inv : (1 : ℝ≥0) ≤ ε⁻¹ ^ (s : ℝ) := by
      simpa only [NNReal.one_rpow] using
        NNReal.rpow_le_rpow ((one_le_inv₀ hε0).mpr hε1) s.coe_nonneg
    exact (by simpa using ENat.toENNReal_mono hcov0 : _ ≤ ((1 : ℝ≥0) : ℝ≥0∞)).trans
      (ENNReal.coe_le_coe.mpr (one_le_mul_of_one_le_of_one_le h1_le_C h1_le_inv))
  · obtain ⟨htwo_m, hD_div_lt⟩ := pow_two_floor_log_bounds ((one_lt_div hε_pos).mpr hε_lt_D)
    let m : ℕ := ⌊Real.log (D / (ε : ℝ)) / Real.log 2⌋₊
    let k : ℕ := m + 1
    have hcov_k : Metric.coveringNumber ε (sierpinskiGasket v) ≤ (3 ^ k : ℕ) :=
      coveringNumber_sierpinskiGasket_le_three_pow k <|
        ((div_lt_iff₀ (pow_pos two_pos k)).mpr
          (by linarith [(div_lt_iff₀ hε_pos).mp hD_div_lt])).le
    have h3m : (3 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ s_real := by
      rw [← two_rpow_log_three_div_log_two, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    have hthree_k : (3 : ℝ) ^ k ≤ (C : ℝ) * ((ε : ℝ)⁻¹) ^ s_real := calc
      (3 : ℝ) ^ k = 3 * ((2 : ℝ) ^ m) ^ s_real := by dsimp [k]; rw [pow_succ', h3m]
      _ ≤ 3 * (D / (ε : ℝ)) ^ s_real :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) htwo_m hs_pos.le) (by norm_num)
      _ = (3 * D ^ s_real) * ((ε : ℝ)⁻¹) ^ s_real := by
        rw [div_eq_mul_inv, Real.mul_rpow hD_pos.le (inv_nonneg.mpr hε_pos.le), mul_assoc]
      _ ≤ (3 * (D + 1) ^ s_real) * ((ε : ℝ)⁻¹) ^ s_real := by gcongr; linarith
      _ = (C : ℝ) * ((ε : ℝ)⁻¹) ^ s_real := by rw [Real.coe_toNNReal _ (by positivity)]
    refine (by simpa using ENat.toENNReal_mono hcov_k : _ ≤ ((3 ^ k : ℕ) : ℝ≥0∞)).trans ?_
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rwa [Real.coe_toNNReal s_real hs_pos.le]

private lemma upperBoxDim_sierpinskiGasket_le {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    Metric.upperBoxDim (sierpinskiGasket v) ≤ ENNReal.ofReal (Real.log 3 / Real.log 2) := by
  obtain ⟨C, hC⟩ := hasBoxScaling_sierpinskiGasket hv
  exact Metric.upperBoxDim_le_of_hasBoxScaling hC

private lemma seqRestrict_eq_of_forall_eq {α : Type*} {x y : ℕ → α} {n : ℕ}
    (h : ∀ k < n, x k = y k) :
    Dynamics.seqRestrict x n = Dynamics.seqRestrict y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_succ, h 0 (Nat.zero_lt_succ n),
      ih (x := Dynamics.seqShift x) (y := Dynamics.seqShift y)
        fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)]

private lemma seqRestrict_getElem {α : Type*} {ω : ℕ → α} {n k : ℕ} (hk : k < n) :
    (Dynamics.seqRestrict ω n)[k]'(by simpa using hk) = ω k := by
  induction n generalizing ω k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [Dynamics.seqRestrict_succ, ih (Nat.succ_lt_succ_iff.mp hk)]

private lemma continuous_sierpinskiCodingMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Continuous (sierpinskiCodingMap v) := by
  have hhyp := isHyperbolicIFSWith_sierpinskiMap v
  have hπ := isCodingMap_sierpinskiCodingMap v
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * Metric.diam (sierpinskiGasket v))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  have hcyl_open : IsOpen (PiNat.wordCylinder (Dynamics.seqRestrict ω N)) := by
    rw [show PiNat.wordCylinder (Dynamics.seqRestrict ω N) =
        ⋂ k : Fin (Dynamics.seqRestrict ω N).length,
          (fun y : ℕ → Fin 3 ↦ y k) ⁻¹' {(Dynamics.seqRestrict ω N)[k]} by
      ext y; simp [PiNat.mem_wordCylinder_iff, Fin.forall_iff]]
    exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.1)
  have hω_mem : ω ∈ PiNat.wordCylinder (Dynamics.seqRestrict ω N) :=
    PiNat.mem_wordCylinder_iff.mpr fun k hk ↦
      (seqRestrict_getElem (by simpa [Dynamics.length_seqRestrict] using hk)).symm
  refine Filter.mem_of_superset (hcyl_open.mem_nhds hω_mem) fun τ hτ ↦ ?_
  have hτ_eq : Dynamics.seqRestrict τ N = Dynamics.seqRestrict ω N :=
    seqRestrict_eq_of_forall_eq fun k hk ↦
      (PiNat.mem_wordCylinder_iff.mp hτ k
        (by simpa [Dynamics.length_seqRestrict] using hk)).trans (seqRestrict_getElem hk)
  have hdist := Metric.dist_le_diam_of_mem
    (Dynamics.isCompact_ifsCell hhyp.continuous (isCompact_sierpinskiGasket v) _).isBounded
    (hτ_eq ▸ hπ.mem_ifsCell_seqRestrict τ N) (hπ.mem_ifsCell_seqRestrict ω N)
  have hdiam := Dynamics.diam_ifsCell_le hhyp (isCompact_sierpinskiGasket v).isBounded
    (Dynamics.seqRestrict ω N)
  rw [Dynamics.length_seqRestrict] at hdiam; push_cast at hdiam
  exact (hdist.trans hdiam).trans_lt (hN N le_rfl)

private lemma uniformBernoulli_singleton_zero (ω : ℕ → Fin 3) :
    Dynamics.bernoulliSymMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) {ω} = 0 := by
  have hp0 : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 3 := fun _ ↦ by norm_num
  have hp1 : ∑ _ : Fin 3, (1 / 3 : ℝ) = 1 := by norm_num
  have hle : ∀ n : ℕ, Dynamics.bernoulliSymMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) {ω} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := fun n ↦ by
    have hmem : ω ∈ PiNat.wordCylinder (Dynamics.seqRestrict ω n) :=
      PiNat.mem_wordCylinder_iff.mpr fun k hk ↦
        (seqRestrict_getElem (by simpa [Dynamics.length_seqRestrict] using hk)).symm
    calc Dynamics.bernoulliSymMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) {ω}
        ≤ Dynamics.bernoulliSymMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
            (PiNat.wordCylinder (Dynamics.seqRestrict ω n)) :=
          measure_mono (singleton_subset_iff.mpr hmem)
      _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by
          rw [Dynamics.bernoulliSymMeasure_wordCylinder hp0 hp1, Dynamics.wordProd_const,
            Dynamics.length_seqRestrict]
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 3 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num))
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

private lemma preimage_ifsCell_subset_wordCylinder_union_finite
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsEquilateralTriangle v)
    (w : Dynamics.Word (Fin 3)) :
    ∃ F : Set (ℕ → Fin 3), F.Finite ∧
      sierpinskiCodingMap v ⁻¹' Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w ⊆
        PiNat.wordCylinder w ∪ F := by
  classical
  have hπ := isCodingMap_sierpinskiCodingMap v
  let k := w.length
  let F : Finset (ℕ → Fin 3) :=
    ((Dynamics.wordsOfLengthFinset (Fin 3) k) ×ˢ (Finset.univ : Finset (Fin 3))).image
      fun p ↦ Dynamics.seqAppendWord p.1 (fun _ ↦ p.2)
  refine ⟨(F : Set (ℕ → Fin 3)), F.finite_toSet, fun ω hω ↦ ?_⟩
  by_cases hpre : Dynamics.seqRestrict ω k = w
  · refine Or.inl (PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ ?_)
    have hjk : j < (Dynamics.seqRestrict ω k).length := by
      simpa [Dynamics.length_seqRestrict] using hj
    have hget : (Dynamics.seqRestrict ω k)[j]? = w[j]? := congr_arg (·[j]?) hpre
    rw [List.getElem?_eq_getElem hjk, List.getElem?_eq_getElem hj, Option.some.injEq] at hget
    exact (seqRestrict_getElem hj).symm.trans hget
  · right
    let u' := Dynamics.seqRestrict ω k
    have hu'k : u'.length = k := Dynamics.length_seqRestrict ω k
    have hinter : sierpinskiCodingMap v ω ∈
        Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) u' ∩
          Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w :=
      ⟨hπ.mem_ifsCell_seqRestrict ω k, hω⟩
    rw [Dynamics.ifsCell_inter_ifsCell_eq_of_ne hπ (isInjectiveIFS_sierpinskiMap v)
      hu'k hpre, ifsBoundary_sierpinskiGasket_eq hv] at hinter
    rcases hinter.1 with ⟨_, ⟨m, rfl⟩, hm_eq⟩
    have hdecomp : ω = Dynamics.seqAppendWord u' (Dynamics.seqShift^[k] ω) :=
      (Dynamics.seqAppendWord_seqRestrict_seqShift ω k).symm
    have hmap_eq : Dynamics.wordMap (sierpinskiMap v) u'
        (sierpinskiCodingMap v (Dynamics.seqShift^[k] ω)) =
          Dynamics.wordMap (sierpinskiMap v) u' (v m) := by
      rw [← hπ.map_seqAppendWord, ← hdecomp, hm_eq]
    have hshift_m : Dynamics.seqShift^[k] ω = fun _ ↦ m :=
      (sierpinskiCodingMap_eq_vertex_iff hv _ m).mp
        (Dynamics.injective_wordMap (isInjectiveIFS_sierpinskiMap v) u' hmap_eq)
    rw [hdecomp, hshift_m]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(u', m), Finset.mem_product.mpr
        ⟨Dynamics.mem_wordsOfLengthFinset_iff.mpr hu'k, Finset.mem_univ m⟩, rfl⟩)

private lemma ofReal_log_three_div_log_two_le_dimH {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    ENNReal.ofReal (Real.log 3 / Real.log 2) ≤ dimH (sierpinskiGasket v) := by
  let P : Measure (ℕ → Fin 3) := Dynamics.bernoulliSymMeasure (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
  have hp0 : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 3 := fun _ ↦ by norm_num
  have hp1 : ∑ _ : Fin 3, (1 / 3 : ℝ) = 1 := by norm_num
  have hmeas_π : Measurable (sierpinskiCodingMap v) := (continuous_sierpinskiCodingMap v).measurable
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := P.map (sierpinskiCodingMap v)
  have hπ := isCodingMap_sierpinskiCodingMap v
  have hμK_ne0 : μ (sierpinskiGasket v) ≠ 0 := by
    rw [Measure.map_apply hmeas_π (isClosed_sierpinskiGasket v).measurableSet,
      ← hπ.range_eq, show sierpinskiCodingMap v ⁻¹' Set.range (sierpinskiCodingMap v) = Set.univ
        by ext; simp]
    have hnil : PiNat.wordCylinder ([] : Dynamics.Word (Fin 3)) = Set.univ := by ext; simp
    rw [← hnil, Dynamics.bernoulliSymMeasure_wordCylinder hp0 hp1 []]; simp
  have hμKc : μ (sierpinskiGasket v)ᶜ = 0 := by
    rw [Measure.map_apply hmeas_π (isClosed_sierpinskiGasket v).measurableSet.compl,
      ← hπ.range_eq, show sierpinskiCodingMap v ⁻¹' (Set.range (sierpinskiCodingMap v))ᶜ = ∅
        by ext; simp, measure_empty]
  have hμ_cell : ∀ w : Dynamics.Word (Fin 3),
      μ (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w) ≤
        ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length) := fun w ↦ by
    rw [Measure.map_apply hmeas_π
      (Dynamics.isCompact_ifsCell (isHyperbolicIFSWith_sierpinskiMap v).continuous
        (isCompact_sierpinskiGasket v) w).isClosed.measurableSet]
    obtain ⟨F, hF_fin, hsub⟩ := preimage_ifsCell_subset_wordCylinder_union_finite hv w
    have hF0 : P F = 0 := by
      rw [← Set.biUnion_of_singleton F]
      exact (measure_biUnion_null_iff hF_fin.countable).mpr
        fun ω _ ↦ uniformBernoulli_singleton_zero ω
    calc P (sierpinskiCodingMap v ⁻¹' Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w)
        ≤ P (PiNat.wordCylinder w) + P F := (measure_mono hsub).trans (measure_union_le _ _)
      _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length) := by
          rw [hF0, add_zero, Dynamics.bernoulliSymMeasure_wordCylinder hp0 hp1 w,
            Dynamics.wordProd_const]
  obtain ⟨M, hM1, hM⟩ := exists_sierpinskiCell_overlap_finset_bound hv 1
  let D : ℝ := Metric.diam (sierpinskiGasket v)
  have hD_pos : 0 < D := diam_sierpinskiGasket_pos hv
  let s : ℝ := Real.log 3 / Real.log 2
  have hs_pos : 0 < s := div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)
  let C : ℝ := (M : ℝ) * (2 / D) ^ s
  have hC_pos : 0 < C :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.rpow_pos_of_pos (by positivity) _)
  refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hμK_ne0 fun x _ ↦
    ⟨C, hC_pos, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hD_pos] with r ⟨hr_pos, hr_lt_D⟩
  obtain ⟨htwo_k_le, hD_r_lt⟩ := pow_two_floor_log_bounds ((one_lt_div hr_pos).mpr hr_lt_D)
  let k : ℕ := ⌊Real.log (D / r) / Real.log 2⌋₊
  have hr_le_scale : r ≤ 1 * (D / (2 : ℝ) ^ k) := by
    rw [one_mul, le_div_iff₀ (pow_pos two_pos k)]
    linarith [(le_div_iff₀ hr_pos).mp htwo_k_le]
  have hhalf_k_lt : (1 / 2 : ℝ) ^ k ≤ (2 / D) * r := by
    rw [one_div, inv_pow, inv_le_comm₀ (pow_pos two_pos k)
      (mul_pos (div_pos two_pos hD_pos) hr_pos)]
    have h1 := (div_lt_iff₀ hr_pos).mp hD_r_lt
    rw [pow_succ'] at h1; field_simp [hD_pos.ne', hr_pos.ne']; linarith
  classical
  let S : Finset (Dynamics.Word (Fin 3)) :=
    {w ∈ Dynamics.wordsOfLengthFinset (Fin 3) k |
      (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w ∩
        Metric.closedBall x (1 * (D / (2 : ℝ) ^ k))).Nonempty}
  have hS_bound : S.card ≤ M := hM k x S fun w hw ↦
    ⟨Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_filter.mp hw).1,
      (Finset.mem_filter.mp hw).2⟩
  have hball_sub : Metric.ball x r ∩ sierpinskiGasket v ⊆
      ⋃ w ∈ S, Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w := by
    rintro y ⟨hy_ball, hyK⟩
    have hdecomp := Dynamics.attractor_eq_iUnion_ifsCell (iUnion_image_sierpinskiGasket v).symm k
    rcases mem_iUnion₂.mp (hdecomp ▸ hyK) with ⟨w, hw, hyw⟩
    exact mem_biUnion (Finset.mem_filter.mpr
      ⟨Dynamics.mem_wordsOfLengthFinset_iff.mpr (Dynamics.mem_wordsOfLength_iff.mp hw),
        ⟨y, hyw, Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_le_scale hy_ball)⟩⟩) hyw
  have hball_meas_eq : μ (Metric.ball x r) = μ (Metric.ball x r ∩ sierpinskiGasket v) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc μ (Metric.ball x r)
        ≤ μ ((Metric.ball x r ∩ sierpinskiGasket v) ∪ (sierpinskiGasket v)ᶜ) :=
          measure_mono fun y hy ↦ by
            by_cases hyK : y ∈ sierpinskiGasket v
            · exact Or.inl ⟨hy, hyK⟩
            · exact Or.inr hyK
      _ ≤ μ (Metric.ball x r ∩ sierpinskiGasket v) + μ (sierpinskiGasket v)ᶜ := measure_union_le _ _
      _ = μ (Metric.ball x r ∩ sierpinskiGasket v) := by rw [hμKc, add_zero]
  have h3k_le : (1 / 3 : ℝ) ^ k ≤ (2 / D) ^ s * r ^ s := by
    have h2k : ((2 : ℝ) ^ k) ^ s = (3 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm, Real.rpow_mul two_pos.le,
        two_rpow_log_three_div_log_two, Real.rpow_natCast]
    have h3_eq : (1 / 3 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ s := by
      rw [one_div, one_div, inv_pow, inv_pow, Real.inv_rpow (pow_nonneg zero_le_two k), h2k]
    rw [h3_eq, ← Real.mul_rpow (by positivity) hr_pos.le]
    exact Real.rpow_le_rpow (by positivity) hhalf_k_lt hs_pos.le
  calc μ (Metric.ball x r)
      ≤ μ (⋃ w ∈ S, Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w) :=
        hball_meas_eq.trans_le (measure_mono hball_sub)
    _ ≤ ∑ w ∈ S, μ (Dynamics.ifsCell (sierpinskiMap v) (sierpinskiGasket v) w) :=
        measure_biUnion_finset_le S _
    _ ≤ ∑ _w ∈ S, ENNReal.ofReal ((1 / 3 : ℝ) ^ k) := Finset.sum_le_sum fun w hw ↦
        (Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_filter.mp hw).1) ▸ hμ_cell w
    _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal ((1 / 3 : ℝ) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_bound) zero_le
    _ = ENNReal.ofReal ((M : ℝ) * (1 / 3 : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    _ ≤ ENNReal.ofReal (C * r ^ s) := ENNReal.ofReal_le_ofReal <| by
        dsimp [C]; linarith [mul_le_mul_of_nonneg_left h3k_le (Nat.cast_nonneg (α := ℝ) M)]

/-- Exact Hausdorff dimension of the Sierpiński Gasket:
$\dim_{\mathrm{H}}(\mathrm{SG}) = \frac{\log 3}{\log 2}$. -/
theorem dimH_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    dimH (sierpinskiGasket v) = ENNReal.ofReal (Real.log 3 / Real.log 2) :=
  le_antisymm
    ((Metric.dimH_le_lowerBoxDim (sierpinskiGasket v)).trans <|
      (Metric.lowerBoxDim_le_upperBoxDim (sierpinskiGasket v)).trans <|
        upperBoxDim_sierpinskiGasket_le hv)
    (ofReal_log_three_div_log_two_le_dimH hv)

/-- Exact lower box-counting dimension of the Sierpiński Gasket:
$\underline{\dim}_{\mathrm{B}}(\mathrm{SG}) = \frac{\log 3}{\log 2}$. -/
theorem lowerBoxDim_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    Metric.lowerBoxDim (sierpinskiGasket v) = ENNReal.ofReal (Real.log 3 / Real.log 2) :=
  le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim (sierpinskiGasket v)).trans <|
      upperBoxDim_sierpinskiGasket_le hv)
    ((dimH_sierpinskiGasket hv).symm.le.trans (Metric.dimH_le_lowerBoxDim (sierpinskiGasket v)))

/-- Exact upper box-counting dimension of the Sierpiński Gasket:
$\overline{\dim}_{\mathrm{B}}(\mathrm{SG}) = \frac{\log 3}{\log 2}$. -/
theorem upperBoxDim_sierpinskiGasket {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsEquilateralTriangle v) :
    Metric.upperBoxDim (sierpinskiGasket v) = ENNReal.ofReal (Real.log 3 / Real.log 2) :=
  le_antisymm
    (upperBoxDim_sierpinskiGasket_le hv)
    ((lowerBoxDim_sierpinskiGasket hv).symm.le.trans
      (Metric.lowerBoxDim_le_upperBoxDim (sierpinskiGasket v)))

end Papers.arxiv_2410_03144
