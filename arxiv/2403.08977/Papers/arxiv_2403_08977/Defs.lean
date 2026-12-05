module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Chacón-Rivera, Pablo Pérez-Lantero,
   "On maximum-sum matchings of bichromatic points", arXiv:2403.08977,
   https://arxiv.org/abs/2403.08977. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Maximum-Sum Matchings of Bichromatic Points

This module defines the planar geometric objects, admissible continuous semi-metrics (properties
P1--P4), bichromatic max-sum matchings, and half-plane/region families `H(p, q)`, `h(p, q)`, and
`S(p, q)` used in Chacón-Rivera and Pérez-Lantero, *On maximum-sum matchings of bichromatic
points* (`arXiv:2403.08977`).

## Main definitions

- `Papers.arxiv_2403_08977.Point`: the Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`).
- `Papers.arxiv_2403_08977.quadrance`: squared Euclidean distance `‖p - q‖ ^ 2`.
- `Papers.arxiv_2403_08977.diametralDisk`: closed disk `ℬ(pq)` with diameter `pq`.
- `Papers.arxiv_2403_08977.lineThrough`, `Papers.arxiv_2403_08977.projOntoLine`: the affine
  line `ℓ(pq)` and orthogonal projection onto `ℓ(pq)`.
- `Papers.arxiv_2403_08977.ray`, `Papers.arxiv_2403_08977.wedge`,
  `Papers.arxiv_2403_08977.triangle`: the ray `τ(pq)`, convex wedge `ω(pqr)`, and triangle
  `Δ pqr`.
- `Papers.arxiv_2403_08977.IsAdmissibleSemiMetric`: continuous semi-metric on `ℝ²` satisfying
  properties P1--P4.
- `Papers.arxiv_2403_08977.IsMaxSumMatching`, `Papers.arxiv_2403_08977.IsMaxSumMatchingFin`,
  `Papers.arxiv_2403_08977.IsMaxSumTriple`: max-sum bichromatic matchings.
- `Papers.arxiv_2403_08977.upperRegion`, `Papers.arxiv_2403_08977.lowerRegion`,
  `Papers.arxiv_2403_08977.strip`: the regions `H(p, q)`, `h(p, q)`, and `S(p, q)`.
-/

public section

namespace Papers.arxiv_2403_08977

/-- The Euclidean plane `ℝ²`, modeled canonically as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Quadrance (squared Euclidean distance) -/

/-- Squared Euclidean distance (Euclidean quadrance) `‖p - q‖ ^ 2` between two planar points. -/
noncomputable def quadrance (p q : Point) : ℝ := ‖p - q‖ ^ 2

/-- Quadrance equals the square of the Euclidean distance. -/
theorem quadrance_eq_dist_sq (p q : Point) : quadrance p q = dist p q ^ 2 := by
  simp only [quadrance, dist_eq_norm]

/-- Quadrance is nonnegative. -/
theorem quadrance_nonneg (p q : Point) : 0 ≤ quadrance p q := sq_nonneg _

/-- Quadrance from a point to itself vanishes. -/
@[simp]
theorem quadrance_self (p : Point) : quadrance p p = 0 := by
  simp only [quadrance, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]

/-- Quadrance is symmetric. -/
theorem quadrance_symm (p q : Point) : quadrance p q = quadrance q p := by
  simp only [quadrance, norm_sub_rev]

/-- Expansion of `quadrance p x - quadrance q x` in terms of the inner product. -/
theorem quadrance_sub_eq_inner (p q x : Point) :
    quadrance p x - quadrance q x = ‖p‖ ^ 2 - ‖q‖ ^ 2 + 2 * inner ℝ (q - p) x := by
  simp only [quadrance, norm_sub_sq_real, inner_sub_left]
  ring

/-- Difference of quadrance differences is linear in `x - y`. -/
theorem quadrance_sub_sub_eq_inner (p q x y : Point) :
    (quadrance p x - quadrance q x) - (quadrance p y - quadrance q y) =
      2 * inner ℝ (q - p) (x - y) := by
  rw [quadrance_sub_eq_inner p q x, quadrance_sub_eq_inner p q y, inner_sub_right]
  ring

/-- Quadrance is continuous on `ℝ² × ℝ²`. -/
@[fun_prop]
theorem continuous_quadrance : Continuous (Function.uncurry quadrance) := by
  unfold Function.uncurry quadrance
  fun_prop

/-! ### Diametral disks -/

/-- The closed diametral disk `ℬ(pq)` having segment `pq` as diameter, i.e., centered at
`midpoint ℝ p q` with radius `dist p q / 2`. -/
noncomputable def diametralDisk (p q : Point) : Set Point :=
  Metric.closedBall (midpoint ℝ p q) (dist p q / 2)

/-- Membership in `diametralDisk p q` in terms of distance to the midpoint. -/
theorem mem_diametralDisk_iff (p q x : Point) :
    x ∈ diametralDisk p q ↔ dist x (midpoint ℝ p q) ≤ dist p q / 2 :=
  Metric.mem_closedBall

/-- Thales' characterization: `x ∈ ℬ(pq)` if and only if `⟪x - p, x - q⟫ ≤ 0`. -/
theorem mem_diametralDisk_iff_inner_nonpos (p q x : Point) :
    x ∈ diametralDisk p q ↔ inner ℝ (x - p) (x - q) ≤ 0 := by
  rw [mem_diametralDisk_iff, dist_eq_norm, dist_eq_norm]
  have hmid : x - midpoint ℝ p q = (1 / 2 : ℝ) • ((x - p) + (x - q)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hsq : ‖x - midpoint ℝ p q‖ ^ 2 - (‖p - q‖ / 2) ^ 2 = inner ℝ (x - p) (x - q) := by
    rw [hmid, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow,
      norm_add_sq_real]
    have hqp : ‖p - q‖ ^ 2 = ‖(x - p) - (x - q)‖ ^ 2 := by
      have : (x - p) - (x - q) = q - p := by abel
      rw [this, norm_sub_rev]
    rw [div_pow ‖p - q‖ 2, hqp, norm_sub_sq_real (x - p) (x - q)]
    ring
  constructor
  · intro h
    have hle : ‖x - midpoint ℝ p q‖ ^ 2 ≤ (‖p - q‖ / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  · intro h
    have hnonneg : 0 ≤ ‖p - q‖ / 2 := by positivity
    nlinarith [hsq, h, hnonneg, norm_nonneg (x - midpoint ℝ p q)]

/-- The endpoint `p` belongs to `ℬ(pq)`. -/
@[simp]
theorem left_mem_diametralDisk (p q : Point) : p ∈ diametralDisk p q := by
  rw [mem_diametralDisk_iff_inner_nonpos, sub_self, inner_zero_left]

/-- The endpoint `q` belongs to `ℬ(pq)`. -/
@[simp]
theorem right_mem_diametralDisk (p q : Point) : q ∈ diametralDisk p q := by
  rw [mem_diametralDisk_iff_inner_nonpos, sub_self, inner_zero_right]

/-- The diametral disk `ℬ(pq)` is symmetric in `p` and `q`. -/
theorem diametralDisk_comm (p q : Point) : diametralDisk p q = diametralDisk q p := by
  ext x
  rw [mem_diametralDisk_iff_inner_nonpos, mem_diametralDisk_iff_inner_nonpos, real_inner_comm]

/-- Every diametral disk is convex. -/
theorem convex_diametralDisk (p q : Point) : Convex ℝ (diametralDisk p q) :=
  convex_closedBall (midpoint ℝ p q) (dist p q / 2)

/-- Every diametral disk is closed. -/
theorem isClosed_diametralDisk (p q : Point) : IsClosed (diametralDisk p q) :=
  Metric.isClosed_closedBall

/-- Every diametral disk is compact. -/
theorem isCompact_diametralDisk (p q : Point) : IsCompact (diametralDisk p q) :=
  isCompact_closedBall (midpoint ℝ p q) (dist p q / 2)

/-! ### Lines, orthogonal projections, rays, wedges, and triangles -/

/-- The affine line `ℓ(pq)` spanned by `p` and `q`. -/
noncomputable def lineThrough (p q : Point) : AffineSubspace ℝ Point :=
  affineSpan ℝ ({p, q} : Set Point)

/-- `p` lies on `lineThrough p q`. -/
@[simp]
theorem left_mem_lineThrough (p q : Point) : p ∈ lineThrough p q :=
  left_mem_affineSpan_pair ℝ p q

/-- `q` lies on `lineThrough p q`. -/
@[simp]
theorem right_mem_lineThrough (p q : Point) : q ∈ lineThrough p q :=
  right_mem_affineSpan_pair ℝ p q

/-- `lineThrough p q` is symmetric in `p` and `q`. -/
theorem lineThrough_comm (p q : Point) : lineThrough p q = lineThrough q p :=
  AffineSubspace.affineSpan_pair_comm

/-- Parametric characterization of membership in `lineThrough p q`. -/
theorem mem_lineThrough_iff (p q x : Point) :
    x ∈ lineThrough p q ↔ ∃ r : ℝ, r • (q - p) = x - p := by
  unfold lineThrough
  constructor
  · intro hx
    have hvadd : (x - p) +ᵥ p ∈ line[ℝ, p, q] := by
      simpa only [vadd_eq_add, sub_add_cancel] using hx
    simpa only [vsub_eq_sub] using (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hvadd
  · rintro ⟨r, hr⟩
    have hvadd : (x - p) +ᵥ p ∈ line[ℝ, p, q] :=
      (vadd_left_mem_affineSpan_pair (k := ℝ)).mpr ⟨r, by simpa only [vsub_eq_sub] using hr⟩
    simpa only [vadd_eq_add, sub_add_cancel] using hvadd

/-- Orthogonal projection of `z` onto the affine line `ℓ(pq)`. -/
noncomputable def projOntoLine (p q z : Point) : Point :=
  p + (lineThrough p q).direction.starProjection (z - p)

/-- The orthogonal projection of `z` onto `ℓ(pq)` lies on `ℓ(pq)`. -/
theorem projOntoLine_mem (p q z : Point) : projOntoLine p q z ∈ lineThrough p q := by
  have hmem := (lineThrough p q).direction.starProjection_apply_mem (z - p)
  have hvadd := AffineSubspace.vadd_mem_of_mem_direction hmem (left_mem_lineThrough p q)
  simpa only [projOntoLine, vadd_eq_add, add_comm] using hvadd

/-- The projection error `z - projOntoLine p q z` is orthogonal to `q - p`. -/
theorem inner_sub_projOntoLine_eq_zero (p q z : Point) :
    inner ℝ (z - projOntoLine p q z) (q - p) = 0 := by
  have horth := (lineThrough p q).direction.sub_starProjection_mem_orthogonal (z - p)
  have hdir : q - p ∈ (lineThrough p q).direction := by
    change q -ᵥ p ∈ (affineSpan ℝ ({p, q} : Set Point)).direction
    rw [direction_affineSpan]
    exact vsub_rev_mem_vectorSpan_pair ℝ p q
  have hzero := (Submodule.mem_orthogonal _ _).mp horth (q - p) hdir
  have hsub : z - projOntoLine p q z =
      (z - p) - (lineThrough p q).direction.starProjection (z - p) := by
    simp only [projOntoLine]; abel
  rw [hsub, real_inner_comm, hzero]

/-- Explicit parameter formula for orthogonal projection onto `ℓ(pq)` when `p ≠ q`. -/
theorem projOntoLine_eq_add_smul {p q : Point} (hpq : p ≠ q) (z : Point) :
    projOntoLine p q z = p + (inner ℝ (z - p) (q - p) / ‖q - p‖ ^ 2) • (q - p) := by
  have hmem : projOntoLine p q z ∈ lineThrough p q := projOntoLine_mem p q z
  obtain ⟨t, ht⟩ := (mem_lineThrough_iff p q (projOntoLine p q z)).mp hmem
  have hproj : projOntoLine p q z = p + t • (q - p) := by
    calc
      projOntoLine p q z = p + (projOntoLine p q z - p) := by abel
      _ = p + t • (q - p) := by rw [ht]
  have horth : inner ℝ (z - projOntoLine p q z) (q - p) = 0 :=
    inner_sub_projOntoLine_eq_zero p q z
  have hnorm_pos : 0 < ‖q - p‖ ^ 2 := by
    have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    positivity
  have ht_eq : t = inner ℝ (z - p) (q - p) / ‖q - p‖ ^ 2 := by
    have h1 : z - projOntoLine p q z = (z - p) - t • (q - p) := by
      rw [hproj]; abel
    rw [h1, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      at horth
    exact eq_div_of_mul_eq (ne_of_gt hnorm_pos) (by linarith)
  rw [hproj, ht_eq]

/-- Orthogonal projection onto `ℓ(pq)` is symmetric in `p` and `q`. -/
theorem projOntoLine_comm (p q z : Point) : projOntoLine p q z = projOntoLine q p z := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [projOntoLine_eq_add_smul hpq z, projOntoLine_eq_add_smul (Ne.symm hpq) z]
    have hnorm_ne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
    have h1 : inner ℝ (z - q) (p - q) = ‖q - p‖ ^ 2 - inner ℝ (z - p) (q - p) := by
      have hz : z - q = (z - p) - (q - p) := by abel
      have hp : p - q = -(q - p) := by abel
      rw [hz, hp, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    rw [h1, norm_sub_rev p q]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring

/-- Orthogonal projection preserves points already on `ℓ(pq)`. -/
theorem projOntoLine_eq_self {p q z : Point} (hz : z ∈ lineThrough p q) :
    projOntoLine p q z = z := by
  unfold projOntoLine
  have hdir : z - p ∈ (lineThrough p q).direction :=
    AffineSubspace.vsub_mem_direction hz (left_mem_lineThrough p q)
  rw [(Submodule.starProjection_eq_self_iff (K := (lineThrough p q).direction)).mpr hdir]
  abel

/-- The closed ray `τ(pq)` with apex `p` passing through `q`. -/
def ray (p q : Point) : Set Point :=
  { x : Point | ∃ t : ℝ, 0 ≤ t ∧ x = p + t • (q - p) }

/-- Membership characterization of `ray p q`. -/
theorem mem_ray_iff (p q x : Point) :
    x ∈ ray p q ↔ ∃ t : ℝ, 0 ≤ t ∧ x = p + t • (q - p) := Iff.rfl

/-- The apex `p` belongs to `τ(pq)`. -/
@[simp]
theorem left_mem_ray (p q : Point) : p ∈ ray p q :=
  ⟨0, le_rfl, by simp⟩

/-- The point `q` belongs to `τ(pq)`. -/
@[simp]
theorem right_mem_ray (p q : Point) : q ∈ ray p q :=
  ⟨1, zero_le_one, by simp⟩

/-- The closed segment `pq` is contained in the ray `τ(pq)`. -/
theorem segment_subset_ray (p q : Point) : segment ℝ p q ⊆ ray p q := by
  intro x hx
  rw [segment_eq_image'] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht.1, rfl⟩

/-- Parameter characterization of `segment ℝ p q` along `ℓ(pq)` when `p ≠ q`. -/
theorem add_smul_mem_segment_iff {p q : Point} (hpq : p ≠ q) (t : ℝ) :
    p + t • (q - p) ∈ segment ℝ p q ↔ 0 ≤ t ∧ t ≤ 1 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨s, hs, heq⟩
    have hsub : s • (q - p) = t • (q - p) := add_left_cancel heq
    have hst : s = t := smul_left_injective ℝ (sub_ne_zero.mpr hpq.symm) hsub
    rwa [← hst]
  · intro ht
    exact ⟨t, ht, rfl⟩

/-- Parameter characterization of `τ(pq) \ pq` along `ℓ(pq)` when `p ≠ q`. -/
theorem add_smul_mem_ray_diff_segment_iff {p q : Point} (hpq : p ≠ q) (t : ℝ) :
    p + t • (q - p) ∈ ray p q \ segment ℝ p q ↔ 1 < t := by
  rw [Set.mem_sdiff, mem_ray_iff, add_smul_mem_segment_iff hpq]
  constructor
  · rintro ⟨⟨s, hs, heq⟩, hnot⟩
    have hst : t = s :=
      smul_left_injective ℝ (sub_ne_zero.mpr hpq.symm) (add_left_cancel heq)
    subst hst
    by_contra hle
    exact hnot ⟨hs, le_of_not_gt hle⟩
  · intro ht
    exact ⟨⟨t, by linarith, rfl⟩, fun h ↦ by linarith [h.2]⟩

/-- Parameter characterization of `τ(qp) \ pq` along `ℓ(pq)` when `p ≠ q`. -/
theorem add_smul_mem_ray_symm_diff_segment_iff {p q : Point} (hpq : p ≠ q) (t : ℝ) :
    p + t • (q - p) ∈ ray q p \ segment ℝ p q ↔ t < 0 := by
  have heq : p + t • (q - p) = q + (1 - t) • (p - q) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [heq, segment_symm, add_smul_mem_ray_diff_segment_iff hpq.symm]
  constructor <;> intro h <;> linarith

/-- The convex wedge `ω(pqr)` with apex `p` bounded by the rays `τ(pq)` and `τ(pr)`. -/
def wedge (p q r : Point) : Set Point :=
  { x : Point | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = p + s • (q - p) + t • (r - p) }

/-- Membership characterization of `wedge p q r`. -/
theorem mem_wedge_iff (p q r x : Point) :
    x ∈ wedge p q r ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = p + s • (q - p) + t • (r - p) :=
  Iff.rfl

/-- `wedge p q r` is symmetric in `q` and `r`. -/
theorem wedge_comm (p q r : Point) : wedge p q r = wedge p r q := by
  ext x
  simp only [mem_wedge_iff]
  constructor <;> rintro ⟨s, t, hs, ht, hx⟩ <;> exact ⟨t, s, ht, hs, by rw [hx]; abel⟩

/-- Every convex wedge `ω(pqr)` is convex. -/
theorem convex_wedge (p q r : Point) : Convex ℝ (wedge p q r) := by
  rintro x ⟨sx, tx, hsx, htx, rfl⟩ y ⟨sy, ty, hsy, hty, rfl⟩ a b ha hb hab
  refine ⟨a * sx + b * sy, a * tx + b * ty, by positivity, by positivity, ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  linear_combination (p i) * hab

/-- The wedge `ω(pqr)` equals the convex hull of the union of the rays `τ(pq)` and `τ(pr)`. -/
theorem wedge_eq_convexHull_ray_union (p q r : Point) :
    wedge p q r = convexHull ℝ (ray p q ∪ ray p r) := by
  apply Set.Subset.antisymm
  · rintro x ⟨s, t, hs, ht, rfl⟩
    have h1 : p + (2 * s) • (q - p) ∈ convexHull ℝ (ray p q ∪ ray p r) :=
      subset_convexHull ℝ _ (Or.inl ⟨2 * s, by linarith, rfl⟩)
    have h2 : p + (2 * t) • (r - p) ∈ convexHull ℝ (ray p q ∪ ray p r) :=
      subset_convexHull ℝ _ (Or.inr ⟨2 * t, by linarith, rfl⟩)
    have hcomb := convex_convexHull ℝ (ray p q ∪ ray p r) h1 h2
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hcomb using 1
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  · refine convexHull_min ?_ (convex_wedge p q r)
    rintro x (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨s, 0, hs, le_rfl, by simp⟩
    · exact ⟨0, t, le_rfl, ht, by simp⟩

/-- The closed triangle `Δ pqr` with vertices `p`, `q`, `r`. -/
def triangle (p q r : Point) : Set Point :=
  convexHull ℝ ({p, q, r} : Set Point)

/-- Barycentric membership characterization of the triangle `Δ pqr`. -/
theorem mem_triangle_iff (p q r x : Point) :
    x ∈ triangle p q r ↔
      ∃ la lb lc : ℝ, 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ la + lb + lc = 1 ∧
        x = la • p + lb • q + lc • r := by
  let S : Set Point :=
    { y | ∃ la lb lc : ℝ, 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ la + lb + lc = 1 ∧
      y = la • p + lb • q + lc • r }
  have hS_conv : Convex ℝ S := by
    rintro y ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, h₁, rfl⟩ z ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, h₂, rfl⟩
      u v hu hv huv
    refine ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, u * c₁ + v * c₂,
      by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro hx
    have hsub : triangle p q r ⊆ S := by
      refine convexHull_min ?_ hS_conv
      rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    exact hsub hx
  · rintro ⟨la, lb, lc, hla, hlb, hlc, hsum, rfl⟩
    have hp : p ∈ triangle p q r := subset_convexHull ℝ {p, q, r} (by simp)
    have hq : q ∈ triangle p q r := subset_convexHull ℝ {p, q, r} (by simp)
    have hr : r ∈ triangle p q r := subset_convexHull ℝ {p, q, r} (by simp)
    by_cases hbc : lb + lc = 0
    · have hlb0 : lb = 0 := by linarith
      have hlc0 : lc = 0 := by linarith
      have hla1 : la = 1 := by linarith
      simpa only [hla1, hlb0, hlc0, one_smul, zero_smul, add_zero] using hp
    · have hpos : 0 < lb + lc := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      have hqr : (lb / (lb + lc)) • q + (lc / (lb + lc)) • r ∈ triangle p q r :=
        convex_convexHull ℝ _ hq hr (div_nonneg hlb hpos.le) (div_nonneg hlc hpos.le)
          (by field_simp)
      have hcomb := convex_convexHull ℝ _ hp hqr hla hpos.le (by linarith)
      have heq : la • p + lb • q + lc • r =
          la • p + (lb + lc) • ((lb / (lb + lc)) • q + (lc / (lb + lc)) • r) := by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
      exact heq.symm ▸ hcomb

/-- The triangle `Δ pqr` is contained in the wedge `ω(pqr)`. -/
theorem triangle_subset_wedge (p q r : Point) : triangle p q r ⊆ wedge p q r := by
  intro x hx
  rw [mem_triangle_iff] at hx
  obtain ⟨la, lb, lc, _, hlb, hlc, hsum, rfl⟩ := hx
  refine ⟨lb, lc, hlb, hlc, ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  linear_combination (p i) * hsum

/-! ### Admissible continuous semi-metrics (Properties P1--P4) -/

/-- A continuous semi-metric on `ℝ²` satisfying properties P1--P4 of Chacón-Rivera and
Pérez-Lantero (`arXiv:2403.08977`):
- continuity on `ℝ² × ℝ²`;
- P1: `d(x, y) ≥ 0` for all `x, y ∈ ℝ²`;
- P2: `d(x, x) = 0` for all `x ∈ ℝ²`;
- P3: `d(x, y) = d(y, x)` for all `x, y ∈ ℝ²`;
- P4: for distinct `p, q ∈ ℝ²` and `t ∈ ℝ`, `{z ∈ ℝ² | d(p, z) - d(q, z) = t}` is connected. -/
structure IsAdmissibleSemiMetric (d : Point → Point → ℝ) : Prop where
  /-- `d` is continuous on `ℝ² × ℝ²`. -/
  continuous : Continuous (Function.uncurry d)
  /-- Property P1: nonnegativity. -/
  nonneg : ∀ x y : Point, 0 ≤ d x y
  /-- Property P2: zero self-distance. -/
  self_eq_zero : ∀ x : Point, d x x = 0
  /-- Property P3: symmetry. -/
  symm : ∀ x y : Point, d x y = d y x
  /-- Property P4: connected difference level sets for distinct points (`IsPreconnected` allows
  empty level sets, as for Euclidean distance when `|t| > ‖p - q‖`). -/
  levelSet_connected : ∀ p q : Point, p ≠ q → ∀ t : ℝ,
    IsPreconnected { z : Point | d p z - d q z = t }

/-! ### Bichromatic max-sum matchings and regions `H`, `h`, `S` -/

/-- A bichromatic matching `M : R ≃ B` between finite planar point sets `R` and `B` is *max-sum*
with respect to `d` if no bijection `M' : R ≃ B` achieves a strictly larger sum of weights. -/
def IsMaxSumMatching {R B : Finset Point} (d : Point → Point → ℝ) (M : R ≃ B) : Prop :=
  ∀ M' : R ≃ B, ∑ p : R, d p.1 (M' p).1 ≤ ∑ p : R, d p.1 (M p).1

/-- Characterization of `IsMaxSumMatching` by summing over all bijections `R ≃ B`. -/
theorem isMaxSumMatching_iff {R B : Finset Point} (d : Point → Point → ℝ) (M : R ≃ B) :
    IsMaxSumMatching d M ↔ ∀ M' : R ≃ B, ∑ p : R, d p.1 (M' p).1 ≤ ∑ p : R, d p.1 (M p).1 :=
  Iff.rfl

/-- Indexed version of a max-sum bichromatic matching between families `r, b : ι → Point`. -/
def IsMaxSumMatchingFin {ι : Type*} [Fintype ι] (d : Point → Point → ℝ)
    (r b : ι → Point) (σ : Equiv.Perm ι) : Prop :=
  ∀ τ : Equiv.Perm ι, ∑ i : ι, d (r i) (b (τ i)) ≤ ∑ i : ι, d (r i) (b (σ i))

/-- Equivalence between `IsMaxSumMatching` on `M : R ≃ B` and `IsMaxSumMatchingFin` for the
identity permutation on `R`. -/
theorem isMaxSumMatching_iff_fin {R B : Finset Point} (d : Point → Point → ℝ) (M : R ≃ B) :
    IsMaxSumMatching d M ↔
      IsMaxSumMatchingFin d (fun p : R ↦ p.1) (fun p : R ↦ (M p).1) (Equiv.refl R) := by
  constructor
  · intro h τ
    exact h (τ.trans M)
  · intro h M'
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.refl_apply] using
      h (M'.trans M.symm)

/-- The matching `{(a, a'), (b, b'), (c, c')}` is a max-sum matching of `{a, b, c}` and
`{a', b', c'}` with respect to `d`. -/
def IsMaxSumTriple (d : Point → Point → ℝ) (a b c a' b' c' : Point) : Prop :=
  IsMaxSumMatchingFin d ![a, b, c] ![a', b', c'] (Equiv.refl (Fin 3))

/-- Explicit characterization of `IsMaxSumTriple` by the five alternative permutations of
`{a', b', c'}`. -/
theorem isMaxSumTriple_iff (d : Point → Point → ℝ) (a b c a' b' c' : Point) :
    IsMaxSumTriple d a b c a' b' c' ↔
      d a b' + d b c' + d c a' ≤ d a a' + d b b' + d c c' ∧
      d a c' + d b a' + d c b' ≤ d a a' + d b b' + d c c' ∧
      d a b' + d b a' ≤ d a a' + d b b' ∧
      d b c' + d c b' ≤ d b b' + d c c' ∧
      d c a' + d a c' ≤ d c c' + d a a' := by
  unfold IsMaxSumTriple IsMaxSumMatchingFin
  have hsum : ∀ σ : Equiv.Perm (Fin 3),
      ∑ i : Fin 3, d (![a, b, c] i) (![a', b', c'] (σ i)) =
        d a (![a', b', c'] (σ 0)) + d b (![a', b', c'] (σ 1)) + d c (![a', b', c'] (σ 2)) := by
    intro σ
    rw [Fin.sum_univ_three]
    rfl
  have hrefl : ∑ i : Fin 3, d (![a, b, c] i) (![a', b', c'] (Equiv.refl (Fin 3) i)) =
      d a a' + d b b' + d c c' := by
    rw [hsum]
    rfl
  constructor
  · intro h
    have h1 := h ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2))
    have h2 := h ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1))
    have h3 := h (Equiv.swap (0 : Fin 3) 1)
    have h4 := h (Equiv.swap (1 : Fin 3) 2)
    have h5 := h (Equiv.swap (0 : Fin 3) 2)
    rw [hrefl, hsum] at h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [Equiv.swap_apply_def] using h1
    · simpa [Equiv.swap_apply_def] using h2
    · have : d a b' + d b a' + d c c' ≤ d a a' + d b b' + d c c' := by
        simpa [Equiv.swap_apply_def] using h3
      linarith
    · have : d a a' + d b c' + d c b' ≤ d a a' + d b b' + d c c' := by
        simpa [Equiv.swap_apply_def] using h4
      linarith
    · have : d a c' + d b b' + d c a' ≤ d a a' + d b b' + d c c' := by
        simpa [Equiv.swap_apply_def] using h5
      linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩ σ
    rw [hrefl, hsum]
    have hval : ∀ i : Fin 3, ![a', b', c'] i =
        if i = 0 then a' else if i = 1 then b' else c' := by
      intro i; fin_cases i <;> rfl
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    generalize hi0 : σ 0 = i0 at h01 h02 ⊢
    generalize hi1 : σ 1 = i1 at h01 h12 ⊢
    generalize hi2 : σ 2 = i2 at h02 h12 ⊢
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | (rw [hval, hval, hval]; dsimp only; norm_num; done)
      | (rw [hval, hval, hval]; dsimp only; norm_num; linarith)

/-- Any two distinct matched pairs of an indexed max-sum matching satisfy the pairwise swap
inequality. -/
theorem IsMaxSumMatchingFin.pair_le {ι : Type*} [Fintype ι]
    {d : Point → Point → ℝ} {r b : ι → Point} {σ : Equiv.Perm ι}
    (hM : IsMaxSumMatchingFin d r b σ) {i j : ι} (hij : i ≠ j) :
    d (r i) (b (σ j)) + d (r j) (b (σ i)) ≤ d (r i) (b (σ i)) + d (r j) (b (σ j)) := by
  classical
  have hswap := hM ((Equiv.swap i j).trans σ)
  have hdiff :
      ∑ k : ι, d (r k) (b (σ k)) - ∑ k : ι, d (r k) (b (σ (Equiv.swap i j k))) =
        (d (r i) (b (σ i)) + d (r j) (b (σ j))) -
          (d (r i) (b (σ j)) + d (r j) (b (σ i))) := by
    rw [← Finset.sum_sub_distrib]
    have hsub : ∀ k ∈ (Finset.univ : Finset ι), k ∉ ({i, j} : Finset ι) →
        d (r k) (b (σ k)) - d (r k) (b (σ (Equiv.swap i j k))) = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)) hsub]
    rw [Finset.sum_pair hij, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  simp only [Equiv.trans_apply] at hswap
  linarith

/-- Any three distinct matched pairs of an indexed max-sum matching form a max-sum triple. -/
theorem IsMaxSumMatchingFin.triple {ι : Type*} [Fintype ι]
    {d : Point → Point → ℝ} {r b : ι → Point} {σ : Equiv.Perm ι}
    (hM : IsMaxSumMatchingFin d r b σ) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    IsMaxSumTriple d (r i) (r j) (r k) (b (σ i)) (b (σ j)) (b (σ k)) := by
  classical
  rw [isMaxSumTriple_iff]
  have hcyc : ∀ (x y z : ι), x ≠ y → y ≠ z → z ≠ x →
      d (r x) (b (σ y)) + d (r y) (b (σ z)) + d (r z) (b (σ x)) ≤
        d (r x) (b (σ x)) + d (r y) (b (σ y)) + d (r z) (b (σ z)) := by
    intro x y z hxy hyz hzx
    let π : Equiv.Perm ι := (Equiv.swap x y).trans (Equiv.swap x z)
    have hπx : π x = y := by
      simp only [π, Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hxy.symm hyz
    have hπy : π y = z := by
      simp only [π, Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have hπz : π z = x := by
      simp only [π, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hzx hyz.symm,
        Equiv.swap_apply_right]
    have hle := hM (π.trans σ)
    have hdiff :
        ∑ m : ι, d (r m) (b (σ m)) - ∑ m : ι, d (r m) (b (σ (π m))) =
          (d (r x) (b (σ x)) + d (r y) (b (σ y)) + d (r z) (b (σ z))) -
            (d (r x) (b (σ y)) + d (r y) (b (σ z)) + d (r z) (b (σ x))) := by
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ m ∈ (Finset.univ : Finset ι), m ∉ ({x, y, z} : Finset ι) →
          d (r m) (b (σ m)) - d (r m) (b (σ (π m))) = 0 := by
        intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hπm : π m = m := by
          simp only [π, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hm.1 hm.2.1,
            Equiv.swap_apply_of_ne_of_ne hm.1 hm.2.2]
        rw [hπm, sub_self]
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y, z} : Finset ι)) hsub]
      rw [Finset.sum_insert (by simp [hxy, hzx.symm]), Finset.sum_pair hyz, hπx, hπy, hπz]
      ring
    simp only [Equiv.trans_apply] at hle
    linarith
  refine ⟨hcyc i j k hij hjk hki, ?_, hM.pair_le hij, hM.pair_le hjk, hM.pair_le hki⟩
  have hrev := hcyc i k j hki.symm hjk.symm hij.symm
  linarith

/-- The upper region `H(p, q) = {x ∈ ℝ² | d(p, q') - d(q, q') ≤ d(p, x) - d(q, x)}`. -/
def upperRegion (d : Point → Point → ℝ) (p q q' : Point) : Set Point :=
  { x : Point | d p q' - d q q' ≤ d p x - d q x }

/-- The lower region `h(p, q) = {x ∈ ℝ² | d(p, x) - d(q, x) ≤ d(p, p') - d(q, p')}`. -/
def lowerRegion (d : Point → Point → ℝ) (p q p' : Point) : Set Point :=
  { x : Point | d p x - d q x ≤ d p p' - d q p' }

/-- The strip `S(p, q) = H(p, q) ∩ h(p, q)`. -/
def strip (d : Point → Point → ℝ) (p q p' q' : Point) : Set Point :=
  upperRegion d p q q' ∩ lowerRegion d p q p'

/-- Membership characterization of `upperRegion`. -/
theorem mem_upperRegion_iff (d : Point → Point → ℝ) (p q q' x : Point) :
    x ∈ upperRegion d p q q' ↔ d p q' - d q q' ≤ d p x - d q x := Iff.rfl

/-- Membership characterization of `lowerRegion`. -/
theorem mem_lowerRegion_iff (d : Point → Point → ℝ) (p q p' x : Point) :
    x ∈ lowerRegion d p q p' ↔ d p x - d q x ≤ d p p' - d q p' := Iff.rfl

/-- Membership characterization of `strip` as intersection of `upperRegion` and `lowerRegion`. -/
theorem mem_strip_iff_inter (d : Point → Point → ℝ) (p q p' q' x : Point) :
    x ∈ strip d p q p' q' ↔ x ∈ upperRegion d p q q' ∧ x ∈ lowerRegion d p q p' := Iff.rfl

/-- Membership characterization of `strip`. -/
theorem mem_strip_iff (d : Point → Point → ℝ) (p q p' q' x : Point) :
    x ∈ strip d p q p' q' ↔
      d p q' - d q q' ≤ d p x - d q x ∧ d p x - d q x ≤ d p p' - d q p' := Iff.rfl

/-- `q'` always lies in `H(p, q)`. -/
@[simp]
theorem self_mem_upperRegion (d : Point → Point → ℝ) (p q q' : Point) :
    q' ∈ upperRegion d p q q' := by
  simp only [mem_upperRegion_iff, le_refl]

/-- `p'` always lies in `h(p, q)`. -/
@[simp]
theorem self_mem_lowerRegion (d : Point → Point → ℝ) (p q p' : Point) :
    p' ∈ lowerRegion d p q p' := by
  simp only [mem_lowerRegion_iff, le_refl]

/-- Symmetry between `lowerRegion` and `upperRegion`: `h(p, q)` equals `H(q, p)`. -/
theorem lowerRegion_eq_upperRegion_swap (d : Point → Point → ℝ) (p q p' : Point) :
    lowerRegion d p q p' = upperRegion d q p p' := by
  ext x
  simp only [mem_lowerRegion_iff, mem_upperRegion_iff]
  constructor <;> intro h <;> linarith

/-- Inner-product characterization of `H(p, q)` for squared Euclidean distance. -/
theorem mem_upperRegion_quadrance_iff (p q q' x : Point) :
    x ∈ upperRegion quadrance p q q' ↔ inner ℝ (q - p) q' ≤ inner ℝ (q - p) x := by
  rw [mem_upperRegion_iff, quadrance_sub_eq_inner p q q', quadrance_sub_eq_inner p q x]
  constructor <;> intro h <;> linarith

/-- Inner-product characterization of `h(p, q)` for squared Euclidean distance. -/
theorem mem_lowerRegion_quadrance_iff (p q p' x : Point) :
    x ∈ lowerRegion quadrance p q p' ↔ inner ℝ (q - p) x ≤ inner ℝ (q - p) p' := by
  rw [mem_lowerRegion_iff, quadrance_sub_eq_inner p q p', quadrance_sub_eq_inner p q x]
  constructor <;> intro h <;> linarith

/-- Inner-product characterization of `S(p, q)` for squared Euclidean distance. -/
theorem mem_strip_quadrance_iff (p q p' q' x : Point) :
    x ∈ strip quadrance p q p' q' ↔
      inner ℝ (q - p) q' ≤ inner ℝ (q - p) x ∧ inner ℝ (q - p) x ≤ inner ℝ (q - p) p' := by
  rw [strip, Set.mem_inter_iff, mem_upperRegion_quadrance_iff, mem_lowerRegion_quadrance_iff]

/-- The family `ℬ_M = {ℬ(pq) : (p, q) ∈ M}` of diametral disks induced by a matching `M`. -/
noncomputable def matchingDisks {R B : Finset Point} (M : R ≃ B) : Set (Set Point) :=
  Set.range (fun p : R ↦ diametralDisk p.1 (M p).1)

/-- Common intersection of `matchingDisks M` equals the indexed intersection over `p : R`. -/
theorem sInter_matchingDisks_eq {R B : Finset Point} (M : R ≃ B) :
    ⋂₀ matchingDisks M = ⋂ p : R, diametralDisk p.1 (M p).1 :=
  Set.sInter_range _

end Papers.arxiv_2403_08977
