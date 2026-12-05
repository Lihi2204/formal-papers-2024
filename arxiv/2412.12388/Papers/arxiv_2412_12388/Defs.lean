module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Lassak, "Spherical quadrilateral with
   three right angles and its application for diameter of extreme points of a convex body",
   arXiv:2412.12388, https://arxiv.org/abs/2412.12388. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.LambertQuad
public import PaperLib.Geometry.Sphere.Slerp
public import PaperLib.Geometry.Sphere.Triangle
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Spherical Geometry Preliminaries for `arXiv:2412.12388`

Intrinsic spherical geometry on $S^2 \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) using
canonical `Metric.sphericalDist`, `Metric.closedSphericalCap`, `Metric.closedHemisphere`,
`Metric.openHemisphere`, `TauCeti.sphereEquator`, and `Metric.slerp`: uniqueness of the great
circle through non-antipodal distinct points, shorter great-circle arcs (`sphericalArc`,
`sphericalOpenArc`), spherical convexity (`IsSphericalConvex`) and convex bodies
(`IsSphericalConvexBody`), extreme points (`sphericalExtremePoints`, with nonemptiness), spherical
diameter (`sphericalDiam`), lunes (`SphericalLune`, with bounding semicircles, corners, thickness,
and hemisphere-swap symmetry), convex spherical quadrilaterals (`IsConvexSphericalQuad`), and
$\varphi(\delta)$.

## Main declarations

- `Papers.arxiv_2412_12388.E3`, `Papers.arxiv_2412_12388.S2`,
  `Papers.arxiv_2412_12388.mkS2`: ambient $\mathbb{R}^3$ and unit 2-sphere $S^2$.
- `Papers.arxiv_2412_12388.existsUnique_sphereEquator_of_ne_of_ne_neg`,
  `Papers.arxiv_2412_12388.closedSphericalCap_cos_eq_sphericalDist`: unique great circle through
  distinct non-antipodal points and geodesic-radius characterization of spherical disks.
- `Papers.arxiv_2412_12388.sphericalArc`, `Papers.arxiv_2412_12388.sphericalOpenArc`:
  closed and open shorter great-circle arcs via `Metric.slerp`.
- `Papers.arxiv_2412_12388.IsSphericalConvex`, `Papers.arxiv_2412_12388.IsSphericalConvexBody`,
  `Papers.arxiv_2412_12388.sphericalExtremePoints`,
  `Papers.arxiv_2412_12388.sphericalExtremePoints_nonempty_of_isSphericalConvexBody`,
  `Papers.arxiv_2412_12388.sphericalDiam`: spherical convexity, convex bodies, nonemptiness of
  extreme points, and intrinsic spherical diameter on $S^2$.
- `Papers.arxiv_2412_12388.SphericalLune`, `Papers.arxiv_2412_12388.SphericalLune.symm`:
  lunes $G \cap H$ on `Metric.closedHemisphere`, bounding semicircles on `TauCeti.sphereEquator`,
  corners, thickness, and hemisphere-swap symmetry.
- `Papers.arxiv_2412_12388.IsConvexSphericalQuad`,
  `Papers.arxiv_2412_12388.isConvexSphericalQuad_iff_exists_inter_sphericalOpenArc`: convex
  spherical quadrilateral in cyclic vertex order within an open hemisphere and its diagonal
  open-arc intersection characterization.
- `Papers.arxiv_2412_12388.phi`: the auxiliary threshold
  $\varphi(\delta) = \arccos((\cos \delta + \sqrt{\cos^2 \delta + 8}) / 4)$.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 1 (lines 74–111) and Section 2 definition of
  $\varphi(\delta)$ (line 119), `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set
open scoped RealInnerProductSpace

/-- Ambient 3-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Unit 2-sphere $S^2 \subset \mathbb{R}^3$. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Construct a point on $S^2$ from three real coordinates with unit Euclidean norm. -/
noncomputable def mkS2 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : S2 :=
  ⟨WithLp.toLp 2 ![x, y, z], mem_sphere_zero_iff_norm.mpr <| by
    have hsq : ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, h]
    nlinarith [norm_nonneg (WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ))]⟩

@[simp, grind =]
theorem coe_mkS2 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkS2 x y z h : E3) = WithLp.toLp 2 ![x, y, z] := (rfl)

/-- Coordinate expansion of the standard inner product on $\mathbb{R}^3$. -/
lemma inner_E3 (u v : E3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-- Two distinct non-antipodal points on $S^2$ are linearly independent in $\mathbb{R}^3$. -/
lemma linearIndependent_pair_of_ne_of_ne_neg {p q : S2} (hpq : p ≠ q) (hneg : p ≠ -q) :
    LinearIndependent ℝ ![(p : E3), (q : E3)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 • (p : E3) + g 1 • (q : E3) = 0 := by simpa [Fin.sum_univ_two] using hg
  have hnorm_p : ‖(p : E3)‖ = 1 := norm_eq_of_mem_sphere p
  have hnorm_q : ‖(q : E3)‖ = 1 := norm_eq_of_mem_sphere q
  have habs_lt : |⟪(p : E3), (q : E3)⟫| < 1 := by
    rw [abs_lt]
    exact ⟨lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc p q).1
        (fun h ↦ hneg ((Metric.inner_unitSphere_eq_neg_one_iff p q).mp h.symm)),
      lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc p q).2
        (fun h ↦ hpq ((Metric.inner_unitSphere_eq_one_iff p q).mp h))⟩
  have hpp : ⟪(p : E3), (p : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm_p, one_pow]
  have hqq : ⟪(q : E3), (q : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm_q, one_pow]
  have hp0 : g 0 + g 1 * ⟪(p : E3), (q : E3)⟫ = 0 := by
    have := congrArg (fun w : E3 ↦ ⟪(p : E3), w⟫) h0
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hpp, inner_zero_right]
      at this
    linarith
  have hq0 : g 0 * ⟪(p : E3), (q : E3)⟫ + g 1 = 0 := by
    have := congrArg (fun w : E3 ↦ ⟪(q : E3), w⟫) h0
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hqq, real_inner_comm,
      inner_zero_right] at this
    linarith
  have h1md : 1 - ⟪(p : E3), (q : E3)⟫ ^ 2 ≠ 0 := by
    have hsq : ⟪(p : E3), (q : E3)⟫ ^ 2 < 1 := by
      have hab : |⟪(p : E3), (q : E3)⟫| ^ 2 < 1 ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg ⟪(p : E3), (q : E3)⟫]) habs_lt
      rwa [sq_abs, one_pow] at hab
    linarith
  have hg0 : g 0 = 0 := by
    have hmul : g 0 * (1 - ⟪(p : E3), (q : E3)⟫ ^ 2) = 0 := by
      linear_combination hp0 - ⟪(p : E3), (q : E3)⟫ * hq0
    exact (mul_eq_zero.mp hmul).resolve_right h1md
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_mul, zero_add] at hq0; exact hq0
  intro i; fin_cases i <;> assumption

private lemma sphericalDist_eq_pi_iff (p q : S2) :
    Metric.sphericalDist p q = Real.pi ↔ p = -q := by
  rw [Metric.sphericalDist_def, Metric.arccos_inner_eq_pi_iff]

private lemma sphericalDist_le_iff_cos_le {p q : S2} {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    Metric.sphericalDist p q ≤ r ↔ Real.cos r ≤ ⟪(p : E3), (q : E3)⟫ := by
  rw [← Metric.cos_sphericalDist p q]
  exact ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi (Metric.sphericalDist_nonneg p q) hrpi h,
    fun h ↦ (Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrpi⟩
      ⟨Metric.sphericalDist_nonneg p q, Metric.sphericalDist_le_pi p q⟩).mp h⟩

/-- Through any two distinct non-antipodal points $p, q \in S^2$ there passes a unique great
circle on $S^2$. -/
theorem existsUnique_sphereEquator_of_ne_of_ne_neg {p q : S2} (hpq : p ≠ q) (hneg : p ≠ -q) :
    ∃! G : Set S2, (∃ u : S2, G = TauCeti.sphereEquator (u : E3)) ∧ p ∈ G ∧ q ∈ G := by
  set v : E3 := p.1.cross q.1
  have hv_ne : v ≠ 0 := EuclideanSpace.cross_ne_zero_iff_linearIndependent.mpr
    (linearIndependent_pair_of_ne_of_ne_neg hpq hneg)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : S2 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']⟩
  refine ⟨TauCeti.sphereEquator (u : E3), ⟨⟨u, rfl⟩, ?_, ?_⟩, ?_⟩
  · rw [TauCeti.mem_sphereEquator]
    change ⟪(p : E3), ‖v‖⁻¹ • (p.1.cross q.1)⟫ = 0
    rw [real_inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero]
  · rw [TauCeti.mem_sphereEquator]
    change ⟪(q : E3), ‖v‖⁻¹ • (p.1.cross q.1)⟫ = 0
    rw [real_inner_smul_right, EuclideanSpace.inner_cross_self, mul_zero]
  · rintro _ ⟨⟨w, rfl⟩, hpG, hqG⟩
    rw [TauCeti.mem_sphereEquator] at hpG hqG
    have hvw : v.cross w.1 = 0 := by
      dsimp only [v]
      rw [EuclideanSpace.cross_cross_left, hpG, hqG, zero_smul, zero_smul, sub_self]
    have huw_cross : (u : E3).cross w.1 = 0 := by
      change (‖v‖⁻¹ • v).cross w.1 = 0
      rw [EuclideanSpace.cross_smul_left, hvw, smul_zero]
    have huw_sq : ⟪(u : E3), w.1⟫ ^ 2 = 1 := by
      have hnsq := EuclideanSpace.norm_sq_cross (u : E3) w.1
      rw [huw_cross, norm_zero, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere w] at hnsq
      linarith
    rcases sq_eq_one_iff.mp huw_sq with h1 | h1
    · have huw : u = w := (Metric.inner_unitSphere_eq_one_iff u w).mp h1
      rw [huw]
    · have huw : u = -w := (Metric.inner_unitSphere_eq_neg_one_iff u w).mp h1
      have hcoe : (u : E3) = -(w : E3) := by rw [huw, coe_neg_sphere]
      rw [hcoe, TauCeti.sphereEquator_neg]

/-- Geodesic-distance characterization of a spherical disk of radius $\rho \in [0, \pi]$ via
`Metric.closedSphericalCap`. -/
theorem closedSphericalCap_cos_eq_sphericalDist {p : S2} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρpi : ρ ≤ Real.pi) :
    Metric.closedSphericalCap (p : E3) (Real.cos ρ) = {x : S2 | Metric.sphericalDist p x ≤ ρ} := by
  ext x
  rw [Metric.mem_closedSphericalCap, mem_ofPred_eq, sphericalDist_le_iff_cos_le hρ0 hρpi,
    real_inner_comm]

/-- Shorter closed great-circle arc $pq$ connecting non-antipodal points $p, q \in S^2$
(empty if $p = -q$). -/
noncomputable def sphericalArc (p q : S2) : Set S2 :=
  if p = -q then ∅ else Metric.slerp p q '' Icc (0 : ℝ) 1

/-- Open interior of the shorter great-circle arc $pq$ connecting $p, q \in S^2$
(empty if $p = -q$). -/
noncomputable def sphericalOpenArc (p q : S2) : Set S2 :=
  if p = -q then ∅ else Metric.slerp p q '' Ioo (0 : ℝ) 1


/-- Definitional unfolding of `sphericalArc`. -/
theorem sphericalArc_def (p q : S2) :
    sphericalArc p q = if p = -q then ∅ else Metric.slerp p q '' Icc (0 : ℝ) 1 := (rfl)

/-- Definitional unfolding of `sphericalOpenArc`. -/
theorem sphericalOpenArc_def (p q : S2) :
    sphericalOpenArc p q = if p = -q then ∅ else Metric.slerp p q '' Ioo (0 : ℝ) 1 := (rfl)

@[simp]
theorem mem_sphericalArc_iff {p q x : S2} (hneq : p ≠ -q) :
    x ∈ sphericalArc p q ↔ ∃ t ∈ Icc (0 : ℝ) 1, Metric.slerp p q t = x := by
  rw [sphericalArc, ite_eq_right hneq]; rfl

@[simp]
theorem mem_sphericalOpenArc_iff {p q x : S2} (hneq : p ≠ -q) :
    x ∈ sphericalOpenArc p q ↔ ∃ t ∈ Ioo (0 : ℝ) 1, Metric.slerp p q t = x := by
  rw [sphericalOpenArc, ite_eq_right hneq]; rfl

/-- Symmetry of the closed shorter great-circle arc $pq = qp$. -/
theorem sphericalArc_comm (p q : S2) : sphericalArc p q = sphericalArc q p := by
  by_cases h : p = -q
  · have h' : q = -p := by rw [h, neg_neg]
    rw [sphericalArc, ite_eq_left h, sphericalArc, ite_eq_left h']
  · have h' : q ≠ -p := fun hq ↦ h (by rw [hq, neg_neg])
    ext x
    rw [mem_sphericalArc_iff h, mem_sphericalArc_iff h']
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩, Metric.slerp_symm h' t⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩, Metric.slerp_symm h t⟩

/-- Symmetry of the open shorter great-circle arc $pq = qp$. -/
theorem sphericalOpenArc_comm (p q : S2) : sphericalOpenArc p q = sphericalOpenArc q p := by
  by_cases h : p = -q
  · have h' : q = -p := by rw [h, neg_neg]
    rw [sphericalOpenArc, ite_eq_left h, sphericalOpenArc, ite_eq_left h']
  · have h' : q ≠ -p := fun hq ↦ h (by rw [hq, neg_neg])
    ext x
    rw [mem_sphericalOpenArc_iff h, mem_sphericalOpenArc_iff h']
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, Metric.slerp_symm h' t⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, Metric.slerp_symm h t⟩

/-- The left endpoint belongs to `sphericalArc p q` when `p ≠ -q`. -/
theorem left_mem_sphericalArc {p q : S2} (hneq : p ≠ -q) : p ∈ sphericalArc p q :=
  (mem_sphericalArc_iff hneq).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, Metric.slerp_zero p q⟩

/-- The right endpoint belongs to `sphericalArc p q` when `p ≠ -q`. -/
theorem right_mem_sphericalArc {p q : S2} (hneq : p ≠ -q) : q ∈ sphericalArc p q :=
  (mem_sphericalArc_iff hneq).mpr ⟨1, ⟨zero_le_one, le_rfl⟩, Metric.slerp_one hneq⟩

/-- Every open shorter arc is contained in the corresponding closed shorter arc. -/
theorem sphericalOpenArc_subset_sphericalArc (p q : S2) :
    sphericalOpenArc p q ⊆ sphericalArc p q := by
  by_cases h : p = -q
  · rw [sphericalOpenArc, ite_eq_left h, sphericalArc, ite_eq_left h]
  · intro x hx
    rcases (mem_sphericalOpenArc_iff h).mp hx with ⟨t, ht, rfl⟩
    exact (mem_sphericalArc_iff h).mpr ⟨t, Ioo_subset_Icc_self ht, rfl⟩

/-- Distance additivity along a shorter great-circle arc: if $x \in pq$, then
$|px| + |xq| = |pq|$. -/
theorem sphericalDist_add_of_mem_sphericalArc {p q x : S2} (hx : x ∈ sphericalArc p q) :
    Metric.sphericalDist p x + Metric.sphericalDist x q = Metric.sphericalDist p q := by
  by_cases h : p = -q
  · rw [sphericalArc, ite_eq_left h] at hx; exact hx.elim
  rcases (mem_sphericalArc_iff h).mp hx with ⟨t, ht, rfl⟩
  set θ := Real.arccos ⟪(p : E3), (q : E3)⟫
  have hθ_dist : Metric.sphericalDist p q = θ := Metric.sphericalDist_def p q
  have hθ : θ ∈ Ico 0 Real.pi := Metric.arccos_inner_mem_Ico_of_ne_neg h
  have htθ0 : 0 ≤ t * θ := mul_nonneg ht.1 hθ.1
  have htθpi : t * θ ≤ Real.pi := (mul_le_of_le_one_left hθ.1 ht.2).trans hθ.2.le
  have h1tθ0 : 0 ≤ (1 - t) * θ := mul_nonneg (sub_nonneg.mpr ht.2) hθ.1
  have h1tθpi : (1 - t) * θ ≤ Real.pi :=
    (mul_le_of_le_one_left hθ.1 (sub_le_self 1 ht.1)).trans hθ.2.le
  have hpx : Metric.sphericalDist p (Metric.slerp p q t) = t * θ := by
    rw [Metric.sphericalDist_comm, Metric.sphericalDist_def, Metric.inner_slerp_left h]
    exact Real.arccos_cos htθ0 htθpi
  have hxq : Metric.sphericalDist (Metric.slerp p q t) q = (1 - t) * θ := by
    rw [Metric.sphericalDist_def, Metric.inner_slerp_right h]
    exact Real.arccos_cos h1tθ0 h1tθpi
  rw [hpx, hxq, hθ_dist]
  ring

/-- Any interior point of `sphericalOpenArc p q` (for `p ≠ q`) is strictly closer to each
endpoint than `|pq|`. -/
theorem sphericalDist_lt_of_mem_sphericalOpenArc {p q x : S2} (hpq : p ≠ q)
    (hx : x ∈ sphericalOpenArc p q) :
    Metric.sphericalDist p x < Metric.sphericalDist p q ∧
      Metric.sphericalDist x q < Metric.sphericalDist p q := by
  have hneg : p ≠ -q := by
    intro h; rw [sphericalOpenArc, ite_eq_left h] at hx; exact hx
  rcases (mem_sphericalOpenArc_iff hneg).mp hx with ⟨t, ht, rfl⟩
  set θ := Real.arccos ⟪(p : E3), (q : E3)⟫
  have hθ_dist : Metric.sphericalDist p q = θ := Metric.sphericalDist_def p q
  have hθ0 : 0 < θ := by
    rw [← hθ_dist]
    exact lt_of_le_of_ne (Metric.sphericalDist_nonneg p q)
      (fun h0 ↦ hpq ((Metric.sphericalDist_eq_zero_iff p q).mp h0.symm))
  have hθpi : θ < Real.pi := by
    rw [← hθ_dist]
    exact lt_of_le_of_ne (Metric.sphericalDist_le_pi p q) (mt (sphericalDist_eq_pi_iff p q).mp hneg)
  have hpx : Metric.sphericalDist p (Metric.slerp p q t) = t * θ := by
    rw [Metric.sphericalDist_comm, Metric.sphericalDist_def, Metric.inner_slerp_left hneg]
    exact Real.arccos_cos (mul_nonneg ht.1.le hθ0.le)
      ((mul_le_of_le_one_left hθ0.le ht.2.le).trans hθpi.le)
  have hxq : Metric.sphericalDist (Metric.slerp p q t) q = (1 - t) * θ := by
    rw [Metric.sphericalDist_def, Metric.inner_slerp_right hneg]
    exact Real.arccos_cos (mul_nonneg (sub_nonneg.mpr ht.2.le) hθ0.le)
      ((mul_le_of_le_one_left hθ0.le (sub_le_self 1 ht.1.le)).trans hθpi.le)
  rw [hpx, hxq, hθ_dist]
  exact ⟨mul_lt_of_lt_one_left hθ0 ht.2, mul_lt_of_lt_one_left hθ0 (sub_lt_self 1 ht.1)⟩

/-- Conical characterization of `sphericalArc p q` when `p ≠ -q`. -/
theorem sphericalArc_eq_conical {p q : S2} (hneq : p ≠ -q) :
    sphericalArc p q =
      {z : S2 | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (z : E3) = a • (p : E3) + b • (q : E3)} := by
  ext z
  rw [mem_sphericalArc_iff hneq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hθ := Metric.arccos_inner_mem_Ico_of_ne_neg hneq
    exact ⟨Metric.slerpCoeff₀ (Real.arccos ⟪(p : E3), (q : E3)⟫) t,
      Metric.slerpCoeff₁ (Real.arccos ⟪(p : E3), (q : E3)⟫) t,
      Metric.slerpCoeff₀_nonneg hθ ht, Metric.slerpCoeff₁_nonneg hθ ht,
      Metric.coe_slerp_of_ne_neg hneq t⟩
  · rintro ⟨a, b, ha, hb, hz⟩
    by_cases hpq : p = q
    · subst hpq
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Metric.slerp_self]
      have hzp : (z : E3) = (a + b) • (p : E3) := by rw [hz, add_smul]
      have hnorm := congrArg norm hzp
      rw [norm_eq_of_mem_sphere z, norm_smul, Real.norm_of_nonneg (add_nonneg ha hb),
        norm_eq_of_mem_sphere p, mul_one] at hnorm
      exact Subtype.ext (by rw [hz, ← add_smul, ← hnorm, one_smul])
    · set θ := Metric.sphericalDist p q
      have hθ0 : 0 < θ := lt_of_le_of_ne (Metric.sphericalDist_nonneg p q)
        (fun h0 ↦ hpq ((Metric.sphericalDist_eq_zero_iff p q).mp h0.symm))
      have hθpi : θ < Real.pi :=
        lt_of_le_of_ne (Metric.sphericalDist_le_pi p q) (mt (sphericalDist_eq_pi_iff p q).mp hneq)
      have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hz_pz : ⟪(z : E3), (p : E3)⟫ = a + b * Real.cos θ := by
        rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow, mul_one,
          ← Metric.cos_sphericalDist q p, Metric.sphericalDist_comm]
      have hab_sq : a ^ 2 + 2 * a * b * Real.cos θ + b ^ 2 = 1 := by
        have h1 := norm_eq_of_mem_sphere z
        have h2 : ‖(z : E3)‖ ^ 2 = 1 := by rw [h1, one_pow]
        rw [hz, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, mul_one, mul_one,
          sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
          ← Metric.cos_sphericalDist p q] at h2
        linarith
      have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hid1 : (a + b * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 = 1 := by
        linear_combination hab_sq + b ^ 2 * hsin_sq
      have hzp_nonneg : Real.cos θ ≤ a + b * Real.cos θ := by
        rcases le_or_gt 0 (Real.cos θ) with hcos0 | hcos0
        · have h2ab : 0 ≤ 2 * a * b * Real.cos θ := by positivity
          have hb2_le : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
          have hsq : Real.cos θ ^ 2 ≤ (a + b * Real.cos θ) ^ 2 := by
            have h1 : b ^ 2 * Real.sin θ ^ 2 ≤ Real.sin θ ^ 2 :=
              mul_le_of_le_one_left (sq_nonneg _) hb2_le
            linarith [hid1, hsin_sq]
          have hsum_nn : 0 ≤ a + b * Real.cos θ := by positivity
          nlinarith
        · rcases le_or_gt b 1 with hb1 | hb1
          · have h1 : 0 ≤ (1 - b) * (-Real.cos θ) := mul_nonneg (by linarith) (by linarith)
            linarith
          · have hsq_lt : (a + b * Real.cos θ) ^ 2 < (-Real.cos θ) ^ 2 := by
              have hsin2_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsinθ
              have hb2 : 1 < b ^ 2 := by nlinarith
              have h1 : Real.sin θ ^ 2 < b ^ 2 * Real.sin θ ^ 2 :=
                lt_mul_of_one_lt_left hsin2_pos hb2
              nlinarith [hid1, hsin_sq]
            have hlt : -(a + b * Real.cos θ) < -Real.cos θ := by nlinarith
            linarith
      have hzp_mem : ⟪(z : E3), (p : E3)⟫ ∈ Icc (Real.cos θ) 1 := by
        rw [hz_pz]
        exact ⟨hzp_nonneg, by rw [← hz_pz]; exact (Metric.inner_unitSphere_mem_Icc z p).2⟩
      set φ := Real.arccos ⟪(z : E3), (p : E3)⟫
      have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
      have hφθ : φ ≤ θ := by
        rw [← Real.arccos_cos hθ0.le hθpi.le]
        exact Real.arccos_le_arccos hzp_mem.1
      set t := φ / θ
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hφ0 hθ0.le, (div_le_one hθ0).mpr hφθ⟩
      refine ⟨t, ht, Subtype.ext ?_⟩
      have htθ : t * θ = φ := div_mul_cancel₀ φ hθ0.ne'
      have hcosφ : Real.cos φ = ⟪(z : E3), (p : E3)⟫ :=
        Real.cos_arccos (Metric.inner_unitSphere_mem_Icc z p).1
          (Metric.inner_unitSphere_mem_Icc z p).2
      have hsinφ : Real.sin φ = b * Real.sin θ := by
        have hsq : Real.sin φ ^ 2 = (b * Real.sin θ) ^ 2 := by
          have := Real.sin_sq_add_cos_sq φ
          rw [hcosφ, hz_pz] at this
          linarith [hid1]
        have hsinφ0 : 0 ≤ Real.sin φ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (hφθ.trans hθpi.le)
        nlinarith [mul_nonneg hb hsinθ.le]
      have h1mtθ : (1 - t) * θ = θ - φ := by rw [sub_mul, one_mul, htθ]
      have hsin1t : Real.sin ((1 - t) * θ) = a * Real.sin θ := by
        rw [h1mtθ, Real.sin_sub, hcosφ, hz_pz, hsinφ]
        nlinarith [hsin_sq]
      have hc0 : Metric.slerpCoeff₀ θ t = a := by
        rw [Metric.slerpCoeff₀_eq_sin_div hθ0.ne', hsin1t, mul_div_cancel_right₀ a hsinθ.ne']
      have hc1 : Metric.slerpCoeff₁ θ t = b := by
        rw [Metric.slerpCoeff₁_eq_sin_div hθ0.ne', htθ, hsinφ, mul_div_cancel_right₀ b hsinθ.ne']
      have hθ_def : Real.arccos ⟪(p : E3), (q : E3)⟫ = θ := (Metric.sphericalDist_def p q).symm
      rw [Metric.coe_slerp_of_ne_neg hneq t, hθ_def, hc0, hc1, hz]

/-- Conical characterization of `sphericalOpenArc p q` when `p ≠ -q` and `p ≠ q`. -/
theorem sphericalOpenArc_eq_conical {p q : S2} (hneq : p ≠ -q) (hpq : p ≠ q) :
    sphericalOpenArc p q =
      {z : S2 | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (z : E3) = a • (p : E3) + b • (q : E3)} := by
  ext z
  rw [mem_sphericalOpenArc_iff hneq]
  set θ := Metric.sphericalDist p q
  have hθ0 : 0 < θ := lt_of_le_of_ne (Metric.sphericalDist_nonneg p q)
    (fun h0 ↦ hpq ((Metric.sphericalDist_eq_zero_iff p q).mp h0.symm))
  have hθpi : θ < Real.pi :=
    lt_of_le_of_ne (Metric.sphericalDist_le_pi p q) (mt (sphericalDist_eq_pi_iff p q).mp hneq)
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hc0 : 0 < Metric.slerpCoeff₀ θ t := by
      rw [Metric.slerpCoeff₀_eq_sin_div hθ0.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr ht.2) hθ0)
        ((mul_lt_of_lt_one_left hθ0 (sub_lt_self 1 ht.1)).trans hθpi)) hsinθ
    have hc1 : 0 < Metric.slerpCoeff₁ θ t := by
      rw [Metric.slerpCoeff₁_eq_sin_div hθ0.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 hθ0)
        ((mul_lt_of_lt_one_left hθ0 ht.2).trans hθpi)) hsinθ
    have hθ_def : Real.arccos ⟪(p : E3), (q : E3)⟫ = θ := (Metric.sphericalDist_def p q).symm
    refine ⟨Metric.slerpCoeff₀ θ t, Metric.slerpCoeff₁ θ t, hc0, hc1, ?_⟩
    rw [Metric.coe_slerp_of_ne_neg hneq t, hθ_def]
  · rintro ⟨a, b, ha, hb, hz⟩
    have hmem : z ∈ sphericalArc p q := by
      rw [sphericalArc_eq_conical hneq]
      exact ⟨a, b, ha.le, hb.le, hz⟩
    rcases (mem_sphericalArc_iff hneq).mp hmem with ⟨t, ht, htz⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [Metric.slerp_zero] at htz
      have hlin : (a - 1) • (p : E3) + b • (q : E3) = 0 := by
        calc (a - 1) • (p : E3) + b • (q : E3) = (a • (p : E3) + b • (q : E3)) - (p : E3) := by
              module
          _ = (z : E3) - (p : E3) := by rw [hz]
          _ = 0 := by rw [htz, sub_self]
      have hli : LinearIndependent ℝ ![(p : E3), (q : E3)] :=
        linearIndependent_pair_of_ne_of_ne_neg hpq hneq
      have := Fintype.linearIndependent_iff.mp hli ![a - 1, b]
      have h0 := this (by simpa [Fin.sum_univ_two] using hlin) 1
      simp at h0; linarith
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [Metric.slerp_one hneq] at htz
      have hlin : a • (p : E3) + (b - 1) • (q : E3) = 0 := by
        calc a • (p : E3) + (b - 1) • (q : E3) = (a • (p : E3) + b • (q : E3)) - (q : E3) := by
              module
          _ = (z : E3) - (q : E3) := by rw [hz]
          _ = 0 := by rw [htz, sub_self]
      have hli : LinearIndependent ℝ ![(p : E3), (q : E3)] :=
        linearIndependent_pair_of_ne_of_ne_neg hpq hneq
      have := Fintype.linearIndependent_iff.mp hli ![a, b - 1]
      have h0 := this (by simpa [Fin.sum_univ_two] using hlin) 0
      simp at h0; linarith
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩, htz⟩

/-- A subset $C \subset S^2$ is **spherically convex** if it contains no pair of antipodes and
contains the shorter great-circle arc $pq$ for every $p, q \in C$. -/
def IsSphericalConvex (C : Set S2) : Prop :=
  (∀ p ∈ C, -p ∉ C) ∧ ∀ p ∈ C, ∀ q ∈ C, sphericalArc p q ⊆ C

/-- Definitional unfolding of `IsSphericalConvex`. -/
theorem isSphericalConvex_def (C : Set S2) :
    IsSphericalConvex C =
      ((∀ p ∈ C, -p ∉ C) ∧ ∀ p ∈ C, ∀ q ∈ C, sphericalArc p q ⊆ C) := (rfl)

@[simp, grind =]
theorem isSphericalConvex_iff {C : Set S2} :
    IsSphericalConvex C ↔
      (∀ p ∈ C, -p ∉ C) ∧ ∀ p ∈ C, ∀ q ∈ C, sphericalArc p q ⊆ C := Iff.rfl

/-- A **spherical convex body** $C \subset S^2$ is a closed, spherically convex set with
nonempty interior. -/
def IsSphericalConvexBody (C : Set S2) : Prop :=
  IsClosed C ∧ IsSphericalConvex C ∧ (interior C).Nonempty

/-- Definitional unfolding of `IsSphericalConvexBody`. -/
theorem isSphericalConvexBody_def (C : Set S2) :
    IsSphericalConvexBody C = (IsClosed C ∧ IsSphericalConvex C ∧ (interior C).Nonempty) := (rfl)

@[simp, grind =]
theorem isSphericalConvexBody_iff {C : Set S2} :
    IsSphericalConvexBody C ↔ IsClosed C ∧ IsSphericalConvex C ∧ (interior C).Nonempty := Iff.rfl

/-- A spherical convex body is closed. -/
theorem IsSphericalConvexBody.isClosed {C : Set S2} (hC : IsSphericalConvexBody C) :
    IsClosed C := hC.1

/-- A spherical convex body is compact. -/
theorem IsSphericalConvexBody.isCompact {C : Set S2} (hC : IsSphericalConvexBody C) :
    IsCompact C :=
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  hC.isClosed.isCompact

/-- A spherical convex body is spherically convex. -/
theorem IsSphericalConvexBody.isSphericalConvex {C : Set S2} (hC : IsSphericalConvexBody C) :
    IsSphericalConvex C := hC.2.1

/-- A spherical convex body has nonempty interior. -/
theorem IsSphericalConvexBody.interior_nonempty {C : Set S2} (hC : IsSphericalConvexBody C) :
    (interior C).Nonempty := hC.2.2

/-- A spherical convex body is nonempty. -/
theorem IsSphericalConvexBody.nonempty {C : Set S2} (hC : IsSphericalConvexBody C) :
    C.Nonempty := hC.2.2.mono interior_subset

/-- A point $p \in C$ is an **extreme point** of $C \subset S^2$ if it does not belong to the
relative interior of any shorter great-circle arc with endpoints in $C$. -/
def sphericalExtremePoints (C : Set S2) : Set S2 :=
  {p ∈ C | ∀ u ∈ C, ∀ v ∈ C, u ≠ v → p ∉ sphericalOpenArc u v}

/-- Definitional unfolding of `sphericalExtremePoints`. -/
theorem sphericalExtremePoints_def (C : Set S2) :
    sphericalExtremePoints C =
      {p ∈ C | ∀ u ∈ C, ∀ v ∈ C, u ≠ v → p ∉ sphericalOpenArc u v} := (rfl)

@[simp, grind =]
theorem mem_sphericalExtremePoints_iff {C : Set S2} {p : S2} :
    p ∈ sphericalExtremePoints C ↔
      p ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → p ∉ sphericalOpenArc u v := Iff.rfl

/-- Every extreme point of $C$ lies in $C$. -/
theorem sphericalExtremePoints_subset (C : Set S2) : sphericalExtremePoints C ⊆ C :=
  fun _ hp ↦ hp.1

private lemma zero_not_mem_convexHull_of_isSphericalConvex {C : Set S2}
    (hconv : IsSphericalConvex C) : (0 : E3) ∉ convexHull ℝ (Subtype.val '' C) := by
  intro h0
  rcases eq_pos_convex_span_of_mem_convexHull h0 with
    ⟨ι, _, z, w, hzs, _, hwpos, hwsum, hzx⟩
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hwsum
  have hind : ∀ t : Finset ι, t.Nonempty →
      ∃ q ∈ C, ∃ r : ℝ, 0 < r ∧ ∑ i ∈ t, w i • z i = r • (q : E3) := fun t ht ↦ by
    refine Finset.Nonempty.cons_induction (motive := fun t _ ↦
        ∃ q ∈ C, ∃ r : ℝ, 0 < r ∧ ∑ i ∈ t, w i • z i = r • (q : E3)) ?_ ?_ ht
    · intro a
      obtain ⟨p, hpC, hpa⟩ := hzs (mem_range_self a)
      refine ⟨p, hpC, w a, hwpos a, ?_⟩
      rw [Finset.sum_singleton, hpa]
    · intro a u ha hu ⟨q, hqC, r, hr, hsum_u⟩
      obtain ⟨p, hpC, hpa⟩ := hzs (mem_range_self a)
      have hneq : p ≠ -q := fun heq ↦ hconv.1 q hqC (heq ▸ hpC)
      set S : E3 := w a • (p : E3) + r • (q : E3)
      have hS_eq : ∑ i ∈ Finset.cons a u ha, w i • z i = S := by
        rw [Finset.sum_cons, ← hpa, hsum_u]
      have hS_ne : S ≠ 0 := by
        intro hS0
        have h1 : w a • (p : E3) = r • ((-q : S2) : E3) := by
          rw [coe_neg_sphere, smul_neg]
          exact eq_neg_of_add_eq_zero_left hS0
        have hnorm := congrArg norm h1
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hwpos a).le, Real.norm_of_nonneg hr.le,
          norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere (-q), mul_one, mul_one] at hnorm
        rw [hnorm] at h1
        have hp_eq : (p : E3) = ((-q : S2) : E3) := by
          have h2 := congrArg (r⁻¹ • ·) h1
          simpa [smul_smul, hr.ne'] using h2
        exact hneq (Subtype.ext hp_eq)
      have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
      let m : S2 := ⟨‖S‖⁻¹ • S, mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le),
          inv_mul_cancel₀ hS_pos.ne']⟩
      have hm_arc : m ∈ sphericalArc p q := by
        rw [sphericalArc_eq_conical hneq]
        refine ⟨‖S‖⁻¹ * w a, ‖S‖⁻¹ * r, mul_nonneg (inv_nonneg.mpr hS_pos.le) (hwpos a).le,
          mul_nonneg (inv_nonneg.mpr hS_pos.le) hr.le, ?_⟩
        change ‖S‖⁻¹ • S = (‖S‖⁻¹ * w a) • (p : E3) + (‖S‖⁻¹ * r) • (q : E3)
        dsimp only [S]; module
      refine ⟨m, hconv.2 p hpC q hqC hm_arc, ‖S‖, hS_pos, ?_⟩
      rw [hS_eq]
      change S = ‖S‖ • (‖S‖⁻¹ • S)
      rw [smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
  obtain ⟨q, _, r, hr, hsum⟩ := hind Finset.univ hne
  rw [hzx] at hsum
  have hnorm := congrArg norm hsum.symm
  rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere q, mul_one, norm_zero] at hnorm
  exact hr.ne' hnorm

private lemma isCompact_convexHull_of_isClosed_sphere {C : Set S2} (hC : IsClosed C)
    (hCne : C.Nonempty) : IsCompact (convexHull ℝ (Subtype.val '' C)) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  set s : Set E3 := Subtype.val '' C
  have hs_compact : IsCompact s := hC.isCompact.image continuous_subtype_val
  have hs_ne : s.Nonempty := hCne.image Subtype.val
  obtain ⟨x₀, hx₀⟩ := hs_ne
  let K₁ : Set (Fin 4 → E3) := Set.univ.pi (fun _ ↦ s)
  let K₂ : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ ↦ Icc 0 1) ∩ {c : Fin 4 → ℝ | ∑ i, c i = 1}
  let f : (Fin 4 → E3) × (Fin 4 → ℝ) → E3 := fun pc ↦ ∑ i : Fin 4, pc.2 i • pc.1 i
  have hK₁ : IsCompact K₁ := isCompact_univ_pi fun _ ↦ hs_compact
  have hK₂ : IsCompact K₂ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (by simp_rw [Fin.sum_univ_four]; fun_prop :
        Continuous fun c : Fin 4 → ℝ ↦ ∑ i : Fin 4, c i) continuous_const)
  have hf_cont : Continuous f := by
    dsimp only [f]
    simp_rw [Fin.sum_univ_four]
    fun_prop
  have himg : convexHull ℝ s = f '' (K₁ ×ˢ K₂) := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      rcases eq_pos_convex_span_of_mem_convexHull hx with
        ⟨ι, _, z, w, hzs, hind, hwpos, hwsum, hzx⟩
      have hcard : Fintype.card ι ≤ 4 := by
        have h1 := hind.card_le_finrank_succ
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E3 :=
          Submodule.finrank_le _
        have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
        omega
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      let p : Fin 4 → E3 := fun i ↦ if h : i.1 < Fintype.card ι then z (e ⟨i.1, h⟩) else x₀
      let c : Fin 4 → ℝ := fun i ↦ if h : i.1 < Fintype.card ι then w (e ⟨i.1, h⟩) else 0
      refine ⟨(p, c), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i _
        dsimp only [p]
        split_ifs with h
        · exact hzs (mem_range_self _)
        · exact hx₀
      · intro i _
        dsimp only [c]
        split_ifs with h
        · refine ⟨(hwpos _).le, ?_⟩
          rw [← hwsum]
          exact Finset.single_le_sum (fun j _ ↦ (hwpos j).le) (Finset.mem_univ _)
        · exact ⟨le_rfl, zero_le_one⟩
      · dsimp only [K₂]; rw [mem_ofPred_eq]
        have hsum_c : ∑ i : Fin 4, c i =
            ∑ i : Fin 4, ∑ j : Fin (Fintype.card ι),
              if Fin.castLE hcard j = i then w (e j) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [c]
          split_ifs with h
          · symm
            rw [Finset.sum_eq_single ⟨i.1, h⟩]
            · simp
            · intro j _ hne
              exact ite_eq_right fun (heq : Fin.castLE hcard j = i) ↦
                hne (Fin.ext (@congrArg (Fin 4) ℕ _ _ Fin.val heq))
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · symm
            refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ h ?_
            rw [← heq]; exact j.2
        rw [hsum_c, Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [e.sum_comp w, hwsum]
      · dsimp only [f]
        have hsum_f : ∑ i : Fin 4, c i • p i =
            ∑ i : Fin 4, ∑ j : Fin (Fintype.card ι),
              if Fin.castLE hcard j = i then w (e j) • z (e j) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [c, p]
          split_ifs with h
          · symm
            rw [Finset.sum_eq_single ⟨i.1, h⟩]
            · simp
            · intro j _ hne
              exact ite_eq_right fun (heq : Fin.castLE hcard j = i) ↦
                hne (Fin.ext (@congrArg (Fin 4) ℕ _ _ Fin.val heq))
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · rw [zero_smul]; symm
            refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ h ?_
            rw [← heq]; exact j.2
        rw [hsum_f, Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [e.sum_comp (fun k ↦ w k • z k), hzx]
    · rintro _ ⟨⟨p, c⟩, ⟨hp, hc1, hc2⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ (hc1 i trivial).1) hc2
        (fun i _ ↦ subset_convexHull ℝ s (hp i trivial))
  rw [himg]
  exact (hK₁.prod hK₂).image hf_cont

/-- Every nonempty closed spherically convex subset of $S^2$ is contained in an open hemisphere. -/
theorem exists_openHemisphere_superset_of_isSphericalConvex {C : Set S2}
    (hC : IsClosed C) (hconv : IsSphericalConvex C) (hCne : C.Nonempty) :
    ∃ u : S2, C ⊆ Metric.openHemisphere (u : E3) := by
  set K : Set E3 := convexHull ℝ (Subtype.val '' C)
  have hK_compact : IsCompact K := isCompact_convexHull_of_isClosed_sphere hC hCne
  have hK_ne : K.Nonempty := (hCne.image Subtype.val).mono (subset_convexHull ℝ _)
  have hK_zero : (0 : E3) ∉ K := zero_not_mem_convexHull_of_isSphericalConvex hconv
  obtain ⟨u₀, hu₀K, hu₀_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (by fun_prop : Continuous fun v : E3 ↦ ‖v‖ ^ 2).continuousOn
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hK_zero (h ▸ hu₀K)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let u : S2 := ⟨‖u₀‖⁻¹ • u₀, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']⟩
  refine ⟨u, fun x hxC ↦ ?_⟩
  rw [Metric.mem_openHemisphere]
  have hxK : (x : E3) ∈ K := subset_convexHull ℝ _ ⟨x, hxC, rfl⟩
  have hle : ‖u₀‖ ^ 2 ≤ ⟪(x : E3), u₀⟫ := by
    by_contra hlt; push Not at hlt
    set d : E3 := (x : E3) - u₀
    have hdu : ⟪u₀, d⟫ < 0 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      linarith
    set t : ℝ := min (1 / 2) (-⟪u₀, d⟫ / (‖d‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hdu) (by positivity))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hcomb : (1 - t) • u₀ + t • (x : E3) ∈ K :=
      convex_iff_add_mem.mp (convex_convexHull ℝ _) hu₀K hxK
        (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hmin := hu₀_min hcomb
    have heq : (1 - t) • u₀ + t • (x : E3) = u₀ + t • d := by
      dsimp only [d]; module
    have hnorm : ‖u₀ + t • d‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * t * ⟪u₀, d⟫ + t ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_right]
      ring
    have ht_bound : t * (‖d‖ ^ 2 + 1) ≤ -⟪u₀, d⟫ :=
      (le_div_iff₀ (by positivity : 0 < ‖d‖ ^ 2 + 1)).mp (min_le_right _ _)
    have hlt_sq : ‖u₀ + t • d‖ ^ 2 < ‖u₀‖ ^ 2 := by
      rw [hnorm]
      have h1 : t * ‖d‖ ^ 2 < -⟪u₀, d⟫ := by nlinarith
      nlinarith
    rw [heq] at hmin
    exact (not_le_of_gt hlt_sq) hmin
  change 0 < ⟪(x : E3), ‖u₀‖⁻¹ • u₀⟫
  rw [real_inner_smul_right]
  exact mul_pos (inv_pos.mpr hu₀_pos) (lt_of_lt_of_le (sq_pos_of_pos hu₀_pos) hle)

/-- Every nonempty closed spherically convex subset of $S^2$ possesses an extreme point. -/
theorem sphericalExtremePoints_nonempty_of_isSphericalConvex {C : Set S2}
    (hC : IsClosed C) (hconv : IsSphericalConvex C) (hCne : C.Nonempty) :
    (sphericalExtremePoints C).Nonempty := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  obtain ⟨u, hu⟩ := exists_openHemisphere_superset_of_isSphericalConvex hC hconv hCne
  obtain ⟨x₀, hx₀C, hx₀_min⟩ :=
    hC.isCompact.exists_isMinOn hCne
      (by fun_prop : Continuous fun x : S2 ↦ ⟪(x : E3), (u : E3)⟫).continuousOn
  refine ⟨x₀, hx₀C, fun p hp q hq hpq hx₀_open ↦ ?_⟩
  have hneg : p ≠ -q := fun h ↦ by
    rw [sphericalOpenArc_def, ite_eq_left h] at hx₀_open; exact hx₀_open
  obtain ⟨a, b, ha, hb, hx₀_eq⟩ := by
    rw [sphericalOpenArc_eq_conical hneg hpq] at hx₀_open; exact hx₀_open
  have hpq_lt : ⟪(p : E3), (q : E3)⟫ < 1 :=
    lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc p q).2
      (fun h ↦ hpq ((Metric.inner_unitSphere_eq_one_iff p q).mp h))
  have hab_gt : 1 < a + b := by
    have hnorm : 1 = a ^ 2 + 2 * a * b * ⟪(p : E3), (q : E3)⟫ + b ^ 2 := by
      have h1 : ‖(x₀ : E3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x₀, one_pow]
      rw [hx₀_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, mul_one,
        mul_one, real_inner_smul_left, real_inner_smul_right] at h1
      linarith
    have hsq : 1 < (a + b) ^ 2 := by nlinarith [mul_pos ha hb]
    nlinarith [add_pos ha hb]
  have hm_pos : 0 < ⟪(x₀ : E3), (u : E3)⟫ := Metric.mem_openHemisphere.mp (hu hx₀C)
  have hpu : ⟪(x₀ : E3), (u : E3)⟫ ≤ ⟪(p : E3), (u : E3)⟫ := hx₀_min hp
  have hqu : ⟪(x₀ : E3), (u : E3)⟫ ≤ ⟪(q : E3), (u : E3)⟫ := hx₀_min hq
  have hsum : ⟪(x₀ : E3), (u : E3)⟫ = a * ⟪(p : E3), (u : E3)⟫ + b * ⟪(q : E3), (u : E3)⟫ := by
    rw [hx₀_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

/-- Every spherical convex body $C \subset S^2$ possesses at least one extreme point. -/
theorem sphericalExtremePoints_nonempty_of_isSphericalConvexBody {C : Set S2}
    (hC : IsSphericalConvexBody C) : (sphericalExtremePoints C).Nonempty :=
  sphericalExtremePoints_nonempty_of_isSphericalConvex hC.isClosed hC.isSphericalConvex hC.nonempty

/-- Intrinsic spherical diameter $\mathrm{diam}(S) = \sup_{p, q \in S} |pq|$ of a subset
$S \subset S^2$ (totalized to $0$ when $S$ is empty). -/
noncomputable def sphericalDiam (S : Set S2) : ℝ :=
  @ite _ S.Nonempty (Classical.propDecidable _)
    (sSup {d : ℝ | ∃ p ∈ S, ∃ q ∈ S, d = Metric.sphericalDist p q}) 0

/-- Definitional unfolding of `sphericalDiam`. -/
theorem sphericalDiam_def (S : Set S2) :
    sphericalDiam S =
      @ite _ S.Nonempty (Classical.propDecidable _)
        (sSup {d : ℝ | ∃ p ∈ S, ∃ q ∈ S, d = Metric.sphericalDist p q}) 0 := (rfl)

private lemma bddAbove_sphericalDist_image (S : Set S2) :
    BddAbove {d : ℝ | ∃ p ∈ S, ∃ q ∈ S, d = Metric.sphericalDist p q} :=
  ⟨Real.pi, by rintro _ ⟨p, _, q, _, rfl⟩; exact Metric.sphericalDist_le_pi p q⟩

/-- Distance between any two points of $S$ is at most `sphericalDiam S`. -/
theorem sphericalDist_le_sphericalDiam {S : Set S2} {p q : S2} (hp : p ∈ S) (hq : q ∈ S) :
    Metric.sphericalDist p q ≤ sphericalDiam S := by
  rw [sphericalDiam_def, ite_eq_left ⟨p, hp⟩]
  exact le_csSup (bddAbove_sphericalDist_image S) ⟨p, hp, q, hq, rfl⟩

/-- Upper bound criterion for `sphericalDiam S`. -/
theorem sphericalDiam_le {S : Set S2} (hS : S.Nonempty) {M : ℝ}
    (hM : ∀ p ∈ S, ∀ q ∈ S, Metric.sphericalDist p q ≤ M) : sphericalDiam S ≤ M := by
  rw [sphericalDiam_def, ite_eq_left hS]
  refine csSup_le ?_ ?_
  · rcases hS with ⟨p, hp⟩; exact ⟨0, p, hp, p, hp, (Metric.sphericalDist_self p).symm⟩
  · rintro _ ⟨p, hp, q, hq, rfl⟩; exact hM p hp q hq

/-- Intrinsic spherical diameter is always nonnegative. -/
theorem sphericalDiam_nonneg (S : Set S2) : 0 ≤ sphericalDiam S := by
  by_cases hS : S.Nonempty
  · rcases hS with ⟨p, hp⟩
    exact (Metric.sphericalDist_self p).symm.trans_le (sphericalDist_le_sphericalDiam hp hp)
  · rw [sphericalDiam_def, ite_eq_right hS]

/-- Monotonicity of `sphericalDiam` on nonempty subsets. -/
theorem sphericalDiam_mono {S T : Set S2} (hS : S.Nonempty) (hST : S ⊆ T) :
    sphericalDiam S ≤ sphericalDiam T :=
  sphericalDiam_le hS fun _ hp _ hq ↦ sphericalDist_le_sphericalDiam (hST hp) (hST hq)

/-- A spherical lune $L = G \cap H$ formed by two distinct non-opposite hemispheres $G$ and $H$. -/
@[ext]
structure SphericalLune where
  /-- Center of the first bounding hemisphere $G$. -/
  centerG : S2
  /-- Center of the second bounding hemisphere $H$. -/
  centerH : S2
  /-- The two hemispheres are distinct. -/
  ne_center : centerG ≠ centerH
  /-- The two hemispheres are not opposite. -/
  ne_neg_center : centerG ≠ -centerH

/-- Swap the two bounding hemispheres of a spherical lune $L = G \cap H$. -/
def SphericalLune.symm (L : SphericalLune) : SphericalLune where
  centerG := L.centerH
  centerH := L.centerG
  ne_center := L.ne_center.symm
  ne_neg_center h := L.ne_neg_center (by rw [h, neg_neg])

@[simp]
theorem SphericalLune.symm_centerG (L : SphericalLune) : L.symm.centerG = L.centerH := (rfl)

@[simp]
theorem SphericalLune.symm_centerH (L : SphericalLune) : L.symm.centerH = L.centerG := (rfl)

@[simp]
theorem SphericalLune.symm_symm (L : SphericalLune) : L.symm.symm = L := (rfl)

/-- Underlying subset $G \cap H \subset S^2$ of a spherical lune. -/
noncomputable def SphericalLune.toSet (L : SphericalLune) : Set S2 :=
  Metric.closedHemisphere (L.centerG : E3) ∩ Metric.closedHemisphere (L.centerH : E3)

/-- Definitional unfolding of `SphericalLune.toSet`. -/
theorem SphericalLune.toSet_def (L : SphericalLune) :
    L.toSet =
      Metric.closedHemisphere (L.centerG : E3) ∩ Metric.closedHemisphere (L.centerH : E3) := (rfl)

@[simp, grind =]
theorem SphericalLune.mem_toSet_iff {L : SphericalLune} {x : S2} :
    x ∈ L.toSet ↔ 0 ≤ ⟪(L.centerG : E3), (x : E3)⟫ ∧ 0 ≤ ⟪(L.centerH : E3), (x : E3)⟫ := by
  rw [SphericalLune.toSet_def, mem_inter_iff, Metric.mem_closedHemisphere,
    Metric.mem_closedHemisphere, real_inner_comm (x : E3) (L.centerG : E3),
    real_inner_comm (x : E3) (L.centerH : E3)]

@[simp]
theorem SphericalLune.toSet_symm (L : SphericalLune) : L.symm.toSet = L.toSet :=
  Set.inter_comm _ _

/-- Every spherical lune $L = G \cap H$ is geodesically convex on $S^2$. -/
theorem SphericalLune.sphericalArc_subset_toSet (L : SphericalLune) {p q : S2}
    (hp : p ∈ L.toSet) (hq : q ∈ L.toSet) : sphericalArc p q ⊆ L.toSet := by
  by_cases hneg : p = -q
  · rw [sphericalArc_def, ite_eq_left hneg]; exact empty_subset _
  intro x hx
  rcases (by rw [sphericalArc_eq_conical hneg] at hx; exact hx) with ⟨a, b, ha, hb, hxeq⟩
  rw [SphericalLune.mem_toSet_iff] at hp hq ⊢
  rw [hxeq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩

/-- Thickness $\Delta(L) = \pi - |c_G c_H|$ of a spherical lune $L = G \cap H$, equal to the
distance between the centers of its two bounding semicircles $G/H$ and $H/G$. -/
noncomputable def SphericalLune.thickness (L : SphericalLune) : ℝ :=
  Real.pi - Metric.sphericalDist L.centerG L.centerH

/-- Definitional unfolding of `SphericalLune.thickness`. -/
theorem SphericalLune.thickness_def (L : SphericalLune) :
    L.thickness = Real.pi - Metric.sphericalDist L.centerG L.centerH := (rfl)

@[simp]
theorem SphericalLune.thickness_symm (L : SphericalLune) : L.symm.thickness = L.thickness := by
  rw [SphericalLune.thickness_def, SphericalLune.thickness_def, L.symm_centerG, L.symm_centerH,
    Metric.sphericalDist_comm]

/-- Thickness of a spherical lune is strictly positive. -/
theorem SphericalLune.thickness_pos (L : SphericalLune) : 0 < L.thickness := by
  rw [SphericalLune.thickness_def]
  have hpi : Metric.sphericalDist L.centerG L.centerH < Real.pi :=
    lt_of_le_of_ne (Metric.sphericalDist_le_pi _ _)
      (mt (sphericalDist_eq_pi_iff _ _).mp L.ne_neg_center)
  linarith

/-- Thickness of a spherical lune is strictly less than $\pi$. -/
theorem SphericalLune.thickness_lt_pi (L : SphericalLune) : L.thickness < Real.pi := by
  rw [SphericalLune.thickness_def]
  have hpos : 0 < Metric.sphericalDist L.centerG L.centerH :=
    lt_of_le_of_ne (Metric.sphericalDist_nonneg _ _)
      (fun h0 ↦ L.ne_center ((Metric.sphericalDist_eq_zero_iff _ _).mp h0.symm))
  linarith

/-- Bounding semicircle $G/H = \partial G \cap H$ of a spherical lune $L = G \cap H$. -/
noncomputable def SphericalLune.semicircleG (L : SphericalLune) : Set S2 :=
  TauCeti.sphereEquator (L.centerG : E3) ∩ Metric.closedHemisphere (L.centerH : E3)

/-- Bounding semicircle $H/G = \partial H \cap G$ of a spherical lune $L = G \cap H$. -/
noncomputable def SphericalLune.semicircleH (L : SphericalLune) : Set S2 :=
  TauCeti.sphereEquator (L.centerH : E3) ∩ Metric.closedHemisphere (L.centerG : E3)

/-- Definitional unfolding of `SphericalLune.semicircleG`. -/
theorem SphericalLune.semicircleG_def (L : SphericalLune) :
    L.semicircleG =
      TauCeti.sphereEquator (L.centerG : E3) ∩ Metric.closedHemisphere (L.centerH : E3) := (rfl)

/-- Definitional unfolding of `SphericalLune.semicircleH`. -/
theorem SphericalLune.semicircleH_def (L : SphericalLune) :
    L.semicircleH =
      TauCeti.sphereEquator (L.centerH : E3) ∩ Metric.closedHemisphere (L.centerG : E3) := (rfl)

@[simp, grind =]
theorem SphericalLune.mem_semicircleG_iff {L : SphericalLune} {x : S2} :
    x ∈ L.semicircleG ↔ ⟪(x : E3), (L.centerG : E3)⟫ = 0 ∧ 0 ≤ ⟪(L.centerH : E3), (x : E3)⟫ := by
  rw [SphericalLune.semicircleG_def, mem_inter_iff, TauCeti.mem_sphereEquator,
    Metric.mem_closedHemisphere, real_inner_comm (x : E3) (L.centerH : E3)]

@[simp, grind =]
theorem SphericalLune.mem_semicircleH_iff {L : SphericalLune} {x : S2} :
    x ∈ L.semicircleH ↔ ⟪(x : E3), (L.centerH : E3)⟫ = 0 ∧ 0 ≤ ⟪(L.centerG : E3), (x : E3)⟫ := by
  rw [SphericalLune.semicircleH_def, mem_inter_iff, TauCeti.mem_sphereEquator,
    Metric.mem_closedHemisphere, real_inner_comm (x : E3) (L.centerG : E3)]

@[simp]
theorem SphericalLune.semicircleG_symm (L : SphericalLune) :
    L.symm.semicircleG = L.semicircleH := (rfl)

@[simp]
theorem SphericalLune.semicircleH_symm (L : SphericalLune) :
    L.symm.semicircleH = L.semicircleG := (rfl)

/-- The bounding semicircle $G/H$ is contained in $L = G \cap H$. -/
theorem SphericalLune.semicircleG_subset_toSet (L : SphericalLune) : L.semicircleG ⊆ L.toSet := by
  intro x hx
  rw [SphericalLune.mem_semicircleG_iff] at hx
  rw [SphericalLune.mem_toSet_iff]
  exact ⟨by rw [real_inner_comm, hx.1], hx.2⟩

/-- The bounding semicircle $H/G$ is contained in $L = G \cap H$. -/
theorem SphericalLune.semicircleH_subset_toSet (L : SphericalLune) : L.semicircleH ⊆ L.toSet :=
  L.toSet_symm ▸ L.symm.semicircleG_subset_toSet

/-- The bounding semicircle $G/H$ is geodesically convex on $S^2$. -/
theorem SphericalLune.sphericalArc_subset_semicircleG (L : SphericalLune) {p q : S2}
    (hp : p ∈ L.semicircleG) (hq : q ∈ L.semicircleG) : sphericalArc p q ⊆ L.semicircleG := by
  by_cases hneg : p = -q
  · rw [sphericalArc_def, ite_eq_left hneg]; exact empty_subset _
  intro x hx
  rcases (by rw [sphericalArc_eq_conical hneg] at hx; exact hx) with ⟨a, b, ha, hb, hxeq⟩
  rw [SphericalLune.mem_semicircleG_iff] at hp hq ⊢
  rw [hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hp.1, hq.1, mul_zero,
    mul_zero, add_zero, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact ⟨rfl, add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩

/-- The bounding semicircle $H/G$ is geodesically convex on $S^2$. -/
theorem SphericalLune.sphericalArc_subset_semicircleH (L : SphericalLune) {p q : S2}
    (hp : p ∈ L.semicircleH) (hq : q ∈ L.semicircleH) : sphericalArc p q ⊆ L.semicircleH :=
  L.symm.sphericalArc_subset_semicircleG hp hq

private lemma SphericalLune.centerG_arc_v_norm_pos (L : SphericalLune) :
    0 < ‖(L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3)‖ :=
  norm_pos_iff.mpr fun hv0 ↦ by
    have hlin := linearIndependent_pair_of_ne_of_ne_neg L.ne_center L.ne_neg_center
    have := Fintype.linearIndependent_iff.mp hlin
      ![-⟪(L.centerG : E3), (L.centerH : E3)⟫, 1]
    have h1 := this (by simpa [Fin.sum_univ_two, sub_eq_add_neg, add_comm] using hv0) 1
    simp at h1

/-- Center of the bounding semicircle $G/H$ of a spherical lune $L = G \cap H$. -/
noncomputable def SphericalLune.centerG_arc (L : SphericalLune) : S2 :=
  let v : E3 := (L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3)
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
    have hnorm_pos := L.centerG_arc_v_norm_pos
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']⟩

/-- Center of the bounding semicircle $H/G$ of a spherical lune $L = G \cap H$. -/
noncomputable def SphericalLune.centerH_arc (L : SphericalLune) : S2 :=
  L.symm.centerG_arc

/-- Definitional unfolding of `SphericalLune.centerG_arc`. -/
theorem SphericalLune.centerG_arc_def (L : SphericalLune) :
    (L.centerG_arc : E3) =
      let v : E3 := (L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3)
      ‖v‖⁻¹ • v := (rfl)

/-- Definitional unfolding of `SphericalLune.centerH_arc`. -/
theorem SphericalLune.centerH_arc_def (L : SphericalLune) :
    (L.centerH_arc : E3) =
      let v : E3 := (L.centerG : E3) - ⟪(L.centerH : E3), (L.centerG : E3)⟫ • (L.centerH : E3)
      ‖v‖⁻¹ • v := (rfl)

@[simp]
theorem SphericalLune.centerG_arc_symm (L : SphericalLune) :
    L.symm.centerG_arc = L.centerH_arc := (rfl)

@[simp]
theorem SphericalLune.centerH_arc_symm (L : SphericalLune) :
    L.symm.centerH_arc = L.centerG_arc := (rfl)

/-- Distance characterization of the bounding semicircle $G/H$:
$G/H = \{x \in S^2 \mid \langle x, c_G \rangle = 0 \land \mathrm{dist}(g, x) \le \pi / 2\}$. -/
theorem SphericalLune.semicircleG_eq_sphericalDist (L : SphericalLune) :
    L.semicircleG =
      {x : S2 | ⟪(x : E3), (L.centerG : E3)⟫ = 0 ∧
        Metric.sphericalDist L.centerG_arc x ≤ Real.pi / 2} := by
  ext x
  rw [mem_semicircleG_iff, mem_ofPred_eq, and_congr_right_iff]
  intro hxG
  rw [Metric.sphericalDist_le_pi_div_two_iff, centerG_arc_def]
  dsimp only
  set v : E3 := (L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3)
  have hv_pos := L.centerG_arc_v_norm_pos
  have hv_dot : ⟪‖v‖⁻¹ • v, (x : E3)⟫ = ‖v‖⁻¹ * ⟪(L.centerH : E3), (x : E3)⟫ := by
    have hxG' : ⟪(L.centerG : E3), (x : E3)⟫ = 0 := by rw [real_inner_comm]; exact hxG
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hxG', mul_zero, sub_zero]
  rw [hv_dot]
  exact ⟨fun h ↦ mul_nonneg (inv_nonneg.mpr hv_pos.le) h,
    fun h ↦ nonneg_of_mul_nonneg_right h (inv_pos.mpr hv_pos)⟩

/-- Distance characterization of the bounding semicircle $H/G$:
$H/G = \{x \in S^2 \mid \langle x, c_H \rangle = 0 \land \mathrm{dist}(h, x) \le \pi / 2\}$. -/
theorem SphericalLune.semicircleH_eq_sphericalDist (L : SphericalLune) :
    L.semicircleH =
      {x : S2 | ⟪(x : E3), (L.centerH : E3)⟫ = 0 ∧
        Metric.sphericalDist L.centerH_arc x ≤ Real.pi / 2} :=
  L.symm.semicircleG_eq_sphericalDist

/-- The center `L.centerG_arc` of $G/H$ lies on $G/H$. -/
theorem SphericalLune.centerG_arc_mem_semicircleG (L : SphericalLune) :
    L.centerG_arc ∈ L.semicircleG := by
  rw [SphericalLune.mem_semicircleG_iff, SphericalLune.centerG_arc_def]
  dsimp only
  set v : E3 := (L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3)
  have hv_pos := L.centerG_arc_v_norm_pos
  have hcG1 : ⟪(L.centerG : E3), (L.centerG : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere L.centerG, one_pow]
  have hv_G : ⟪v, (L.centerG : E3)⟫ = 0 := by
    dsimp only [v]
    rw [inner_sub_left, real_inner_smul_left, hcG1, mul_one, real_inner_comm, sub_self]
  have hHv : ⟪(L.centerH : E3), v⟫ = ‖v‖ ^ 2 := by
    have hvv : ⟪v, v⟫ = ⟪v, (L.centerH : E3)⟫ := by
      nth_rw 2 [show v = (L.centerH : E3) -
          ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3) from rfl]
      rw [inner_sub_right, real_inner_smul_right, hv_G, mul_zero, sub_zero]
    rw [← real_inner_self_eq_norm_sq, hvv, real_inner_comm]
  refine ⟨?_, ?_⟩
  · rw [real_inner_smul_left, hv_G, mul_zero]
  · rw [real_inner_smul_right, hHv]
    exact mul_nonneg (inv_nonneg.mpr hv_pos.le) (sq_nonneg _)

/-- The center `L.centerH_arc` of $H/G$ lies on $H/G$. -/
theorem SphericalLune.centerH_arc_mem_semicircleH (L : SphericalLune) :
    L.centerH_arc ∈ L.semicircleH :=
  L.symm.centerG_arc_mem_semicircleG

/-- The two corners of a spherical lune $L = G \cap H$, namely the common points $G/H \cap H/G$ of
its two bounding semicircles. -/
noncomputable def SphericalLune.corners (L : SphericalLune) : Set S2 :=
  L.semicircleG ∩ L.semicircleH

/-- Definitional unfolding of `SphericalLune.corners`. -/
theorem SphericalLune.corners_def (L : SphericalLune) :
    L.corners = L.semicircleG ∩ L.semicircleH := (rfl)

@[simp, grind =]
theorem SphericalLune.mem_corners_iff {L : SphericalLune} {x : S2} :
    x ∈ L.corners ↔
      ⟪(x : E3), (L.centerG : E3)⟫ = 0 ∧ ⟪(x : E3), (L.centerH : E3)⟫ = 0 := by
  rw [SphericalLune.corners_def, mem_inter_iff, mem_semicircleG_iff, mem_semicircleH_iff]
  constructor
  · rintro ⟨⟨hxG, _⟩, ⟨hxH, _⟩⟩; exact ⟨hxG, hxH⟩
  · rintro ⟨hxG, hxH⟩
    exact ⟨⟨hxG, by rw [real_inner_comm, hxH]⟩, ⟨hxH, by rw [real_inner_comm, hxG]⟩⟩

@[simp]
theorem SphericalLune.corners_symm (L : SphericalLune) : L.symm.corners = L.corners := by
  rw [corners_def, corners_def, semicircleG_symm, semicircleH_symm, Set.inter_comm]

/-- A quadruple `(a, b, c, d)` on $S^2$ forms a **convex spherical quadrilateral** if all four
vertices lie in a common open hemisphere and the two diagonals `ac` and `bd` strictly separate the
remaining pairs of vertices. -/
def IsConvexSphericalQuad (a b c d : S2) : Prop :=
  (∃ u : S2, a ∈ Metric.openHemisphere (u : E3) ∧ b ∈ Metric.openHemisphere (u : E3) ∧
    c ∈ Metric.openHemisphere (u : E3) ∧ d ∈ Metric.openHemisphere (u : E3)) ∧
  EuclideanSpace.tripleProd a.1 c.1 b.1 * EuclideanSpace.tripleProd a.1 c.1 d.1 < 0 ∧
  EuclideanSpace.tripleProd b.1 d.1 a.1 * EuclideanSpace.tripleProd b.1 d.1 c.1 < 0

/-- Definitional unfolding of `IsConvexSphericalQuad`. -/
theorem isConvexSphericalQuad_def (a b c d : S2) :
    IsConvexSphericalQuad a b c d =
      ((∃ u : S2, a ∈ Metric.openHemisphere (u : E3) ∧ b ∈ Metric.openHemisphere (u : E3) ∧
          c ∈ Metric.openHemisphere (u : E3) ∧ d ∈ Metric.openHemisphere (u : E3)) ∧
        EuclideanSpace.tripleProd a.1 c.1 b.1 * EuclideanSpace.tripleProd a.1 c.1 d.1 < 0 ∧
        EuclideanSpace.tripleProd b.1 d.1 a.1 * EuclideanSpace.tripleProd b.1 d.1 c.1 < 0) := (rfl)

/-- Characterization of `IsConvexSphericalQuad`. -/
theorem isConvexSphericalQuad_iff {a b c d : S2} :
    IsConvexSphericalQuad a b c d ↔
      (∃ u : S2, a ∈ Metric.openHemisphere (u : E3) ∧ b ∈ Metric.openHemisphere (u : E3) ∧
        c ∈ Metric.openHemisphere (u : E3) ∧ d ∈ Metric.openHemisphere (u : E3)) ∧
      EuclideanSpace.tripleProd a.1 c.1 b.1 * EuclideanSpace.tripleProd a.1 c.1 d.1 < 0 ∧
      EuclideanSpace.tripleProd b.1 d.1 a.1 * EuclideanSpace.tripleProd b.1 d.1 c.1 < 0 :=
  Iff.rfl

/-- Geometric characterization of a convex spherical quadrilateral: the four vertices lie in a
common open hemisphere, `(a, c, b)` is linearly independent (non-coplanar), `b ≠ d`, and the open
shorter diagonal arcs `ac` and `bd` intersect. -/
theorem isConvexSphericalQuad_iff_exists_inter_sphericalOpenArc (a b c d : S2) :
    IsConvexSphericalQuad a b c d ↔
      (∃ u : S2, a ∈ Metric.openHemisphere (u : E3) ∧ b ∈ Metric.openHemisphere (u : E3) ∧
        c ∈ Metric.openHemisphere (u : E3) ∧ d ∈ Metric.openHemisphere (u : E3)) ∧
      LinearIndependent ℝ ![(a : E3), (c : E3), (b : E3)] ∧
      b ≠ d ∧
      (sphericalOpenArc a c ∩ sphericalOpenArc b d).Nonempty := by
  have hcross_left : (a.1.cross c.1).cross (b.1.cross d.1) =
      (-EuclideanSpace.tripleProd b.1 d.1 c.1) • a.1 +
        EuclideanSpace.tripleProd b.1 d.1 a.1 • c.1 := by
    rw [EuclideanSpace.cross_cross_left]
    have h1 : ⟪a.1, b.1.cross d.1⟫ = EuclideanSpace.tripleProd b.1 d.1 a.1 := by
      rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic]
    have h2 : ⟪c.1, b.1.cross d.1⟫ = EuclideanSpace.tripleProd b.1 d.1 c.1 := by
      rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic]
    rw [h1, h2]; module
  have hcross_right : (a.1.cross c.1).cross (b.1.cross d.1) =
      EuclideanSpace.tripleProd a.1 c.1 d.1 • b.1 +
        (-EuclideanSpace.tripleProd a.1 c.1 b.1) • d.1 := by
    rw [EuclideanSpace.cross_cross_right]
    have h1 : ⟪a.1.cross c.1, d.1⟫ = EuclideanSpace.tripleProd a.1 c.1 d.1 := by
      rw [real_inner_comm, ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic]
    have h2 : ⟪a.1.cross c.1, b.1⟫ = EuclideanSpace.tripleProd a.1 c.1 b.1 := by
      rw [real_inner_comm, ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic]
    rw [h1, h2]; module
  constructor
  · rintro ⟨⟨u, hua, hub, huc, hud⟩, hsep_ac, hsep_bd⟩
    have hua_mem := hua
    have hub_mem := hub
    have huc_mem := huc
    have hud_mem := hud
    rw [Metric.mem_openHemisphere] at hua hub huc hud
    have hacb_nz : EuclideanSpace.tripleProd a.1 c.1 b.1 ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hsep_ac; exact lt_irrefl 0 hsep_ac
    have hli_acb : LinearIndependent ℝ ![(a : E3), (c : E3), (b : E3)] :=
      EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hacb_nz
    have hbd_ne : b ≠ d := fun h ↦ by
      have h0 : EuclideanSpace.tripleProd b.1 d.1 a.1 = 0 := by
        rw [h, EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring
      rw [h0, zero_mul] at hsep_bd; exact lt_irrefl 0 hsep_bd
    have hac_ne : a ≠ c := fun h ↦ hacb_nz (by
      rw [h, EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
    have hac_neg : a ≠ -c := fun h ↦ by
      have h1 : (a : E3) = -(c : E3) := by rw [h, coe_neg_sphere]
      have h2 := congrArg (fun z : E3 ↦ ⟪z, (u : E3)⟫) h1
      rw [inner_neg_left] at h2; linarith
    have hbd_neg : b ≠ -d := fun h ↦ by
      have h1 : (b : E3) = -(d : E3) := by rw [h, coe_neg_sphere]
      have h2 := congrArg (fun z : E3 ↦ ⟪z, (u : E3)⟫) h1
      rw [inner_neg_left] at h2; linarith
    set w := (a.1.cross c.1).cross (b.1.cross d.1)
    have hwu_left : ⟪w, (u : E3)⟫ =
        (-EuclideanSpace.tripleProd b.1 d.1 c.1) * ⟪a.1, (u : E3)⟫ +
          EuclideanSpace.tripleProd b.1 d.1 a.1 * ⟪c.1, (u : E3)⟫ := by
      rw [hcross_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hwu_right : ⟪w, (u : E3)⟫ =
        EuclideanSpace.tripleProd a.1 c.1 d.1 * ⟪b.1, (u : E3)⟫ +
          (-EuclideanSpace.tripleProd a.1 c.1 b.1) * ⟪d.1, (u : E3)⟫ := by
      rw [hcross_right, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hsame_bd : 0 < (-EuclideanSpace.tripleProd b.1 d.1 c.1) *
        EuclideanSpace.tripleProd b.1 d.1 a.1 := by linarith
    have hsame_ac : 0 < EuclideanSpace.tripleProd a.1 c.1 d.1 *
        (-EuclideanSpace.tripleProd a.1 c.1 b.1) := by linarith
    refine ⟨⟨u, hua_mem, hub_mem, huc_mem, hud_mem⟩, hli_acb, hbd_ne, ?_⟩
    rcases lt_trichotomy 0 (EuclideanSpace.tripleProd b.1 d.1 a.1) with hpos | hzero | hneg
    · have hc_pos : 0 < -EuclideanSpace.tripleProd b.1 d.1 c.1 :=
        (mul_pos_iff_of_pos_right hpos).mp hsame_bd
      have hwu_pos : 0 < ⟪w, (u : E3)⟫ := by rw [hwu_left]; positivity
      have hd_pos : 0 < EuclideanSpace.tripleProd a.1 c.1 d.1 := by
        by_contra hle; push Not at hle
        have hlt : EuclideanSpace.tripleProd a.1 c.1 d.1 < 0 := lt_of_le_of_ne hle fun h ↦ by
          rw [h, zero_mul] at hsame_ac; exact lt_irrefl 0 hsame_ac
        have hneg2 : -EuclideanSpace.tripleProd a.1 c.1 b.1 < 0 := by nlinarith
        have : ⟪w, (u : E3)⟫ < 0 := by rw [hwu_right]; nlinarith
        linarith
      have hb_pos : 0 < -EuclideanSpace.tripleProd a.1 c.1 b.1 :=
        (mul_pos_iff_of_pos_left hd_pos).mp hsame_ac
      have hw_ne : w ≠ 0 := fun h ↦ by rw [h, inner_zero_left] at hwu_pos; exact lt_irrefl 0 hwu_pos
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let x : S2 := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']⟩
      refine ⟨x, ?_, ?_⟩
      · rw [sphericalOpenArc_eq_conical hac_neg hac_ne]
        refine ⟨‖w‖⁻¹ * (-EuclideanSpace.tripleProd b.1 d.1 c.1),
          ‖w‖⁻¹ * EuclideanSpace.tripleProd b.1 d.1 a.1,
          mul_pos (inv_pos.mpr hw_pos) hc_pos, mul_pos (inv_pos.mpr hw_pos) hpos, ?_⟩
        change ‖w‖⁻¹ • w = _
        rw [hcross_left]; module
      · rw [sphericalOpenArc_eq_conical hbd_neg hbd_ne]
        refine ⟨‖w‖⁻¹ * EuclideanSpace.tripleProd a.1 c.1 d.1,
          ‖w‖⁻¹ * (-EuclideanSpace.tripleProd a.1 c.1 b.1),
          mul_pos (inv_pos.mpr hw_pos) hd_pos, mul_pos (inv_pos.mpr hw_pos) hb_pos, ?_⟩
        change ‖w‖⁻¹ • w = _
        rw [hcross_right]; module
    · exfalso; rw [← hzero, zero_mul] at hsep_bd; exact lt_irrefl 0 hsep_bd
    · have ha_pos : 0 < -EuclideanSpace.tripleProd b.1 d.1 a.1 := neg_pos.mpr hneg
      have hc_pos : 0 < EuclideanSpace.tripleProd b.1 d.1 c.1 := by nlinarith
      have hwu_neg : ⟪w, (u : E3)⟫ < 0 := by rw [hwu_left]; nlinarith
      have hd_pos : 0 < -EuclideanSpace.tripleProd a.1 c.1 d.1 := by
        by_contra hle; push Not at hle
        have hpos_d : 0 < EuclideanSpace.tripleProd a.1 c.1 d.1 := lt_of_le_of_ne (by linarith)
          fun h ↦ by rw [← h, zero_mul] at hsame_ac; exact lt_irrefl 0 hsame_ac
        have hb_pos : 0 < -EuclideanSpace.tripleProd a.1 c.1 b.1 :=
          (mul_pos_iff_of_pos_left hpos_d).mp hsame_ac
        have : 0 < ⟪w, (u : E3)⟫ := by rw [hwu_right]; positivity
        linarith
      have hb_pos : 0 < EuclideanSpace.tripleProd a.1 c.1 b.1 := by nlinarith
      have hw_ne : -w ≠ 0 := fun h ↦ by
        have h1 : w = 0 := neg_eq_zero.mp h
        rw [h1, inner_zero_left] at hwu_neg; exact lt_irrefl 0 hwu_neg
      have hw_pos : 0 < ‖-w‖ := norm_pos_iff.mpr hw_ne
      let x : S2 := ⟨‖-w‖⁻¹ • (-w), mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']⟩
      refine ⟨x, ?_, ?_⟩
      · rw [sphericalOpenArc_eq_conical hac_neg hac_ne]
        refine ⟨‖-w‖⁻¹ * EuclideanSpace.tripleProd b.1 d.1 c.1,
          ‖-w‖⁻¹ * (-EuclideanSpace.tripleProd b.1 d.1 a.1),
          mul_pos (inv_pos.mpr hw_pos) hc_pos, mul_pos (inv_pos.mpr hw_pos) ha_pos, ?_⟩
        change ‖-w‖⁻¹ • (-w) = _
        rw [hcross_left]; module
      · rw [sphericalOpenArc_eq_conical hbd_neg hbd_ne]
        refine ⟨‖-w‖⁻¹ * (-EuclideanSpace.tripleProd a.1 c.1 d.1),
          ‖-w‖⁻¹ * EuclideanSpace.tripleProd a.1 c.1 b.1,
          mul_pos (inv_pos.mpr hw_pos) hd_pos, mul_pos (inv_pos.mpr hw_pos) hb_pos, ?_⟩
        change ‖-w‖⁻¹ • (-w) = _
        rw [hcross_right]; module
  · rintro ⟨⟨u, hua, hub, huc, hud⟩, hli_acb, hbd_ne, x, hx_ac, hx_bd⟩
    have hua_mem := hua
    have hub_mem := hub
    have huc_mem := huc
    have hud_mem := hud
    rw [Metric.mem_openHemisphere] at hua hub huc hud
    have hacb_nz : EuclideanSpace.tripleProd a.1 c.1 b.1 ≠ 0 :=
      EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli_acb
    have hac_ne : a ≠ c := fun h ↦ hacb_nz (by
      rw [h, EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
    have hac_neg : a ≠ -c := fun h ↦ by
      have h1 : (a : E3) = -(c : E3) := by rw [h, coe_neg_sphere]
      have h2 := congrArg (fun z : E3 ↦ ⟪z, (u : E3)⟫) h1
      rw [inner_neg_left] at h2; linarith
    have hbd_neg : b ≠ -d := fun h ↦ by
      have h1 : (b : E3) = -(d : E3) := by rw [h, coe_neg_sphere]
      have h2 := congrArg (fun z : E3 ↦ ⟪z, (u : E3)⟫) h1
      rw [inner_neg_left] at h2; linarith
    obtain ⟨α, γ, hα, hγ, hx_ac_eq⟩ := by
      rw [sphericalOpenArc_eq_conical hac_neg hac_ne] at hx_ac; exact hx_ac
    obtain ⟨β, δ, hβ, hδ, hx_bd_eq⟩ := by
      rw [sphericalOpenArc_eq_conical hbd_neg hbd_ne] at hx_bd; exact hx_bd
    have hdot_ac : β * EuclideanSpace.tripleProd a.1 c.1 b.1 +
        δ * EuclideanSpace.tripleProd a.1 c.1 d.1 = 0 := by
      have h1 := congrArg (fun z : E3 ↦ ⟪z, a.1.cross c.1⟫) (hx_ac_eq.symm.trans hx_bd_eq)
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        EuclideanSpace.inner_self_cross, EuclideanSpace.inner_cross_self, mul_zero, mul_zero,
        add_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
      have htp_b : ⟪b.1, a.1.cross c.1⟫ = EuclideanSpace.tripleProd a.1 c.1 b.1 := by
        rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic]
      have htp_d : ⟪d.1, a.1.cross c.1⟫ = EuclideanSpace.tripleProd a.1 c.1 d.1 := by
        rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic]
      rw [htp_b, htp_d] at h1
      exact h1.symm
    have hsep_ac : EuclideanSpace.tripleProd a.1 c.1 b.1 *
        EuclideanSpace.tripleProd a.1 c.1 d.1 < 0 := by
      have hsq : 0 < β * EuclideanSpace.tripleProd a.1 c.1 b.1 ^ 2 :=
        mul_pos hβ (sq_pos_of_ne_zero hacb_nz)
      have hmul : δ * (EuclideanSpace.tripleProd a.1 c.1 b.1 *
          EuclideanSpace.tripleProd a.1 c.1 d.1) =
          -(β * EuclideanSpace.tripleProd a.1 c.1 b.1 ^ 2) := by
        linear_combination EuclideanSpace.tripleProd a.1 c.1 b.1 * hdot_ac
      nlinarith
    have hdot_bd : α * EuclideanSpace.tripleProd b.1 d.1 a.1 +
        γ * EuclideanSpace.tripleProd b.1 d.1 c.1 = 0 := by
      have h1 := congrArg (fun z : E3 ↦ ⟪z, b.1.cross d.1⟫) (hx_ac_eq.symm.trans hx_bd_eq)
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
      conv_rhs at h1 =>
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          EuclideanSpace.inner_self_cross, EuclideanSpace.inner_cross_self, mul_zero, mul_zero,
          add_zero]
      have htp_a : ⟪a.1, b.1.cross d.1⟫ = EuclideanSpace.tripleProd b.1 d.1 a.1 := by
        rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic]
      have htp_c : ⟪c.1, b.1.cross d.1⟫ = EuclideanSpace.tripleProd b.1 d.1 c.1 := by
        rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic]
      rw [htp_a, htp_c] at h1
      exact h1
    have hbda_nz : EuclideanSpace.tripleProd b.1 d.1 a.1 ≠ 0 := by
      intro h0
      have h0c : EuclideanSpace.tripleProd b.1 d.1 c.1 = 0 := by
        rw [h0, mul_zero, zero_add] at hdot_bd
        exact (mul_eq_zero.mp hdot_bd).resolve_left hγ.ne'
      have hw0 : EuclideanSpace.tripleProd a.1 c.1 d.1 • b.1 +
          (-EuclideanSpace.tripleProd a.1 c.1 b.1) • d.1 = 0 := by
        rw [← hcross_right, hcross_left, h0, h0c, neg_zero, zero_smul, zero_smul, add_zero]
      have hli_bd := linearIndependent_pair_of_ne_of_ne_neg hbd_ne hbd_neg
      have := Fintype.linearIndependent_iff.mp hli_bd
        ![EuclideanSpace.tripleProd a.1 c.1 d.1, -EuclideanSpace.tripleProd a.1 c.1 b.1]
      have hcomb : ∑ i : Fin 2,
          ![EuclideanSpace.tripleProd a.1 c.1 d.1, -EuclideanSpace.tripleProd a.1 c.1 b.1] i •
            ![(b : E3), (d : E3)] i = 0 := by
        simpa [Fin.sum_univ_two] using hw0
      have hk := this hcomb 1
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_eq_zero] at hk
      exact hacb_nz hk
    have hsep_bd : EuclideanSpace.tripleProd b.1 d.1 a.1 *
        EuclideanSpace.tripleProd b.1 d.1 c.1 < 0 := by
      have hsq : 0 < α * EuclideanSpace.tripleProd b.1 d.1 a.1 ^ 2 :=
        mul_pos hα (sq_pos_of_ne_zero hbda_nz)
      have hmul : γ * (EuclideanSpace.tripleProd b.1 d.1 a.1 *
          EuclideanSpace.tripleProd b.1 d.1 c.1) =
          -(α * EuclideanSpace.tripleProd b.1 d.1 a.1 ^ 2) := by
        linear_combination EuclideanSpace.tripleProd b.1 d.1 a.1 * hdot_bd
      nlinarith
    exact ⟨⟨u, hua_mem, hub_mem, huc_mem, hud_mem⟩, hsep_ac, hsep_bd⟩

/-- The auxiliary threshold function
$\varphi(\delta) = \arccos((\cos \delta + \sqrt{\cos^2 \delta + 8}) / 4)$. -/
noncomputable def phi (δ : ℝ) : ℝ :=
  Real.arccos ((Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4)

/-- Definitional unfolding of `phi`. -/
theorem phi_def (δ : ℝ) :
    phi δ = Real.arccos ((Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4) := (rfl)

end Papers.arxiv_2412_12388
