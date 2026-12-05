module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, D. Sagaya Rani Jeba, Paul
   Manuel, Akbar Davoodi, "Metric Dimension of Villarceau Grids", arXiv:2410.08662,
   https://arxiv.org/abs/2410.08662. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08662.Defs
public import Papers.arxiv_2410_08662.LowerBounds
public import Papers.arxiv_2410_08662.ConjectureAndErrata
public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric

/-!
# Metric Dimension Upper Bounds and Exact Values for Villarceau Grids

This module formalizes Section 1 (metric spheres and distance codes) and Section 3 (sphere
intersections, resolving-set upper bounds, and exact metric dimension $\dim = 3$ for
$2 \le n \le 2m + 1$) of Prabhu, Jeba, Manuel, and Davoodi, *"Metric Dimension of Villarceau
Grids"* (`arXiv:2410.08662`), together with intended-domain non-vacuity and benchmark witnesses:

1. **Metric spheres and distance codes**: `metricSphere` ($N_r(s)$) and `metricCode`
   ($\mathscr{C}_{\mathscr{R}}(s)$), with `isMetricGenerator_coe_toFinset_iff_injective_metricCode`.
2. **Type I Villarceau grids $VG^1_{m,n}$ ($2 \le n \le 2m + 1$)**: exact sphere-intersection
   characterization around the bottom boundary landmarks $(1, 0)$ and $(2n - 1, 0)$
   (`lemma4_vg1_sphere_inter_iff`, `lemma4_vg1_sphere_inter_nonempty_iff`,
   `lemma4_vg1_pair_collision_cases`), the three-element resolving sets
   `vg1OffDiagResolvingFinset` ($m < n$) and `vg1DiagResolvingFinset` ($m = n$), upper bounds
   `lemma5_vg1_metricDim_le_three` and `vg1_diag_metricDim_le_three`, exact metric dimension
   `thm6_vg1_metricDim` ($\dim(VG^1_{m,n}) = 3$), and metric-basis proofs.
3. **Type II Villarceau grids $VG^2_{m,n}$ ($1 \le m < n \le 2m + 1$)**: exact sphere-intersection
   characterization around $(0, 0)$ and $(2n - 2, 0)$ (`lemma8_vg2_sphere_inter_iff`,
   `lemma8_vg2_sphere_inter_nonempty_iff`, `lemma8_vg2_pair_collision_cases`), the three-element
   resolving set `vg2ResolvingFinset` with top landmark $(2m, 2m)$, upper bound
   `lemma9_vg2_metricDim_le_three`, exact metric dimension `thm10_vg2_metricDim`
   ($\dim(VG^2_{m,n}) = 3$), and metric-basis proof.
4. **Intended-domain non-vacuity and figure benchmarks**: concrete witnesses on $VG^1_{4,5}$,
   $VG^2_{4,6}$, $VG^1_{4,9}$, $VG^1_{6,9}$, $VG^1_{4,4}$, $VG^1_{4,20}$, $VG^2_{4,20}$,
   $VG^1_{4,17}$, and $VG^1_{4,21}$.

## Main declarations

* `Papers.arxiv_2410_08662.metricSphere`, `Papers.arxiv_2410_08662.metricCode`,
  `Papers.arxiv_2410_08662.isMetricGenerator_coe_toFinset_iff_injective_metricCode`.
* `Papers.arxiv_2410_08662.vg1LeftLandmark`, `Papers.arxiv_2410_08662.vg1RightLandmark`,
  `Papers.arxiv_2410_08662.lemma4_vg1_sphere_inter_iff`,
  `Papers.arxiv_2410_08662.lemma4_vg1_sphere_inter_nonempty_iff`,
  `Papers.arxiv_2410_08662.lemma4_vg1_pair_collision_cases`.
* `Papers.arxiv_2410_08662.vg1TopOffDiagLandmark`,
  `Papers.arxiv_2410_08662.vg1OffDiagResolvingFinset`,
  `Papers.arxiv_2410_08662.isMetricGenerator_vg1OffDiagResolvingFinset`,
  `Papers.arxiv_2410_08662.lemma5_vg1_metricDim_le_three`,
  `Papers.arxiv_2410_08662.vg1DiagTopLandmark`,
  `Papers.arxiv_2410_08662.vg1DiagResolvingFinset`,
  `Papers.arxiv_2410_08662.isMetricGenerator_vg1DiagResolvingFinset`,
  `Papers.arxiv_2410_08662.vg1_diag_metricDim_le_three`,
  `Papers.arxiv_2410_08662.thm6_vg1_metricDim`,
  `Papers.arxiv_2410_08662.isMetricBasis_vg1OffDiagResolvingFinset`,
  `Papers.arxiv_2410_08662.isMetricBasis_vg1DiagResolvingFinset`.
* `Papers.arxiv_2410_08662.vg2LeftLandmark`, `Papers.arxiv_2410_08662.vg2RightLandmark`,
  `Papers.arxiv_2410_08662.vg2TopLandmark`,
  `Papers.arxiv_2410_08662.lemma8_vg2_sphere_inter_iff`,
  `Papers.arxiv_2410_08662.lemma8_vg2_sphere_inter_nonempty_iff`,
  `Papers.arxiv_2410_08662.lemma8_vg2_pair_collision_cases`,
  `Papers.arxiv_2410_08662.vg2ResolvingFinset`,
  `Papers.arxiv_2410_08662.isMetricGenerator_vg2ResolvingFinset`,
  `Papers.arxiv_2410_08662.lemma9_vg2_metricDim_le_three`,
  `Papers.arxiv_2410_08662.thm10_vg2_metricDim`,
  `Papers.arxiv_2410_08662.isMetricBasis_vg2ResolvingFinset`.
* `Papers.arxiv_2410_08662.intended_domain_witness_vg1_four_five`,
  `Papers.arxiv_2410_08662.intended_domain_witness_vg2_four_six`,
  `Papers.arxiv_2410_08662.intended_domain_witness_vg1_extremal_and_diag`,
  `Papers.arxiv_2410_08662.intended_domain_witness_large_n_upper_bounds`.

## Source correspondence

* `MDVG22.tex`:
  * Section 1 (lines 76--80): `metricSphere`, `metricCode`,
    `isMetricGenerator_coe_toFinset_iff_injective_metricCode`.
  * Section 3, Lemma 4: `lemma4_vg1_sphere_inter_iff`,
    `lemma4_vg1_sphere_inter_nonempty_iff`, `lemma4_vg1_pair_collision_cases`.
  * Section 3, Lemma 5 & Theorem 6:
    `vg1OffDiagResolvingFinset`, `isMetricGenerator_vg1OffDiagResolvingFinset`,
    `lemma5_vg1_metricDim_le_three`, `vg1DiagResolvingFinset`,
    `isMetricGenerator_vg1DiagResolvingFinset`, `vg1_diag_metricDim_le_three`,
    `thm6_vg1_metricDim`, `isMetricBasis_vg1OffDiagResolvingFinset`,
    `isMetricBasis_vg1DiagResolvingFinset`.
  * Section 3, Lemma 8, Lemma 9, & Theorem 10:
    `lemma8_vg2_sphere_inter_iff`, `lemma8_vg2_sphere_inter_nonempty_iff`,
    `lemma8_vg2_pair_collision_cases`, `vg2ResolvingFinset`,
    `isMetricGenerator_vg2ResolvingFinset`, `lemma9_vg2_metricDim_le_three`,
    `thm10_vg2_metricDim`, `isMetricBasis_vg2ResolvingFinset`.

## Formalization Notes

* Lemma 4 and Lemma 8 of `MDVG22.tex` omit quantifier
  constraints on $(r_1, r_2)$ in their statements and are formalized here as exact `iff`
  sphere-intersection characterizations (`lemma4_vg1_sphere_inter_nonempty_iff` and
  `lemma8_vg2_sphere_inter_nonempty_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2410_08662

/-! ### 1. Metric Spheres and Distance Codes -/

section MetricSpheresAndCodes

/-- The metric sphere of radius `r` centered at `s` in a simple graph `G`, consisting of all
vertices at shortest-path distance `r` from `s`. -/
def metricSphere {V : Type*} (G : SimpleGraph V) (s : V) (r : ℕ) : Set V :=
  { v : V | G.dist s v = r }

/-- Definitional expansion of `metricSphere`. -/
theorem metricSphere_def {V : Type*} (G : SimpleGraph V) (s : V) (r : ℕ) :
    metricSphere G s r = { v : V | G.dist s v = r } :=
  rfl

/-- Membership characterization for `metricSphere`. -/
@[simp, grind =]
theorem mem_metricSphere_iff {V : Type*} (G : SimpleGraph V) (s : V) (r : ℕ) (v : V) :
    v ∈ metricSphere G s r ↔ G.dist s v = r :=
  Iff.rfl

/-- The distance code of a vertex `s` with respect to an ordered list of landmarks `R` in `G`. -/
noncomputable def metricCode {V : Type*} (G : SimpleGraph V) (R : List V) (s : V) : List ℕ :=
  R.map (fun r ↦ G.dist s r)

/-- Definitional expansion of `metricCode`. -/
theorem metricCode_def {V : Type*} (G : SimpleGraph V) (R : List V) (s : V) :
    metricCode G R s = R.map (fun r ↦ G.dist s r) :=
  rfl

/-- Length of `metricCode G R s`. -/
@[simp]
theorem metricCode_length {V : Type*} (G : SimpleGraph V) (R : List V) (s : V) :
    (metricCode G R s).length = R.length :=
  List.length_map _

/-- On a connected simple graph, the finite landmark set `R.toFinset` is a metric generator if and
only if the distance-code map `s ↦ metricCode G R s` is injective. -/
theorem isMetricGenerator_coe_toFinset_iff_injective_metricCode {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (R : List V) :
    G.IsMetricGenerator (R.toFinset : Set V) ↔ Function.Injective (metricCode G R) := by
  rw [hconn.isMetricGenerator_iff_dist]
  constructor
  · intro h u v huv
    by_contra hne
    obtain ⟨r, hr, hdist⟩ := h hne
    rw [Finset.mem_coe, List.mem_toFinset] at hr
    have hmap : R.map (fun x ↦ G.dist u x) = R.map (fun x ↦ G.dist v x) := huv
    have hmem := List.map_inj_left.mp hmap r hr
    exact hdist (SimpleGraph.dist_comm.trans (hmem.trans SimpleGraph.dist_comm))
  · intro hinj u v huv
    by_contra hnot
    push Not at hnot
    have hmap : metricCode G R u = metricCode G R v := by
      rw [metricCode_def, metricCode_def, List.map_inj_left]
      intro r hr
      exact SimpleGraph.dist_comm.trans
        ((hnot r (Finset.mem_coe.mpr (List.mem_toFinset.mpr hr))).trans SimpleGraph.dist_comm)
    exact huv (hinj hmap)

end MetricSpheresAndCodes

/-! ### 2. Sphere Intersections on Type I Villarceau Grids -/

section VG1SphereIntersections

/-- Left bottom boundary landmark `(1, 0)` of `vg1Graph m n` for $1 \le m \le n$. -/
def vg1LeftLandmark (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : VG1Vertex m n :=
  VG1Vertex.mkOfCoords 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Coordinate evaluation of `vg1LeftLandmark`. -/
@[simp, grind =]
theorem vg1LeftLandmark_apply (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (vg1LeftLandmark m n hm hmn).1 = (1, 0) :=
  rfl

/-- Right bottom boundary landmark `(2n - 1, 0)` of `vg1Graph m n` for $1 \le m \le n$. -/
def vg1RightLandmark (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : VG1Vertex m n :=
  VG1Vertex.mkOfCoords (2 * n - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Coordinate evaluation of `vg1RightLandmark`. -/
@[simp, grind =]
theorem vg1RightLandmark_apply (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (vg1RightLandmark m n hm hmn).1 = (2 * (n : ℤ) - 1, 0) :=
  rfl

/-- Coordinate characterization of membership in the intersection of metric spheres centered at
`(1, 0)` and `(2n - 1, 0)` in `vg1Graph m n` for $1 \le m \le n$. -/
theorem lemma4_vg1_sphere_inter_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (r₁ r₂ : ℕ) (v : VG1Vertex m n) :
    v ∈ metricSphere (vg1Graph m n) (vg1LeftLandmark m n hm hmn) r₁ ∩
        metricSphere (vg1Graph m n) (vg1RightLandmark m n hm hmn) r₂ ↔
      max (Int.natAbs (v.1.1 - 1)) (Int.natAbs v.1.2) = r₁ ∧
        max (Int.natAbs (v.1.1 - (2 * n - 1))) (Int.natAbs v.1.2) = r₂ := by
  simp only [Set.mem_inter_iff, mem_metricSphere_iff, vg1Graph_dist hm hmn,
    vg1LeftLandmark_apply, vg1RightLandmark_apply]
  omega

/-- Exact necessary and sufficient condition for the intersection of metric spheres centered at
`(1, 0)` and `(2n - 1, 0)` in `vg1Graph m n` ($1 \le m \le n$, $2 \le n \le 2m + 1$) to be
nonempty. -/
theorem lemma4_vg1_sphere_inter_nonempty_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hn : 2 ≤ n) (hupper : n ≤ 2 * m + 1) (r₁ r₂ : ℕ) :
    (metricSphere (vg1Graph m n) (vg1LeftLandmark m n hm (by omega)) r₁ ∩
        metricSphere (vg1Graph m n) (vg1RightLandmark m n hm (by omega)) r₂).Nonempty ↔
      r₁ % 2 = r₂ % 2 ∧
        (r₁ + r₂ = 2 * n - 2 ∨
          (2 * n - 2 < r₁ + r₂ ∧ min r₁ r₂ ≤ 2 * m ∧
            (max r₁ r₂ ≤ 2 * n - 2 ∨ (m = n ∧ r₁ = 2 * n ∧ r₂ = 2 * n))) ∨
          (max r₁ r₂ = 2 * n - 1 ∧ min r₁ r₂ ≤ 2 * m - 1)) := by
  simp only [Set.Nonempty, lemma4_vg1_sphere_inter_iff hm hmn]
  constructor
  · rintro ⟨⟨⟨x, y⟩, hv⟩, h1, h2⟩
    rw [isVG1Vertex_iff] at hv
    dsimp only at hv h1 h2
    by_cases hx0 : x = 0 <;> by_cases hx2n : x = 2 * n <;> by_cases hy : y ≤ 2 * n - 2 <;>
      omega
  · rintro ⟨hpar, hsum | ⟨hsum, hmin, hmax | ⟨rfl, rfl, rfl⟩⟩ | ⟨hmax, hmin⟩⟩
    · refine ⟨VG1Vertex.mkOfCoords (1 + r₁) (r₁ % 2)
        (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
      simp only [VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd]
      omega
    · by_cases hle : r₁ ≤ r₂
      · refine ⟨VG1Vertex.mkOfCoords (2 * n - 1 - r₂) r₁
          (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
        simp only [VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd]
        omega
      · refine ⟨VG1Vertex.mkOfCoords (1 + r₁) r₂
          (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
        simp only [VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd]
        omega
    · refine ⟨VG1Vertex.mkOfCoords 1 (2 * m)
        (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
      simp only [VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd]
      omega
    · by_cases hle : r₁ ≤ r₂
      · refine ⟨VG1Vertex.mkOfCoords 0 r₁
          (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
        simp only [VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd]
        omega
      · refine ⟨VG1Vertex.mkOfCoords (2 * n) r₂
          (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
        simp only [VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd]
        omega

private lemma vg1_point_of_lt {m n : ℕ} {x y : ℤ} {r₁ r₂ : ℕ}
    (h : 0 ≤ x ∧ x ≤ 2 * n ∧ 0 ≤ y ∧ y ≤ 2 * m ∧ (x + y) % 2 = 1)
    (h1 : max (Int.natAbs (1 - x)) (Int.natAbs y) = r₁)
    (h2 : max (Int.natAbs ((2 * (n : ℤ) - 1) - x)) (Int.natAbs y) = r₂)
    (hlt : r₁ < r₂) :
    x = 2 * n - 1 - r₂ ∧
      ((r₁ + r₂ = 2 * n - 2 ∧ y ≤ x - 1 ∧ y ≤ 2 * n - 1 - x) ∨
       (2 * n - 2 < r₁ + r₂ ∧ y = r₁)) := by
  refine ⟨by omega, ?_⟩
  by_cases hsum : r₁ + r₂ = 2 * n - 2
  · left
    omega
  · right
    omega

private lemma vg1_point_of_gt {m n : ℕ} {x y : ℤ} {r₁ r₂ : ℕ}
    (h : 0 ≤ x ∧ x ≤ 2 * n ∧ 0 ≤ y ∧ y ≤ 2 * m ∧ (x + y) % 2 = 1)
    (h1 : max (Int.natAbs (1 - x)) (Int.natAbs y) = r₁)
    (h2 : max (Int.natAbs ((2 * (n : ℤ) - 1) - x)) (Int.natAbs y) = r₂)
    (hgt : r₂ < r₁) :
    x = 1 + r₁ ∧
      ((r₁ + r₂ = 2 * n - 2 ∧ y ≤ x - 1 ∧ y ≤ 2 * n - 1 - x) ∨
       (2 * n - 2 < r₁ + r₂ ∧ y = r₂)) := by
  refine ⟨by omega, ?_⟩
  by_cases hsum : r₁ + r₂ = 2 * n - 2
  · left
    omega
  · right
    omega

private lemma vg1_point_of_eq {m n : ℕ} {x y : ℤ} {r : ℕ}
    (h : 0 ≤ x ∧ x ≤ 2 * n ∧ 0 ≤ y ∧ y ≤ 2 * m ∧ (x + y) % 2 = 1)
    (h1 : max (Int.natAbs (1 - x)) (Int.natAbs y) = r)
    (h2 : max (Int.natAbs ((2 * (n : ℤ) - 1) - x)) (Int.natAbs y) = r) :
    (2 * r = 2 * n - 2 ∧ x = n ∧ y ≤ n - 1) ∨
      (2 * n - 2 < 2 * r ∧ y = r ∧ 1 - y ≤ x ∧ x ≤ y + 1 ∧
        2 * n - 1 - y ≤ x ∧ x ≤ 2 * n - 1 + y) := by
  by_cases hsum : 2 * r = 2 * n - 2
  · left
    omega
  · right
    omega

/-- Classification of distinct vertices `u ≠ v` in `vg1Graph m n` ($1 \le m \le n$,
$2 \le n \le 2m + 1$) that have equal shortest-path distances to `(1, 0)` and `(2n - 1, 0)`. -/
theorem lemma4_vg1_pair_collision_cases {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hn : 2 ≤ n) (hupper : n ≤ 2 * m + 1) {u v : VG1Vertex m n} (huv : u ≠ v)
    (h1 : (vg1Graph m n).dist (vg1LeftLandmark m n hm (by omega)) u =
      (vg1Graph m n).dist (vg1LeftLandmark m n hm (by omega)) v)
    (h2 : (vg1Graph m n).dist (vg1RightLandmark m n hm (by omega)) u =
      (vg1Graph m n).dist (vg1RightLandmark m n hm (by omega)) v) :
    (u.1.1 = v.1.1 ∧ 1 ≤ u.1.1 ∧ u.1.1 ≤ 2 * n - 1 ∧
        u.1.2 ≤ min (u.1.1 - 1) (2 * n - 1 - u.1.1) ∧
        v.1.2 ≤ min (u.1.1 - 1) (2 * n - 1 - u.1.1)) ∨
      (u.1.2 = v.1.2 ∧ n ≤ u.1.2 ∧ u.1.2 ≤ 2 * m ∧
        2 * n - 1 - u.1.2 ≤ u.1.1 ∧ u.1.1 ≤ u.1.2 + 1 ∧
        2 * n - 1 - u.1.2 ≤ v.1.1 ∧ v.1.1 ≤ u.1.2 + 1) := by
  have hu := (isVG1Vertex_iff m n u.1).mp u.2
  have hv := (isVG1Vertex_iff m n v.1).mp v.2
  have hne : u.1.1 ≠ v.1.1 ∨ u.1.2 ≠ v.1.2 := by
    by_contra h
    push Not at h
    exact huv (VG1Vertex.ext (Prod.ext h.1 h.2))
  have hm_right : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    have hn1 : n ≤ 1 := by simpa [hm0] using hupper
    omega
  simp_rw [vg1Graph_dist hm hmn] at h1
  simp_rw [vg1Graph_dist hm_right hmn] at h2
  simp only [vg1LeftLandmark_apply, vg1RightLandmark_apply, zero_sub, Int.natAbs_neg] at h1 h2
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℕ, max (Int.natAbs (1 - u.1.1)) (Int.natAbs u.1.2) = r₁ := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ :
      ∃ r₂ : ℕ, max (Int.natAbs ((2 * (n : ℤ) - 1) - u.1.1)) (Int.natAbs u.1.2) = r₂ :=
    ⟨_, rfl⟩
  have h1v : max (Int.natAbs (1 - v.1.1)) (Int.natAbs v.1.2) = r₁ := h1.symm.trans hr₁
  have h2v : max (Int.natAbs ((2 * (n : ℤ) - 1) - v.1.1)) (Int.natAbs v.1.2) = r₂ :=
    h2.symm.trans hr₂
  clear h1 h2
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hcu := vg1_point_of_lt hu hr₁ hr₂ hlt
    have hcv := vg1_point_of_lt hv h1v h2v hlt
    clear hr₁ hr₂ h1v h2v hlt
    rcases hcu with ⟨hux, ⟨hsum, huy1, huy2⟩ | ⟨hsum, huy⟩⟩ <;>
      rcases hcv with ⟨hvx, ⟨_, hvy1, hvy2⟩ | ⟨_, hvy⟩⟩
    · left
      omega
    · omega
    · omega
    · omega
  · subst heq
    have hcu := vg1_point_of_eq hu hr₁ hr₂
    have hcv := vg1_point_of_eq hv h1v h2v
    clear hr₁ hr₂ h1v h2v
    rcases hcu with ⟨hsum, hux, huy⟩ | ⟨hsum, huy, hux1, hux2, hux3, hux4⟩ <;>
      rcases hcv with ⟨_, hvx, hvy⟩ | ⟨_, hvy, hvx1, hvx2, hvx3, hvx4⟩
    · left
      omega
    · omega
    · omega
    · right
      omega
  · have hcu := vg1_point_of_gt hu hr₁ hr₂ hgt
    have hcv := vg1_point_of_gt hv h1v h2v hgt
    clear hr₁ hr₂ h1v h2v hgt
    rcases hcu with ⟨hux, ⟨hsum, huy1, huy2⟩ | ⟨hsum, huy⟩⟩ <;>
      rcases hcv with ⟨hvx, ⟨_, hvy1, hvy2⟩ | ⟨_, hvy⟩⟩
    · left
      omega
    · omega
    · omega
    · omega

end VG1SphereIntersections

/-! ### 3. Resolving Sets, Upper Bounds, and Exact Metric Dimension for `VG1` -/

section VG1UpperBounds

/-- Top boundary landmark `(2m + 1, 2m)` of `vg1Graph m n` for $1 \le m < n$. -/
def vg1TopOffDiagLandmark (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) : VG1Vertex m n :=
  VG1Vertex.mkOfCoords (2 * m + 1) (2 * m) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Coordinate evaluation of `vg1TopOffDiagLandmark`. -/
@[simp, grind =]
theorem vg1TopOffDiagLandmark_apply (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    (vg1TopOffDiagLandmark m n hm hmn).1 = (2 * (m : ℤ) + 1, 2 * (m : ℤ)) :=
  rfl

/-- Three-element resolving set `{(1, 0), (2n - 1, 0), (2m + 1, 2m)}` of `vg1Graph m n` for
$1 \le m < n$. -/
def vg1OffDiagResolvingFinset (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) : Finset (VG1Vertex m n) :=
  {vg1LeftLandmark m n hm hmn.le, vg1RightLandmark m n hm hmn.le,
    vg1TopOffDiagLandmark m n hm hmn}

/-- Definitional expansion of `vg1OffDiagResolvingFinset`. -/
theorem vg1OffDiagResolvingFinset_def (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    vg1OffDiagResolvingFinset m n hm hmn =
      {vg1LeftLandmark m n hm hmn.le, vg1RightLandmark m n hm hmn.le,
        vg1TopOffDiagLandmark m n hm hmn} :=
  rfl

/-- For $1 \le m < n \le 2m + 1$ with $n \ge 2$, `vg1OffDiagResolvingFinset m n hm hmn` is a
metric generator for `vg1Graph m n`. -/
theorem isMetricGenerator_vg1OffDiagResolvingFinset {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hupper : n ≤ 2 * m + 1) (hmn : m < n) :
    (vg1Graph m n).IsMetricGenerator
      (vg1OffDiagResolvingFinset m n hm hmn : Set (VG1Vertex m n)) := by
  rw [(connected_vg1Graph hm hmn.le).isMetricGenerator_iff_dist]
  intro u v huv
  by_contra hnot
  push Not at hnot
  have h1 : (vg1Graph m n).dist (vg1LeftLandmark m n hm hmn.le) u =
      (vg1Graph m n).dist (vg1LeftLandmark m n hm hmn.le) v :=
    hnot _ (by simp [vg1OffDiagResolvingFinset])
  have h2 : (vg1Graph m n).dist (vg1RightLandmark m n hm hmn.le) u =
      (vg1Graph m n).dist (vg1RightLandmark m n hm hmn.le) v :=
    hnot _ (by simp [vg1OffDiagResolvingFinset])
  have h3 : (vg1Graph m n).dist (vg1TopOffDiagLandmark m n hm hmn) u =
      (vg1Graph m n).dist (vg1TopOffDiagLandmark m n hm hmn) v :=
    hnot _ (by simp [vg1OffDiagResolvingFinset])
  rw [vg1Graph_dist hm hmn.le, vg1Graph_dist hm hmn.le] at h3
  simp only [vg1TopOffDiagLandmark_apply] at h3
  have hu := (isVG1Vertex_iff m n u.1).mp u.2
  have hv := (isVG1Vertex_iff m n v.1).mp v.2
  rcases lemma4_vg1_pair_collision_cases hm hmn.le hn hupper huv h1 h2 with
    ⟨hx, hx1, hxn, huy, hvy⟩ | ⟨hy, hyn, hym, hux1, hux2, hvx1, hvx2⟩
  · have hy_eq : u.1.2 = v.1.2 := by omega
    exact huv (VG1Vertex.ext (Prod.ext hx hy_eq))
  · have hx_eq : u.1.1 = v.1.1 := by omega
    exact huv (VG1Vertex.ext (Prod.ext hx_eq hy))

/-- Upper bound $\dim(VG^1_{m,n}) \le 3$ for $1 \le m \le n$, $2 \le n \le 2m + 1$, and
$m \neq n$. -/
theorem lemma5_vg1_metricDim_le_three {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hn : 2 ≤ n) (hupper : n ≤ 2 * m + 1) (hne : m ≠ n) :
    (vg1Graph m n).metricDim ≤ 3 :=
  (SimpleGraph.metricDim_le_of_isMetricGenerator
    (isMetricGenerator_vg1OffDiagResolvingFinset hm hn hupper (by omega))).trans
    Finset.card_le_three

/-- Top boundary landmark `(2m, 2m - 1)` of `vg1Graph m m` for $1 \le m$. -/
def vg1DiagTopLandmark (m : ℕ) (hm : 1 ≤ m) : VG1Vertex m m :=
  VG1Vertex.mkOfCoords (2 * m) (2 * m - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Coordinate evaluation of `vg1DiagTopLandmark`. -/
@[simp, grind =]
theorem vg1DiagTopLandmark_apply (m : ℕ) (hm : 1 ≤ m) :
    (vg1DiagTopLandmark m hm).1 = (2 * (m : ℤ), 2 * (m : ℤ) - 1) :=
  rfl

/-- Three-element resolving set `{(1, 0), (2m - 1, 0), (2m, 2m - 1)}` of `vg1Graph m m` for
$1 \le m$. -/
def vg1DiagResolvingFinset (m : ℕ) (hm : 1 ≤ m) : Finset (VG1Vertex m m) :=
  {vg1LeftLandmark m m hm le_rfl, vg1RightLandmark m m hm le_rfl, vg1DiagTopLandmark m hm}

/-- Definitional expansion of `vg1DiagResolvingFinset`. -/
theorem vg1DiagResolvingFinset_def (m : ℕ) (hm : 1 ≤ m) :
    vg1DiagResolvingFinset m hm =
      {vg1LeftLandmark m m hm le_rfl, vg1RightLandmark m m hm le_rfl, vg1DiagTopLandmark m hm} :=
  rfl

/-- For $2 \le m$, `vg1DiagResolvingFinset m (by omega)` is a metric generator for
`vg1Graph m m`. -/
theorem isMetricGenerator_vg1DiagResolvingFinset {m : ℕ} (hm : 2 ≤ m) :
    (vg1Graph m m).IsMetricGenerator
      (vg1DiagResolvingFinset m (by omega) : Set (VG1Vertex m m)) := by
  have hm1 : 1 ≤ m := by omega
  rw [(connected_vg1Graph hm1 le_rfl).isMetricGenerator_iff_dist]
  intro u v huv
  by_contra hnot
  push Not at hnot
  have h1 : (vg1Graph m m).dist (vg1LeftLandmark m m hm1 le_rfl) u =
      (vg1Graph m m).dist (vg1LeftLandmark m m hm1 le_rfl) v :=
    hnot _ (by simp [vg1DiagResolvingFinset])
  have h2 : (vg1Graph m m).dist (vg1RightLandmark m m hm1 le_rfl) u =
      (vg1Graph m m).dist (vg1RightLandmark m m hm1 le_rfl) v :=
    hnot _ (by simp [vg1DiagResolvingFinset])
  have h3 : (vg1Graph m m).dist (vg1DiagTopLandmark m hm1) u =
      (vg1Graph m m).dist (vg1DiagTopLandmark m hm1) v :=
    hnot _ (by simp [vg1DiagResolvingFinset])
  rw [vg1Graph_dist hm1 le_rfl, vg1Graph_dist hm1 le_rfl] at h3
  simp only [vg1DiagTopLandmark_apply] at h3
  have hu := (isVG1Vertex_iff m m u.1).mp u.2
  have hv := (isVG1Vertex_iff m m v.1).mp v.2
  rcases lemma4_vg1_pair_collision_cases hm1 le_rfl hm (by omega) huv h1 h2 with
    ⟨hx, hx1, hxn, huy, hvy⟩ | ⟨hy, hyn, hym, hux1, hux2, hvx1, hvx2⟩
  · have hy_eq : u.1.2 = v.1.2 := by omega
    exact huv (VG1Vertex.ext (Prod.ext hx hy_eq))
  · have hx_eq : u.1.1 = v.1.1 := by omega
    exact huv (VG1Vertex.ext (Prod.ext hx_eq hy))

/-- Upper bound $\dim(VG^1_{m,n}) \le 3$ on the diagonal $m = n \ge 2$. -/
theorem vg1_diag_metricDim_le_three {m n : ℕ} (hn : 2 ≤ n) (hmn : m = n) :
    (vg1Graph m n).metricDim ≤ 3 := by
  subst hmn
  exact (SimpleGraph.metricDim_le_of_isMetricGenerator
    (isMetricGenerator_vg1DiagResolvingFinset hn)).trans Finset.card_le_three

/-- Exact metric dimension of $VG^1_{m,n}$: for $1 \le m \le n$ and $2 \le n \le 2m + 1$,
$\dim(VG^1_{m,n}) = 3$. -/
theorem thm6_vg1_metricDim {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hn : 2 ≤ n) (hupper : n ≤ 2 * m + 1) :
    (vg1Graph m n).metricDim = 3 := by
  apply le_antisymm
  · by_cases hne : m = n
    · exact vg1_diag_metricDim_le_three hn hne
    · exact lemma5_vg1_metricDim_le_three hm hmn hn hupper hne
  · exact two_lt_metricDim_vg1Graph hm hn

/-- For $1 \le m < n \le 2m + 1$ with $n \ge 2$, `vg1OffDiagResolvingFinset m n hm hmn` is a
metric basis for `vg1Graph m n`. -/
theorem isMetricBasis_vg1OffDiagResolvingFinset {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hupper : n ≤ 2 * m + 1) (hmn : m < n) :
    (vg1Graph m n).IsMetricBasis
      (vg1OffDiagResolvingFinset m n hm hmn : Set (VG1Vertex m n)) := by
  have hgen := isMetricGenerator_vg1OffDiagResolvingFinset hm hn hupper hmn
  rw [SimpleGraph.isMetricBasis_coe_finset_iff, thm6_vg1_metricDim hm hmn.le hn hupper]
  refine ⟨hgen, le_antisymm Finset.card_le_three ?_⟩
  rw [← thm6_vg1_metricDim hm hmn.le hn hupper]
  exact SimpleGraph.metricDim_le_of_isMetricGenerator hgen

/-- For $2 \le m$, `vg1DiagResolvingFinset m (by omega)` is a metric basis for `vg1Graph m m`. -/
theorem isMetricBasis_vg1DiagResolvingFinset {m : ℕ} (hm : 2 ≤ m) :
    (vg1Graph m m).IsMetricBasis
      (vg1DiagResolvingFinset m (by omega) : Set (VG1Vertex m m)) := by
  have hgen := isMetricGenerator_vg1DiagResolvingFinset hm
  rw [SimpleGraph.isMetricBasis_coe_finset_iff,
    thm6_vg1_metricDim (by omega) le_rfl hm (by omega)]
  refine ⟨hgen, le_antisymm Finset.card_le_three ?_⟩
  rw [← thm6_vg1_metricDim (by omega) le_rfl hm (by omega)]
  exact SimpleGraph.metricDim_le_of_isMetricGenerator hgen

end VG1UpperBounds

/-! ### 4. Sphere Intersections, Upper Bounds, and Exact Metric Dimension for `VG2` -/

section VG2UpperBounds

/-- Left bottom boundary landmark `(0, 0)` of `vg2Graph m n` for $1 \le m < n$. -/
def vg2LeftLandmark (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) : VG2Vertex m n :=
  VG2Vertex.mkOfCoords 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Coordinate evaluation of `vg2LeftLandmark`. -/
@[simp, grind =]
theorem vg2LeftLandmark_apply (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    (vg2LeftLandmark m n hm hmn).1 = (0, 0) :=
  rfl

/-- Right bottom boundary landmark `(2n - 2, 0)` of `vg2Graph m n` for $1 \le m < n$. -/
def vg2RightLandmark (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) : VG2Vertex m n :=
  VG2Vertex.mkOfCoords (2 * n - 2) 0 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Coordinate evaluation of `vg2RightLandmark`. -/
@[simp, grind =]
theorem vg2RightLandmark_apply (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    (vg2RightLandmark m n hm hmn).1 = (2 * (n : ℤ) - 2, 0) :=
  rfl

/-- Top boundary landmark `(2m, 2m)` of `vg2Graph m n` for $1 \le m < n$. -/
def vg2TopLandmark (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) : VG2Vertex m n :=
  VG2Vertex.mkOfCoords (2 * m) (2 * m) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Coordinate evaluation of `vg2TopLandmark`. -/
@[simp, grind =]
theorem vg2TopLandmark_apply (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    (vg2TopLandmark m n hm hmn).1 = (2 * (m : ℤ), 2 * (m : ℤ)) :=
  rfl

/-- Coordinate characterization of membership in the intersection of metric spheres centered at
`(0, 0)` and `(2n - 2, 0)` in `vg2Graph m n` for $1 \le m < n$. -/
theorem lemma8_vg2_sphere_inter_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (r₁ r₂ : ℕ) (v : VG2Vertex m n) :
    v ∈ metricSphere (vg2Graph m n) (vg2LeftLandmark m n hm hmn) r₁ ∩
        metricSphere (vg2Graph m n) (vg2RightLandmark m n hm hmn) r₂ ↔
      max (Int.natAbs v.1.1) (Int.natAbs v.1.2) = r₁ ∧
        max (Int.natAbs (v.1.1 - (2 * n - 2))) (Int.natAbs v.1.2) = r₂ := by
  simp only [Set.mem_inter_iff, mem_metricSphere_iff, vg2Graph_dist hm hmn,
    vg2LeftLandmark_apply, vg2RightLandmark_apply]
  omega

/-- Exact necessary and sufficient condition for the intersection of metric spheres centered at
`(0, 0)` and `(2n - 2, 0)` in `vg2Graph m n` ($1 \le m < n \le 2m + 1$) to be nonempty. -/
theorem lemma8_vg2_sphere_inter_nonempty_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hupper : n ≤ 2 * m + 1) (r₁ r₂ : ℕ) :
    (metricSphere (vg2Graph m n) (vg2LeftLandmark m n hm hmn) r₁ ∩
        metricSphere (vg2Graph m n) (vg2RightLandmark m n hm hmn) r₂).Nonempty ↔
      r₁ % 2 = r₂ % 2 ∧
        (r₁ + r₂ = 2 * n - 2 ∨
          (2 * n - 2 < r₁ + r₂ ∧ min r₁ r₂ ≤ 2 * m ∧ max r₁ r₂ ≤ 2 * n - 2)) := by
  simp only [Set.Nonempty, lemma8_vg2_sphere_inter_iff hm hmn]
  constructor
  · rintro ⟨⟨⟨x, y⟩, hv⟩, h1, h2⟩
    rw [isVG2Vertex_iff] at hv
    dsimp only at hv h1 h2
    omega
  · rintro ⟨hpar, hsum | ⟨hsum, hmin, hmax⟩⟩
    · refine ⟨VG2Vertex.mkOfCoords r₁ (r₁ % 2)
        (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
      simp only [VG2Vertex.mkOfCoords_fst, VG2Vertex.mkOfCoords_snd]
      omega
    · by_cases hle : r₁ ≤ r₂
      · refine ⟨VG2Vertex.mkOfCoords (2 * n - 2 - r₂) r₁
          (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
        simp only [VG2Vertex.mkOfCoords_fst, VG2Vertex.mkOfCoords_snd]
        omega
      · refine ⟨VG2Vertex.mkOfCoords r₁ r₂
          (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
        simp only [VG2Vertex.mkOfCoords_fst, VG2Vertex.mkOfCoords_snd]
        omega

private lemma vg2_point_of_lt {m n : ℕ} {x y : ℤ} {r₁ r₂ : ℕ}
    (h : 0 ≤ x ∧ x ≤ 2 * n - 2 ∧ 0 ≤ y ∧ y ≤ 2 * m ∧ (x + y) % 2 = 0)
    (h1 : max (Int.natAbs x) (Int.natAbs y) = r₁)
    (h2 : max (Int.natAbs ((2 * (n : ℤ) - 2) - x)) (Int.natAbs y) = r₂)
    (hlt : r₁ < r₂) :
    x = 2 * n - 2 - r₂ ∧
      ((r₁ + r₂ = 2 * n - 2 ∧ y ≤ x ∧ y ≤ 2 * n - 2 - x) ∨
       (2 * n - 2 < r₁ + r₂ ∧ y = r₁)) := by
  refine ⟨by omega, ?_⟩
  by_cases hsum : r₁ + r₂ = 2 * n - 2
  · left
    omega
  · right
    omega

private lemma vg2_point_of_gt {m n : ℕ} {x y : ℤ} {r₁ r₂ : ℕ}
    (h : 0 ≤ x ∧ x ≤ 2 * n - 2 ∧ 0 ≤ y ∧ y ≤ 2 * m ∧ (x + y) % 2 = 0)
    (h1 : max (Int.natAbs x) (Int.natAbs y) = r₁)
    (h2 : max (Int.natAbs ((2 * (n : ℤ) - 2) - x)) (Int.natAbs y) = r₂)
    (hgt : r₂ < r₁) :
    x = r₁ ∧
      ((r₁ + r₂ = 2 * n - 2 ∧ y ≤ x ∧ y ≤ 2 * n - 2 - x) ∨
       (2 * n - 2 < r₁ + r₂ ∧ y = r₂)) := by
  refine ⟨by omega, ?_⟩
  by_cases hsum : r₁ + r₂ = 2 * n - 2
  · left
    omega
  · right
    omega

private lemma vg2_point_of_eq {m n : ℕ} {x y : ℤ} {r : ℕ}
    (h : 0 ≤ x ∧ x ≤ 2 * n - 2 ∧ 0 ≤ y ∧ y ≤ 2 * m ∧ (x + y) % 2 = 0)
    (h1 : max (Int.natAbs x) (Int.natAbs y) = r)
    (h2 : max (Int.natAbs ((2 * (n : ℤ) - 2) - x)) (Int.natAbs y) = r) :
    (2 * r = 2 * n - 2 ∧ x = n - 1 ∧ y ≤ n - 1) ∨
      (2 * n - 2 < 2 * r ∧ y = r ∧ x ≤ y ∧ 2 * n - 2 - y ≤ x) := by
  by_cases hsum : 2 * r = 2 * n - 2
  · left
    omega
  · right
    omega

/-- Classification of distinct vertices `u ≠ v` in `vg2Graph m n` ($1 \le m < n \le 2m + 1$) that
have equal shortest-path distances to `(0, 0)` and `(2n - 2, 0)`. -/
theorem lemma8_vg2_pair_collision_cases {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hupper : n ≤ 2 * m + 1) {u v : VG2Vertex m n} (huv : u ≠ v)
    (h1 : (vg2Graph m n).dist (vg2LeftLandmark m n hm hmn) u =
      (vg2Graph m n).dist (vg2LeftLandmark m n hm hmn) v)
    (h2 : (vg2Graph m n).dist (vg2RightLandmark m n hm hmn) u =
      (vg2Graph m n).dist (vg2RightLandmark m n hm hmn) v) :
    (u.1.1 = v.1.1 ∧ 0 ≤ u.1.1 ∧ u.1.1 ≤ 2 * n - 2 ∧
        u.1.2 ≤ min u.1.1 (2 * n - 2 - u.1.1) ∧
        v.1.2 ≤ min u.1.1 (2 * n - 2 - u.1.1)) ∨
      (u.1.2 = v.1.2 ∧ n ≤ u.1.2 ∧ u.1.2 ≤ 2 * m ∧
        2 * n - 2 - u.1.2 ≤ u.1.1 ∧ u.1.1 ≤ u.1.2 ∧
        2 * n - 2 - u.1.2 ≤ v.1.1 ∧ v.1.1 ≤ u.1.2) := by
  have hu := (isVG2Vertex_iff m n u.1).mp u.2
  have hv := (isVG2Vertex_iff m n v.1).mp v.2
  have hne : u.1.1 ≠ v.1.1 ∨ u.1.2 ≠ v.1.2 := by
    by_contra h
    push Not at h
    exact huv (VG2Vertex.ext (Prod.ext h.1 h.2))
  have hm_right : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    have hn1 : n ≤ 1 := by simpa [hm0] using hupper
    omega
  simp_rw [vg2Graph_dist hm hmn] at h1
  simp_rw [vg2Graph_dist hm_right hmn] at h2
  simp only [vg2LeftLandmark_apply, vg2RightLandmark_apply, zero_sub, Int.natAbs_neg] at h1 h2
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℕ, max (Int.natAbs u.1.1) (Int.natAbs u.1.2) = r₁ := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ :
      ∃ r₂ : ℕ, max (Int.natAbs ((2 * (n : ℤ) - 2) - u.1.1)) (Int.natAbs u.1.2) = r₂ :=
    ⟨_, rfl⟩
  have h1v : max (Int.natAbs v.1.1) (Int.natAbs v.1.2) = r₁ := h1.symm.trans hr₁
  have h2v : max (Int.natAbs ((2 * (n : ℤ) - 2) - v.1.1)) (Int.natAbs v.1.2) = r₂ :=
    h2.symm.trans hr₂
  clear h1 h2
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hcu := vg2_point_of_lt hu hr₁ hr₂ hlt
    have hcv := vg2_point_of_lt hv h1v h2v hlt
    clear hr₁ hr₂ h1v h2v hlt
    rcases hcu with ⟨hux, ⟨hsum, huy1, huy2⟩ | ⟨hsum, huy⟩⟩ <;>
      rcases hcv with ⟨hvx, ⟨_, hvy1, hvy2⟩ | ⟨_, hvy⟩⟩
    · left
      omega
    · omega
    · omega
    · omega
  · subst heq
    have hcu := vg2_point_of_eq hu hr₁ hr₂
    have hcv := vg2_point_of_eq hv h1v h2v
    clear hr₁ hr₂ h1v h2v
    rcases hcu with ⟨hsum, hux, huy⟩ | ⟨hsum, huy, hux1, hux2⟩ <;>
      rcases hcv with ⟨_, hvx, hvy⟩ | ⟨_, hvy, hvx1, hvx2⟩
    · left
      omega
    · omega
    · omega
    · right
      omega
  · have hcu := vg2_point_of_gt hu hr₁ hr₂ hgt
    have hcv := vg2_point_of_gt hv h1v h2v hgt
    clear hr₁ hr₂ h1v h2v hgt
    rcases hcu with ⟨hux, ⟨hsum, huy1, huy2⟩ | ⟨hsum, huy⟩⟩ <;>
      rcases hcv with ⟨hvx, ⟨_, hvy1, hvy2⟩ | ⟨_, hvy⟩⟩
    · left
      omega
    · omega
    · omega
    · omega

/-- Three-element resolving set `{(0, 0), (2n - 2, 0), (2m, 2m)}` of `vg2Graph m n` for
$1 \le m < n$. -/
def vg2ResolvingFinset (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) : Finset (VG2Vertex m n) :=
  {vg2LeftLandmark m n hm hmn, vg2RightLandmark m n hm hmn, vg2TopLandmark m n hm hmn}

/-- Definitional expansion of `vg2ResolvingFinset`. -/
theorem vg2ResolvingFinset_def (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    vg2ResolvingFinset m n hm hmn =
      {vg2LeftLandmark m n hm hmn, vg2RightLandmark m n hm hmn, vg2TopLandmark m n hm hmn} :=
  rfl

/-- For $1 \le m < n \le 2m + 1$, `vg2ResolvingFinset m n hm hmn` is a metric generator for
`vg2Graph m n`. -/
theorem isMetricGenerator_vg2ResolvingFinset {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hupper : n ≤ 2 * m + 1) :
    (vg2Graph m n).IsMetricGenerator
      (vg2ResolvingFinset m n hm hmn : Set (VG2Vertex m n)) := by
  rw [(connected_vg2Graph hm hmn).isMetricGenerator_iff_dist]
  intro u v huv
  by_contra hnot
  push Not at hnot
  have h1 : (vg2Graph m n).dist (vg2LeftLandmark m n hm hmn) u =
      (vg2Graph m n).dist (vg2LeftLandmark m n hm hmn) v :=
    hnot _ (by simp [vg2ResolvingFinset])
  have h2 : (vg2Graph m n).dist (vg2RightLandmark m n hm hmn) u =
      (vg2Graph m n).dist (vg2RightLandmark m n hm hmn) v :=
    hnot _ (by simp [vg2ResolvingFinset])
  have h3 : (vg2Graph m n).dist (vg2TopLandmark m n hm hmn) u =
      (vg2Graph m n).dist (vg2TopLandmark m n hm hmn) v :=
    hnot _ (by simp [vg2ResolvingFinset])
  rw [vg2Graph_dist hm hmn, vg2Graph_dist hm hmn] at h3
  simp only [vg2TopLandmark_apply] at h3
  have hu := (isVG2Vertex_iff m n u.1).mp u.2
  have hv := (isVG2Vertex_iff m n v.1).mp v.2
  rcases lemma8_vg2_pair_collision_cases hm hmn hupper huv h1 h2 with
    ⟨hx, hx0, hxn, huy, hvy⟩ | ⟨hy, hyn, hym, hux1, hux2, hvx1, hvx2⟩
  · have hy_eq : u.1.2 = v.1.2 := by omega
    exact huv (VG2Vertex.ext (Prod.ext hx hy_eq))
  · have hx_eq : u.1.1 = v.1.1 := by omega
    exact huv (VG2Vertex.ext (Prod.ext hx_eq hy))

/-- Upper bound $\dim(VG^2_{m,n}) \le 3$ for $1 \le m < n \le 2m + 1$. -/
theorem lemma9_vg2_metricDim_le_three {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hupper : n ≤ 2 * m + 1) :
    (vg2Graph m n).metricDim ≤ 3 :=
  (SimpleGraph.metricDim_le_of_isMetricGenerator
    (isMetricGenerator_vg2ResolvingFinset hm hmn hupper)).trans Finset.card_le_three

/-- Exact metric dimension of $VG^2_{m,n}$: for $1 \le m < n \le 2m + 1$,
$\dim(VG^2_{m,n}) = 3$. -/
theorem thm10_vg2_metricDim {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hupper : n ≤ 2 * m + 1) :
    (vg2Graph m n).metricDim = 3 :=
  le_antisymm (lemma9_vg2_metricDim_le_three hm hmn hupper)
    (lemma7_vg2_metricDim_gt_two hm hmn)

/-- For $1 \le m < n \le 2m + 1$, `vg2ResolvingFinset m n hm hmn` is a metric basis for
`vg2Graph m n`. -/
theorem isMetricBasis_vg2ResolvingFinset {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hupper : n ≤ 2 * m + 1) :
    (vg2Graph m n).IsMetricBasis
      (vg2ResolvingFinset m n hm hmn : Set (VG2Vertex m n)) := by
  have hgen := isMetricGenerator_vg2ResolvingFinset hm hmn hupper
  rw [SimpleGraph.isMetricBasis_coe_finset_iff, thm10_vg2_metricDim hm hmn hupper]
  refine ⟨hgen, le_antisymm Finset.card_le_three ?_⟩
  rw [← thm10_vg2_metricDim hm hmn hupper]
  exact SimpleGraph.metricDim_le_of_isMetricGenerator hgen

end VG2UpperBounds

/-! ### 5. Intended-Domain Non-Vacuity and Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Intended-domain benchmark witness on $VG^1_{4,5}$: connectedness, vertex count $49$, edge
count $80$, diameter $10$, and metric dimension $3$. -/
theorem intended_domain_witness_vg1_four_five :
    (vg1Graph 4 5).Connected ∧
      Fintype.card (VG1Vertex 4 5) = 49 ∧
      (vg1Graph 4 5).edgeFinset.card = 80 ∧
      (vg1Graph 4 5).diam = 10 ∧
      (vg1Graph 4 5).metricDim = 3 :=
  ⟨connected_vg1Graph (by decide) (by decide),
    card_vg1Vertex 4 5,
    card_edgeFinset_vg1Graph 4 5,
    diam_vg1Graph (by decide) (by decide),
    thm6_vg1_metricDim (by decide) (by decide) (by decide) (by decide)⟩

/-- Intended-domain benchmark witness on $VG^2_{4,6}$: connectedness, vertex count $50$, edge
count $80$, diameter $10$, and metric dimension $3$. -/
theorem intended_domain_witness_vg2_four_six :
    (vg2Graph 4 6).Connected ∧
      Fintype.card (VG2Vertex 4 6) = 50 ∧
      (vg2Graph 4 6).edgeFinset.card = 80 ∧
      (vg2Graph 4 6).diam = 10 ∧
      (vg2Graph 4 6).metricDim = 3 :=
  ⟨connected_vg2Graph (by decide) (by decide),
    card_vg2Vertex (by decide) (by decide),
    card_edgeFinset_vg2Graph (by decide),
    diam_vg2Graph (by decide) (by decide),
    thm10_vg2_metricDim (by decide) (by decide) (by decide)⟩

/-- Intended-domain benchmark witness on extremal and diagonal Type I Villarceau grids
$VG^1_{4,9}$, $VG^1_{6,9}$, and $VG^1_{4,4}$, each having metric dimension $3$. -/
theorem intended_domain_witness_vg1_extremal_and_diag :
    (vg1Graph 4 9).metricDim = 3 ∧
      (vg1Graph 6 9).metricDim = 3 ∧
      (vg1Graph 4 4).metricDim = 3 :=
  ⟨thm6_vg1_metricDim (by decide) (by decide) (by decide) (by decide),
    thm6_vg1_metricDim (by decide) (by decide) (by decide) (by decide),
    thm6_vg1_metricDim (by decide) (by decide) (by decide) (by decide)⟩

/-- Intended-domain benchmark witness for large-$n$ resolving-set upper bounds ($n > 2m + 1$)
on $VG^1_{4,20}$, $VG^2_{4,20}$, $VG^1_{4,17}$, and $VG^1_{4,21}$. -/
theorem intended_domain_witness_large_n_upper_bounds :
    (vg1Graph 4 20).metricDim ≤ 6 ∧
      (vg2Graph 4 20).metricDim ≤ 6 ∧
      (vg1Graph 4 17).metricDim ≤ 5 ∧
      (vg1Graph 4 21).metricDim ≤ 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := vg1_metricDim_le_ceil (m := 4) (n := 20) (by decide) (by decide)
    rw [natCeil_sub_one_div_eq (by decide) (by decide)] at h
    exact h
  · have h := vg2_metricDim_le_ceil (m := 4) (n := 20) (by decide) (by decide)
    rw [natCeil_sub_one_div_eq (by decide) (by decide)] at h
    exact h
  · have h := vg1_metricDim_le_ceil (m := 4) (n := 17) (by decide) (by decide)
    rw [natCeil_sub_one_div_eq (by decide) (by decide)] at h
    exact h
  · have h := vg1_metricDim_le_ceil (m := 4) (n := 21) (by decide) (by decide)
    rw [natCeil_sub_one_div_eq (by decide) (by decide)] at h
    exact h

end BenchmarkWitnesses

end Papers.arxiv_2410_08662
