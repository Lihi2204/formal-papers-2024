module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.ClusterDS
public import Papers.arxiv_2407_19304.DyadicPointLoc
public import Papers.arxiv_2407_19304.Defs

import Papers.arxiv_2407_19304.Frechet
import Papers.arxiv_2407_19304.GonzalezCluster
import Papers.arxiv_2407_19304.GraphProps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Density Edge Sampling, 3D Troughs, and Range-Searching Data Structure

This module formalizes the three Section 5 low-density ingredients of `arXiv:2407.19304`:

* **Lemma 17 (`lem:ld_points`, `main.tex:886-930`)**: `lemma_ld_points` — for any
  `λ`-low-density `t`-spanner `P` and query square `S` of side length `2r`, constructs a finite
  candidate set `T` of metric-graph points of size `O((t / ε)² + λ / ε³)` covering every point
  `p ∈ F ∩ S` within intrinsic metric-graph distance `εr` (using the concentric `4r` square
  `S.scale 2` with accuracy `ε / 4` for the vertex component, repairing the concentric-square slip
  at `main.tex:926`).
* **Lemma 20 (`lem:trough_ld`, `main.tex:982-1024`)**: `lemma_trough_ld` — proves tight trough
  bounding-cube bounds `16 |e| / ε ≤ objectSize3 (trough e ε) ≤ 18 |e| / ε` and shows that
  `{ trough(e, ε) | e ∈ E }` is `O(λ / ε²)`-low density in `ℝ³` over all axis-parallel cubes
  (including cubes with negative minimum `z`-coordinate via `z_min⁺ = max z_min 0`, repairing the
  implicit `z_min ≥ 0` assumption at `main.tex:999`).
* **Lemma 21 (`lem:ld_ds`, `main.tex:1030-1038`)**: `LowDensityDS` and `lemma_ld_ds` — combines
  `ClusterDS P t (ε / 4)` with a 3D compressed octree centroid point-location structure
  `DyadicPointLoc 3` over canonical covers of all edge troughs, achieving `O(n · λ / ε²)` space
  and `O(log n + (t / ε)² + λ / ε³)` query time.
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Clamping and orthogonal projection onto planar line segments -/

/-- Clamp a real scalar to `[0, 1]`. -/
def clampUnit (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

theorem abs_clampUnit_sub_le (x : ℝ) (t : unitInterval) :
    |(clampUnit x : ℝ) - (t : ℝ)| ≤ |x - (t : ℝ)| := by
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  change |max 0 (min 1 x) - (t : ℝ)| ≤ |x - (t : ℝ)|
  rcases le_total x 0 with hx0 | hx0
  · have hmin : min 1 x = x := min_eq_right (by linarith)
    have hmax : max 0 (min 1 x) = 0 := by rw [hmin]; exact max_eq_left hx0
    rw [hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total 1 x with hx1 | hx1
    · have hmin : min 1 x = 1 := min_eq_left hx1
      have hmax : max 0 (min 1 x) = 1 := by rw [hmin]; exact max_eq_right zero_le_one
      rw [hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hmin : min 1 x = x := min_eq_right hx1
      have hmax : max 0 (min 1 x) = x := by rw [hmin]; exact max_eq_right hx0
      rw [hmax]

/-- Exact closest-point parameter `t₀ ∈ [0, 1]` on the segment `a b` to a query point `c ∈ ℝ²`. -/
noncomputable def segProjParam (c a b : Point2) : unitInterval :=
  let dx := b 0 - a 0
  let dy := b 1 - a 1
  let d2 := dx ^ 2 + dy ^ 2
  if d2 = 0 then 0
  else clampUnit (((c 0 - a 0) * dx + (c 1 - a 1) * dy) / d2)

private theorem dist_sq_segmentCurve_eq (c a b : Point2) (t : unitInterval) :
    dist c (segmentCurve a b t) ^ 2 =
      (a 0 + (t : ℝ) * (b 0 - a 0) - c 0) ^ 2 + (a 1 + (t : ℝ) * (b 1 - a 1) - c 1) ^ 2 := by
  rw [dist_comm, dist_sq_eq_point2, segmentCurve_apply, AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Pythagorean projection inequality for `segProjParam`: for every `t ∈ [0, 1]`,
`dist(c, seg(t))² ≥ dist(c, seg(t₀))² + |t - t₀|² · ‖a - b‖²`. -/
theorem dist_sq_segmentCurve_ge_segProjParam (c a b : Point2) (t : unitInterval) :
    dist c (segmentCurve a b (segProjParam c a b)) ^ 2 +
      ((t : ℝ) - (segProjParam c a b : ℝ)) ^ 2 * dist a b ^ 2 ≤
    dist c (segmentCurve a b t) ^ 2 := by
  set dx := b 0 - a 0
  set dy := b 1 - a 1
  set d2 := dx ^ 2 + dy ^ 2
  have hd2_eq : dist a b ^ 2 = d2 := by
    rw [dist_sq_eq_point2]; dsimp only [d2, dx, dy]; ring
  rw [dist_sq_segmentCurve_eq, dist_sq_segmentCurve_eq, hd2_eq]
  by_cases hd0 : d2 = 0
  · have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    change (a 0 + _ * dx - c 0) ^ 2 + (a 1 + _ * dy - c 1) ^ 2 + _ * d2 ≤
      (a 0 + _ * dx - c 0) ^ 2 + (a 1 + _ * dy - c 1) ^ 2
    rw [hdx, hdy, hd0]; ring_nf; exact le_rfl
  · have hd2_pos : 0 < d2 := lt_of_le_of_ne (by positivity) (Ne.symm hd0)
    set num := (c 0 - a 0) * dx + (c 1 - a 1) * dy
    set s := num / d2
    have hproj : (segProjParam c a b : ℝ) = max 0 (min 1 s) := by
      simp only [segProjParam, dx, dy, d2, hd0, ↓reduceIte, clampUnit, s, num]
    rw [hproj]
    set t₀ := max 0 (min 1 s)
    have hident :
        ((a 0 + (t : ℝ) * dx - c 0) ^ 2 + (a 1 + (t : ℝ) * dy - c 1) ^ 2) -
        ((a 0 + t₀ * dx - c 0) ^ 2 + (a 1 + t₀ * dy - c 1) ^ 2) =
        ((t : ℝ) - t₀) ^ 2 * d2 + 2 * ((t : ℝ) - t₀) * (t₀ * d2 - num) := by
      dsimp only [d2, num]; ring
    have hcross : 0 ≤ ((t : ℝ) - t₀) * (t₀ * d2 - num) := by
      rcases le_total s 0 with hs0 | hs0
      · have ht₀ : t₀ = 0 := by
          dsimp only [t₀]; rw [min_eq_right (by linarith), max_eq_left hs0]
        have hnum : num ≤ 0 := by
          have : num / d2 ≤ 0 := hs0
          exact (div_nonpos_iff.mp this).elim
            (fun h ↦ absurd h.2 (not_le.mpr hd2_pos)) (fun h ↦ h.1)
        rw [ht₀]; nlinarith [t.2.1]
      · rcases le_total 1 s with hs1 | hs1
        · have ht₀ : t₀ = 1 := by
            dsimp only [t₀]; rw [min_eq_left hs1, max_eq_right zero_le_one]
          have hnum : d2 ≤ num := (one_le_div hd2_pos).mp hs1
          rw [ht₀]; nlinarith [t.2.2]
        · have ht₀ : t₀ = s := by
            dsimp only [t₀]; rw [min_eq_right hs1, max_eq_right hs0]
          have hmul : t₀ * d2 = num := by
            rw [ht₀]; exact div_mul_cancel₀ num hd2_pos.ne'
          rw [hmul, sub_self, mul_zero]
    change (a 0 + t₀ * dx - c 0) ^ 2 + (a 1 + t₀ * dy - c 1) ^ 2 +
        ((t : ℝ) - t₀) ^ 2 * d2 ≤
      (a 0 + (t : ℝ) * dx - c 0) ^ 2 + (a 1 + (t : ℝ) * dy - c 1) ^ 2
    linarith

/-- `segProjParam c a b` attains the exact point-to-segment distance `distPointToSegment c a b`. -/
theorem dist_segProjParam_eq_distPointToSegment (c a b : Point2) :
    dist c (segmentCurve a b (segProjParam c a b)) = distPointToSegment c a b := by
  apply le_antisymm
  · obtain ⟨x, hx, hxe⟩ := exists_mem_segment_dist_eq c a b
    obtain ⟨t, rfl⟩ := mem_segment_iff_exists_unitInterval.mp hx
    rw [← hxe]
    have hsq := dist_sq_segmentCurve_ge_segProjParam c a b t
    have hnn : 0 ≤ ((t : ℝ) - (segProjParam c a b : ℝ)) ^ 2 * dist a b ^ 2 := by positivity
    nlinarith [dist_nonneg (x := c) (y := segmentCurve a b (segProjParam c a b)),
      dist_nonneg (x := c) (y := segmentCurve a b t)]
  · exact distPointToSegment_le (segmentCurve_mem_segment a b (segProjParam c a b))

/-- Parameter offset from the orthogonal projection is controlled by distance to `c`. -/
theorem abs_sub_segProjParam_mul_dist_le (c a b : Point2) (t : unitInterval) :
    |(t : ℝ) - (segProjParam c a b : ℝ)| * dist a b ≤ dist c (segmentCurve a b t) := by
  have hsq := dist_sq_segmentCurve_ge_segProjParam c a b t
  have h1 : (|(t : ℝ) - (segProjParam c a b : ℝ)| * dist a b) ^ 2 ≤
      dist c (segmentCurve a b t) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (dist c (segmentCurve a b (segProjParam c a b)))]
  have hnn1 : 0 ≤ |(t : ℝ) - (segProjParam c a b : ℝ)| * dist a b := by positivity
  nlinarith [dist_nonneg (x := c) (y := segmentCurve a b t)]

/-! ### Disk-covering counting lemma for `λ`-low-density graphs -/

/-- Any closed disk `B(c, R)` in `ℝ²` can be covered by `(Nat.ceil (4 * R / ρ) + 1)^2` closed
disks of diameter `ρ`, so in any `λ`-low-density graph at most
`lam * (Nat.ceil (4 * R / ρ) + 1)^2` edges of length `≥ ρ` intersect `B(c, R)`. -/
theorem edges_intersecting_closedBall_finite_and_ncard_le {V : Type*} (P : GeometricGraph V)
    {lam : ℕ} (hld : P.IsLowDensity lam) (c : Point2) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    let Ehit := { e ∈ P.graph.edgeSet |
      ρ ≤ P.edgeLength e ∧ (P.edgeSegment e ∩ Metric.closedBall c R).Nonempty }
    Ehit.Finite ∧ Ehit.ncard ≤ lam * (Nat.ceil (4 * R / ρ) + 1) ^ 2 := by
  classical
  rw [GeometricGraph.isLowDensity_iff] at hld
  set m : ℕ := Nat.ceil (4 * R / ρ) + 1
  set δ : ℝ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  let center : Fin m × Fin m → Point2 := fun ij ↦
    mkPt2 (c 0 - R + ((ij.1.1 : ℝ) + 1 / 2) * δ) (c 1 - R + ((ij.2.1 : ℝ) + 1 / 2) * δ)
  let Bset : Fin m × Fin m → Set (Sym2 V) := fun ij ↦
    { e ∈ P.graph.edgeSet |
      2 * δ ≤ P.edgeLength e ∧ (P.edgeSegment e ∩ Metric.closedBall (center ij) δ).Nonempty }
  have hB : ∀ ij : Fin m × Fin m, (Bset ij).Finite ∧ (Bset ij).ncard ≤ lam :=
    fun ij ↦ hld (center ij) δ hδ
  intro Ehit
  have hsub : Ehit ⊆ ⋃ ij : Fin m × Fin m, Bset ij := by
    intro e he
    rcases he with ⟨heE, hlen, x, hxSeg, hxBall⟩
    have hx_d : dist x c ≤ R := Metric.mem_closedBall.mp hxBall
    have h0 : |x 0 - c 0| ≤ R := le_trans (abs_sub_le_dist_point2 x c 0) hx_d
    have h1 : |x 1 - c 1| ≤ R := le_trans (abs_sub_le_dist_point2 x c 1) hx_d
    have h0_lo : 0 ≤ x 0 - (c 0 - R) := by linarith [(abs_le.mp h0).1]
    have h0_hi : x 0 - (c 0 - R) ≤ 2 * R := by linarith [(abs_le.mp h0).2]
    have h1_lo : 0 ≤ x 1 - (c 1 - R) := by linarith [(abs_le.mp h1).1]
    have h1_hi : x 1 - (c 1 - R) ≤ 2 * R := by linarith [(abs_le.mp h1).2]
    set u0 := (x 0 - (c 0 - R)) / δ
    set u1 := (x 1 - (c 1 - R)) / δ
    have hu0_nn : 0 ≤ u0 := div_nonneg h0_lo hδ.le
    have hu1_nn : 0 ≤ u1 := div_nonneg h1_lo hδ.le
    have hu0_le : u0 ≤ 4 * R / ρ := by
      have : (2 * R) / δ = 4 * R / ρ := by dsimp only [δ]; field_simp [hρ.ne']; ring
      exact le_trans (div_le_div_of_nonneg_right h0_hi hδ.le) this.le
    have hu1_le : u1 ≤ 4 * R / ρ := by
      have : (2 * R) / δ = 4 * R / ρ := by dsimp only [δ]; field_simp [hρ.ne']; ring
      exact le_trans (div_le_div_of_nonneg_right h1_hi hδ.le) this.le
    have hk0_lt : Nat.floor u0 < m := by
      have hle : Nat.floor u0 ≤ Nat.ceil (4 * R / ρ) :=
        Nat.floor_le_of_le (le_trans hu0_le (Nat.le_ceil _))
      omega
    have hk1_lt : Nat.floor u1 < m := by
      have hle : Nat.floor u1 ≤ Nat.ceil (4 * R / ρ) :=
        Nat.floor_le_of_le (le_trans hu1_le (Nat.le_ceil _))
      omega
    let ij : Fin m × Fin m := (⟨Nat.floor u0, hk0_lt⟩, ⟨Nat.floor u1, hk1_lt⟩)
    refine Set.mem_iUnion.mpr ⟨ij, heE, ?_, x, hxSeg, ?_⟩
    · dsimp only [δ]; linarith
    · rw [Metric.mem_closedBall]
      have hf0_lo : (Nat.floor u0 : ℝ) ≤ u0 := Nat.floor_le hu0_nn
      have hf0_hi : u0 < (Nat.floor u0 : ℝ) + 1 := Nat.lt_floor_add_one u0
      have hf1_lo : (Nat.floor u1 : ℝ) ≤ u1 := Nat.floor_le hu1_nn
      have hf1_hi : u1 < (Nat.floor u1 : ℝ) + 1 := Nat.lt_floor_add_one u1
      have hx0_lo : (Nat.floor u0 : ℝ) * δ ≤ x 0 - (c 0 - R) := (le_div_iff₀ hδ).mp hf0_lo
      have hx0_hi : x 0 - (c 0 - R) < ((Nat.floor u0 : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hf0_hi
      have hx1_lo : (Nat.floor u1 : ℝ) * δ ≤ x 1 - (c 1 - R) := (le_div_iff₀ hδ).mp hf1_lo
      have hx1_hi : x 1 - (c 1 - R) < ((Nat.floor u1 : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hf1_hi
      have hd0 : |x 0 - center ij 0| ≤ δ / 2 := by
        simp only [center, ij, mkPt2_apply_zero]
        rw [abs_le]; constructor <;> linarith
      have hd1 : |x 1 - center ij 1| ≤ δ / 2 := by
        simp only [center, ij, mkPt2_apply_one]
        rw [abs_le]; constructor <;> linarith
      have hsq : dist x (center ij) ^ 2 ≤ δ ^ 2 := by
        rw [dist_sq_eq_point2]
        have h0s : (x 0 - center ij 0) ^ 2 ≤ (δ / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
        have h1s : (x 1 - center ij 1) ^ 2 ≤ (δ / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
        nlinarith
      nlinarith [dist_nonneg (x := x) (y := center ij)]
  have hfinU : (⋃ ij : Fin m × Fin m, Bset ij).Finite := Set.finite_iUnion fun ij ↦ (hB ij).1
  have hfinE : Ehit.Finite := hfinU.subset hsub
  refine ⟨hfinE, ?_⟩
  let Fset : Finset (Sym2 V) :=
    (Finset.univ : Finset (Fin m × Fin m)).biUnion fun ij ↦ (hB ij).1.toFinset
  have hE_sub_F : Ehit ⊆ (Fset : Set (Sym2 V)) := by
    intro e he
    obtain ⟨ij, hij⟩ := Set.mem_iUnion.mp (hsub he)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨ij, Finset.mem_univ _, (hB ij).1.mem_toFinset.mpr hij⟩)
  calc Ehit.ncard
      ≤ (Fset : Set (Sym2 V)).ncard := Set.ncard_le_ncard hE_sub_F (Finset.finite_toSet Fset)
    _ = Fset.card := Set.ncard_coe_finset Fset
    _ ≤ ∑ ij : Fin m × Fin m, (hB ij).1.toFinset.card := Finset.card_biUnion_le
    _ = ∑ ij : Fin m × Fin m, (Bset ij).ncard :=
        Finset.sum_congr rfl fun ij _ ↦ (Set.ncard_eq_toFinset_card _ (hB ij).1).symm
    _ ≤ ∑ _ij : Fin m × Fin m, lam := Finset.sum_le_sum fun ij _ ↦ (hB ij).2
    _ = lam * m ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul]
        ring

/-! ### Lemma 17 (`lem:ld_points`): Candidate points on edges in a query square -/

/-- Uniformly spaced metric-graph sample points along edge `e` around the orthogonal projection
of `c` onto `e`, with step `εr` covering `e ∩ B(c, 2r)` using `2 ⌈2 / ε⌉ + 1` points. -/
noncomputable def edgeSamples {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    (c : Point2) (r eps : ℝ) (e : Sym2 V) :
    Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) := by
  classical
  exact if he : e ∈ P.graph.edgeSet then
    have hex : ∃ d : (P.toWeightedGraph hconn).graph.Dart, d.edge = e := by
      induction e using Sym2.ind with
      | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩
    let d := Classical.choose hex
    let t₀ := segProjParam c (P.pos d.fst) (P.pos d.snd)
    let N := Nat.ceil (2 / eps)
    let h := eps * r / P.edgeLength e
    (Finset.univ : Finset (Fin (2 * N + 1))).image fun j ↦
      SimpleGraph.MetricGraph.edgePoint d (clampUnit ((t₀ : ℝ) + ((j.1 : ℝ) - (N : ℝ)) * h))
  else ∅

theorem card_edgeSamples_le {V : Type*} (P : GeometricGraph V) (hconn : P.graph.Connected)
    (c : Point2) (r eps : ℝ) (e : Sym2 V) :
    (edgeSamples P hconn c r eps e).card ≤ 2 * Nat.ceil (2 / eps) + 1 := by
  classical
  unfold edgeSamples
  split_ifs with he
  · exact le_trans Finset.card_image_le (by simp)
  · simp

/-- Any point on a long edge (`|e| ≥ εr`) within Euclidean distance `2r` of `c` lies within
intrinsic metric-graph distance `εr` of a point in `edgeSamples P hconn c r eps e`. -/
theorem exists_edgeSamples_dist_le {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) (c : Point2) {r eps : ℝ} (hr : 0 < r) (h0 : 0 < eps)
    {d' : (P.toWeightedGraph hconn).graph.Dart} {s : unitInterval}
    (hlen : eps * r ≤ P.edgeLength d'.edge)
    (hdist_c : dist c (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d' s)) ≤ 2 * r) :
    ∃ z ∈ edgeSamples P hconn c r eps d'.edge,
      dist (SimpleGraph.MetricGraph.edgePoint d' s) z ≤ eps * r := by
  classical
  have he : d'.edge ∈ P.graph.edgeSet := d'.adj
  have hex : ∃ d : (P.toWeightedGraph hconn).graph.Dart, d.edge = d'.edge := ⟨d', rfl⟩
  set d := Classical.choose hex
  have hd_edge : d.edge = d'.edge := Classical.choose_spec hex
  have hlen_pos : 0 < P.edgeLength d'.edge := lt_of_lt_of_le (by positivity) hlen
  have hwt_d : (P.toWeightedGraph hconn).weight d.edge = P.edgeLength d'.edge := by
    rw [GeometricGraph.toWeightedGraph_weight, hd_edge]
  have hdist_d : dist (P.pos d.fst) (P.pos d.snd) = P.edgeLength d'.edge := by
    rw [← P.edgeLength_mk d.fst d.snd]; exact congrArg P.edgeLength hd_edge
  have hex_t : ∃ t : unitInterval,
      (SimpleGraph.MetricGraph.edgePoint d' s :
        SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) =
      SimpleGraph.MetricGraph.edgePoint d t := by
    have hsym : s(d'.fst, d'.snd) = s(d.fst, d.snd) := hd_edge.symm
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hdeq : d' = d := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
      exact ⟨s, by rw [hdeq]⟩
    · have hdeq : d' = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
      exact ⟨unitInterval.symm s, by rw [hdeq, SimpleGraph.MetricGraph.edgePoint_symm']⟩
  obtain ⟨t, ht_eq⟩ := hex_t
  rw [ht_eq] at hdist_c ⊢
  rw [P.embed_edgePoint, ← segmentCurve_apply] at hdist_c
  set t₀ := segProjParam c (P.pos d.fst) (P.pos d.snd)
  set N := Nat.ceil (2 / eps)
  set h := eps * r / P.edgeLength d'.edge
  have hh_pos : 0 < h := by positivity
  have hoff : |(t : ℝ) - (t₀ : ℝ)| * P.edgeLength d'.edge ≤ 2 * r := by
    rw [← hdist_d]
    exact le_trans (abs_sub_segProjParam_mul_dist_le c (P.pos d.fst) (P.pos d.snd) t) hdist_c
  set u := ((t : ℝ) - (t₀ : ℝ)) / h
  have hu_abs : |u| ≤ (N : ℝ) := by
    have h1 : |u| ≤ 2 / eps := by
      dsimp only [u, h]
      rw [abs_div, abs_of_pos hh_pos]
      rw [div_le_iff₀ hh_pos]
      have heq : 2 / eps * (eps * r / P.edgeLength d'.edge) = 2 * r / P.edgeLength d'.edge := by
        field_simp [h0.ne', hlen_pos.ne']
      rw [heq, le_div_iff₀ hlen_pos]
      exact hoff
    exact le_trans h1 (Nat.le_ceil (2 / eps))
  have huN_lo : 0 ≤ u + (N : ℝ) := by linarith [(abs_le.mp hu_abs).1]
  have huN_hi : u + (N : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
    push_cast; linarith [(abs_le.mp hu_abs).2]
  have hj_lt : Nat.floor (u + (N : ℝ)) < 2 * N + 1 := by
    have hle : Nat.floor (u + (N : ℝ)) ≤ 2 * N := Nat.floor_le_of_le huN_hi
    omega
  let j : Fin (2 * N + 1) := ⟨Nat.floor (u + (N : ℝ)), hj_lt⟩
  let y : ℝ := (t₀ : ℝ) + ((j.1 : ℝ) - (N : ℝ)) * h
  let s_j : unitInterval := clampUnit y
  refine ⟨SimpleGraph.MetricGraph.edgePoint d s_j, ?_, ?_⟩
  · simp only [edgeSamples, he, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  · have hstep_diff : |y - (t : ℝ)| ≤ h := by
      have hfl_lo : (j.1 : ℝ) ≤ u + (N : ℝ) := Nat.floor_le huN_lo
      have hfl_hi : u + (N : ℝ) < (j.1 : ℝ) + 1 := Nat.lt_floor_add_one (u + (N : ℝ))
      have hu_eq : u * h = (t : ℝ) - (t₀ : ℝ) := div_mul_cancel₀ _ hh_pos.ne'
      have hy_sub : y - (t : ℝ) = ((j.1 : ℝ) - (u + (N : ℝ))) * h := by
        dsimp only [y]; linarith
      rw [hy_sub, abs_mul, abs_of_pos hh_pos]
      have habs : |(j.1 : ℝ) - (u + (N : ℝ))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    have hclamp : |(t : ℝ) - (s_j : ℝ)| ≤ h := by
      rw [abs_sub_comm]
      exact le_trans (abs_clampUnit_sub_le y t) hstep_diff
    calc dist (SimpleGraph.MetricGraph.edgePoint d t) (SimpleGraph.MetricGraph.edgePoint d s_j)
        ≤ (P.toWeightedGraph hconn).weight d.edge * |(t : ℝ) - (s_j : ℝ)| :=
          SimpleGraph.MetricGraph.dist_edgePoint_self_le d t s_j
      _ = P.edgeLength d'.edge * |(t : ℝ) - (s_j : ℝ)| := by rw [hwt_d]
      _ ≤ P.edgeLength d'.edge * h := mul_le_mul_of_nonneg_left hclamp hlen_pos.le
      _ = eps * r := by dsimp only [h]; exact mul_div_cancel₀ (eps * r) hlen_pos.ne'

private theorem walkLength_eq_simpleGraph {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) : P.walkLength π = SimpleGraph.walkLength P.edgeLength π := by
  induction π with
  | nil => simp
  | cons h q ih => simp [ih]

/-- **Lemma 17 (`lem:ld_points`, `main.tex:886-930`)**: For any finite `λ`-low-density `t`-spanner
`P` (`t ≥ 1`), `0 < ε ≤ 1`, and query square `S` of side length `2r` (`r > 0`), there exists a
finite set `T` of metric-graph points of cardinality `O((t / ε)² + λ / ε³)` such that every
metric-graph point `p` with planar image in `S` lies within graph distance `εr` of some `z ∈ T`. -/
theorem lemma_ld_points {V : Type*} [Finite V]
    (P : GeometricGraph V) {lam : ℕ} (hld : P.IsLowDensity lam)
    {t : ℝ} (hspan : P.IsSpanner t) (ht : 1 ≤ t) [Nonempty V]
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1)
    (S : Square2D) (hr : 0 < S.halfSide) :
    let hconn := hspan.connected
    ∃ T : Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)),
      (T.card : ℝ) ≤ 1312 * (t / eps) ^ 2 + 700 * (lam : ℝ) / eps ^ 3 ∧
      ∀ p : SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
        P.embed hconn p ∈ S.toSet → ∃ z ∈ T, dist p z ≤ eps * S.halfSide := by
  classical
  let _ := Fintype.ofFinite V
  have hconn := hspan.connected
  set r := S.halfSide
  have h04 : 0 < eps / 4 := by positivity
  have h14 : eps / 4 ≤ 1 := by linarith
  have hr2 : 0 < (S.scale 2).halfSide := by
    rw [Square2D.scale_halfSide]; positivity
  let T1_verts := gonzalezCandidateSet P (eps / 4) (S.scale 2)
  have ⟨hT1_card, hT1_cov⟩ := gonzalezCandidateSet_spec P hspan ht h04 h14 (S.scale 2) hr2
  let T1 : Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :=
    T1_verts.image SimpleGraph.MetricGraph.vertex
  let Er : Finset (Sym2 V) :=
    P.graph.edgeSet.toFinset.filter fun e ↦
      eps * r ≤ P.edgeLength e ∧ (P.edgeSegment e ∩ S.toSet).Nonempty
  let T2 : Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :=
    Er.biUnion fun e ↦ edgeSamples P hconn S.center r eps e
  refine ⟨T1 ∪ T2, ?_, ?_⟩
  · -- Cardinality bound
    have hS_sub_ball : S.toSet ⊆ Metric.closedBall S.center (2 * r) := by
      intro x hx
      rw [Metric.mem_closedBall]
      rw [Square2D.mem_toSet_iff] at hx
      have hsq : dist x S.center ^ 2 ≤ (2 * r) ^ 2 := by
        rw [dist_sq_eq_point2]
        have h0s : (x 0 - S.center 0) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1 2
        have h1s : (x 1 - S.center 1) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2 2
        nlinarith
      nlinarith [dist_nonneg (x := x) (y := S.center)]
    have hEr_card : Er.card ≤ lam * (Nat.ceil (4 * (2 * r) / (eps * r)) + 1) ^ 2 := by
      have ⟨hfin, hnc⟩ := edges_intersecting_closedBall_finite_and_ncard_le P hld S.center
        (R := 2 * r) (ρ := eps * r) (by positivity) (by positivity)
      have hsub : (Er : Set (Sym2 V)) ⊆ { e ∈ P.graph.edgeSet |
          eps * r ≤ P.edgeLength e ∧
            (P.edgeSegment e ∩ Metric.closedBall S.center (2 * r)).Nonempty } := by
        intro e he
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heE, hlen, x, hxSeg, hxS⟩
        exact ⟨Set.mem_toFinset.mp heE, hlen, x, hxSeg, hS_sub_ball hxS⟩
      rw [← Set.ncard_coe_finset]
      exact le_trans (Set.ncard_le_ncard hsub hfin) hnc
    have hrat : 4 * (2 * r) / (eps * r) = 8 / eps := by field_simp [hr.ne', h0.ne']; ring
    rw [hrat] at hEr_card
    have hEr_R : (Er.card : ℝ) ≤ 100 * (lam : ℝ) / eps ^ 2 := by
      have hceil : (Nat.ceil (8 / eps) : ℝ) < 8 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ 1 / eps := (one_le_div h0).mpr h1
      have hsum : ((Nat.ceil (8 / eps) + 1 : ℕ) : ℝ) ≤ 10 / eps := by
        have hring : 8 / eps + 2 * (1 / eps) = 10 / eps := by ring
        push_cast; linarith
      have hsq : (((Nat.ceil (8 / eps) + 1 : ℕ) : ℝ)) ^ 2 ≤ (10 / eps) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 2
      have h1' : (Er.card : ℝ) ≤ (lam : ℝ) * (((Nat.ceil (8 / eps) + 1 : ℕ) : ℝ)) ^ 2 := by
        exact_mod_cast hEr_card
      calc (Er.card : ℝ)
          ≤ (lam : ℝ) * (((Nat.ceil (8 / eps) + 1 : ℕ) : ℝ)) ^ 2 := h1'
        _ ≤ (lam : ℝ) * (10 / eps) ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
        _ = 100 * (lam : ℝ) / eps ^ 2 := by ring
    have hN_R : ((2 * Nat.ceil (2 / eps) + 1 : ℕ) : ℝ) ≤ 7 / eps := by
      have hceil : (Nat.ceil (2 / eps) : ℝ) < 2 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ 1 / eps := (one_le_div h0).mpr h1
      have hring : 2 * (2 / eps) + 3 * (1 / eps) = 7 / eps := by ring
      push_cast; linarith
    have hT2_card : (T2.card : ℝ) ≤ 700 * (lam : ℝ) / eps ^ 3 := by
      have hnat : T2.card ≤ Er.card * (2 * Nat.ceil (2 / eps) + 1) := by
        calc T2.card
            ≤ ∑ e ∈ Er, (edgeSamples P hconn S.center r eps e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ Er, (2 * Nat.ceil (2 / eps) + 1) :=
              Finset.sum_le_sum fun e _ ↦ card_edgeSamples_le P hconn S.center r eps e
          _ = Er.card * (2 * Nat.ceil (2 / eps) + 1) := by simp
      have hR : (T2.card : ℝ) ≤ (Er.card : ℝ) * ((2 * Nat.ceil (2 / eps) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      calc (T2.card : ℝ)
          ≤ (Er.card : ℝ) * ((2 * Nat.ceil (2 / eps) + 1 : ℕ) : ℝ) := hR
        _ ≤ (100 * (lam : ℝ) / eps ^ 2) * (7 / eps) :=
            mul_le_mul hEr_R hN_R (Nat.cast_nonneg _) (by positivity)
        _ = 700 * (lam : ℝ) / eps ^ 3 := by ring
    have hT1_R : (T1.card : ℝ) ≤ 1312 * (t / eps) ^ 2 := by
      have h1' : (T1.card : ℝ) ≤ (T1_verts.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have heq : 82 * (t / (eps / 4)) ^ 2 = 1312 * (t / eps) ^ 2 := by ring
      linarith
    have hunion : ((T1 ∪ T2).card : ℝ) ≤ (T1.card : ℝ) + (T2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le T1 T2
    linarith
  · -- Metric-graph coverage
    intro p hpS
    have hvert_cov : ∀ v : V, P.pos v ∈ (S.scale 2).toSet →
        ∃ z ∈ T1, dist (SimpleGraph.MetricGraph.vertex v :
          SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) z ≤ (eps / 2) * r := by
      intro v hv
      obtain ⟨z₀, hz₀, hdz⟩ := hT1_cov v hv
      refine ⟨SimpleGraph.MetricGraph.vertex z₀,
        Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩, ?_⟩
      have hw : (P.toWeightedGraph hconn).weight = P.edgeLength :=
        funext (P.toWeightedGraph_weight hconn)
      rw [SimpleGraph.MetricGraph.dist_vertex, GeometricGraph.toWeightedGraph_graph, hw]
      have hvd : SimpleGraph.vertexDist P.graph P.edgeLength v z₀ ≤ P.vertexDist v z₀ := by
        obtain ⟨π, -, hπ⟩ := P.exists_isPath_walkLength_eq_vertexDist (hconn v z₀)
        rw [← hπ, walkLength_eq_simpleGraph]
        exact SimpleGraph.vertexDist_le (fun _ _ _ ↦ P.edgeLength_nonneg _) π
      simp only [Square2D.scale_halfSide] at hdz
      linarith
    induction p using SimpleGraph.MetricGraph.ind_simple with
    | vertex v =>
      rw [P.embed_vertex] at hpS
      have hv2 : P.pos v ∈ (S.scale 2).toSet := by
        rw [Square2D.mem_toSet_iff] at hpS ⊢
        simp only [Square2D.scale_center, Square2D.scale_halfSide]
        exact ⟨by linarith [hpS.1], by linarith [hpS.2]⟩
      obtain ⟨z, hz, hdz⟩ := hvert_cov v hv2
      exact ⟨z, Finset.mem_union_left _ hz, by nlinarith⟩
    | edgePoint d s =>
      set e := d.edge
      by_cases hlong : eps * r ≤ P.edgeLength e
      · have he_Er : e ∈ Er := by
          refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr d.adj, hlong,
            P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s), ?_, hpS⟩
          rw [P.embed_edgePoint, ← segmentCurve_apply]
          have heq : e = s(d.fst, d.snd) := rfl
          rw [heq, P.edgeSegment_mk]
          exact segmentCurve_mem_segment _ _ _
        have hdist_c : dist S.center (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s)) ≤
            2 * r := by
          rw [dist_comm]
          rw [Square2D.mem_toSet_iff] at hpS
          have hsq : dist (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s)) S.center ^ 2 ≤
              (2 * r) ^ 2 := by
            rw [dist_sq_eq_point2]
            have h0s : (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s) 0 -
                S.center 0) ^ 2 ≤ r ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpS.1 2
            have h1s : (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s) 1 -
                S.center 1) ^ 2 ≤ r ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpS.2 2
            nlinarith
          nlinarith [dist_nonneg (x := P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s))
            (y := S.center)]
        obtain ⟨z, hz, hdz⟩ := exists_edgeSamples_dist_le P hconn S.center hr h0 hlong hdist_c
        exact ⟨z, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he_Er, hz⟩), hdz⟩
      · push Not at hlong
        have hwt : (P.toWeightedGraph hconn).weight d.edge = P.edgeLength e := by
          rw [GeometricGraph.toWeightedGraph_weight]
        have hnear_vert : ∃ v : V, P.pos v ∈ (S.scale 2).toSet ∧
            dist (SimpleGraph.MetricGraph.edgePoint d s)
              (SimpleGraph.MetricGraph.vertex v :
                SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) ≤ (eps / 2) * r := by
          rcases le_total (s : ℝ) (1 / 2) with hs | hs
          · refine ⟨d.fst, ?_, ?_⟩
            · have hdp : dist (P.pos d.fst) (P.embed hconn
                  (SimpleGraph.MetricGraph.edgePoint d s)) ≤ r := by
                have h1' : dist (SimpleGraph.MetricGraph.vertex d.fst :
                    SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
                    (SimpleGraph.MetricGraph.edgePoint d s) ≤ (eps / 2) * r := by
                  rw [← SimpleGraph.MetricGraph.edgePoint_zero d]
                  have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d 0 s
                  rw [hwt] at h2'
                  have habs : |((0 : unitInterval) : ℝ) - (s : ℝ)| = (s : ℝ) := by
                    simp [abs_of_nonneg s.2.1]
                  rw [habs] at h2'
                  nlinarith [P.edgeLength_nonneg e, s.2.1]
                have h2' := P.dist_embed_le hconn
                  (SimpleGraph.MetricGraph.vertex d.fst)
                  (SimpleGraph.MetricGraph.edgePoint d s)
                rw [P.embed_vertex] at h2'
                nlinarith
              rw [Square2D.mem_toSet_iff] at hpS ⊢
              simp only [Square2D.scale_center, Square2D.scale_halfSide]
              have hx0 := le_trans (abs_sub_le_dist_point2 _ _ 0) hdp
              have hx1 := le_trans (abs_sub_le_dist_point2 _ _ 1) hdp
              constructor
              · exact le_trans (abs_sub_le _ _ _) (by linarith [hpS.1])
              · exact le_trans (abs_sub_le _ _ _) (by linarith [hpS.2])
            · rw [← SimpleGraph.MetricGraph.edgePoint_zero d]
              have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s 0
              rw [hwt] at h2'
              have habs : |(s : ℝ) - ((0 : unitInterval) : ℝ)| = (s : ℝ) := by
                simp [abs_of_nonneg s.2.1]
              rw [habs] at h2'
              nlinarith [P.edgeLength_nonneg e, s.2.1]
          · refine ⟨d.snd, ?_, ?_⟩
            · have hdp : dist (P.pos d.snd) (P.embed hconn
                  (SimpleGraph.MetricGraph.edgePoint d s)) ≤ r := by
                have h1' : dist (SimpleGraph.MetricGraph.vertex d.snd :
                    SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
                    (SimpleGraph.MetricGraph.edgePoint d s) ≤ (eps / 2) * r := by
                  rw [← SimpleGraph.MetricGraph.edgePoint_one d]
                  have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d 1 s
                  rw [hwt] at h2'
                  have habs : |((1 : unitInterval) : ℝ) - (s : ℝ)| = 1 - (s : ℝ) := by
                    simp [abs_of_nonneg (sub_nonneg.mpr s.2.2)]
                  rw [habs] at h2'
                  nlinarith [P.edgeLength_nonneg e, s.2.2]
                have h2' := P.dist_embed_le hconn
                  (SimpleGraph.MetricGraph.vertex d.snd)
                  (SimpleGraph.MetricGraph.edgePoint d s)
                rw [P.embed_vertex] at h2'
                nlinarith
              rw [Square2D.mem_toSet_iff] at hpS ⊢
              simp only [Square2D.scale_center, Square2D.scale_halfSide]
              have hx0 := le_trans (abs_sub_le_dist_point2 _ _ 0) hdp
              have hx1 := le_trans (abs_sub_le_dist_point2 _ _ 1) hdp
              constructor
              · exact le_trans (abs_sub_le _ _ _) (by linarith [hpS.1])
              · exact le_trans (abs_sub_le _ _ _) (by linarith [hpS.2])
            · rw [← SimpleGraph.MetricGraph.edgePoint_one d]
              have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s 1
              rw [hwt] at h2'
              have habs : |(s : ℝ) - ((1 : unitInterval) : ℝ)| = 1 - (s : ℝ) := by
                rw [abs_sub_comm]; simp [abs_of_nonneg (sub_nonneg.mpr s.2.2)]
              rw [habs] at h2'
              nlinarith [P.edgeLength_nonneg e, s.2.2]
        obtain ⟨v, hvS, hdv⟩ := hnear_vert
        obtain ⟨z, hz, hdz⟩ := hvert_cov v hvS
        exact ⟨z, Finset.mem_union_left _ hz,
          le_trans (dist_triangle _ (SimpleGraph.MetricGraph.vertex v) z) (by linarith)⟩

/-! ### Lemma 20 (`lem:trough_ld`): Tight trough sizes and 3D low density -/

/-- Enclosing cube center in `ℝ³` for `trough a b eps`, with radius `9 * dist a b / eps`. -/
noncomputable def troughCenter (a b : Point2) (eps : ℝ) : Point3 :=
  mkPt3 ((a 0 + b 0) / 2) ((a 1 + b 1) / 2) (9 * dist a b / eps)

/-- Every point of `trough a b eps` lies within `ℓ∞`-distance `9 * dist a b / eps` of
`troughCenter a b eps`. -/
theorem trough_linf_le {a b : Point2} {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1)
    {p : Point3} (hp : p ∈ trough a b eps) (i : Fin 3) :
    |p i - troughCenter a b eps i| ≤ 9 * dist a b / eps := by
  rw [mem_trough_iff] at hp
  have hd_nn : 0 ≤ dist a b := dist_nonneg
  have hz_nn : 0 ≤ p 2 := by linarith [distPointToSegment_nonneg (projXY p) a b, hp.1]
  have hz_hi : p 2 ≤ 2 * dist a b / eps := by
    have : 4 * (2 * dist a b / eps) = 8 * dist a b / eps := by ring
    linarith [hp.2]
  have h1_le : (1 : ℝ) ≤ 1 / eps := (one_le_div h0).mpr h1
  fin_cases i
  · obtain ⟨x, hx, hxe⟩ := exists_mem_segment_dist_eq (projXY p) a b
    obtain ⟨t, ht_eq⟩ := mem_segment_iff_exists_unitInterval.mp hx
    set m : Point2 := mkPt2 ((a 0 + b 0) / 2) ((a 1 + b 1) / 2)
    have hxm : dist x m ≤ dist a b / 2 := by
      have hma : dist a m = dist a b / 2 := by
        have hsq : dist a m ^ 2 = (dist a b / 2) ^ 2 := by
          rw [div_pow, dist_sq_eq_point2, dist_sq_eq_point2]; simp [m]; ring
        nlinarith [dist_nonneg (x := a) (y := m), hd_nn]
      have hmb : dist b m = dist a b / 2 := by
        have hsq : dist b m ^ 2 = (dist a b / 2) ^ 2 := by
          rw [div_pow, dist_sq_eq_point2, dist_sq_eq_point2]; simp [m]; ring
        nlinarith [dist_nonneg (x := b) (y := m), hd_nn]
      rw [← ht_eq]
      exact le_trans (dist_segmentCurve_le_max a b m t) (by rw [hma, hmb, max_self])
    have hpm : dist (projXY p) m ≤ 9 * dist a b / eps := by
      have hhalf : dist a b / 2 ≤ dist a b / eps := by
        have : dist a b / 2 ≤ dist a b * (1 / eps) := by nlinarith
        simpa [div_eq_mul_inv] using this
      calc dist (projXY p) m
          ≤ dist (projXY p) x + dist x m := dist_triangle _ _ _
        _ ≤ 8 * dist a b / eps + dist a b / 2 := by linarith [hxe, hp.1, hp.2]
        _ ≤ 8 * dist a b / eps + dist a b / eps := by linarith
        _ = 9 * dist a b / eps := by ring
    have h0' := abs_sub_le_dist_point2 (projXY p) m 0
    simpa [troughCenter, m, projXY_apply_zero] using le_trans h0' hpm
  · obtain ⟨x, hx, hxe⟩ := exists_mem_segment_dist_eq (projXY p) a b
    obtain ⟨t, ht_eq⟩ := mem_segment_iff_exists_unitInterval.mp hx
    set m : Point2 := mkPt2 ((a 0 + b 0) / 2) ((a 1 + b 1) / 2)
    have hxm : dist x m ≤ dist a b / 2 := by
      have hma : dist a m = dist a b / 2 := by
        have hsq : dist a m ^ 2 = (dist a b / 2) ^ 2 := by
          rw [div_pow, dist_sq_eq_point2, dist_sq_eq_point2]; simp [m]; ring
        nlinarith [dist_nonneg (x := a) (y := m), hd_nn]
      have hmb : dist b m = dist a b / 2 := by
        have hsq : dist b m ^ 2 = (dist a b / 2) ^ 2 := by
          rw [div_pow, dist_sq_eq_point2, dist_sq_eq_point2]; simp [m]; ring
        nlinarith [dist_nonneg (x := b) (y := m), hd_nn]
      rw [← ht_eq]
      exact le_trans (dist_segmentCurve_le_max a b m t) (by rw [hma, hmb, max_self])
    have hpm : dist (projXY p) m ≤ 9 * dist a b / eps := by
      have hhalf : dist a b / 2 ≤ dist a b / eps := by
        have : dist a b / 2 ≤ dist a b * (1 / eps) := by nlinarith
        simpa [div_eq_mul_inv] using this
      calc dist (projXY p) m
          ≤ dist (projXY p) x + dist x m := dist_triangle _ _ _
        _ ≤ 8 * dist a b / eps + dist a b / 2 := by linarith [hxe, hp.1, hp.2]
        _ ≤ 8 * dist a b / eps + dist a b / eps := by linarith
        _ = 9 * dist a b / eps := by ring
    have h1' := abs_sub_le_dist_point2 (projXY p) m 1
    simpa [troughCenter, m, projXY_apply_one] using le_trans h1' hpm
  · change |p 2 - troughCenter a b eps 2| ≤ 9 * dist a b / eps
    simp only [troughCenter, mkPt3_apply_two]
    rw [abs_le]
    have hnn : 0 ≤ dist a b / eps := by positivity
    have h2_eq : 2 * dist a b / eps = 2 * (dist a b / eps) := by ring
    have h9_eq : 9 * dist a b / eps = 9 * (dist a b / eps) := by ring
    constructor <;> linarith

/-- Upper bound on the 3D bounding-cube size of a trough: `objectSize3 (trough a b eps) ≤ 18|ab|/ε`.
-/
theorem objectSize3_trough_le (a b : Point2) {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1) :
    objectSize3 (trough a b eps) ≤ 18 * dist a b / eps := by
  rw [objectSize3_eq_sInf]
  set rad := 9 * dist a b / eps
  let corner : Point3 := mkPt3 (troughCenter a b eps 0 - rad) (troughCenter a b eps 1 - rad)
    (troughCenter a b eps 2 - rad)
  have hsub : trough a b eps ⊆ AxisCube3 corner (2 * rad) := by
    intro p hp
    rw [mem_axisCube3_iff]
    intro i
    fin_cases i
    · have hli := abs_le.mp (trough_linf_le h0 h1 hp 0)
      change corner 0 ≤ p 0 ∧ p 0 ≤ corner 0 + 2 * rad
      simp only [corner, mkPt3_apply_zero]
      exact ⟨by linarith [hli.1], by linarith [hli.2]⟩
    · have hli := abs_le.mp (trough_linf_le h0 h1 hp 1)
      change corner 1 ≤ p 1 ∧ p 1 ≤ corner 1 + 2 * rad
      simp only [corner, mkPt3_apply_one]
      exact ⟨by linarith [hli.1], by linarith [hli.2]⟩
    · have hli := abs_le.mp (trough_linf_le h0 h1 hp 2)
      change corner 2 ≤ p 2 ∧ p 2 ≤ corner 2 + 2 * rad
      simp only [corner, mkPt3_apply_two]
      exact ⟨by linarith [hli.1], by linarith [hli.2]⟩
  have hmem : 2 * rad ∈ { r : ℝ | 0 ≤ r ∧ ∃ c : Point3, trough a b eps ⊆ AxisCube3 c r } :=
    ⟨by positivity, corner, hsub⟩
  have hbdd : BddBelow { r : ℝ | 0 ≤ r ∧ ∃ c : Point3, trough a b eps ⊆ AxisCube3 c r } :=
    ⟨0, fun _ hr ↦ hr.1⟩
  have hle := csInf_le hbdd hmem
  have h18 : 2 * rad = 18 * dist a b / eps := by dsimp only [rad]; ring
  linarith

/-- Lower bound on the 3D bounding-cube size of a trough: `16|ab|/ε ≤ objectSize3 (trough a b eps)`.
-/
theorem objectSize3_trough_ge (a b : Point2) {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1) :
    16 * dist a b / eps ≤ objectSize3 (trough a b eps) := by
  rw [objectSize3_eq_sInf]
  set s := 8 * dist a b / eps
  set z₀ := 2 * dist a b / eps
  have hsnn : 0 ≤ s := by positivity
  let p₁ : Point3 := mkPt3 (a 0 - s) (a 1) z₀
  let p₂ : Point3 := mkPt3 (a 0 + s) (a 1) z₀
  have h4z : 4 * z₀ = s := by dsimp only [s, z₀]; ring
  have hp₁ : p₁ ∈ trough a b eps := by
    rw [mem_trough_iff]
    have hd : dist (projXY p₁) a = s := by
      have hsq : dist (projXY p₁) a ^ 2 = s ^ 2 := by
        rw [dist_sq_eq_point2]; simp [p₁]
      nlinarith [dist_nonneg (x := projXY p₁) (y := a), hsnn]
    refine ⟨?_, ?_⟩
    · calc distPointToSegment (projXY p₁) a b
          ≤ dist (projXY p₁) a := distPointToSegment_le_left _ _ _
        _ = s := hd
        _ = 4 * p₁ 2 := by simp [p₁, h4z]
    · simp only [p₁, mkPt3_apply_two]; linarith
  have hp₂ : p₂ ∈ trough a b eps := by
    rw [mem_trough_iff]
    have hd : dist (projXY p₂) a = s := by
      have hsq : dist (projXY p₂) a ^ 2 = s ^ 2 := by
        rw [dist_sq_eq_point2]; simp [p₂]
      nlinarith [dist_nonneg (x := projXY p₂) (y := a), hsnn]
    refine ⟨?_, ?_⟩
    · calc distPointToSegment (projXY p₂) a b
          ≤ dist (projXY p₂) a := distPointToSegment_le_left _ _ _
        _ = s := hd
        _ = 4 * p₂ 2 := by simp [p₂, h4z]
    · simp only [p₂, mkPt3_apply_two]; linarith
  have hne : { r : ℝ | 0 ≤ r ∧ ∃ c : Point3, trough a b eps ⊆ AxisCube3 c r }.Nonempty := by
    set rad := 9 * dist a b / eps
    let corner : Point3 := mkPt3 (troughCenter a b eps 0 - rad) (troughCenter a b eps 1 - rad)
      (troughCenter a b eps 2 - rad)
    refine ⟨2 * rad, by positivity, corner, fun p hp ↦ ?_⟩
    rw [mem_axisCube3_iff]
    intro i
    fin_cases i
    · have hli := abs_le.mp (trough_linf_le h0 h1 hp 0)
      change corner 0 ≤ p 0 ∧ p 0 ≤ corner 0 + 2 * rad
      simp only [corner, mkPt3_apply_zero]
      exact ⟨by linarith [hli.1], by linarith [hli.2]⟩
    · have hli := abs_le.mp (trough_linf_le h0 h1 hp 1)
      change corner 1 ≤ p 1 ∧ p 1 ≤ corner 1 + 2 * rad
      simp only [corner, mkPt3_apply_one]
      exact ⟨by linarith [hli.1], by linarith [hli.2]⟩
    · have hli := abs_le.mp (trough_linf_le h0 h1 hp 2)
      change corner 2 ≤ p 2 ∧ p 2 ≤ corner 2 + 2 * rad
      simp only [corner, mkPt3_apply_two]
      exact ⟨by linarith [hli.1], by linarith [hli.2]⟩
  refine le_csInf hne ?_
  rintro r ⟨_, corner, hsub⟩
  have h1' := (mem_axisCube3_iff corner r).mp (hsub hp₁) 0
  have h2' := (mem_axisCube3_iff corner r).mp (hsub hp₂) 0
  simp only [p₁, p₂, mkPt3_apply_zero] at h1' h2'
  have h16 : 16 * dist a b / eps = 2 * s := by dsimp only [s]; ring
  linarith

/-- Edge-level trough counting bound for any axis-parallel cube in `ℝ³` (including cubes with
`corner 2 < 0`). -/
theorem edges_trough_intersecting_cube_finite_and_ncard_le {V : Type*} (P : GeometricGraph V)
    {lam : ℕ} (hld : P.IsLowDensity lam) {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1)
    (corner : Point3) {r : ℝ} (hr : 0 < r) :
    let Ehit := { e ∈ P.graph.edgeSet |
      r ≤ objectSize3 (P.edgeTrough e eps) ∧ (P.edgeTrough e eps ∩ AxisCube3 corner r).Nonempty }
    Ehit.Finite ∧ Ehit.ncard ≤ lam * (Nat.ceil (392 / eps) + 1) ^ 2 := by
  set zMinPos := max (corner 2) 0
  have hzMin_nn : 0 ≤ zMinPos := le_max_right _ _
  set h : Point2 := mkPt2 (corner 0 + r / 2) (corner 1 + r / 2)
  set R : ℝ := 5 * r + 4 * zMinPos
  have hR : 0 < R := by linarith
  set ρ : ℝ := R * eps / 98
  have hρ : 0 < ρ := by positivity
  have ⟨hfin_ball, hnc_ball⟩ :=
    edges_intersecting_closedBall_finite_and_ncard_le P hld h hR hρ
  have hrat : 4 * R / ρ = 392 / eps := by
    dsimp only [ρ]; field_simp [hR.ne', h0.ne']; ring
  rw [hrat] at hnc_ball
  intro Ehit
  have hsub : Ehit ⊆ { e ∈ P.graph.edgeSet |
      ρ ≤ P.edgeLength e ∧ (P.edgeSegment e ∩ Metric.closedBall h R).Nonempty } := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rcases he with ⟨heE, hsz, p, hpT, hpC⟩
      rw [P.edgeTrough_mk] at hsz hpT
      rw [mem_trough_iff] at hpT
      rw [mem_axisCube3_iff] at hpC
      have hpz_nn : 0 ≤ p 2 := by
        linarith [distPointToSegment_nonneg (projXY p) (P.pos u) (P.pos v), hpT.1]
      have hpz_ge : zMinPos ≤ p 2 := max_le (hpC 2).1 hpz_nn
      have hpz_le : p 2 ≤ zMinPos + r := by linarith [(hpC 2).2, le_max_left (corner 2) 0]
      have hsz_le : objectSize3 (trough (P.pos u) (P.pos v) eps) ≤
          18 * dist (P.pos u) (P.pos v) / eps := objectSize3_trough_le (P.pos u) (P.pos v) h0 h1
      have hr_le : r ≤ 18 * dist (P.pos u) (P.pos v) / eps := le_trans hsz hsz_le
      have hz_le : zMinPos ≤ 2 * dist (P.pos u) (P.pos v) / eps := by
        have h4 : 4 * (2 * dist (P.pos u) (P.pos v) / eps) =
            8 * dist (P.pos u) (P.pos v) / eps := by ring
        linarith [hpT.2]
      have hR_le : R ≤ 98 * dist (P.pos u) (P.pos v) / eps := by
        have h98 : 5 * (18 * dist (P.pos u) (P.pos v) / eps) +
            4 * (2 * dist (P.pos u) (P.pos v) / eps) =
            98 * dist (P.pos u) (P.pos v) / eps := by ring
        dsimp only [R]; linarith
      have hlen_ge : ρ ≤ P.edgeLength s(u, v) := by
        rw [P.edgeLength_mk]
        dsimp only [ρ]
        have h1' : R * eps ≤ 98 * dist (P.pos u) (P.pos v) := by
          have := (le_div_iff₀ h0).mp hR_le; linarith
        linarith
      obtain ⟨x, hxSeg, hxe⟩ := exists_mem_segment_dist_eq (projXY p) (P.pos u) (P.pos v)
      have hhp : dist h (projXY p) ≤ r := by
        have h0' : |h 0 - projXY p 0| ≤ r / 2 := by
          simp only [h, mkPt2_apply_zero, projXY_apply_zero]
          rw [abs_le]; constructor <;> linarith [(hpC 0).1, (hpC 0).2]
        have h1' : |h 1 - projXY p 1| ≤ r / 2 := by
          simp only [h, mkPt2_apply_one, projXY_apply_one]
          rw [abs_le]; constructor <;> linarith [(hpC 1).1, (hpC 1).2]
        exact le_trans (dist_point2_le_abs_add h (projXY p)) (by linarith)
      have hhx : dist x h ≤ R := by
        rw [dist_comm]
        calc dist h x
            ≤ dist h (projXY p) + dist (projXY p) x := dist_triangle _ _ _
          _ ≤ r + 4 * p 2 := by linarith [hxe, hpT.1]
          _ ≤ R := by dsimp only [R]; linarith
      exact ⟨heE, hlen_ge, x, by rw [P.edgeSegment_mk]; exact hxSeg, Metric.mem_closedBall.mpr hhx⟩
  exact ⟨hfin_ball.subset hsub, le_trans (Set.ncard_le_ncard hsub hfin_ball) hnc_ball⟩

/-- **Lemma 20 (`lem:trough_ld`, `main.tex:982-1024`)**: For any `λ`-low-density geometric graph `P`
and `0 < ε ≤ 1`, the set of all edge troughs `{ trough(e, ε) | e ∈ E }` is `k`-low density in `ℝ³`
with `k ≤ 160000 · λ / ε²`. -/
theorem lemma_trough_ld {V : Type*} (P : GeometricGraph V)
    {lam : ℕ} (hld : P.IsLowDensity lam) {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1) :
    ∃ k : ℕ, (k : ℝ) ≤ 160000 * (lam : ℝ) / eps ^ 2 ∧
      IsLowDensity3D { A : Set Point3 | ∃ e ∈ P.graph.edgeSet, A = P.edgeTrough e eps } k := by
  refine ⟨lam * (Nat.ceil (392 / eps) + 1) ^ 2, ?_, ?_⟩
  · have hceil : (Nat.ceil (392 / eps) : ℝ) < 392 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / eps := (one_le_div h0).mpr h1
    have hsum : ((Nat.ceil (392 / eps) + 1 : ℕ) : ℝ) ≤ 394 / eps := by
      have hring : 392 / eps + 2 * (1 / eps) = 394 / eps := by ring
      push_cast; linarith
    have hsq : (((Nat.ceil (392 / eps) + 1 : ℕ) : ℝ)) ^ 2 ≤ (394 / eps) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 2
    have hcast : ((lam * (Nat.ceil (392 / eps) + 1) ^ 2 : ℕ) : ℝ) =
        (lam : ℝ) * (((Nat.ceil (392 / eps) + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; ring
    rw [hcast]
    have hle : (lam : ℝ) * (394 / eps) ^ 2 ≤ 160000 * (lam : ℝ) / eps ^ 2 := by
      have hnn : (0 : ℝ) ≤ (lam : ℝ) / eps ^ 2 := by positivity
      have heq : (lam : ℝ) * (394 / eps) ^ 2 = 155236 * ((lam : ℝ) / eps ^ 2) := by ring
      have heq2 : 160000 * (lam : ℝ) / eps ^ 2 = 160000 * ((lam : ℝ) / eps ^ 2) := by ring
      rw [heq, heq2]; linarith
    exact le_trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)) hle
  · rw [isLowDensity3D_iff]
    intro corner r hr
    have ⟨hfinE, hncE⟩ :=
      edges_trough_intersecting_cube_finite_and_ncard_le P hld h0 h1 corner hr
    set Ehit := { e ∈ P.graph.edgeSet |
      r ≤ objectSize3 (P.edgeTrough e eps) ∧ (P.edgeTrough e eps ∩ AxisCube3 corner r).Nonempty }
    set Ohit := { A ∈ { A : Set Point3 | ∃ e ∈ P.graph.edgeSet, A = P.edgeTrough e eps } |
      r ≤ objectSize3 A ∧ (A ∩ AxisCube3 corner r).Nonempty }
    have hsub : Ohit ⊆ (fun e ↦ P.edgeTrough e eps) '' Ehit := by
      rintro A ⟨⟨e, heE, rfl⟩, hsz, hne⟩
      exact ⟨e, ⟨heE, hsz, hne⟩, rfl⟩
    have hfinImg : ((fun e ↦ P.edgeTrough e eps) '' Ehit).Finite := hfinE.image _
    refine ⟨hfinImg.subset hsub, ?_⟩
    exact le_trans (Set.ncard_le_ncard hsub hfinImg)
      (le_trans (Set.ncard_image_le hfinE) hncE)

/-! ### Lemma 21 (`lem:ld_ds`): 3D trough point-location data structure -/

/-- Closed axis-parallel cube in `ℝ³` corresponding to a 3D dyadic box `B`. -/
noncomputable def DyadicBox.toCube3 (B : DyadicBox 3) : Set Point3 :=
  AxisCube3 (WithLp.toLp 2 fun i ↦ (B.coord i : ℝ) * B.side) B.side

theorem DyadicBox.mem_toCube3_of_mem {B : DyadicBox 3} {x : Point3} (hx : B.mem x) :
    x ∈ B.toCube3 := by
  rw [DyadicBox.toCube3, mem_axisCube3_iff]
  intro i
  rcases DyadicBox.mem_iff.mp hx i with ⟨hlo, hhi⟩
  simp only [Int.cast_add, Int.cast_one] at hhi
  exact ⟨hlo, by linarith⟩

/-- Canonical 3D dyadic cover (`≤ 8` boxes) of the enclosing cube of `P.edgeTrough e eps`. -/
noncomputable def edgeTroughCover {V : Type*} (P : GeometricGraph V) (eps : ℝ) (e : Sym2 V) :
    Finset (DyadicBox 3) := by
  classical
  exact if he : e ∈ P.graph.edgeSet then
    have hex : ∃ p : V × V, s(p.1, p.2) = e := by
      induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl⟩
    let uv := Classical.choose hex
    DyadicBox.canonicalCover (troughCenter (P.pos uv.1) (P.pos uv.2) eps)
      (9 * P.edgeLength e / eps)
  else ∅

theorem card_edgeTroughCover_le {V : Type*} (P : GeometricGraph V) (eps : ℝ) (e : Sym2 V) :
    (edgeTroughCover P eps e).card ≤ 8 := by
  classical
  unfold edgeTroughCover
  split_ifs
  · exact le_trans (DyadicBox.card_canonicalCover_le _ _) (by norm_num)
  · simp

theorem mem_edgeTroughCover_of_mem_trough {V : Type*} (P : GeometricGraph V)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1) {e : Sym2 V} (he : e ∈ P.graph.edgeSet)
    {p : Point3} (hp : p ∈ P.edgeTrough e eps) :
    ∃ B ∈ edgeTroughCover P eps e, B.mem p := by
  classical
  have hex : ∃ q : V × V, s(q.1, q.2) = e := by
    induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl⟩
  set uv := Classical.choose hex
  have huv : s(uv.1, uv.2) = e := Classical.choose_spec hex
  have hadj : P.graph.Adj uv.1 uv.2 := by rw [← huv] at he; exact he
  have hlen_eq : P.edgeLength e = dist (P.pos uv.1) (P.pos uv.2) := by
    rw [← huv, P.edgeLength_mk]
  have hlen_pos : 0 < P.edgeLength e := by rw [← huv]; exact P.edgeLength_pos hadj
  have hp' : p ∈ trough (P.pos uv.1) (P.pos uv.2) eps := by
    rw [← huv, P.edgeTrough_mk] at hp; exact hp
  have hrad_pos : 0 < 9 * P.edgeLength e / eps := by positivity
  obtain ⟨B, hB, hBp⟩ := DyadicBox.mem_canonicalCover_of_linf hrad_pos fun i ↦ by
    rw [hlen_eq]; exact trough_linf_le h0 h1 hp' i
  exact ⟨B, by simp only [edgeTroughCover, he, ↓reduceDIte]; exact hB, hBp⟩

theorem side_le_three_mul_objectSize3_of_mem_edgeTroughCover {V : Type*} (P : GeometricGraph V)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1) {e : Sym2 V} (he : e ∈ P.graph.edgeSet)
    {B : DyadicBox 3} (hB : B ∈ edgeTroughCover P eps e) :
    B.side ≤ 3 * objectSize3 (P.edgeTrough e eps) := by
  classical
  have hex : ∃ q : V × V, s(q.1, q.2) = e := by
    induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl⟩
  set uv := Classical.choose hex
  have huv : s(uv.1, uv.2) = e := Classical.choose_spec hex
  have hadj : P.graph.Adj uv.1 uv.2 := by rw [← huv] at he; exact he
  have hlen_eq : P.edgeLength e = dist (P.pos uv.1) (P.pos uv.2) := by
    rw [← huv, P.edgeLength_mk]
  have hlen_pos : 0 < P.edgeLength e := by rw [← huv]; exact P.edgeLength_pos hadj
  have hrad_pos : 0 < 9 * P.edgeLength e / eps := by positivity
  simp only [edgeTroughCover, he, ↓reduceDIte] at hB
  have hside := (DyadicBox.canonicalCover_side hrad_pos hB).2
  have hge : 16 * P.edgeLength e / eps ≤ objectSize3 (P.edgeTrough e eps) := by
    rw [← huv, P.edgeTrough_mk, P.edgeLength_mk]
    exact objectSize3_trough_ge (P.pos uv.1) (P.pos uv.2) h0 h1
  have hnn : 0 ≤ P.edgeLength e / eps := by positivity
  have h1' : 4 * (9 * P.edgeLength e / eps) = 36 * (P.edgeLength e / eps) := by ring
  have h2' : 16 * P.edgeLength e / eps = 16 * (P.edgeLength e / eps) := by ring
  linarith

/-- Concrete data structure for **Lemma 21 (`lem:ld_ds`, `main.tex:1030-1038`)**:
combines `ClusterDS P t (ε / 4)` for vertex candidates in `S.scale 2` with a 3D compressed
octree centroid point-location index `pl3` over canonical covers of all edge troughs, storing at
each indexed box `B` the `O(λ / ε²)` long-trough edges intersecting `B`. -/
structure LowDensityDS {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (hconn : P.graph.Connected) (t eps : ℝ) where
  /-- Vertex-clustering data structure (`lem:cluster_ds`) at accuracy `ε / 4`. -/
  clusterDS : ClusterDS P t (eps / 4)
  /-- Indexed 3D dyadic boxes covering all edge troughs (`|boxes| ≤ 8 |E|`). -/
  boxes : Finset (DyadicBox 3)
  /-- 3D compressed octree centroid point-location structure over `boxes`. -/
  pl3 : DyadicPointLoc 3
  /-- Edges whose trough covers and intersects a given indexed 3D box (`≤ O(λ / ε²)`). -/
  edgesAt : DyadicBox 3 → Finset (Sym2 V)

namespace LowDensityDS

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V}
  {hconn : P.graph.Connected} {t eps : ℝ}

/-- Total storage size of `LowDensityDS`: `clusterDS.space + pl3.space + ∑ B ∈ boxes, |edgesAt B|`.
-/
noncomputable def space (ds : LowDensityDS P hconn t eps) : ℕ :=
  ds.clusterDS.space + ds.pl3.space + ∑ B ∈ ds.boxes, (ds.edgesAt B).card

/-- Long-edge candidate set returned by 3D trough point location at `(S.center, S.halfSide)`. -/
noncomputable def queryEdges (ds : LowDensityDS P hconn t eps) (S : Square2D) : Finset (Sym2 V) :=
  match ds.pl3.locate (mkPt3 (S.center 0) (S.center 1) S.halfSide) with
  | none => ∅
  | some B => ds.edgesAt B

theorem queryEdges_eq (ds : LowDensityDS P hconn t eps) (S : Square2D) :
    ds.queryEdges S = match ds.pl3.locate (mkPt3 (S.center 0) (S.center 1) S.halfSide) with
      | none => ∅
      | some B => ds.edgesAt B := by rfl

/-- Candidate metric-graph point set `T` returned by `LowDensityDS` for a query square `S`. -/
noncomputable def query (ds : LowDensityDS P hconn t eps) (S : Square2D) :
    Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) := by
  classical
  exact ((ds.clusterDS.query (S.scale 2)).image SimpleGraph.MetricGraph.vertex) ∪
    ((ds.queryEdges S).biUnion fun e ↦ edgeSamples P hconn S.center S.halfSide eps e)

/-- Exact query step count: `ClusterDS` query on `S.scale 2` + 3D point location + edge sampling. -/
noncomputable def querySteps (ds : LowDensityDS P hconn t eps) (S : Square2D) : ℕ :=
  ds.clusterDS.querySteps (S.scale 2) +
    ds.pl3.locateSteps (mkPt3 (S.center 0) (S.center 1) S.halfSide) +
    (ds.queryEdges S).card * (2 * Nat.ceil (2 / eps) + 1)

end LowDensityDS

private theorem card_edgesAt_box_le {V : Type*} [Finite V]
    (P : GeometricGraph V) {lam : ℕ} (hld : P.IsLowDensity lam)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1) (B : DyadicBox 3) :
    ({ e ∈ P.graph.edgeSet |
        (∃ B' ∈ edgeTroughCover P eps e, B.subbox B') ∧
        (P.edgeTrough e eps ∩ B.toCube3).Nonempty }.ncard : ℝ) ≤
      4320000 * (lam : ℝ) / eps ^ 2 := by
  classical
  let _ := Fintype.ofFinite V
  set edgeFin := P.graph.edgeSet.toFinset
  set edgesB := edgeFin.filter fun e ↦
    (∃ B' ∈ edgeTroughCover P eps e, B.subbox B') ∧ (P.edgeTrough e eps ∩ B.toCube3).Nonempty
  have hncard_eq : { e ∈ P.graph.edgeSet |
      (∃ B' ∈ edgeTroughCover P eps e, B.subbox B') ∧
      (P.edgeTrough e eps ∩ B.toCube3).Nonempty }.ncard = edgesB.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext e
    simp [edgesB, edgeFin]
  rw [hncard_eq]
  set s := B.side / 3
  have hs_pos : 0 < s := by have := B.side_pos; positivity
  let subCorner : Fin 3 × Fin 3 × Fin 3 → Point3 := fun ijk ↦
    mkPt3 ((B.coord 0 : ℝ) * B.side + (ijk.1.1 : ℝ) * s)
          ((B.coord 1 : ℝ) * B.side + (ijk.2.1.1 : ℝ) * s)
          ((B.coord 2 : ℝ) * B.side + (ijk.2.2.1 : ℝ) * s)
  let subHit : Fin 3 × Fin 3 × Fin 3 → Set (Sym2 V) := fun ijk ↦
    { e ∈ P.graph.edgeSet |
      s ≤ objectSize3 (P.edgeTrough e eps) ∧
        (P.edgeTrough e eps ∩ AxisCube3 (subCorner ijk) s).Nonempty }
  have hsubHit : ∀ ijk, (subHit ijk).Finite ∧
      (subHit ijk).ncard ≤ lam * (Nat.ceil (392 / eps) + 1) ^ 2 :=
    fun ijk ↦ edges_trough_intersecting_cube_finite_and_ncard_le P hld h0 h1
      (subCorner ijk) hs_pos
  have hcover : ∀ x ∈ B.toCube3,
      ∃ ijk : Fin 3 × Fin 3 × Fin 3, x ∈ AxisCube3 (subCorner ijk) s := by
    intro x hx
    rw [DyadicBox.toCube3, mem_axisCube3_iff] at hx
    have hcoord : ∀ idx : Fin 3, ∃ k : Fin 3,
        (B.coord idx : ℝ) * B.side + (k.1 : ℝ) * s ≤ x idx ∧
        x idx ≤ (B.coord idx : ℝ) * B.side + (k.1 : ℝ) * s + s := by
      intro idx
      rcases hx idx with ⟨hlo, hhi⟩
      change (B.coord idx : ℝ) * B.side ≤ x idx at hlo
      change x idx ≤ (B.coord idx : ℝ) * B.side + B.side at hhi
      by_cases h1' : x idx ≤ (B.coord idx : ℝ) * B.side + s
      · exact ⟨⟨0, by norm_num⟩, by simp; linarith, by simp; linarith⟩
      · by_cases h2' : x idx ≤ (B.coord idx : ℝ) * B.side + 2 * s
        · exact ⟨⟨1, by norm_num⟩, by simp; linarith, by simp; linarith⟩
        · exact ⟨⟨2, by norm_num⟩, by simp; linarith, by simp; dsimp only [s]; linarith⟩
    obtain ⟨k0, hk0⟩ := hcoord 0
    obtain ⟨k1, hk1⟩ := hcoord 1
    obtain ⟨k2, hk2⟩ := hcoord 2
    refine ⟨(k0, k1, k2), ?_⟩
    rw [mem_axisCube3_iff]
    intro idx
    fin_cases idx
    · simpa [subCorner] using hk0
    · simpa [subCorner] using hk1
    · simpa [subCorner] using hk2
  have hsub_u : (edgesB : Set (Sym2 V)) ⊆ ⋃ ijk : Fin 3 × Fin 3 × Fin 3, subHit ijk := by
    intro e he
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heF, ⟨B', hB'cov, hBB'⟩, x, hxT, hxB⟩
    have heE : e ∈ P.graph.edgeSet := Set.mem_toFinset.mp heF
    have hside_le : B.side ≤ B'.side := by
      rw [DyadicBox.side_eq, DyadicBox.side_eq]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (DyadicBox.subbox_scale_le hBB')
    have hsz_ge : s ≤ objectSize3 (P.edgeTrough e eps) := by
      have h3 := side_le_three_mul_objectSize3_of_mem_edgeTroughCover P h0 h1 heE hB'cov
      dsimp only [s]; linarith
    obtain ⟨ijk, hijk⟩ := hcover x hxB
    exact Set.mem_iUnion.mpr ⟨ijk, heE, hsz_ge, x, hxT, hijk⟩
  have hnat : edgesB.card ≤ 27 * (lam * (Nat.ceil (392 / eps) + 1) ^ 2) := by
    let Ufin : Finset (Sym2 V) :=
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).biUnion fun ijk ↦ (hsubHit ijk).1.toFinset
    have hsubF : edgesB ⊆ Ufin := by
      intro e he
      obtain ⟨ijk, hijk⟩ := Set.mem_iUnion.mp (hsub_u (Finset.mem_coe.mpr he))
      exact Finset.mem_biUnion.mpr ⟨ijk, Finset.mem_univ _, (hsubHit ijk).1.mem_toFinset.mpr hijk⟩
    calc edgesB.card
        ≤ Ufin.card := Finset.card_le_card hsubF
      _ ≤ ∑ ijk : Fin 3 × Fin 3 × Fin 3, (hsubHit ijk).1.toFinset.card := Finset.card_biUnion_le
      _ = ∑ ijk : Fin 3 × Fin 3 × Fin 3, (subHit ijk).ncard :=
          Finset.sum_congr rfl fun ijk _ ↦ (Set.ncard_eq_toFinset_card _ (hsubHit ijk).1).symm
      _ ≤ ∑ _ijk : Fin 3 × Fin 3 × Fin 3, lam * (Nat.ceil (392 / eps) + 1) ^ 2 :=
          Finset.sum_le_sum fun ijk _ ↦ (hsubHit ijk).2
      _ = 27 * (lam * (Nat.ceil (392 / eps) + 1) ^ 2) := by simp
  have hceil : (Nat.ceil (392 / eps) : ℝ) < 392 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1_le : (1 : ℝ) ≤ 1 / eps := (one_le_div h0).mpr h1
  have hsum : ((Nat.ceil (392 / eps) + 1 : ℕ) : ℝ) ≤ 394 / eps := by
    have hring : 392 / eps + 2 * (1 / eps) = 394 / eps := by ring
    push_cast; linarith
  have hsq : (((Nat.ceil (392 / eps) + 1 : ℕ) : ℝ)) ^ 2 ≤ (394 / eps) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 2
  have hR : (edgesB.card : ℝ) ≤
      27 * ((lam : ℝ) * (((Nat.ceil (392 / eps) + 1 : ℕ) : ℝ)) ^ 2) := by
    exact_mod_cast hnat
  have hnn : (0 : ℝ) ≤ (lam : ℝ) / eps ^ 2 := by positivity
  calc (edgesB.card : ℝ)
      ≤ 27 * ((lam : ℝ) * (394 / eps) ^ 2) :=
        le_trans hR (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)) (by norm_num))
    _ = 4191372 * ((lam : ℝ) / eps ^ 2) := by ring
    _ ≤ 4320000 * ((lam : ℝ) / eps ^ 2) := by linarith
    _ = 4320000 * (lam : ℝ) / eps ^ 2 := by ring

/-- **Lemma 21 (`lem:ld_ds`, `main.tex:1030-1038`)**: Given a finite `λ`-low-density `t`-spanner
`P` (`t ≥ 1`) and `0 < ε ≤ 1`, there exists a `LowDensityDS` using `O(n · (λ / ε² + 1))` space
that answers every query square `S` of side length `2r` (`r > 0`) in
`O(log n + (t / ε)² + λ / ε³)` steps, returning a metric-graph candidate set `T` of size
`O((t / ε)² + λ / ε³)` covering every point of `F ∩ S` within graph distance `εr`. -/
theorem lemma_ld_ds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : GeometricGraph V) {lam : ℕ} (hld : P.IsLowDensity lam)
    {t : ℝ} (hspan : P.IsSpanner t) (ht : 1 ≤ t)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1) :
    let hconn := hspan.connected
    ∃ ds : LowDensityDS P hconn t eps,
      (∀ S : Square2D, 0 < S.halfSide →
        ((ds.query S).card : ℝ) ≤ 1312 * (t / eps) ^ 2 + 30240000 * (lam : ℝ) / eps ^ 3 ∧
        ((ds.queryEdges S).card : ℝ) ≤ 4320000 * (lam : ℝ) / eps ^ 2 ∧
        (∀ p : SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
          P.embed hconn p ∈ S.toSet → ∃ z ∈ ds.query S, dist p z ≤ eps * S.halfSide) ∧
        (∀ e ∈ P.graph.edgeSet, eps * S.halfSide ≤ P.edgeLength e →
          (P.edgeSegment e ∩ S.toSet).Nonempty → e ∈ ds.queryEdges S) ∧
        (ds.querySteps S : ℝ) ≤
          40 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) +
            650000 * (t / eps) ^ 2 + 30240000 * (lam : ℝ) / eps ^ 3) ∧
      (ds.space : ℝ) ≤ 35 * 10 ^ 6 * (P.complexity : ℝ) * ((lam : ℝ) / eps ^ 2 + 1) + 30 ∧
      (∀ B ∈ ds.boxes, ∀ e ∈ ds.edgesAt B, e ∈ P.graph.edgeSet) ∧
      ds.boxes.card ≤ 8 * P.complexity ∧
      (∀ x : Point3, ds.pl3.locateSteps x ≤ 9 * (Nat.log 2 (16 * P.complexity + 1) + 1)) ∧
      ds.pl3 = DyadicPointLoc.build ds.boxes ∧
      (∀ S : Square2D, 0 < S.halfSide →
        ds.clusterDS.query S = gonzalezCandidateSet P (eps / 4) S) ∧
      (∀ v : V, ds.clusterDS.boxLoc.locate (P.pos v) =
          some (DyadicBox.cellAt ds.clusterDS.leafScale (P.pos v)) ∧
        ds.clusterDS.minRankVert (DyadicBox.cellAt ds.clusterDS.leafScale (P.pos v)) = some v) ∧
      (∀ x : Point2, ds.clusterDS.boxLoc.locateSteps x ≤
        5 * (Nat.log 2 (4 * Fintype.card V + 9) + 1)) ∧
      (∀ B : DyadicBox 2, ∀ v : V, ds.clusterDS.minRankVert B = some v → B.mem (P.pos v)) ∧
      ds.clusterDS.radii = gonzalezRadius P := by
  classical
  have hconn := hspan.connected
  have h04 : 0 < eps / 4 := by positivity
  have h14 : eps / 4 ≤ 1 := by linarith
  obtain ⟨clusDS, hclus_q, hclus_sp, hclus_loc, hclus_locSt, hclus_minMem, hclus_rad⟩ :=
    lemma_cluster_ds P hspan ht h04 h14
  let edgeFin : Finset (Sym2 V) := P.graph.edgeSet.toFinset
  let F3 : Finset (DyadicBox 3) := edgeFin.biUnion fun e ↦ edgeTroughCover P eps e
  let pl3 : DyadicPointLoc 3 := DyadicPointLoc.build F3
  have ⟨hpl3_sp, hpl3_locSt, hpl3_loc, _, _⟩ := DyadicPointLoc.build_spec F3
  let edgesAt : DyadicBox 3 → Finset (Sym2 V) := fun B ↦
    edgeFin.filter fun e ↦
      (∃ B' ∈ edgeTroughCover P eps e, B.subbox B') ∧ (P.edgeTrough e eps ∩ B.toCube3).Nonempty
  let ds : LowDensityDS P hconn t eps :=
    { clusterDS := clusDS, boxes := F3, pl3 := pl3, edgesAt := edgesAt }
  have hF3_card : F3.card ≤ 8 * P.complexity := by
    have hE_le : edgeFin.card ≤ P.complexity := by
      rw [GeometricGraph.complexity_eq, Set.ncard_eq_toFinset_card']
      dsimp only [edgeFin]; omega
    calc F3.card
        ≤ ∑ e ∈ edgeFin, (edgeTroughCover P eps e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ edgeFin, 8 := Finset.sum_le_sum fun e _ ↦ card_edgeTroughCover_le P eps e
      _ = 8 * edgeFin.card := by simp [mul_comm]
      _ ≤ 8 * P.complexity := Nat.mul_le_mul_left 8 hE_le
  have hedgesAt_card : ∀ B : DyadicBox 3,
      ((edgesAt B).card : ℝ) ≤ 4320000 * (lam : ℝ) / eps ^ 2 := by
    intro B
    have hEq : (edgesAt B).card = { e ∈ P.graph.edgeSet |
        (∃ B' ∈ edgeTroughCover P eps e, B.subbox B') ∧
        (P.edgeTrough e eps ∩ B.toCube3).Nonempty }.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext e
      simp [edgesAt, edgeFin]
    rw [hEq]
    exact card_edgesAt_box_le P hld h0 h1 B
  -- Helper bounds on `P.complexity` and `Fintype.card V`
  have hcard_le_comp : Fintype.card V ≤ P.complexity := by
    rw [GeometricGraph.complexity_eq]; omega
  have hpl3_st_le : ∀ x : Point3,
      ds.pl3.locateSteps x ≤ 9 * (Nat.log 2 (16 * P.complexity + 1) + 1) := by
    intro x
    have h1' := hpl3_locSt x
    have h9 : 2 ^ 3 + 1 = 9 := by norm_num
    rw [h9] at h1'
    have hlog : Nat.log 2 (2 * F3.card + 1) ≤ Nat.log 2 (16 * P.complexity + 1) :=
      Nat.log_mono_right (by omega)
    exact le_trans h1' (Nat.mul_le_mul_left 9 (by omega))
  -- Space bound
  have hspace_le : (ds.space : ℝ) ≤
      35 * 10 ^ 6 * (P.complexity : ℝ) * ((lam : ℝ) / eps ^ 2 + 1) + 30 := by
    have hsum_edges : (∑ B ∈ F3, ((edgesAt B).card : ℝ)) ≤
        8 * (P.complexity : ℝ) * (4320000 * (lam : ℝ) / eps ^ 2) := by
      calc ∑ B ∈ F3, ((edgesAt B).card : ℝ)
          ≤ ∑ _B ∈ F3, (4320000 * (lam : ℝ) / eps ^ 2) :=
            Finset.sum_le_sum fun B _ ↦ hedgesAt_card B
        _ = (F3.card : ℝ) * (4320000 * (lam : ℝ) / eps ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * (P.complexity : ℝ)) * (4320000 * (lam : ℝ) / eps ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hF3_card) (by positivity)
    have hpl3_sp' : pl3.space ≤ 16 * P.complexity + 8 := by
      have h8 : 2 ^ 3 = 8 := by norm_num
      have h1' : pl3.space ≤ 2 * F3.card + 8 := h8 ▸ hpl3_sp
      omega
    have hclus_sp' : clusDS.space ≤ 10 * P.complexity + 20 := by omega
    have hcast : (ds.space : ℝ) = (clusDS.space : ℝ) + (pl3.space : ℝ) +
        ∑ B ∈ F3, ((edgesAt B).card : ℝ) := by
      unfold LowDensityDS.space; dsimp only [ds]; push_cast; rfl
    rw [hcast]
    have hclusR : (clusDS.space : ℝ) ≤ 10 * (P.complexity : ℝ) + 20 := by exact_mod_cast hclus_sp'
    have hpl3R : (pl3.space : ℝ) ≤ 16 * (P.complexity : ℝ) + 8 := by exact_mod_cast hpl3_sp'
    have hnn_c : (0 : ℝ) ≤ (P.complexity : ℝ) := Nat.cast_nonneg _
    have hnn_l : (0 : ℝ) ≤ (lam : ℝ) / eps ^ 2 := by positivity
    have hprod_eq : 8 * (P.complexity : ℝ) * (4320000 * (lam : ℝ) / eps ^ 2) =
        34560000 * ((P.complexity : ℝ) * ((lam : ℝ) / eps ^ 2)) := by ring
    have hrhs_eq : 35 * 10 ^ 6 * (P.complexity : ℝ) * ((lam : ℝ) / eps ^ 2 + 1) + 30 =
        35000000 * ((P.complexity : ℝ) * ((lam : ℝ) / eps ^ 2)) +
          35000000 * (P.complexity : ℝ) + 30 := by ring
    rw [hrhs_eq]
    nlinarith
  refine ⟨ds, ?_, hspace_le, fun B _ e he ↦ Set.mem_toFinset.mp (Finset.mem_filter.mp he).1,
    hF3_card, hpl3_st_le, rfl, fun S hr ↦ (hclus_q S hr).1, hclus_loc, hclus_locSt, hclus_minMem,
    hclus_rad⟩
  -- Query correctness, cardinality, and step count for every square `S`
  intro S hr
  set r := S.halfSide
  have hr2 : 0 < (S.scale 2).halfSide := by
    rw [Square2D.scale_halfSide]; positivity
  have ⟨_, hclus_card, hclus_cov, hclus_steps⟩ := hclus_q (S.scale 2) hr2
  have hqE_card : ((ds.queryEdges S).card : ℝ) ≤ 4320000 * (lam : ℝ) / eps ^ 2 := by
    unfold LowDensityDS.queryEdges
    cases pl3.locate (mkPt3 (S.center 0) (S.center 1) r) with
    | none => simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
    | some B => exact hedgesAt_card B
  have hlong_mem : ∀ e ∈ P.graph.edgeSet, eps * r ≤ P.edgeLength e →
      (P.edgeSegment e ∩ S.toSet).Nonempty → e ∈ ds.queryEdges S := by
    intro e heE hlen ⟨x, hxSeg, hxS⟩
    set q3 := mkPt3 (S.center 0) (S.center 1) r
    have hq3_trough : q3 ∈ P.edgeTrough e eps := by
      induction e using Sym2.ind with
      | _ u v =>
        rw [P.edgeTrough_mk, mem_trough_iff]
        rw [P.edgeLength_mk] at hlen
        rw [P.edgeSegment_mk] at hxSeg
        rw [Square2D.mem_toSet_iff] at hxS
        have hd_cx : dist S.center x ≤ 2 * r := by
          have h1' := dist_point2_le_abs_add S.center x
          rw [abs_sub_comm (S.center 0), abs_sub_comm (S.center 1)] at h1'
          linarith [hxS.1, hxS.2]
        refine ⟨?_, ?_⟩
        · calc distPointToSegment (projXY q3) (P.pos u) (P.pos v)
              = distPointToSegment S.center (P.pos u) (P.pos v) := by
                congr 1; ext i; fin_cases i <;> simp [q3]
            _ ≤ dist S.center x := distPointToSegment_le hxSeg
            _ ≤ 2 * r := hd_cx
            _ ≤ 4 * q3 2 := by simp [q3]; linarith
        · simp only [q3, mkPt3_apply_two]
          have h1' : 4 * (eps * r) ≤ 4 * dist (P.pos u) (P.pos v) := by linarith
          have h2' : 4 * r ≤ 4 * dist (P.pos u) (P.pos v) / eps :=
            (le_div_iff₀ h0).mpr (by linarith)
          have hnn : 0 ≤ dist (P.pos u) (P.pos v) / eps := by positivity
          have h4 : 4 * dist (P.pos u) (P.pos v) / eps = 4 * (dist (P.pos u) (P.pos v) / eps) := by
            ring
          have h8 : 8 * dist (P.pos u) (P.pos v) / eps = 8 * (dist (P.pos u) (P.pos v) / eps) := by
            ring
          linarith
    obtain ⟨B', hB'cov, hB'q3⟩ := mem_edgeTroughCover_of_mem_trough P h0 h1 heE hq3_trough
    have hB'_F3 : B' ∈ F3 := Finset.mem_biUnion.mpr ⟨e, Set.mem_toFinset.mpr heE, hB'cov⟩
    have hloc := hpl3_loc q3
    unfold LowDensityDS.queryEdges
    dsimp only [ds]
    cases hres : pl3.locate q3 with
    | none =>
      rw [hres, DyadicTree.isDeepestIn_none_iff] at hloc
      exact absurd hB'q3 (hloc B' hB'_F3)
    | some B₀ =>
      rw [hres, DyadicTree.isDeepestIn_some_iff] at hloc
      rcases hloc with ⟨_, hB₀q3, hB₀min⟩
      have hsc_le : B₀.scale ≤ B'.scale := hB₀min B' hB'_F3 hB'q3
      have hsub : B₀.subbox B' :=
        DyadicBox.subbox_iff.mpr ⟨hsc_le, DyadicBox.parent_eq_of_mem hsc_le hB₀q3 hB'q3⟩
      exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr heE, ⟨B', hB'cov, hsub⟩,
        q3, hq3_trough, DyadicBox.mem_toCube3_of_mem hB₀q3⟩
  have hN_R : ((2 * Nat.ceil (2 / eps) + 1 : ℕ) : ℝ) ≤ 7 / eps := by
    have hceil : (Nat.ceil (2 / eps) : ℝ) < 2 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / eps := (one_le_div h0).mpr h1
    have hring : 2 * (2 / eps) + 3 * (1 / eps) = 7 / eps := by ring
    push_cast; linarith
  have hprod_E : ((ds.queryEdges S).card : ℝ) * ((2 * Nat.ceil (2 / eps) + 1 : ℕ) : ℝ) ≤
      30240000 * (lam : ℝ) / eps ^ 3 := by
    calc ((ds.queryEdges S).card : ℝ) * ((2 * Nat.ceil (2 / eps) + 1 : ℕ) : ℝ)
        ≤ (4320000 * (lam : ℝ) / eps ^ 2) * (7 / eps) :=
          mul_le_mul hqE_card hN_R (Nat.cast_nonneg _) (by positivity)
      _ = 30240000 * (lam : ℝ) / eps ^ 3 := by ring
  refine ⟨?_, hqE_card, ?_, hlong_mem, ?_⟩
  · -- Candidate cardinality
    have hnat : (ds.query S).card ≤
        (clusDS.query (S.scale 2)).card +
          (ds.queryEdges S).card * (2 * Nat.ceil (2 / eps) + 1) := by
      unfold LowDensityDS.query
      refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le ?_)
      calc ((ds.queryEdges S).biUnion fun e ↦ edgeSamples P hconn S.center r eps e).card
          ≤ ∑ e ∈ ds.queryEdges S, (edgeSamples P hconn S.center r eps e).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ ds.queryEdges S, (2 * Nat.ceil (2 / eps) + 1) :=
            Finset.sum_le_sum fun e _ ↦ card_edgeSamples_le P hconn S.center r eps e
        _ = (ds.queryEdges S).card * (2 * Nat.ceil (2 / eps) + 1) := by simp
    have hR : ((ds.query S).card : ℝ) ≤ ((clusDS.query (S.scale 2)).card : ℝ) +
        ((ds.queryEdges S).card : ℝ) * ((2 * Nat.ceil (2 / eps) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have heq : 82 * (t / (eps / 4)) ^ 2 = 1312 * (t / eps) ^ 2 := by ring
    linarith
  · -- Metric-graph coverage
    intro p hpS
    have hvert_cov : ∀ v : V, P.pos v ∈ (S.scale 2).toSet →
        ∃ z ∈ ds.query S, dist (SimpleGraph.MetricGraph.vertex v :
          SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) z ≤ (eps / 2) * r := by
      intro v hv
      obtain ⟨z₀, hz₀, hdz⟩ := hclus_cov v hv
      refine ⟨SimpleGraph.MetricGraph.vertex z₀, ?_, ?_⟩
      · unfold LowDensityDS.query
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩)
      · have hw : (P.toWeightedGraph hconn).weight = P.edgeLength :=
          funext (P.toWeightedGraph_weight hconn)
        rw [SimpleGraph.MetricGraph.dist_vertex, GeometricGraph.toWeightedGraph_graph, hw]
        have hvd : SimpleGraph.vertexDist P.graph P.edgeLength v z₀ ≤ P.vertexDist v z₀ := by
          obtain ⟨π, -, hπ⟩ := P.exists_isPath_walkLength_eq_vertexDist (hconn v z₀)
          rw [← hπ, walkLength_eq_simpleGraph]
          exact SimpleGraph.vertexDist_le (fun _ _ _ ↦ P.edgeLength_nonneg _) π
        simp only [Square2D.scale_halfSide] at hdz
        linarith
    induction p using SimpleGraph.MetricGraph.ind_simple with
    | vertex v =>
      rw [P.embed_vertex] at hpS
      have hv2 : P.pos v ∈ (S.scale 2).toSet := by
        rw [Square2D.mem_toSet_iff] at hpS ⊢
        simp only [Square2D.scale_center, Square2D.scale_halfSide]
        exact ⟨by linarith [hpS.1], by linarith [hpS.2]⟩
      obtain ⟨z, hz, hdz⟩ := hvert_cov v hv2
      exact ⟨z, hz, by nlinarith⟩
    | edgePoint d s =>
      set e := d.edge
      by_cases hlong : eps * r ≤ P.edgeLength e
      · have he_qE : e ∈ ds.queryEdges S := hlong_mem e d.adj hlong
          ⟨P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s), by
            rw [P.embed_edgePoint, ← segmentCurve_apply]
            have heq : e = s(d.fst, d.snd) := rfl
            rw [heq, P.edgeSegment_mk]; exact segmentCurve_mem_segment _ _ _, hpS⟩
        have hdist_c : dist S.center (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s)) ≤
            2 * r := by
          rw [Square2D.mem_toSet_iff] at hpS
          have h1' := dist_point2_le_abs_add S.center
            (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s))
          rw [abs_sub_comm (S.center 0), abs_sub_comm (S.center 1)] at h1'
          linarith [hpS.1, hpS.2]
        obtain ⟨z, hz, hdz⟩ := exists_edgeSamples_dist_le P hconn S.center hr h0 hlong hdist_c
        exact ⟨z, (by unfold LowDensityDS.query
                      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he_qE, hz⟩)), hdz⟩
      · push Not at hlong
        have hwt : (P.toWeightedGraph hconn).weight d.edge = P.edgeLength e := by
          rw [GeometricGraph.toWeightedGraph_weight]
        have hnear_vert : ∃ v : V, P.pos v ∈ (S.scale 2).toSet ∧
            dist (SimpleGraph.MetricGraph.edgePoint d s)
              (SimpleGraph.MetricGraph.vertex v :
                SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) ≤ (eps / 2) * r := by
          rcases le_total (s : ℝ) (1 / 2) with hs | hs
          · refine ⟨d.fst, ?_, ?_⟩
            · have hdp : dist (P.pos d.fst) (P.embed hconn
                  (SimpleGraph.MetricGraph.edgePoint d s)) ≤ r := by
                have h1' : dist (SimpleGraph.MetricGraph.vertex d.fst :
                    SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
                    (SimpleGraph.MetricGraph.edgePoint d s) ≤ (eps / 2) * r := by
                  rw [← SimpleGraph.MetricGraph.edgePoint_zero d]
                  have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d 0 s
                  rw [hwt] at h2'
                  have habs : |((0 : unitInterval) : ℝ) - (s : ℝ)| = (s : ℝ) := by
                    simp [abs_of_nonneg s.2.1]
                  rw [habs] at h2'
                  nlinarith [P.edgeLength_nonneg e, s.2.1]
                have h2' := P.dist_embed_le hconn
                  (SimpleGraph.MetricGraph.vertex d.fst)
                  (SimpleGraph.MetricGraph.edgePoint d s)
                rw [P.embed_vertex] at h2'
                nlinarith
              rw [Square2D.mem_toSet_iff] at hpS ⊢
              simp only [Square2D.scale_center, Square2D.scale_halfSide]
              have hx0 := le_trans (abs_sub_le_dist_point2 _ _ 0) hdp
              have hx1 := le_trans (abs_sub_le_dist_point2 _ _ 1) hdp
              exact ⟨le_trans (abs_sub_le _ _ _) (by linarith [hpS.1]),
                le_trans (abs_sub_le _ _ _) (by linarith [hpS.2])⟩
            · rw [← SimpleGraph.MetricGraph.edgePoint_zero d]
              have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s 0
              rw [hwt] at h2'
              have habs : |(s : ℝ) - ((0 : unitInterval) : ℝ)| = (s : ℝ) := by
                simp [abs_of_nonneg s.2.1]
              rw [habs] at h2'
              nlinarith [P.edgeLength_nonneg e, s.2.1]
          · refine ⟨d.snd, ?_, ?_⟩
            · have hdp : dist (P.pos d.snd) (P.embed hconn
                  (SimpleGraph.MetricGraph.edgePoint d s)) ≤ r := by
                have h1' : dist (SimpleGraph.MetricGraph.vertex d.snd :
                    SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
                    (SimpleGraph.MetricGraph.edgePoint d s) ≤ (eps / 2) * r := by
                  rw [← SimpleGraph.MetricGraph.edgePoint_one d]
                  have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d 1 s
                  rw [hwt] at h2'
                  have habs : |((1 : unitInterval) : ℝ) - (s : ℝ)| = 1 - (s : ℝ) := by
                    simp [abs_of_nonneg (sub_nonneg.mpr s.2.2)]
                  rw [habs] at h2'
                  nlinarith [P.edgeLength_nonneg e, s.2.2]
                have h2' := P.dist_embed_le hconn
                  (SimpleGraph.MetricGraph.vertex d.snd)
                  (SimpleGraph.MetricGraph.edgePoint d s)
                rw [P.embed_vertex] at h2'
                nlinarith
              rw [Square2D.mem_toSet_iff] at hpS ⊢
              simp only [Square2D.scale_center, Square2D.scale_halfSide]
              have hx0 := le_trans (abs_sub_le_dist_point2 _ _ 0) hdp
              have hx1 := le_trans (abs_sub_le_dist_point2 _ _ 1) hdp
              exact ⟨le_trans (abs_sub_le _ _ _) (by linarith [hpS.1]),
                le_trans (abs_sub_le _ _ _) (by linarith [hpS.2])⟩
            · rw [← SimpleGraph.MetricGraph.edgePoint_one d]
              have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s 1
              rw [hwt] at h2'
              have habs : |(s : ℝ) - ((1 : unitInterval) : ℝ)| = 1 - (s : ℝ) := by
                rw [abs_sub_comm]; simp [abs_of_nonneg (sub_nonneg.mpr s.2.2)]
              rw [habs] at h2'
              nlinarith [P.edgeLength_nonneg e, s.2.2]
        obtain ⟨v, hvS, hdv⟩ := hnear_vert
        obtain ⟨z, hz, hdz⟩ := hvert_cov v hvS
        exact ⟨z, hz, le_trans (dist_triangle _ (SimpleGraph.MetricGraph.vertex v) z) (by linarith)⟩
  · -- Query steps bound
    have hlog1 : Nat.log 2 (4 * Fintype.card V + 9) ≤ Nat.log 2 (16 * P.complexity + 9) :=
      Nat.log_mono_right (by omega)
    have hlog2 : Nat.log 2 (16 * P.complexity + 1) ≤ Nat.log 2 (16 * P.complexity + 9) :=
      Nat.log_mono_right (by omega)
    have hlog1R : ((Nat.log 2 (4 * Fintype.card V + 9) + 1 : ℕ) : ℝ) ≤
        ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega :
          Nat.log 2 (4 * Fintype.card V + 9) + 1 ≤ Nat.log 2 (16 * P.complexity + 9) + 1)
    have hpl3R : (ds.pl3.locateSteps (mkPt3 (S.center 0) (S.center 1) r) : ℝ) ≤
        9 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) := by
      have h1' := hpl3_st_le (mkPt3 (S.center 0) (S.center 1) r)
      exact_mod_cast (show ds.pl3.locateSteps (mkPt3 (S.center 0) (S.center 1) r) ≤
        9 * (Nat.log 2 (16 * P.complexity + 9) + 1) by omega)
    have hte_eq : 40050 * (t / (eps / 4)) ^ 2 = 640800 * (t / eps) ^ 2 := by ring
    have hcast : (ds.querySteps S : ℝ) = (clusDS.querySteps (S.scale 2) : ℝ) +
        (ds.pl3.locateSteps (mkPt3 (S.center 0) (S.center 1) r) : ℝ) +
        ((ds.queryEdges S).card : ℝ) * ((2 * Nat.ceil (2 / eps) + 1 : ℕ) : ℝ) := by
      rw [LowDensityDS.querySteps, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    have hnn_log : (0 : ℝ) ≤ ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnn_te : (0 : ℝ) ≤ (t / eps) ^ 2 := by positivity
    linarith

end Papers.arxiv_2407_19304
