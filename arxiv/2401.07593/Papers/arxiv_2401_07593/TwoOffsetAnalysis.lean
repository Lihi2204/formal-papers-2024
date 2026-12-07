module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "The Largest Empty Sphere
   Problem in 3D Hollowed Point Clouds", arXiv:2401.07593, https://arxiv.org/abs/2401.07593.
   Original paper copyright (c) 2024 Netzer Moriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, models, and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2401_07593.ConfigurationsAndComplexity

/-!
# Exact Convex-Hull, Largest-Empty-Sphere, and Optimal-Segment Analysis for Configuration 2

Completes the exact geometric analysis of Configuration 2 (`twoOffsetSpheresCloud`, Sections 5.1
and 5.2 of `arXiv:2401.07593`):

* **Hull decomposition**: `twoOffsetWaistCloud` (the 4 shared waist points `(0, ±4/5, 0)` and
  `(0, 0, ±4/5)`) equals `interiorCloud twoOffsetSpheresCloud`, while `twoOffsetOuterCloud`
  (the 10 outer points `(±8/5, 0, 0)`, `(±3/5, ±1, 0)`, `(±3/5, 0, ±1)`) equals
  `convexHullVertices twoOffsetSpheresCloud` (`hullPairCount twoOffsetSpheresCloud = 45`).
* **Largest empty sphere optimality and classification**: both offset unit spheres
  `⟨(-3/5, 0, 0), 1⟩` and `⟨(3/5, 0, 0), 1⟩` satisfy `IsLargestEmptySphere` inside
  `convexHull ℝ twoOffsetSpheresCloud`, and no other sphere attains radius `1`
  (`eq_left_or_right_of_isLargestEmptySphere_twoOffsetSpheresCloud`).
* **Optimal hull segments (`IsBestHullSegment`)**: the four antipodal ring-to-ring segments
  crossing the waist through `0` attain the minimum `mdsScore = (√(72/425) + 4/5) / 2`
  (`isBestHullSegment_antipodal_twoOffsetSpheresCloud`).
-/

public section

namespace Papers.arxiv_2401_07593

namespace LargestEmptySphere

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private lemma r3_ext' {x y : R3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma r3_dist_sq' (x y : R3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

private lemma r3_dist_eq_of_sq' {x y : R3} {r : ℝ} (hr : 0 ≤ r) (hsq : dist x y ^ 2 = r ^ 2) :
    dist x y = r := by nlinarith [dist_nonneg (x := x) (y := y)]

private lemma r3_le_dist_of_sq' {x y : R3} {r : ℝ} (hsq : r ^ 2 ≤ dist x y ^ 2) : r ≤ dist x y := by
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma r3_dist_lt_of_sq' {x y : R3} {r : ℝ} (hr : 0 ≤ r) (hsq : dist x y ^ 2 < r ^ 2) :
    dist x y < r := by nlinarith [dist_nonneg (x := x) (y := y)]

private def osCoords' : Fin 14 → ℤ × ℤ × ℤ :=
  ![(-8, 0, 0), (-3, 5, 0), (-3, -5, 0), (-3, 0, 5), (-3, 0, -5), (0, 4, 0), (0, -4, 0),
    (0, 0, 4), (0, 0, -4), (8, 0, 0), (3, 5, 0), (3, -5, 0), (3, 0, 5), (3, 0, -5)]

private noncomputable def osPt' (k : Fin 14) : R3 :=
  WithLp.toLp 2 ![((osCoords' k).1 : ℝ) / 5, ((osCoords' k).2.1 : ℝ) / 5,
    ((osCoords' k).2.2 : ℝ) / 5]

private lemma osPt_injective' : Function.Injective osPt' := by
  have hq : Function.Injective osCoords' := by intro i j h; revert i j h; decide
  have hdiv : Function.Injective (fun z : ℤ ↦ (z : ℝ) / 5) := fun a b hab ↦ by
    have h : (a : ℝ) = (b : ℝ) := by dsimp only at hab; linear_combination 5 * hab
    exact Int.cast_injective h
  intro i j hij; exact hq (Prod.ext (hdiv (congrArg (fun v : R3 ↦ v 0) hij))
    (Prod.ext (hdiv (congrArg (fun v : R3 ↦ v 1) hij))
      (hdiv (congrArg (fun v : R3 ↦ v 2) hij))))

private lemma twoOffsetSpheresCloud_eq_image' :
    twoOffsetSpheresCloud = (Finset.univ : Finset (Fin 14)).image osPt' := by
  rw [twoOffsetSpheresCloud_def]; ext p
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by norm_num [osPt', osCoords']⟩, ⟨1, by norm_num [osPt', osCoords']⟩,
      ⟨2, by norm_num [osPt', osCoords']⟩, ⟨3, by norm_num [osPt', osCoords']⟩,
      ⟨4, by norm_num [osPt', osCoords']⟩, ⟨5, by norm_num [osPt', osCoords']⟩,
      ⟨6, by norm_num [osPt', osCoords']⟩, ⟨7, by norm_num [osPt', osCoords']⟩,
      ⟨8, by norm_num [osPt', osCoords']⟩, ⟨9, by norm_num [osPt', osCoords']⟩,
      ⟨10, by norm_num [osPt', osCoords']⟩, ⟨11, by norm_num [osPt', osCoords']⟩,
      ⟨12, by norm_num [osPt', osCoords']⟩, ⟨13, by norm_num [osPt', osCoords']⟩]
  · rintro ⟨k, rfl⟩; fin_cases k <;> norm_num [osPt', osCoords']

/-- The four interior waist points `(0, ±4/5, 0)` and `(0, 0, ±4/5)` of
`twoOffsetSpheresCloud`. -/
@[expose]
noncomputable def twoOffsetWaistCloud : Finset (EuclideanSpace ℝ (Fin 3)) :=
  { WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0], WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0],
    WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5], WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] }

/-- Definitional unfolding of `twoOffsetWaistCloud`. -/
lemma twoOffsetWaistCloud_def :
    twoOffsetWaistCloud =
      { WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0], WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0],
        WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5], WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] } :=
  rfl

/-- Membership characterization for `twoOffsetWaistCloud`. -/
@[simp, grind =]
lemma mem_twoOffsetWaistCloud_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ twoOffsetWaistCloud ↔
      x = WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0] ∨ x = WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0] ∨
      x = WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5] ∨ x = WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] := by
  rw [twoOffsetWaistCloud_def]; simp

/-- `twoOffsetWaistCloud` is a subset of `twoOffsetSpheresCloud`. -/
lemma twoOffsetWaistCloud_subset : twoOffsetWaistCloud ⊆ twoOffsetSpheresCloud := by
  intro x hx
  rcases mem_twoOffsetWaistCloud_iff.mp hx with rfl | rfl | rfl | rfl <;>
    simp [mem_twoOffsetSpheresCloud_iff]

/-- `twoOffsetWaistCloud` has cardinality `4`. -/
theorem card_twoOffsetWaistCloud : twoOffsetWaistCloud.card = 4 := by
  have himg : twoOffsetWaistCloud = ({5, 6, 7, 8} : Finset (Fin 14)).image osPt' := by
    ext p
    simp only [mem_twoOffsetWaistCloud_iff, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨5, Or.inl rfl, by norm_num [osPt', osCoords']⟩,
        ⟨6, Or.inr (Or.inl rfl), by norm_num [osPt', osCoords']⟩,
        ⟨7, Or.inr (Or.inr (Or.inl rfl)), by norm_num [osPt', osCoords']⟩,
        ⟨8, Or.inr (Or.inr (Or.inr rfl)), by norm_num [osPt', osCoords']⟩]
    · rintro ⟨k, hk, rfl⟩
      rcases hk with rfl | rfl | rfl | rfl <;> norm_num [osPt', osCoords']
  rw [himg, Finset.card_image_of_injective _ osPt_injective']
  decide

/-- The ten convex-hull vertices of `twoOffsetSpheresCloud` (`twoOffsetSpheresCloud \
twoOffsetWaistCloud`). -/
@[expose]
noncomputable def twoOffsetOuterCloud : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact twoOffsetSpheresCloud \ twoOffsetWaistCloud

/-- Definitional unfolding of `twoOffsetOuterCloud`. -/
lemma twoOffsetOuterCloud_def :
    twoOffsetOuterCloud = by
      classical
      exact twoOffsetSpheresCloud \ twoOffsetWaistCloud :=
  rfl

/-- `twoOffsetOuterCloud` has cardinality `10`. -/
theorem card_twoOffsetOuterCloud : twoOffsetOuterCloud.card = 10 := by
  classical
  rw [twoOffsetOuterCloud_def, Finset.card_sdiff_of_subset twoOffsetWaistCloud_subset,
    card_twoOffsetSpheresCloud, card_twoOffsetWaistCloud]

/-- Every point in `convexHull ℝ twoOffsetSpheresCloud` satisfies `|x 1| + |x 2| ≤ 1` and
`|x 0| + |x 1| + |x 2| ≤ 8 / 5`. -/
theorem mem_convexHull_twoOffsetSpheresCloud_bounds {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ (twoOffsetSpheresCloud : Set (EuclideanSpace ℝ (Fin 3)))) :
    |x 1| + |x 2| ≤ 1 ∧ |x 0| + |x 1| + |x 2| ≤ 8 / 5 := by
  let B : Set R3 := {y : R3 | |y 1| + |y 2| ≤ 1 ∧ |y 0| + |y 1| + |y 2| ≤ 8 / 5}
  have hB_conv : Convex ℝ B := fun y hy z hz a b ha hb hab ↦ by
    change |y 1| + |y 2| ≤ 1 ∧ |y 0| + |y 1| + |y 2| ≤ 8 / 5 at hy
    change |z 1| + |z 2| ≤ 1 ∧ |z 0| + |z 1| + |z 2| ≤ 8 / 5 at hz
    change |(a • y + b • z) 1| + |(a • y + b • z) 2| ≤ 1 ∧
      |(a • y + b • z) 0| + |(a • y + b • z) 1| + |(a • y + b • z) 2| ≤ 8 / 5
    have hcomp : ∀ i : Fin 3, |(a • y + b • z) i| ≤ a * |y i| + b * |z i| := fun i ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * y i + b * z i| ≤ |a * y i| + |b * z i| := abs_add_le _ _
        _ = a * |y i| + b * |z i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact ⟨by linarith [hcomp 1, hcomp 2, mul_le_mul_of_nonneg_left hy.1 ha,
        mul_le_mul_of_nonneg_left hz.1 hb],
      by linarith [hcomp 0, hcomp 1, hcomp 2, mul_le_mul_of_nonneg_left hy.2 ha,
        mul_le_mul_of_nonneg_left hz.2 hb]⟩
  refine convexHull_min (fun p hp ↦ ?_) hB_conv hx
  rw [Finset.mem_coe, twoOffsetSpheresCloud_eq_image', Finset.mem_image] at hp
  rcases hp with ⟨k, -, rfl⟩
  simp only [B, Set.mem_ofPred_eq, osPt']; fin_cases k <;> norm_num [osCoords']

private lemma twoOffset_mid_mem_hull (a b c : R3) (ha : a ∈ twoOffsetSpheresCloud)
    (hb : b ∈ twoOffsetSpheresCloud) (hc : c = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    c ∈ convexHull ℝ (twoOffsetSpheresCloud : Set R3) := by
  rw [hc]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha))
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hb)) (by norm_num) (by norm_num) (by norm_num)

private lemma twoOffset_pole_extreme (s : ℝ) (hs : s = 1 ∨ s = -1) :
    WithLp.toLp 2 ![s * (8 / 5 : ℝ), 0, 0] ∈
      Set.extremePoints ℝ (convexHull ℝ (twoOffsetSpheresCloud : Set R3)) := by
  have hp_mem : WithLp.toLp 2 ![s * (8 / 5 : ℝ), 0, 0] ∈ twoOffsetSpheresCloud := by
    rcases hs with rfl | rfl <;> norm_num [mem_twoOffsetSpheresCloud_iff]
  refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hp_mem), ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩
  have hxb := mem_convexHull_twoOffsetSpheresCloud_bounds hx
  have hyb := mem_convexHull_twoOffsetSpheresCloud_bounds hy
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hle : ∀ z : R3, |z 0| + |z 1| + |z 2| ≤ 8 / 5 → s * z 0 ≤ 8 / 5 := fun z hz ↦ by
    have habs : |s * z 0| = |z 0| := by rw [abs_mul]; rcases hs with rfl | rfl <;> simp
    linarith [le_abs_self (s * z 0), abs_nonneg (z 1), abs_nonneg (z 2)]
  have h0 := congrArg (fun v : R3 ↦ v 0) hcomb
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
  have hval : a * (s * x 0) + b * (s * y 0) = 8 / 5 := by
    calc a * (s * x 0) + b * (s * y 0) = s * (a * x 0 + b * y 0) := by ring
      _ = s * (s * (8 / 5)) := by rw [h0]
      _ = 8 / 5 := by linear_combination (8 / 5 : ℝ) * hs2
  have hx0 : s * x 0 = 8 / 5 := by nlinarith [hle x hxb.2, hle y hyb.2]
  have hx0_abs : |x 0| = 8 / 5 := by
    have h1 : |x 0| = |s * x 0| := by rw [abs_mul]; rcases hs with rfl | rfl <;> simp
    linarith [hxb.2, abs_nonneg (x 1), abs_nonneg (x 2), le_abs_self (s * x 0)]
  have hx1_zero : |x 1| = 0 := by linarith [hxb.2, abs_nonneg (x 1), abs_nonneg (x 2)]
  have hx2_zero : |x 2| = 0 := by linarith [hxb.2, abs_nonneg (x 1), abs_nonneg (x 2)]
  refine r3_ext' ?_ (by simpa using abs_eq_zero.mp hx1_zero)
    (by simpa using abs_eq_zero.mp hx2_zero)
  calc x 0 = (s * s) * x 0 := by rw [hs2, one_mul]
    _ = s * (s * x 0) := by ring
    _ = s * (8 / 5) := by rw [hx0]
    _ = (WithLp.toLp 2 ![s * (8 / 5 : ℝ), 0, 0]) 0 := rfl

private lemma twoOffset_ring_mem {s t : ℝ} {j k : Fin 3}
    (hjk : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (WithLp.toLp 2 ![s * (3 / 5 : ℝ), 0, 0] + t • EuclideanSpace.single j (1 : ℝ)) ∈
      twoOffsetSpheresCloud := by
  rw [twoOffsetSpheresCloud_eq_image', Finset.mem_image]
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;>
    rcases ht with rfl | rfl
  · exact ⟨10, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨11, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨1, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨2, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨12, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨13, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨3, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨4, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩

private lemma twoOffset_ring_extreme (s t : ℝ) (j k : Fin 3)
    (hjk : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1))
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (WithLp.toLp 2 ![s * (3 / 5 : ℝ), 0, 0] + t • EuclideanSpace.single j (1 : ℝ)) ∈
      Set.extremePoints ℝ (convexHull ℝ (twoOffsetSpheresCloud : Set R3)) := by
  let p : R3 := WithLp.toLp 2 ![s * (3 / 5 : ℝ), 0, 0] + t • EuclideanSpace.single j (1 : ℝ)
  have hp_mem : p ∈ twoOffsetSpheresCloud := twoOffset_ring_mem hjk hs ht
  refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hp_mem), ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩
  have hxb := mem_convexHull_twoOffsetSpheresCloud_bounds hx
  have hyb := mem_convexHull_twoOffsetSpheresCloud_bounds hy
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have habs_s : ∀ u : ℝ, |s * u| = |u| := fun u ↦ by
    rw [abs_mul]; rcases hs with rfl | rfl <;> simp
  have habs_t : ∀ u : ℝ, |t * u| = |u| := fun u ↦ by
    rw [abs_mul]; rcases ht with rfl | rfl <;> simp
  have hjk_sum : ∀ z : R3, |z j| + |z k| = |z 1| + |z 2| := fun z ↦ by
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hlin : ∀ z : R3, |z 1| + |z 2| ≤ 1 → |z 0| + |z 1| + |z 2| ≤ 8 / 5 →
      s * z 0 + 2 * (t * z j) ≤ 13 / 5 := fun z hz1 hz2 ↦ by
    have h1 := le_abs_self (s * z 0); rw [habs_s] at h1
    have h2 := le_abs_self (t * z j); rw [habs_t] at h2
    have hjk1 := hjk_sum z
    linarith [abs_nonneg (z k)]
  have h0 : a * x 0 + b * y 0 = p 0 := by
    have := congrArg (fun v : R3 ↦ v 0) hcomb
    simpa only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hj : a * x j + b * y j = p j := by
    have := congrArg (fun v : R3 ↦ v j) hcomb
    simpa only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hp0 : p 0 = s * (3 / 5) := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p]
  have hpj : p j = t := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p]
  have hpk : p k = 0 := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p]
  have hval : a * (s * x 0 + 2 * (t * x j)) + b * (s * y 0 + 2 * (t * y j)) = 13 / 5 := by
    calc _ = s * (a * x 0 + b * y 0) + 2 * (t * (a * x j + b * y j)) := by ring
      _ = s * (s * (3 / 5)) + 2 * (t * t) := by rw [h0, hj, hp0, hpj]
      _ = 13 / 5 := by linear_combination (3 / 5 : ℝ) * hs2 + 2 * ht2
  have hx_eq : s * x 0 + 2 * (t * x j) = 13 / 5 := by
    have hxl := hlin x hxb.1 hxb.2; have hyl := hlin y hyb.1 hyb.2
    nlinarith
  have hxk : x k = 0 := by
    have hsx := le_abs_self (s * x 0); rw [habs_s] at hsx
    have htx := le_abs_self (t * x j); rw [habs_t] at htx
    have hjk1 := hjk_sum x
    exact abs_eq_zero.mp (by linarith [hxb.1, hxb.2, abs_nonneg (x k)])
  have htxj : t * x j = 1 := by
    have hsx := le_abs_self (s * x 0); rw [habs_s] at hsx
    have htx := le_abs_self (t * x j); rw [habs_t] at htx
    have hjk1 := hjk_sum x
    linarith [hxb.1, hxb.2, abs_nonneg (x k)]
  have hsx0 : s * x 0 = 3 / 5 := by linarith
  have hx0_eq : x 0 = p 0 := by
    rw [hp0]; calc x 0 = (s * s) * x 0 := by rw [hs2, one_mul]
      _ = s * (s * x 0) := by ring
      _ = s * (3 / 5) := by rw [hsx0]
  have hxj_eq : x j = p j := by
    rw [hpj]; calc x j = (t * t) * x j := by rw [ht2, one_mul]
      _ = t * (t * x j) := by ring
      _ = t := by rw [htxj, mul_one]
  have hxk_eq : x k = p k := by rw [hxk, hpk]
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact r3_ext' hx0_eq hxj_eq hxk_eq
  · exact r3_ext' hx0_eq hxk_eq hxj_eq

/-- The convex hull vertices of `twoOffsetSpheresCloud` are precisely the ten outer points
`twoOffsetOuterCloud`. -/
theorem convexHullVertices_twoOffsetSpheresCloud :
    convexHullVertices twoOffsetSpheresCloud = twoOffsetOuterCloud := by
  classical
  ext p
  rw [mem_convexHullVertices_iff, twoOffsetOuterCloud_def, Finset.mem_sdiff]
  have hw_not_ext : ∀ w ∈ twoOffsetWaistCloud,
      w ∉ Set.extremePoints ℝ (convexHull ℝ (twoOffsetSpheresCloud : Set R3)) := by
    intro w hw hwExt
    have h0_mem := twoOffset_mid_mem_hull (WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0])
      (WithLp.toLp 2 ![(8 / 5 : ℝ), 0, 0]) 0
      (by simp [mem_twoOffsetSpheresCloud_iff]) (by simp [mem_twoOffsetSpheresCloud_iff])
      (r3_ext' (by norm_num) (by norm_num) (by norm_num))
    have check_waist : ∀ a b m : R3, a ∈ twoOffsetSpheresCloud → b ∈ twoOffsetSpheresCloud →
        m = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b → w = (4 / 5 : ℝ) • m → False := by
      intro a b m ha hb hm hwm
      have hm_hull := twoOffset_mid_mem_hull a b m ha hb hm
      have hseg : w ∈ openSegment ℝ m (0 : R3) :=
        ⟨4 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, by rw [hwm]; simp⟩
      have hweq := hwExt.2 hm_hull h0_mem hseg
      have hm0 : m = 0 := by
        have h1 : (4 / 5 : ℝ) • m = (1 : ℝ) • m := by rw [← hwm, one_smul]; exact hweq.symm
        have h2 : (1 / 5 : ℝ) • m = 0 := by
          have hsub := congrArg (· - (4 / 5 : ℝ) • m) h1
          simp only [sub_self] at hsub
          rw [← sub_smul, show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num] at hsub
          exact hsub.symm
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hm0, smul_zero] at hwm
      rcases mem_twoOffsetWaistCloud_iff.mp hw with rfl | rfl | rfl | rfl <;>
        [have hc := congrArg (fun v : R3 ↦ v 1) hwm;
         have hc := congrArg (fun v : R3 ↦ v 1) hwm;
         have hc := congrArg (fun v : R3 ↦ v 2) hwm;
         have hc := congrArg (fun v : R3 ↦ v 2) hwm] <;> norm_num at hc
    rcases mem_twoOffsetWaistCloud_iff.mp hw with rfl | rfl | rfl | rfl
    · exact check_waist (WithLp.toLp 2 ![(-3 / 5 : ℝ), 1, 0]) (WithLp.toLp 2 ![(3 / 5 : ℝ), 1, 0])
        (WithLp.toLp 2 ![(0 : ℝ), 1, 0]) (by simp [mem_twoOffsetSpheresCloud_iff])
        (by simp [mem_twoOffsetSpheresCloud_iff])
        (r3_ext' (by norm_num) (by norm_num) (by norm_num))
        (r3_ext' (by norm_num) (by norm_num) (by norm_num))
    · exact check_waist (WithLp.toLp 2 ![(-3 / 5 : ℝ), -1, 0])
        (WithLp.toLp 2 ![(3 / 5 : ℝ), -1, 0]) (WithLp.toLp 2 ![(0 : ℝ), -1, 0])
        (by simp [mem_twoOffsetSpheresCloud_iff]) (by simp [mem_twoOffsetSpheresCloud_iff])
        (r3_ext' (by norm_num) (by norm_num) (by norm_num))
        (r3_ext' (by norm_num) (by norm_num) (by norm_num))
    · exact check_waist (WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 1]) (WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 1])
        (WithLp.toLp 2 ![(0 : ℝ), 0, 1]) (by simp [mem_twoOffsetSpheresCloud_iff])
        (by simp [mem_twoOffsetSpheresCloud_iff])
        (r3_ext' (by norm_num) (by norm_num) (by norm_num))
        (r3_ext' (by norm_num) (by norm_num) (by norm_num))
    · exact check_waist (WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, -1])
        (WithLp.toLp 2 ![(3 / 5 : ℝ), 0, -1]) (WithLp.toLp 2 ![(0 : ℝ), 0, -1])
        (by simp [mem_twoOffsetSpheresCloud_iff]) (by simp [mem_twoOffsetSpheresCloud_iff])
        (r3_ext' (by norm_num) (by norm_num) (by norm_num))
        (r3_ext' (by norm_num) (by norm_num) (by norm_num))
  constructor
  · rintro ⟨hpP, hpExt⟩; exact ⟨hpP, fun hpw ↦ hw_not_ext p hpw hpExt⟩
  · rintro ⟨hpP, hpno⟩; refine ⟨hpP, ?_⟩
    rcases mem_twoOffsetSpheresCloud_iff.mp hpP with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · convert twoOffset_pole_extreme (-1) (Or.inr rfl) using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · convert twoOffset_ring_extreme (-1) 1 1 2 (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl) (Or.inl rfl)
        using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · convert twoOffset_ring_extreme (-1) (-1) 1 2 (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl) (Or.inr rfl)
        using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · convert twoOffset_ring_extreme (-1) 1 2 1 (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) (Or.inl rfl)
        using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · convert twoOffset_ring_extreme (-1) (-1) 2 1 (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) (Or.inr rfl)
        using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · exact False.elim (hpno (by simp [mem_twoOffsetWaistCloud_iff]))
    · exact False.elim (hpno (by simp [mem_twoOffsetWaistCloud_iff]))
    · exact False.elim (hpno (by simp [mem_twoOffsetWaistCloud_iff]))
    · exact False.elim (hpno (by simp [mem_twoOffsetWaistCloud_iff]))
    · convert twoOffset_pole_extreme 1 (Or.inl rfl) using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · convert twoOffset_ring_extreme 1 1 1 2 (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) (Or.inl rfl)
        using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · convert twoOffset_ring_extreme 1 (-1) 1 2 (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) (Or.inr rfl)
        using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · convert twoOffset_ring_extreme 1 1 2 1 (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl) (Or.inl rfl)
        using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)
    · convert twoOffset_ring_extreme 1 (-1) 2 1 (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl) (Or.inr rfl)
        using 1
      exact r3_ext' (by norm_num) (by norm_num) (by norm_num)

/-- The interior cloud of `twoOffsetSpheresCloud` consists of the four waist points
`twoOffsetWaistCloud`. -/
theorem interiorCloud_twoOffsetSpheresCloud :
    interiorCloud twoOffsetSpheresCloud = twoOffsetWaistCloud := by
  classical
  ext x
  simp only [interiorCloud_def, Finset.mem_sdiff, convexHullVertices_twoOffsetSpheresCloud,
    twoOffsetOuterCloud_def]
  exact ⟨fun ⟨hx, hno⟩ ↦ by_contra fun hnw ↦ hno ⟨hx, hnw⟩,
    fun hx ↦ ⟨twoOffsetWaistCloud_subset hx, fun ⟨_, hnw⟩ ↦ hnw hx⟩⟩

private lemma twoOffset_neg_mem {p : R3} (hp : p ∈ twoOffsetSpheresCloud) :
    -p ∈ twoOffsetSpheresCloud := by
  rw [twoOffsetSpheresCloud_eq_image', Finset.mem_image] at hp ⊢
  rcases hp with ⟨k, -, rfl⟩
  let inv : Fin 14 → Fin 14 := ![9, 11, 10, 13, 12, 6, 5, 8, 7, 0, 2, 1, 4, 3]
  refine ⟨inv k, Finset.mem_univ _, ?_⟩
  fin_cases k <;> refine r3_ext' ?_ ?_ ?_ <;> simp [inv, osPt', osCoords'] <;> norm_num

private lemma twoOffset_quad_ab_le {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (hab : a + b ≤ 1) :
    a ^ 2 + b ^ 2 ≤ a := by
  by_cases ha : a ≤ 1 - a <;> nlinarith

private lemma twoOffset_waist_mem {σ : ℝ} {j k : Fin 3}
    (hjk : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) (hσ : σ = 1 ∨ σ = -1) :
    (σ * (4 / 5)) • EuclideanSpace.single j (1 : ℝ) ∈ twoOffsetSpheresCloud := by
  rw [twoOffsetSpheresCloud_eq_image', Finset.mem_image]
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ with rfl | rfl
  · exact ⟨5, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨6, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨7, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩
  · exact ⟨8, Finset.mem_univ _, r3_ext' (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])⟩

private lemma exists_twoOffset_dist_lt_one_ordered {x : R3} (hx0 : x 0 ≤ 0)
    (j k : Fin 3) (hjk : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1))
    (h12 : |x j| + |x k| ≤ 1) (h012 : |x 0| + |x j| + |x k| ≤ 8 / 5)
    (hkj : |x k| ≤ |x j|) (hne : x ≠ WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0]) :
    ∃ p ∈ twoOffsetSpheresCloud, dist x p < 1 := by
  let a := |x j|
  let b := |x k|
  let σ : ℝ := if 0 ≤ x j then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have ha_eq : x j - σ * (4 / 5) = σ * (a - 4 / 5) := by
    dsimp [a, σ]; split_ifs with h <;>
      [rw [abs_of_nonneg h]; rw [abs_of_neg (lt_of_not_ge h)]] <;> ring
  have ha_eq1 : x j - σ = σ * (a - 1) := by
    dsimp [a, σ]; split_ifs with h <;>
      [rw [abs_of_nonneg h]; rw [abs_of_neg (lt_of_not_ge h)]] <;> ring
  have hdist_comp : ∀ y : R3, dist x y ^ 2 =
      (x 0 - y 0) ^ 2 + (x j - y j) ^ 2 + (x k - y k) ^ 2 := fun y ↦ by
    rw [r3_dist_sq']; rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hquad := twoOffset_quad_ab_le (abs_nonneg (x k)) hkj h12
  have ha_sq : x j ^ 2 = a ^ 2 := (sq_abs (x j)).symm
  have hb_sq : x k ^ 2 = b ^ 2 := (sq_abs (x k)).symm
  by_cases hx0_ge : -3 / 5 ≤ x 0
  · let s : ℝ := x 0 + 3 / 5
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs35 : s ≤ 3 / 5 := by dsimp [s]; linarith
    let pw : R3 := (σ * (4 / 5)) • EuclideanSpace.single j (1 : ℝ)
    refine ⟨pw, twoOffset_waist_mem hjk hσ, r3_dist_lt_of_sq' zero_le_one ?_⟩
    have hpw0 : pw 0 = 0 := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pw]
    have hpwj : pw j = σ * (4 / 5) := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pw]
    have hpwk : pw k = 0 := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pw]
    rw [hdist_comp, hpw0, hpwj, hpwk, sub_zero, sub_zero, ha_eq, mul_pow, hσ_sq, one_mul, hb_sq,
      show x 0 = s - 3 / 5 by dsimp [s]; ring, one_pow]
    have hident :
        (s - 3 / 5) ^ 2 + (a - 4 / 5) ^ 2 + b ^ 2 =
          1 - s * (6 / 5 - s) - (a - (a ^ 2 + b ^ 2)) - (3 / 5) * a := by ring
    rw [hident]
    have hs_prod : 0 ≤ s * (6 / 5 - s) := mul_nonneg hs0 (by linarith)
    have ha_ge0 : 0 ≤ a := abs_nonneg (x j)
    by_cases hsa : s = 0 ∧ a = 0
    · exfalso; apply hne
      have hx0' : x 0 = -3 / 5 := by dsimp [s] at hsa; linarith
      have hxj' : x j = 0 := abs_eq_zero.mp hsa.2
      have hxk' : x k = 0 := abs_eq_zero.mp (le_antisymm (hkj.trans_eq hsa.2) (abs_nonneg _))
      rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r3_ext' (by simpa using hx0') (by simpa using hxj') (by simpa using hxk')
      · exact r3_ext' (by simpa using hx0') (by simpa using hxk') (by simpa using hxj')
    · rcases not_and_or.mp hsa with hs_ne | ha_ne
      · have hs_pos : 0 < s * (6 / 5 - s) :=
          mul_pos (lt_of_le_of_ne hs0 (Ne.symm hs_ne)) (by linarith)
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha_ge0 (Ne.symm ha_ne)
        linarith
  · have hx0_lt : x 0 < -3 / 5 := lt_of_not_ge hx0_ge
    let t : ℝ := -(x 0 + 3 / 5)
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ha_ge0 : 0 ≤ a := abs_nonneg (x j)
    have hb_ge0 : 0 ≤ b := abs_nonneg (x k)
    have htabs : t + a + b ≤ 1 := by
      have habs0 : |x 0| = -x 0 := abs_of_nonpos hx0
      dsimp [t, a, b]; linarith
    let p_end : R3 := WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0]
    have hpend_mem : p_end ∈ twoOffsetSpheresCloud := by simp [p_end, mem_twoOffsetSpheresCloud_iff]
    have hpend_0 : p_end 0 = -8 / 5 := rfl
    have hpend_j : p_end j = 0 := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p_end]
    have hpend_k : p_end k = 0 := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p_end]
    have hpend_sq : dist x p_end ^ 2 = (1 - t) ^ 2 + a ^ 2 + b ^ 2 := by
      rw [hdist_comp, hpend_0, hpend_j, hpend_k, sub_zero, sub_zero, ha_sq, hb_sq]
      dsimp [t]; ring
    by_cases hlt_end : dist x p_end ^ 2 < 1
    · exact ⟨p_end, hpend_mem, r3_dist_lt_of_sq' zero_le_one (by simpa using hlt_end)⟩
    · have hge_end : 1 ≤ dist x p_end ^ 2 := le_of_not_gt hlt_end
      let pr : R3 := WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ)
      have hpr_mem : pr ∈ twoOffsetSpheresCloud := by
        convert twoOffset_ring_mem hjk (Or.inr rfl) hσ using 1
        refine r3_ext' ?_ ?_ ?_ <;> simp [pr]; ring
      have hpr_0 : pr 0 = -3 / 5 := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pr]
      have hpr_j : pr j = σ := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pr]
      have hpr_k : pr k = 0 := by rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pr]
      have hpr_sq : dist x pr ^ 2 = t ^ 2 + (a - 1) ^ 2 + b ^ 2 := by
        rw [hdist_comp, hpr_0, hpr_j, hpr_k, ha_eq1, mul_pow, hσ_sq, one_mul, sub_zero, hb_sq]
        dsimp [t]; ring
      have hgap_id :
          2 - (((1 - t) ^ 2 + a ^ 2 + b ^ 2) + (t ^ 2 + (a - 1) ^ 2 + b ^ 2)) =
            2 * (t + a) * (1 - t - a - b) + 4 * (t * a) + 2 * (b * (t + a - b)) := by ring
      have hgap1 : 0 ≤ 2 * (t + a) * (1 - t - a - b) :=
        mul_nonneg (by linarith) (by linarith)
      have hgap2 : 0 ≤ t * a := mul_nonneg ht_pos.le ha_ge0
      have hgap3 : 0 ≤ b * (t + a - b) := mul_nonneg hb_ge0 (by linarith [hkj])
      have hsum_le : dist x p_end ^ 2 + dist x pr ^ 2 ≤ 2 := by
        rw [hpend_sq, hpr_sq]; linarith
      have hpr_lt : dist x pr ^ 2 < 1 := by
        by_contra! hge
        have hgap0 :
            2 * (t + a) * (1 - t - a - b) + 4 * (t * a) + 2 * (b * (t + a - b)) = 0 := by
          linarith [hpend_sq, hpr_sq]
        have hta0 : t * a = 0 := by linarith
        have ha0 : a = 0 := (mul_eq_zero.mp hta0).resolve_left ht_pos.ne'
        have hb0 : b = 0 := le_antisymm (hkj.trans_eq ha0) hb_ge0
        have hrem : 2 * t * (1 - t) = 0 := by
          have : 2 * (t + a) * (1 - t - a - b) = 0 := by linarith
          simpa [ha0, hb0] using this
        have ht1 : t = 1 := by
          have h1t : 1 - t = 0 := (mul_eq_zero.mp hrem).resolve_left (by linarith)
          linarith
        rw [hpend_sq, ht1, ha0, hb0] at hge_end; norm_num at hge_end
      exact ⟨pr, hpr_mem, r3_dist_lt_of_sq' zero_le_one (by simpa using hpr_lt)⟩

private lemma exists_twoOffset_dist_lt_one {x : R3}
    (hx : x ∈ convexHull ℝ (twoOffsetSpheresCloud : Set R3))
    (hneL : x ≠ WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0])
    (hneR : x ≠ WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0]) :
    ∃ p ∈ twoOffsetSpheresCloud, dist x p < 1 := by
  obtain ⟨h12, h012⟩ := mem_convexHull_twoOffsetSpheresCloud_bounds hx
  have helper : ∀ y : R3, y 0 ≤ 0 → |y 1| + |y 2| ≤ 1 → |y 0| + |y 1| + |y 2| ≤ 8 / 5 →
      y ≠ WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] → ∃ p ∈ twoOffsetSpheresCloud, dist y p < 1 := by
    intro y hy0 hy12 hy012 hyne
    by_cases h21 : |y 2| ≤ |y 1|
    · exact exists_twoOffset_dist_lt_one_ordered hy0 1 2 (Or.inl ⟨rfl, rfl⟩) hy12 hy012 h21 hyne
    · exact exists_twoOffset_dist_lt_one_ordered hy0 2 1 (Or.inr ⟨rfl, rfl⟩) (by linarith)
        (by linarith) (le_of_not_ge h21) hyne
  by_cases hx0 : x 0 ≤ 0
  · exact helper x hx0 h12 h012 hneL
  · have hnx0 : (-x) 0 ≤ 0 := by simp; linarith
    have hn12 : |(-x) 1| + |(-x) 2| ≤ 1 := by simpa [PiLp.neg_apply, abs_neg] using h12
    have hn012 : |(-x) 0| + |(-x) 1| + |(-x) 2| ≤ 8 / 5 := by
      simpa [PiLp.neg_apply, abs_neg] using h012
    have hne : -x ≠ WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] := fun heq ↦ hneR (by
      have hneg := congrArg Neg.neg heq; rw [neg_neg] at hneg
      rw [hneg]; exact r3_ext' (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨p, hp, hdist⟩ := helper (-x) hnx0 hn12 hn012 hne
    refine ⟨-p, twoOffset_neg_mem hp, ?_⟩
    rw [← dist_neg_neg x (-p), neg_neg]
    exact hdist

private lemma radius_le_one_of_isFeasibleEmptySphere_twoOffset
    {s : EuclideanGeometry.Sphere R3}
    (hs : IsFeasibleEmptySphere twoOffsetSpheresCloud
      (convexHull ℝ (twoOffsetSpheresCloud : Set R3)) s) :
    s.radius ≤ 1 := by
  rcases isFeasibleEmptySphere_iff.mp hs with ⟨hc_hull, _, hempty⟩
  rw [EuclideanGeometry.isEmptyCircle_iff] at hempty
  by_cases hL : s.center = WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0]
  · have hle := hempty (WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0])
      (by simp [mem_twoOffsetSpheresCloud_iff])
    have hd : dist s.center (WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0]) = 1 := by
      rw [hL]; refine r3_dist_eq_of_sq' zero_le_one ?_; rw [r3_dist_sq']; norm_num
    linarith
  · by_cases hR : s.center = WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0]
    · have hle := hempty (WithLp.toLp 2 ![(8 / 5 : ℝ), 0, 0])
        (by simp [mem_twoOffsetSpheresCloud_iff])
      have hd : dist s.center (WithLp.toLp 2 ![(8 / 5 : ℝ), 0, 0]) = 1 := by
        rw [hR]; refine r3_dist_eq_of_sq' zero_le_one ?_; rw [r3_dist_sq']; norm_num
      linarith
    · obtain ⟨p, hp, hlt⟩ := exists_twoOffset_dist_lt_one hc_hull hL hR
      exact le_trans (hempty p hp) hlt.le

/-- The left offset unit sphere `⟨(-3/5, 0, 0), 1⟩` is a largest empty sphere for
`twoOffsetSpheresCloud` inside its convex hull. -/
theorem isLargestEmptySphere_leftOffsetSphere :
    IsLargestEmptySphere twoOffsetSpheresCloud
      (convexHull ℝ (twoOffsetSpheresCloud : Set (EuclideanSpace ℝ (Fin 3))))
      ⟨WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0], 1⟩ :=
  isLargestEmptySphere_iff.mpr
    ⟨leftOffsetSphere_isFeasibleEmptySphere.1,
      fun _ hs' ↦ radius_le_one_of_isFeasibleEmptySphere_twoOffset hs'⟩

/-- The right offset unit sphere `⟨(3/5, 0, 0), 1⟩` is a largest empty sphere for
`twoOffsetSpheresCloud` inside its convex hull. -/
theorem isLargestEmptySphere_rightOffsetSphere :
    IsLargestEmptySphere twoOffsetSpheresCloud
      (convexHull ℝ (twoOffsetSpheresCloud : Set (EuclideanSpace ℝ (Fin 3))))
      ⟨WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0], 1⟩ :=
  isLargestEmptySphere_iff.mpr
    ⟨rightOffsetSphere_isFeasibleEmptySphere.1,
      fun _ hs' ↦ radius_le_one_of_isFeasibleEmptySphere_twoOffset hs'⟩

/-- Every largest empty sphere for `twoOffsetSpheresCloud` inside its convex hull is either the
left offset unit sphere `⟨(-3/5, 0, 0), 1⟩` or the right offset unit sphere `⟨(3/5, 0, 0), 1⟩`. -/
theorem eq_left_or_right_of_isLargestEmptySphere_twoOffsetSpheresCloud
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3))}
    (hs : IsLargestEmptySphere twoOffsetSpheresCloud
      (convexHull ℝ (twoOffsetSpheresCloud : Set (EuclideanSpace ℝ (Fin 3)))) s) :
    s = ⟨WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0], 1⟩ ∨
      s = ⟨WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0], 1⟩ := by
  have hs' := isLargestEmptySphere_iff.mp hs
  have hfeas := isFeasibleEmptySphere_iff.mp hs'.1
  have hr1 : s.radius = 1 :=
    le_antisymm (radius_le_one_of_isFeasibleEmptySphere_twoOffset hs'.1)
      (hs'.2 _ leftOffsetSphere_isFeasibleEmptySphere.1)
  have hL_or_R : s.center = WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] ∨
      s.center = WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0] := by
    by_contra! hne
    obtain ⟨p, hp, hlt⟩ := exists_twoOffset_dist_lt_one hfeas.1 hne.1 hne.2
    have hle := (EuclideanGeometry.isEmptyCircle_iff.mp hfeas.2.2) p hp
    linarith
  rcases hL_or_R with hc | hc
  · left; exact EuclideanGeometry.Sphere.ext hc hr1
  · right; exact EuclideanGeometry.Sphere.ext hc hr1

private lemma twoOffset_waist_sum_eq (f : R3 → ℝ) :
    ∑ w ∈ twoOffsetWaistCloud, f w =
      f (WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0]) + f (WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0]) +
      f (WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5]) + f (WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5]) := by
  classical
  have h12 : WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0] ≠ WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0] := by
    intro h; have := congrArg (fun v : R3 ↦ v 1) h; norm_num at this
  have h13 : WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0] ≠ WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5] := by
    intro h; have := congrArg (fun v : R3 ↦ v 1) h; norm_num at this
  have h14 : WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0] ≠ WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] := by
    intro h; have := congrArg (fun v : R3 ↦ v 1) h; norm_num at this
  have h23 : WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0] ≠ WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5] := by
    intro h; have := congrArg (fun v : R3 ↦ v 1) h; norm_num at this
  have h24 : WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0] ≠ WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] := by
    intro h; have := congrArg (fun v : R3 ↦ v 1) h; norm_num at this
  have h34 : WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5] ≠ WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] := by
    intro h; have := congrArg (fun v : R3 ↦ v 2) h; norm_num at this
  rw [twoOffsetWaistCloud_def, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
    Finset.sum_singleton]
  ring

private lemma segDist_antipodal_twoOffset_same {j k : Fin 3}
    (hjk : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) {σ τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    segDist (WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ))
      (-(WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ)))
      ((τ * (4 / 5)) • EuclideanSpace.single j (1 : ℝ)) = Real.sqrt (72 / 425) := by
  let u : R3 := WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ)
  let p : R3 := (τ * (4 / 5)) • EuclideanSpace.single j (1 : ℝ)
  rw [segDist_eq_dist_segProj]
  have hu_ne : u ≠ -u := by
    intro h; have h0 := congrArg (fun v : R3 ↦ v 0) h
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [u] at h0 <;> linarith
  have hnorm_sq : ‖-u - u‖ ^ 2 = 136 / 25 := by
    rw [← dist_eq_norm, dist_comm, r3_dist_sq']
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ with rfl | rfl <;>
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
  have hinner : inner ℝ (p - u) (-u - u) = if σ = τ then 28 / 25 else 108 / 25 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ with rfl | rfl <;>
      rcases hτ with rfl | rfl <;>
      simp only [u, p, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, star_trivial] <;> norm_num
  have ht_eq : segProjParam u (-u) p = if σ = τ then 7 / 34 else 27 / 34 := by
    simp only [segProjParam_def, hu_ne, ite_false, hnorm_sq, hinner]; split_ifs <;> norm_num
  refine r3_dist_eq_of_sq' (Real.sqrt_nonneg _) ?_
  rw [segProj_def, ht_eq, AffineMap.lineMap_apply_module, r3_dist_sq', Real.sq_sqrt (by norm_num)]
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ with rfl | rfl <;>
    rcases hτ with rfl | rfl <;>
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

private lemma segDist_antipodal_twoOffset_perp {j k : Fin 3}
    (hjk : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) {σ τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    segDist (WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ))
      (-(WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ)))
      ((τ * (4 / 5)) • EuclideanSpace.single k (1 : ℝ)) = 4 / 5 := by
  let u : R3 := WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ)
  let p : R3 := (τ * (4 / 5)) • EuclideanSpace.single k (1 : ℝ)
  rw [segDist_eq_dist_segProj]
  have hu_ne : u ≠ -u := by
    intro h; have h0 := congrArg (fun v : R3 ↦ v 0) h
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [u] at h0 <;> linarith
  have hnorm_sq : ‖-u - u‖ ^ 2 = 136 / 25 := by
    rw [← dist_eq_norm, dist_comm, r3_dist_sq']
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ with rfl | rfl <;>
      simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
  have hinner : inner ℝ (p - u) (-u - u) = 68 / 25 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ with rfl | rfl <;>
      rcases hτ with rfl | rfl <;>
      simp only [u, p, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, star_trivial] <;> norm_num
  have ht_eq : segProjParam u (-u) p = 1 / 2 := by
    simp only [segProjParam_def, hu_ne, ite_false, hnorm_sq, hinner]; norm_num
  refine r3_dist_eq_of_sq' (by norm_num) ?_
  rw [segProj_def, ht_eq, AffineMap.lineMap_apply_module, r3_dist_sq']
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ with rfl | rfl <;>
    rcases hτ with rfl | rfl <;>
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-- Every antipodal ring-to-ring segment of `twoOffsetSpheresCloud` has
`mdsScore = (Real.sqrt (72 / 425) + 4 / 5) / 2`. -/
theorem mdsScore_antipodal_twoOffsetSpheresCloud {j : Fin 3} (hj : j = 1 ∨ j = 2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    mdsScore twoOffsetSpheresCloud interiorCloud_twoOffsetSpheresCloud_nonempty
      (WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ))
      (-(WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ))) =
      (Real.sqrt (72 / 425) + 4 / 5) / 2 := by
  rw [mdsScore_def, interiorCloud_twoOffsetSpheresCloud, card_twoOffsetWaistCloud,
    twoOffset_waist_sum_eq]
  have e1 : (4 / 5 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1 =
      WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0] := r3_ext' (by simp) (by simp) (by simp)
  have e2 : (-(4 / 5) : ℝ) • EuclideanSpace.single (1 : Fin 3) 1 =
      WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0] := by
    refine r3_ext' (by simp) (by simp; norm_num) (by simp)
  have e3 : (4 / 5 : ℝ) • EuclideanSpace.single (2 : Fin 3) 1 =
      WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5] := r3_ext' (by simp) (by simp) (by simp)
  have e4 : (-(4 / 5) : ℝ) • EuclideanSpace.single (2 : Fin 3) 1 =
      WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] := by
    refine r3_ext' (by simp) (by simp) (by simp; norm_num)
  rcases hj with rfl | rfl
  · have h1 := segDist_antipodal_twoOffset_same (Or.inl ⟨rfl, rfl⟩) hσ (Or.inl rfl)
    have h2 := segDist_antipodal_twoOffset_same (Or.inl ⟨rfl, rfl⟩) hσ (Or.inr rfl)
    have h3 := segDist_antipodal_twoOffset_perp (Or.inl ⟨rfl, rfl⟩) hσ (Or.inl rfl)
    have h4 := segDist_antipodal_twoOffset_perp (Or.inl ⟨rfl, rfl⟩) hσ (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at h1 h2 h3 h4
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
    rw [h1, h2, h3, h4]; norm_num; ring
  · have h1 := segDist_antipodal_twoOffset_perp (Or.inr ⟨rfl, rfl⟩) hσ (Or.inl rfl)
    have h2 := segDist_antipodal_twoOffset_perp (Or.inr ⟨rfl, rfl⟩) hσ (Or.inr rfl)
    have h3 := segDist_antipodal_twoOffset_same (Or.inr ⟨rfl, rfl⟩) hσ (Or.inl rfl)
    have h4 := segDist_antipodal_twoOffset_same (Or.inr ⟨rfl, rfl⟩) hσ (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at h1 h2 h3 h4
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
    rw [h1, h2, h3, h4]; norm_num; ring

private lemma segDist_ge_of_quad {u v p : R3} {c : ℝ} (_hc : 0 ≤ c) (hne : u ≠ v)
    (h : (inner ℝ (p - u) (v - u) ≤ 0 ∧ c ^ 2 ≤ dist p u ^ 2) ∨
         (dist u v ^ 2 ≤ inner ℝ (p - u) (v - u) ∧ c ^ 2 ≤ dist p v ^ 2) ∨
         (c ^ 2 * dist u v ^ 2 ≤
           dist u v ^ 2 * dist p u ^ 2 - inner ℝ (p - u) (v - u) ^ 2)) :
    c ≤ segDist u v p := by
  rw [segDist_eq_dist_segProj, segProj_def]
  set t : ℝ := segProjParam u v p
  have ht_eq : t = max 0 (min 1 (inner ℝ (p - u) (v - u) / ‖v - u‖ ^ 2)) := by
    simp only [t, segProjParam_def, hne, ite_false]
  have ht0 : 0 ≤ t := by rw [ht_eq]; exact le_max_left _ _
  have ht1 : t ≤ 1 := by rw [ht_eq]; exact max_le zero_le_one (min_le_left _ _)
  have hnorm_uv : ‖v - u‖ = dist u v := by rw [dist_comm, dist_eq_norm]
  have hnorm_pu : ‖p - u‖ = dist p u := dist_eq_norm p u
  have hdist_sq : dist p (AffineMap.lineMap u v t) ^ 2 =
      dist p u ^ 2 - 2 * t * inner ℝ (p - u) (v - u) + t ^ 2 * dist u v ^ 2 := by
    rw [AffineMap.lineMap_apply_module, dist_eq_norm]
    have hsub : p - ((1 - t) • u + t • v) = (p - u) - t • (v - u) := by module
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0, hnorm_pu, hnorm_uv,
      real_inner_smul_right]
    ring
  refine r3_le_dist_of_sq' ?_
  rcases h with ⟨hdot, hdu⟩ | ⟨hdv_dot, hdv⟩ | hquad
  · have h2t : 0 ≤ -2 * t * inner ℝ (p - u) (v - u) := by
      nlinarith
    have hsq : 0 ≤ t ^ 2 * dist u v ^ 2 := mul_nonneg (sq_nonneg t) (sq_nonneg _)
    linarith
  · have hdv_eq : dist p v ^ 2 =
        dist p u ^ 2 - 2 * inner ℝ (p - u) (v - u) + dist u v ^ 2 := by
      rw [dist_eq_norm]
      have hsub : p - v = (p - u) - (v - u) := by module
      rw [hsub, norm_sub_sq_real, hnorm_pu, hnorm_uv]
    have hdiff : dist p (AffineMap.lineMap u v t) ^ 2 - dist p v ^ 2 =
        (1 - t) * (2 * (inner ℝ (p - u) (v - u) - dist u v ^ 2) +
          (1 - t) * dist u v ^ 2) := by
      rw [hdist_sq, hdv_eq]; ring
    have hpos : 0 ≤ (1 - t) * (2 * (inner ℝ (p - u) (v - u) - dist u v ^ 2) +
        (1 - t) * dist u v ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (dist u v)])
    linarith
  · have hd2_pos : 0 < dist u v ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
    have hmul : dist u v ^ 2 * c ^ 2 ≤
        dist u v ^ 2 * dist p (AffineMap.lineMap u v t) ^ 2 := by
      have hid : dist u v ^ 2 * dist p (AffineMap.lineMap u v t) ^ 2 =
          (dist u v ^ 2 * dist p u ^ 2 - inner ℝ (p - u) (v - u) ^ 2) +
            (t * dist u v ^ 2 - inner ℝ (p - u) (v - u)) ^ 2 := by
        rw [hdist_sq]; ring
      linarith [sq_nonneg (t * dist u v ^ 2 - inner ℝ (p - u) (v - u))]
    exact le_of_mul_le_mul_left hmul hd2_pos

private def osSub3 (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

private def osDot25 (a b : ℤ × ℤ × ℤ) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private def osNormSq25 (a : ℤ × ℤ × ℤ) : ℤ := a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2

private def osISqrt (n : ℕ) : ℕ :=
  if 36 ≤ n then 6
  else if 25 ≤ n then 5
  else if 16 ≤ n then 4
  else if 9 ≤ n then 3
  else if 4 ≤ n then 2
  else if 1 ≤ n then 1
  else 0

private lemma osISqrt_sq_le (n : ℕ) : osISqrt n * osISqrt n ≤ n := by
  dsimp only [osISqrt]
  split_ifs <;> omega

private def osMinM (k₁ k₂ kw : Fin 14) : ℕ :=
  let uv := osSub3 (osCoords' k₂) (osCoords' k₁)
  let wu := osSub3 (osCoords' kw) (osCoords' k₁)
  let wv := osSub3 (osCoords' kw) (osCoords' k₂)
  let duv := osNormSq25 uv
  let dot := osDot25 wu uv
  let du := osNormSq25 wu
  let dv := osNormSq25 wv
  if dot ≤ 0 then osISqrt du.toNat
  else if duv ≤ dot then osISqrt dv.toNat
  else osISqrt ((duv * du - dot * dot).toNat / duv.toNat)

private lemma os_duv_pos_of_ne :
    ∀ k₁ k₂ : Fin 14, k₁ ≠ k₂ → 0 < osNormSq25 (osSub3 (osCoords' k₂) (osCoords' k₁)) := by
  decide

private lemma os_disc_nonneg :
    ∀ k₁ k₂ kw : Fin 14,
      0 ≤ osNormSq25 (osSub3 (osCoords' k₂) (osCoords' k₁)) *
            osNormSq25 (osSub3 (osCoords' kw) (osCoords' k₁)) -
          osDot25 (osSub3 (osCoords' kw) (osCoords' k₁))
            (osSub3 (osCoords' k₂) (osCoords' k₁)) ^ 2 := by
  decide

private lemma os_nonantipodal_minM_sum :
    ∀ k₁ k₂ : Fin 14,
      k₁ ≠ 5 → k₁ ≠ 6 → k₁ ≠ 7 → k₁ ≠ 8 →
      k₂ ≠ 5 → k₂ ≠ 6 → k₂ ≠ 7 → k₂ ≠ 8 →
      k₁ ≠ k₂ →
      ((osCoords' k₂).1 ≠ -(osCoords' k₁).1 ∨
       (osCoords' k₂).2.1 ≠ -(osCoords' k₁).2.1 ∨
       (osCoords' k₂).2.2 ≠ -(osCoords' k₁).2.2 ∨
       (osCoords' k₁).1 * (osCoords' k₁).1 ≠ 9) →
      13 ≤ osMinM k₁ k₂ 5 + osMinM k₁ k₂ 6 + osMinM k₁ k₂ 7 + osMinM k₁ k₂ 8 := by
  decide

private lemma dist_osPt_sq (k₁ k₂ : Fin 14) :
    dist (osPt' k₁) (osPt' k₂) ^ 2 =
      (osNormSq25 (osSub3 (osCoords' k₂) (osCoords' k₁)) : ℝ) / 25 := by
  rw [dist_comm, r3_dist_sq']
  simp only [osPt', osNormSq25, osSub3]
  push_cast
  ring

private lemma inner_osPt_eq (k₁ k₂ kw : Fin 14) :
    inner ℝ (osPt' kw - osPt' k₁) (osPt' k₂ - osPt' k₁) =
      (osDot25 (osSub3 (osCoords' kw) (osCoords' k₁))
        (osSub3 (osCoords' k₂) (osCoords' k₁)) : ℝ) / 25 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [osPt', osDot25, osSub3, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, star_trivial]
  push_cast
  ring

private lemma osMinM_div_5_le_segDist {k₁ k₂ : Fin 14} (hk : k₁ ≠ k₂) (kw : Fin 14) :
    (osMinM k₁ k₂ kw : ℝ) / 5 ≤ segDist (osPt' k₁) (osPt' k₂) (osPt' kw) := by
  have hne : osPt' k₁ ≠ osPt' k₂ := fun h ↦ hk (osPt_injective' h)
  refine segDist_ge_of_quad (by positivity) hne ?_
  set uv := osSub3 (osCoords' k₂) (osCoords' k₁)
  set wu := osSub3 (osCoords' kw) (osCoords' k₁)
  set wv := osSub3 (osCoords' kw) (osCoords' k₂)
  set duv : ℤ := osNormSq25 uv
  set dot : ℤ := osDot25 wu uv
  set du : ℤ := osNormSq25 wu
  set dv : ℤ := osNormSq25 wv
  have hduv_pos : 0 < duv := os_duv_pos_of_ne k₁ k₂ hk
  have hdu_nn : 0 ≤ du :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hdv_nn : 0 ≤ dv :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hdisc_nn : 0 ≤ duv * du - dot * dot := by
    simpa [uv, wu, duv, du, dot, sq] using os_disc_nonneg k₁ k₂ kw
  have hdist_uv : dist (osPt' k₁) (osPt' k₂) ^ 2 = (duv : ℝ) / 25 := dist_osPt_sq k₁ k₂
  have hdist_pu : dist (osPt' kw) (osPt' k₁) ^ 2 = (du : ℝ) / 25 := by
    rw [dist_comm]; exact dist_osPt_sq k₁ kw
  have hdist_pv : dist (osPt' kw) (osPt' k₂) ^ 2 = (dv : ℝ) / 25 := by
    rw [dist_comm]; exact dist_osPt_sq k₂ kw
  have hinner : inner ℝ (osPt' kw - osPt' k₁) (osPt' k₂ - osPt' k₁) = (dot : ℝ) / 25 :=
    inner_osPt_eq k₁ k₂ kw
  by_cases hdot : dot ≤ 0
  · left
    have hM_def : osMinM k₁ k₂ kw = osISqrt du.toNat := by
      simp only [osMinM, uv, wu, dot, du, hdot, ite_true]
    have hM_nat : osMinM k₁ k₂ kw * osMinM k₁ k₂ kw ≤ du.toNat := by
      rw [hM_def]; exact osISqrt_sq_le du.toNat
    have hM_real : (osMinM k₁ k₂ kw : ℝ) ^ 2 ≤ (du : ℝ) := by
      rw [sq]
      have hcast : ((osMinM k₁ k₂ kw * osMinM k₁ k₂ kw : ℕ) : ℝ) ≤ (du.toNat : ℕ) := by
        exact_mod_cast hM_nat
      have hto : (du.toNat : ℝ) = (du : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hdu_nn
      push_cast at hcast
      linarith
    refine ⟨by
      rw [hinner]
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hdot) (by norm_num), ?_⟩
    rw [hdist_pu, div_pow]
    linarith
  · by_cases hdv_dot : duv ≤ dot
    · right; left
      have hM_def : osMinM k₁ k₂ kw = osISqrt dv.toNat := by
        simp only [osMinM, uv, wu, wv, duv, dot, dv, hdot, hdv_dot, ite_false, ite_true]
      have hM_nat : osMinM k₁ k₂ kw * osMinM k₁ k₂ kw ≤ dv.toNat := by
        rw [hM_def]; exact osISqrt_sq_le dv.toNat
      have hM_real : (osMinM k₁ k₂ kw : ℝ) ^ 2 ≤ (dv : ℝ) := by
        rw [sq]
        have hcast : ((osMinM k₁ k₂ kw * osMinM k₁ k₂ kw : ℕ) : ℝ) ≤ (dv.toNat : ℕ) := by
          exact_mod_cast hM_nat
        have hto : (dv.toNat : ℝ) = (dv : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hdv_nn
        push_cast at hcast
        linarith
      refine ⟨by
        rw [hdist_uv, hinner]
        linarith [show (duv : ℝ) ≤ dot by exact_mod_cast hdv_dot], ?_⟩
      rw [hdist_pv, div_pow]
      linarith
    · right; right
      have hM_def :
          osMinM k₁ k₂ kw = osISqrt ((duv * du - dot * dot).toNat / duv.toNat) := by
        simp only [osMinM, uv, wu, duv, dot, du, hdot, hdv_dot, ite_false]
      have hM_div : osMinM k₁ k₂ kw * osMinM k₁ k₂ kw ≤
          (duv * du - dot * dot).toNat / duv.toNat := by
        rw [hM_def]; exact osISqrt_sq_le _
      have hM_mul : (osMinM k₁ k₂ kw * osMinM k₁ k₂ kw) * duv.toNat ≤
          (duv * du - dot * dot).toNat :=
        (Nat.mul_le_mul_right duv.toNat hM_div).trans (Nat.div_mul_le_self _ _)
      have hM_real : (osMinM k₁ k₂ kw : ℝ) ^ 2 * (duv : ℝ) ≤
          (duv : ℝ) * (du : ℝ) - (dot : ℝ) ^ 2 := by
        have hcast : ((osMinM k₁ k₂ kw * osMinM k₁ k₂ kw * duv.toNat : ℕ) : ℝ) ≤
            ((duv * du - dot * dot).toNat : ℕ) := by exact_mod_cast hM_mul
        have h1 : (duv.toNat : ℝ) = (duv : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hduv_pos.le
        have h2 : ((duv * du - dot * dot).toNat : ℝ) = (duv : ℝ) * (du : ℝ) - (dot : ℝ) ^ 2 := by
          have := Int.toNat_of_nonneg hdisc_nn
          have h2' : ((duv * du - dot * dot).toNat : ℝ) = ((duv * du - dot * dot : ℤ) : ℝ) := by
            exact_mod_cast this
          push_cast at h2'
          linarith [h2']
        push_cast at hcast
        rw [h1, h2] at hcast
        linarith
      rw [hdist_uv, hdist_pu, hinner, div_pow]
      linarith

private lemma twoOffset_nonantipodal_mds_ge {u' v' : R3}
    (hu' : u' ∈ twoOffsetOuterCloud) (hv' : v' ∈ twoOffsetOuterCloud) (hne : u' ≠ v')
    (hnon : v' ≠ -u' ∨ |u' 0| ≠ 3 / 5) :
    61 / 100 ≤
      mdsScore twoOffsetSpheresCloud interiorCloud_twoOffsetSpheresCloud_nonempty u' v' := by
  have hmem : ∀ z ∈ twoOffsetOuterCloud, ∃ k : Fin 14,
      k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ osPt' k = z := by
    intro z hz
    rw [twoOffsetOuterCloud_def, Finset.mem_sdiff, twoOffsetSpheresCloud_eq_image',
      Finset.mem_image] at hz
    rcases hz with ⟨⟨k, -, rfl⟩, hnw⟩
    refine ⟨k, ?_, ?_, ?_, ?_, rfl⟩ <;> intro hk <;> subst hk <;>
      exact hnw (by simp [osPt', osCoords', mem_twoOffsetWaistCloud_iff])
  rw [mdsScore_def, interiorCloud_twoOffsetSpheresCloud, card_twoOffsetWaistCloud,
    twoOffset_waist_sum_eq]
  norm_num only [Nat.cast_ofNat]
  rcases hmem u' hu' with ⟨k₁, h15, h16, h17, h18, rfl⟩
  rcases hmem v' hv' with ⟨k₂, h25, h26, h27, h28, rfl⟩
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg osPt' h)
  have hcoord :
      (osCoords' k₂).1 ≠ -(osCoords' k₁).1 ∨
      (osCoords' k₂).2.1 ≠ -(osCoords' k₁).2.1 ∨
      (osCoords' k₂).2.2 ≠ -(osCoords' k₁).2.2 ∨
      (osCoords' k₁).1 * (osCoords' k₁).1 ≠ 9 := by
    rcases hnon with hv_ne | hu0_ne
    · by_contra! hc
      apply hv_ne
      refine r3_ext' ?_ ?_ ?_ <;> simp only [osPt', PiLp.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      · rw [hc.1]; push_cast; ring
      · rw [hc.2.1]; push_cast; ring
      · rw [hc.2.2.1]; push_cast; ring
    · right; right; right
      intro hsq
      apply hu0_ne
      simp only [osPt']
      have hfac : ((osCoords' k₁).1 - 3) * ((osCoords' k₁).1 + 3) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · rw [show (osCoords' k₁).1 = 3 by linarith]; norm_num
      · rw [show (osCoords' k₁).1 = -3 by linarith]; norm_num
  have hsum_nat := os_nonantipodal_minM_sum k₁ k₂ h15 h16 h17 h18 h25 h26 h27 h28 hk_ne hcoord
  have hsum_real : (13 : ℝ) / 5 ≤
      (osMinM k₁ k₂ 5 : ℝ) / 5 + (osMinM k₁ k₂ 6 : ℝ) / 5 +
      (osMinM k₁ k₂ 7 : ℝ) / 5 + (osMinM k₁ k₂ 8 : ℝ) / 5 := by
    have : (13 : ℝ) ≤ (osMinM k₁ k₂ 5 : ℝ) + (osMinM k₁ k₂ 6 : ℝ) +
        (osMinM k₁ k₂ 7 : ℝ) + (osMinM k₁ k₂ 8 : ℝ) := by exact_mod_cast hsum_nat
    linarith
  have hm5 := osMinM_div_5_le_segDist hk_ne 5
  have hm6 := osMinM_div_5_le_segDist hk_ne 6
  have hm7 := osMinM_div_5_le_segDist hk_ne 7
  have hm8 := osMinM_div_5_le_segDist hk_ne 8
  have hw5 : osPt' 5 = WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0] :=
    r3_ext' (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords'])
  have hw6 : osPt' 6 = WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0] :=
    r3_ext' (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords'])
  have hw7 : osPt' 7 = WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5] :=
    r3_ext' (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords'])
  have hw8 : osPt' 8 = WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] :=
    r3_ext' (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
      (by norm_num [osPt', osCoords'])
  rw [hw5] at hm5; rw [hw6] at hm6; rw [hw7] at hm7; rw [hw8] at hm8
  linarith

/-- Every antipodal ring-to-ring segment of `twoOffsetSpheresCloud` is an optimal hull segment
(`IsBestHullSegment`) and passes through the origin `0` at its midpoint. -/
theorem isBestHullSegment_antipodal_twoOffsetSpheresCloud {j : Fin 3} (hj : j = 1 ∨ j = 2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsBestHullSegment twoOffsetSpheresCloud interiorCloud_twoOffsetSpheresCloud_nonempty
      (WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ))
      (-(WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ))) ∧
    midpoint ℝ
      (WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ))
      (-(WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ))) = 0 := by
  let u : R3 := WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ • EuclideanSpace.single j (1 : ℝ)
  have hu_mem : u ∈ convexHullVertices twoOffsetSpheresCloud := by
    rw [convexHullVertices_twoOffsetSpheresCloud, twoOffsetOuterCloud_def, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rcases hj with rfl | rfl
      · convert twoOffset_ring_mem (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl) hσ using 1
        refine r3_ext' ?_ ?_ ?_ <;> simp [u]; ring
      · convert twoOffset_ring_mem (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) hσ using 1
        refine r3_ext' ?_ ?_ ?_ <;> simp [u]; ring
    · intro hw
      rcases hj with rfl | rfl <;>
        rcases mem_twoOffsetWaistCloud_iff.mp hw with h | h | h | h
      all_goals have := congrArg (fun v : R3 ↦ v 0) h; norm_num [u] at this
  have hv_mem : -u ∈ convexHullVertices twoOffsetSpheresCloud := by
    rw [convexHullVertices_twoOffsetSpheresCloud, twoOffsetOuterCloud_def, Finset.mem_sdiff]
    refine ⟨twoOffset_neg_mem (by rw [convexHullVertices_twoOffsetSpheresCloud,
      twoOffsetOuterCloud_def, Finset.mem_sdiff] at hu_mem; exact hu_mem.1), fun hw ↦ ?_⟩
    rcases hj with rfl | rfl <;> rcases mem_twoOffsetWaistCloud_iff.mp hw with h | h | h | h
    all_goals have := congrArg (fun v : R3 ↦ v 0) h; norm_num [u] at this
  have hne : u ≠ -u := fun h ↦ by
    have := congrArg (fun v : R3 ↦ v 0) h; rcases hj with rfl | rfl <;> norm_num [u] at this
  have hsqrt_lt : Real.sqrt (72 / 425) < 21 / 50 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hmds_u := mdsScore_antipodal_twoOffsetSpheresCloud hj hσ
  have hmds_lt :
      mdsScore twoOffsetSpheresCloud interiorCloud_twoOffsetSpheresCloud_nonempty u (-u) <
        61 / 100 := by
    dsimp only [u]; rw [hmds_u]; linarith
  have hmid0 : midpoint ℝ u (-u) = 0 := by
    rw [midpoint_eq_smul_add, add_neg_cancel, smul_zero]
  refine ⟨(isBestHullSegment_iff _ _ _ _).mpr
    ⟨hu_mem, hv_mem, hne, fun u' hu' v' hv' hne' ↦ ?_⟩, hmid0⟩
  rw [convexHullVertices_twoOffsetSpheresCloud] at hu' hv'
  by_cases hanti : v' = -u' ∧ |u' 0| = 3 / 5
  · rcases hanti with ⟨rfl, hu0⟩
    rw [twoOffsetOuterCloud_def, Finset.mem_sdiff, twoOffsetSpheresCloud_eq_image',
      Finset.mem_image] at hu'
    rcases hu' with ⟨⟨k, -, rfl⟩, _⟩
    have ring_pt : ∀ (j' : Fin 3) (σ' : ℝ), (j' = 1 ∨ j' = 2) → (σ' = 1 ∨ σ' = -1) →
        (osPt' k = WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] + σ' • EuclideanSpace.single j' (1 : ℝ) ∨
         osPt' k = -(WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0] +
           σ' • EuclideanSpace.single j' (1 : ℝ))) →
        mdsScore twoOffsetSpheresCloud interiorCloud_twoOffsetSpheresCloud_nonempty u (-u) ≤
          mdsScore twoOffsetSpheresCloud interiorCloud_twoOffsetSpheresCloud_nonempty
            (osPt' k) (-(osPt' k)) := by
      rintro j' σ' hj' hσ' (hpos | hneg)
      · rw [hpos, mdsScore_antipodal_twoOffsetSpheresCloud hj' hσ']; dsimp only [u]; rw [hmds_u]
      · rw [hneg, neg_neg]
        nth_rw 2 [mdsScore_symm]
        rw [mdsScore_antipodal_twoOffsetSpheresCloud hj' hσ']
        dsimp only [u]; rw [hmds_u]
    fin_cases k <;> try (exfalso; norm_num [osPt', osCoords'] at hu0; done)
    · exact ring_pt 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl (r3_ext'
        (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
        (by norm_num [osPt', osCoords'])))
    · exact ring_pt 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl (r3_ext'
        (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
        (by norm_num [osPt', osCoords'])))
    · exact ring_pt 2 1 (Or.inr rfl) (Or.inl rfl) (Or.inl (r3_ext'
        (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
        (by norm_num [osPt', osCoords'])))
    · exact ring_pt 2 (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl (r3_ext'
        (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
        (by norm_num [osPt', osCoords'])))
    · exact ring_pt 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr (r3_ext'
        (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
        (by norm_num [osPt', osCoords'])))
    · exact ring_pt 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inr (r3_ext'
        (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
        (by norm_num [osPt', osCoords'])))
    · exact ring_pt 2 (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr (r3_ext'
        (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
        (by norm_num [osPt', osCoords'])))
    · exact ring_pt 2 1 (Or.inr rfl) (Or.inl rfl) (Or.inr (r3_ext'
        (by norm_num [osPt', osCoords']) (by norm_num [osPt', osCoords'])
        (by norm_num [osPt', osCoords'])))
  · exact hmds_lt.le.trans (twoOffset_nonantipodal_mds_ge hu' hv' hne' (not_and_or.mp hanti))

/-- Exact convex-hull vertex pair count on `twoOffsetSpheresCloud` (`10` vertices give `45` pairs).
-/
theorem hullPairCount_twoOffsetSpheresCloud : hullPairCount twoOffsetSpheresCloud = 45 := by
  rw [hullPairCount_eq_choose, convexHullVertices_twoOffsetSpheresCloud, card_twoOffsetOuterCloud]
  decide

end LargestEmptySphere

end Papers.arxiv_2401_07593
