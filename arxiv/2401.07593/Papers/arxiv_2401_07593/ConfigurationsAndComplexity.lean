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

public import Papers.arxiv_2401_07593.ConvexHullSegments
public import Papers.arxiv_2401_07593.EmptySphere
public import Papers.arxiv_2401_07593.MieAlgorithm

/-!
# Point Cloud Configurations, Exact LESP Analysis, and Asymptotic Complexity

Formalization of the two 3D point-cloud configurations, their convex-hull / MDS / empty-sphere
properties, and the complexity bounds from Sections 4, 4.1.2, 5.1, 5.2, and 5.3 of Netzer Moriya,
*The Largest Empty Sphere Problem in 3D Hollowed Point Clouds* (`arXiv:2401.07593`).

1. **Configuration 1 (`octahedralShellCloud`)**: 12-point 3D octahedral shell combining 6 inner
   points `± e_i` (`octahedralInnerShell`) and 6 outer points `± (6 / 5) • e_i`
   (`octahedralOuterShell`). We characterize its convex hull as $\{|x_0| + |x_1| + |x_2| \le 6/5\}$,
   prove `convexHullVertices octahedralShellCloud = octahedralOuterShell`,
   `interiorCloud octahedralShellCloud = octahedralInnerShell`, `0` lies in the convex hull
   interior, `⟨0, 1⟩` is the unique largest empty sphere, antipodal outer-hull segments attain
   minimum `mdsScore = 2 / 3` (`isBestHullSegment_antipodal_octahedralShellCloud`), and give
   a concrete 3D witness (`argMax_auxPhi_fails_on_octahedralShellCloud`) showing that maximizing
   `auxPhi` does not recover the largest empty sphere.
2. **Configuration 2 (`twoOffsetSpheresCloud`)**: 14-point 3D cloud from two offset unit spheres
   at `(±3/5, 0, 0)` sharing four waist points `(0, ±4/5, 0)` and `(0, 0, ±4/5)`. We prove
   `card_twoOffsetSpheresCloud = 14`, `interiorCloud_twoOffsetSpheresCloud_nonempty`, feasibility
   and `9` contact sites for both offset spheres, and feasibility of `⟨0, 4/5⟩` in the interior.
3. **Asymptotic and concrete complexity (Sections 4.1.2 & 5.3)**: we define `hullComplexity`,
   `pairGenComplexity`, and `overallComplexity`, prove `Θ(n^2)` and `o`-dominance relations,
   and bridge them to concrete algorithm operation counts (`hullPairCount`, `mdsEvalCount`,
   `segmentScanEvalCount`) on finite point clouds `P`.

## Main declarations

* **Configuration 1**: `LargestEmptySphere.octahedralInnerShell`, `octahedralInnerShell_def`,
  `mem_octahedralInnerShell_iff`, `card_octahedralInnerShell`, `octahedralOuterShell`,
  `octahedralOuterShell_def`, `mem_octahedralOuterShell_iff`, `card_octahedralOuterShell`,
  `octahedralShellCloud`, `octahedralShellCloud_def`, `mem_octahedralShellCloud_iff`,
  `octahedralShellCloud_nonempty`, `card_octahedralShellCloud`,
  `mem_convexHull_octahedralShellCloud_l1_le`, `mem_convexHull_octahedralShellCloud_iff_l1_le`,
  `convexHullVertices_octahedralShellCloud`, `interiorCloud_octahedralShellCloud`,
  `interiorCloud_octahedralShellCloud_nonempty`, `card_interiorCloud_octahedralShellCloud`,
  `zero_mem_interior_convexHull_octahedralShellCloud`, `isLargestEmptySphere_octahedralShellCloud`,
  `eq_zero_of_isLargestEmptySphere_octahedralShellCloud`, `mdsScore_antipodal_octahedralShellCloud`,
  `two_thirds_lt_mdsScore_nonantipodal_octahedralShellCloud`,
  `isBestHullSegment_antipodal_octahedralShellCloud`,
  `argMax_auxPhi_fails_on_octahedralShellCloud`.
* **Configuration 2**: `LargestEmptySphere.twoOffsetSpheresCloud`, `twoOffsetSpheresCloud_def`,
  `mem_twoOffsetSpheresCloud_iff`, `twoOffsetSpheresCloud_nonempty`, `card_twoOffsetSpheresCloud`,
  `interiorCloud_twoOffsetSpheresCloud_nonempty`, `leftOffsetSphere_isFeasibleEmptySphere`,
  `rightOffsetSphere_isFeasibleEmptySphere`, `waistSphere_isFeasibleEmptySphere`.
* **Complexity**: `LargestEmptySphere.hullComplexity`, `hullComplexity_def`,
  `pairGenComplexity`, `pairGenComplexity_def`, `overallComplexity`, `overallComplexity_def`,
  `hullComplexity_nonneg`, `pairGenComplexity_nonneg`, `overallComplexity_nonneg`,
  `hullComplexity_le_overallComplexity`, `hullComplexity_isLittleO_pairGenComplexity`,
  `hullComplexity_isLittleO_overallComplexity`, `hullPairCount`, `hullPairCount_def`,
  `mdsEvalCount`, `mdsEvalCount_def`, `segmentScanEvalCount`, `segmentScanEvalCount_def`,
  `hullPairCount_eq_choose`, `hullPairCount_le_card_sq`,
  `hullPairCount_le_pairGenComplexity_of_hull_fraction`, `hullPairCount_le_fifty_pairGenComplexity`,
  `mdsEvalCount_le_cube`, `card_candidateSpheres_segmentSample_le`, `segmentScanEvalCount_le_sq`,
  `pairGenComplexity_isTheta_sq`, `overallComplexity_isTheta_sq`,
  `firstOrderSegmentScan_isLittleO_hullComplexity`, `firstOrderLes_isTheta_hullComplexity`,
  `firstOrderLes_isLittleO_overallComplexity`, `hullPairCount_octahedralShellCloud`,
  `mdsEvalCount_octahedralShellCloud`, `segmentScanEvalCount_octahedralShellCloud`.

## Source correspondence

`Largest_Empty_Sphere_Problem_4.tex`: Sections 4, 5.1, 5.2
(lines 183--185, 305--362) for `octahedralShellCloud` and `twoOffsetSpheresCloud`; Sections 4.1.2,
5.3 (lines 241--251, 363--383) for concrete and asymptotic complexity; Section 3.1 (line 153)
objective comparison by `argMax_auxPhi_fails_on_octahedralShellCloud`.
-/

public section

namespace Papers.arxiv_2401_07593

namespace LargestEmptySphere

open Filter Set

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### Private `ℝ³` Coordinate and Convexity Helpers -/

section Helpers

private lemma r3_ext {x y : R3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma r3_norm_sq (u : R3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, pow_two]

private lemma r3_dist_sq (x y : R3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, r3_norm_sq]; simp

private lemma r3_dist_eq_of_sq {x y : R3} {r : ℝ} (hr : 0 ≤ r) (hsq : dist x y ^ 2 = r ^ 2) :
    dist x y = r := by nlinarith [dist_nonneg (x := x) (y := y)]

private lemma r3_le_dist_of_sq {x y : R3} {r : ℝ} (hsq : r ^ 2 ≤ dist x y ^ 2) : r ≤ dist x y := by
  by_cases hr : 0 ≤ r <;> [nlinarith [dist_nonneg (x := x) (y := y)];
    linarith [dist_nonneg (x := x) (y := y)]]

private lemma r3_dist_lt_of_sq {x y : R3} {r : ℝ} (hr : 0 ≤ r) (hsq : dist x y ^ 2 < r ^ 2) :
    dist x y < r := by nlinarith [dist_nonneg (x := x) (y := y)]

private noncomputable def axisPt (r σ : ℝ) (i : Fin 3) : R3 :=
  σ • r • EuclideanSpace.single i (1 : ℝ)

private lemma axisPt_apply (r σ : ℝ) (i j : Fin 3) :
    axisPt r σ i j = if j = i then σ * r else 0 := by
  simp only [axisPt, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]; split_ifs <;> ring

private lemma axisPt_l1 (r σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (i : Fin 3) :
    |axisPt r σ i 0| + |axisPt r σ i 1| + |axisPt r σ i 2| = |r| := by
  simp only [axisPt_apply]; fin_cases i <;> rcases hσ with rfl | rfl <;> simp

private lemma axisPt_inj {r : ℝ} (hr : r ≠ 0) {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    {i₁ i₂ : Fin 3} (heq : axisPt r σ₁ i₁ = axisPt r σ₂ i₂) : σ₁ = σ₂ ∧ i₁ = i₂ := by
  have h1 : σ₁ ≠ 0 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hcoord := congrArg (fun v : R3 ↦ v i₁) heq
  simp only [axisPt_apply, ↓reduceIte] at hcoord
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte] at hcoord; exact ⟨mul_right_cancel₀ hr hcoord, rfl⟩
  · simp only [hi, ↓reduceIte, mul_eq_zero, h1, hr, or_self] at hcoord

private lemma mem_axisImage_iff (r : ℝ) (x : R3) :
    x ∈ (({(1 : ℝ), -1} : Finset ℝ) ×ˢ (Finset.univ : Finset (Fin 3))).image
        (fun p ↦ p.1 • r • EuclideanSpace.single p.2 (1 : ℝ)) ↔
      ∃ (σ : ℝ) (i : Fin 3), (σ = 1 ∨ σ = -1) ∧ x = axisPt r σ i := by
  rw [Finset.mem_image]; constructor
  · rintro ⟨⟨σ, i⟩, hp, rfl⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      and_true] at hp
    exact ⟨σ, i, hp, rfl⟩
  · rintro ⟨σ, i, hσ, rfl⟩; exact ⟨(σ, i), by simp [hσ], rfl⟩

private lemma axisPt_card (r : ℝ) (hr : r ≠ 0) :
    ((({(1 : ℝ), -1} : Finset ℝ) ×ˢ (Finset.univ : Finset (Fin 3))).image
      (fun p ↦ axisPt r p.1 p.2)).card = 6 := by
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_pair (by norm_num), Finset.card_univ, Fintype.card_fin]
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true] at ha hb
    rcases axisPt_inj hr ha hab with ⟨h1, h2⟩; exact Prod.ext h1 h2

private lemma zero_mem_convexHull_of_axes {S : Set R3} (r : Fin 3 → ℝ)
    (hmem : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ i, axisPt (r i) σ i ∈ S) :
    (0 : R3) ∈ convexHull ℝ S := by
  have hzero : (0 : R3) = (1 / 2 : ℝ) • axisPt (r 0) 1 0 + (1 / 2 : ℝ) • axisPt (r 0) (-1) 0 := by
    ext j; simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axisPt_apply]
    split_ifs <;> ring
  rw [hzero]; exact (convex_convexHull ℝ S) (subset_convexHull ℝ S (hmem 1 (Or.inl rfl) 0))
    (subset_convexHull ℝ S (hmem (-1) (Or.inr rfl) 0)) (by norm_num) (by norm_num) (by norm_num)

private lemma l1_weighted_subset_convexHull {S : Set R3} (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i)
    (hmem : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ i, axisPt (r i) σ i ∈ S) :
    {x : R3 | (∑ i : Fin 3, |x i| / r i) ≤ 1} ⊆ convexHull ℝ S := by
  intro x hx; change (∑ i : Fin 3, |x i| / r i) ≤ 1 at hx
  let w : Option (Fin 3) → ℝ := fun o ↦ match o with
    | none => 1 - ∑ i : Fin 3, |x i| / r i | some i => |x i| / r i
  let z : Option (Fin 3) → R3 := fun o ↦ match o with
    | none => 0 | some i => axisPt (r i) (if 0 ≤ x i then 1 else -1) i
  have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin 3))), 0 ≤ w o := fun o _ ↦ by
    rcases o with _ | i; · exact sub_nonneg.mpr hx
    · exact div_nonneg (abs_nonneg _) (hr i).le
  have hw1 : ∑ o ∈ (Finset.univ : Finset (Option (Fin 3))), w o = 1 := by
    rw [Fintype.sum_option]; dsimp only [w]; ring
  have hz : ∀ o ∈ (Finset.univ : Finset (Option (Fin 3))), z o ∈ convexHull ℝ S := fun o _ ↦ by
    rcases o with _ | i; · exact zero_mem_convexHull_of_axes r hmem
    · apply subset_convexHull ℝ S; apply hmem; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hterm : ∀ i : Fin 3, w (some i) • z (some i) = x i • EuclideanSpace.single i (1 : ℝ) := by
    intro i; simp only [w, z, axisPt, smul_smul]; congr 1; have hrne := (hr i).ne'
    split_ifs with hsign
    · rw [abs_of_nonneg hsign]; field_simp
    · rw [abs_of_neg (not_le.mp hsign)]; field_simp
  have hsum : (Finset.univ : Finset (Option (Fin 3))).centerMass w z = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Fintype.sum_option]
    simp only [z, smul_zero, zero_add, hterm, Fin.sum_univ_three]; ext j; fin_cases j <;> simp
  rw [← hsum]; exact (convex_convexHull ℝ S).centerMass_mem hw0 (by rw [hw1]; exact zero_lt_one) hz

private lemma zero_mem_interior_convexHull_of_axes {S : Set R3} (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 < r i) (hmem : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ i, axisPt (r i) σ i ∈ S) :
    (0 : R3) ∈ interior (convexHull ℝ S) := by
  let m : ℝ := min (r 0) (min (r 1) (r 2))
  have hm_pos : 0 < m := lt_min (hr 0) (lt_min (hr 1) (hr 2))
  have hm_le : ∀ i : Fin 3, m ≤ r i := fun i ↦ by
    fin_cases i <;> [exact min_le_left _ _; exact (min_le_right _ _).trans (min_le_left _ _);
      exact (min_le_right _ _).trans (min_le_right _ _)]
  refine interior_maximal (fun x hx ↦ l1_weighted_subset_convexHull r hr hmem ?_)
    Metric.isOpen_ball (Metric.mem_ball_self (by positivity : 0 < m / 3))
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hterm : ∀ i : Fin 3, |x i| / r i < 1 / 3 := fun i ↦ by
    have hlt_r : |x i| < r i / 3 :=
      (PiLp.norm_apply_le x i).trans_lt hx |>.trans_le (by linarith [hm_le i])
    rw [div_lt_div_iff₀ (hr i) (by norm_num)]; linarith
  change (∑ i : Fin 3, |x i| / r i) ≤ 1; rw [Fin.sum_univ_three]
  linarith [hterm 0, hterm 1, hterm 2]

end Helpers

/-! ### Section 1: Configuration 1 — 3D Octahedral Spherical Shell Cloud -/

section OctahedralShell

/-- The six inner-shell points `± EuclideanSpace.single i 1` (`i : Fin 3`) of radius `1`. -/
noncomputable def octahedralInnerShell : Finset (EuclideanSpace ℝ (Fin 3)) :=
  (({(1 : ℝ), -1} : Finset ℝ) ×ˢ (Finset.univ : Finset (Fin 3))).image
    fun p ↦ p.1 • (1 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ)

/-- Definitional unfolding of `octahedralInnerShell`. -/
lemma octahedralInnerShell_def :
    octahedralInnerShell = (({(1 : ℝ), -1} : Finset ℝ) ×ˢ (Finset.univ : Finset (Fin 3))).image
      fun p ↦ p.1 • (1 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ) := by rfl

/-- Membership characterization of `octahedralInnerShell`. -/
@[grind =]
lemma mem_octahedralInnerShell_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ octahedralInnerShell ↔
      ∃ (σ : ℝ) (i : Fin 3), (σ = 1 ∨ σ = -1) ∧ x = σ • EuclideanSpace.single i (1 : ℝ) := by
  rw [octahedralInnerShell_def]; simpa [axisPt] using mem_axisImage_iff 1 x

/-- `octahedralInnerShell` has cardinality `6`. -/
theorem card_octahedralInnerShell : octahedralInnerShell.card = 6 := by
  simpa [octahedralInnerShell_def, axisPt] using axisPt_card 1 one_ne_zero

/-- The six outer-shell points `± (6 / 5) • EuclideanSpace.single i 1` (`i : Fin 3`). -/
noncomputable def octahedralOuterShell : Finset (EuclideanSpace ℝ (Fin 3)) :=
  (({(1 : ℝ), -1} : Finset ℝ) ×ˢ (Finset.univ : Finset (Fin 3))).image
    fun p ↦ p.1 • (6 / 5 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ)
/-- Definitional unfolding of `octahedralOuterShell`. -/
lemma octahedralOuterShell_def :
    octahedralOuterShell = (({(1 : ℝ), -1} : Finset ℝ) ×ˢ (Finset.univ : Finset (Fin 3))).image
      fun p ↦ p.1 • (6 / 5 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ) := by rfl
/-- Membership characterization of `octahedralOuterShell`. -/
@[grind =]
lemma mem_octahedralOuterShell_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ octahedralOuterShell ↔ ∃ (σ : ℝ) (i : Fin 3), (σ = 1 ∨ σ = -1) ∧
      x = σ • (6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
  rw [octahedralOuterShell_def]; simpa [axisPt] using mem_axisImage_iff (6 / 5) x
/-- `octahedralOuterShell` has cardinality `6`. -/
theorem card_octahedralOuterShell : octahedralOuterShell.card = 6 := by
  simpa [octahedralOuterShell_def, axisPt] using axisPt_card (6 / 5) (by norm_num)

/-- Configuration 1: 12-point 3D octahedral shell cloud (`± e_i` and `± (6 / 5) • e_i`). -/
noncomputable def octahedralShellCloud : Finset (EuclideanSpace ℝ (Fin 3)) :=
  octahedralInnerShell ∪ octahedralOuterShell
/-- Definitional unfolding of `octahedralShellCloud`. -/
lemma octahedralShellCloud_def :
    octahedralShellCloud = octahedralInnerShell ∪ octahedralOuterShell := by rfl
/-- Membership characterization of `octahedralShellCloud`. -/
@[simp, grind =]
lemma mem_octahedralShellCloud_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ octahedralShellCloud ↔ x ∈ octahedralInnerShell ∨ x ∈ octahedralOuterShell := by
  rw [octahedralShellCloud_def, Finset.mem_union]
/-- `octahedralShellCloud` is nonempty. -/
theorem octahedralShellCloud_nonempty : octahedralShellCloud.Nonempty :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), mem_octahedralShellCloud_iff.mpr
    (Or.inl (mem_octahedralInnerShell_iff.mpr ⟨1, 0, Or.inl rfl, by simp⟩))⟩

private lemma disjoint_octahedralInner_outer :
    Disjoint octahedralInnerShell octahedralOuterShell := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  rcases mem_octahedralInnerShell_iff.mp hp1 with ⟨σ₁, i₁, hσ₁, rfl⟩
  rcases mem_octahedralOuterShell_iff.mp hp2 with ⟨σ₂, i₂, hσ₂, hEq⟩
  have hc := congrArg (fun v : R3 ↦ |v i₁|) hEq
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one] at hc
  split_ifs at hc
  · rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> norm_num at hc
  · rcases hσ₁ with rfl | rfl <;> norm_num at hc

/-- `octahedralShellCloud` has cardinality `12`. -/
theorem card_octahedralShellCloud : octahedralShellCloud.card = 12 := by
  rw [octahedralShellCloud_def, Finset.card_union_of_disjoint disjoint_octahedralInner_outer,
    card_octahedralInnerShell, card_octahedralOuterShell]

/-- Every point in the convex hull of `octahedralShellCloud` has $\ell^1$-norm at most `6 / 5`. -/
theorem mem_convexHull_octahedralShellCloud_l1_le {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3)))) :
    |x 0| + |x 1| + |x 2| ≤ 6 / 5 := by
  let B : Set R3 := {y : R3 | |y 0| + |y 1| + |y 2| ≤ 6 / 5}
  have hB_conv : Convex ℝ B := fun y hy z hz a b ha hb hab ↦ by
    change |y 0| + |y 1| + |y 2| ≤ 6 / 5 at hy; change |z 0| + |z 1| + |z 2| ≤ 6 / 5 at hz
    change |(a • y + b • z) 0| + |(a • y + b • z) 1| + |(a • y + b • z) 2| ≤ 6 / 5
    have hcomp : ∀ i : Fin 3, |(a • y + b • z) i| ≤ a * |y i| + b * |z i| := fun i ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * y i + b * z i| ≤ |a * y i| + |b * z i| := abs_add_le _ _
        _ = a * |y i| + b * |z i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc _ ≤ a * (|y 0| + |y 1| + |y 2|) + b * (|z 0| + |z 1| + |z 2|) := by
          linarith [hcomp 0, hcomp 1, hcomp 2]
      _ ≤ a * (6 / 5) + b * (6 / 5) := by
          linarith [mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hz hb]
      _ = 6 / 5 := by linear_combination (6 / 5 : ℝ) * hab
  refine convexHull_min (fun p hp ↦ ?_) hB_conv hx
  rcases mem_octahedralShellCloud_iff.mp (Finset.mem_coe.mp hp) with hpI | hpO
  · rcases mem_octahedralInnerShell_iff.mp hpI with ⟨σ, i, hσ, rfl⟩
    simpa [B, axisPt] using (axisPt_l1 1 σ hσ i).le.trans (by norm_num)
  · rcases mem_octahedralOuterShell_iff.mp hpO with ⟨σ, i, hσ, rfl⟩
    simpa [B, axisPt] using (axisPt_l1 (6 / 5) σ hσ i).le.trans (by norm_num)

private lemma octahedralShellCloud_axes_subset :
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ i : Fin 3,
      axisPt (6 / 5) σ i ∈ (octahedralShellCloud : Set R3) := fun σ hσ i ↦
  Finset.mem_coe.mpr (mem_octahedralShellCloud_iff.mpr
    (Or.inr (mem_octahedralOuterShell_iff.mpr ⟨σ, i, hσ, rfl⟩)))

/-- A point lies in the convex hull of `octahedralShellCloud` if and only if its $\ell^1$-norm is
at most `6 / 5`. -/
theorem mem_convexHull_octahedralShellCloud_iff_l1_le {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3))) ↔
      |x 0| + |x 1| + |x 2| ≤ 6 / 5 := by
  refine ⟨mem_convexHull_octahedralShellCloud_l1_le, fun hl1 ↦ ?_⟩
  refine l1_weighted_subset_convexHull (fun _ ↦ 6 / 5) (fun _ ↦ by norm_num)
    octahedralShellCloud_axes_subset ?_
  change (∑ i : Fin 3, |x i| / (6 / 5)) ≤ 1; rw [Fin.sum_univ_three]; linarith

/-- The origin `0` lies strictly in the interior of `convexHull ℝ octahedralShellCloud`. -/
theorem zero_mem_interior_convexHull_octahedralShellCloud :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈
      interior (convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3)))) :=
  zero_mem_interior_convexHull_of_axes (fun _ ↦ 6 / 5) (fun _ ↦ by norm_num)
    octahedralShellCloud_axes_subset

/-- The convex hull vertices of `octahedralShellCloud` are precisely the six outer points
`octahedralOuterShell`. -/
theorem convexHullVertices_octahedralShellCloud :
    convexHullVertices octahedralShellCloud = octahedralOuterShell := by
  ext p; rw [mem_convexHullVertices_iff]; constructor
  · rintro ⟨hpP, hpExt⟩; rcases mem_octahedralShellCloud_iff.mp hpP with hpI | hpO
    · exfalso; rcases mem_octahedralInnerShell_iff.mp hpI with ⟨σ, i, hσ, rfl⟩
      have h0 : (0 : R3) ∈ convexHull ℝ (octahedralShellCloud : Set R3) :=
        mem_convexHull_octahedralShellCloud_iff_l1_le.mpr (by norm_num [PiLp.zero_apply])
      have hq := subset_convexHull ℝ (octahedralShellCloud : Set R3) (Finset.mem_coe.mpr
        (mem_octahedralShellCloud_iff.mpr
          (Or.inr (mem_octahedralOuterShell_iff.mpr ⟨σ, i, hσ, rfl⟩))))
      have hseg : σ • EuclideanSpace.single i (1 : ℝ) ∈
          openSegment ℝ (0 : R3) (σ • (6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
        refine ⟨1 / 6, 5 / 6, by norm_num, by norm_num, by norm_num, ?_⟩
        ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero,
          zero_add, PiLp.single_apply]; ring
      have hcoord := congrArg (fun v : R3 ↦ v i) (hpExt.2 h0 hq hseg)
      simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, mul_one] at hcoord
      rcases hσ with rfl | rfl <;> norm_num at hcoord
    · exact hpO
  · intro hpO
    refine ⟨mem_octahedralShellCloud_iff.mpr (Or.inr hpO),
      ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_octahedralShellCloud_iff.mpr (Or.inr hpO))),
        ?_⟩⟩
    rcases mem_octahedralOuterShell_iff.mp hpO with ⟨σ, i, hσ, rfl⟩
    rintro x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩
    have hxl1 := mem_convexHull_octahedralShellCloud_l1_le hx
    have hyl1 := mem_convexHull_octahedralShellCloud_l1_le hy
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hcoord_sum : ∀ z : R3, |z 0| + |z 1| + |z 2| ≤ 6 / 5 →
        σ * z i ≤ 6 / 5 ∧ |z i| ≤ 6 / 5 := fun z hzl1 ↦ by
      have habs : |σ * z i| = |z i| := by rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
      have hsum : ∑ m : Fin 3, |z m| ≤ 6 / 5 := by rw [Fin.sum_univ_three]; exact hzl1
      have hle := Finset.single_le_sum (f := fun m : Fin 3 ↦ |z m|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
      exact ⟨by linarith [le_abs_self (σ * z i)], by linarith⟩
    have hxi_le := (hcoord_sum x hxl1).1; have hyi_le := (hcoord_sum y hyl1).1
    have hcomb_i := congrArg (fun v : R3 ↦ σ * v i) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ↓reduceIte, mul_one] at hcomb_i
    have hval' : a * (σ * x i) + b * (σ * y i) = 6 / 5 := by
      calc _ = σ * (a * x i + b * y i) := by ring
        _ = (σ * σ) * (6 / 5) := by rw [hcomb_i]; ring
        _ = 6 / 5 := by rw [hσ2, one_mul]
    have hxi_eq : σ * x i = 6 / 5 := by nlinarith
    have hxabs : |x i| = 6 / 5 := by
      have h1 : |x i| = |σ * x i| := by rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
      linarith [(hcoord_sum x hxl1).2, le_abs_self (σ * x i)]
    ext j; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte, mul_one]
      calc x j = (σ * σ) * x j := by rw [hσ2, one_mul]
        _ = σ * (6 / 5) := by rw [mul_assoc, hxi_eq]
    · simp only [hj, ↓reduceIte, mul_zero]
      have hsum_l1 : ∑ m : Fin 3, |x m| ≤ 6 / 5 := by rw [Fin.sum_univ_three]; exact hxl1
      have hij_sum : |x j| + |x i| ≤ ∑ m : Fin 3, |x m| := by
        simpa [Finset.sum_pair hj] using Finset.sum_le_sum_of_subset_of_nonneg
          (show ({j, i} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
          fun (m : Fin 3) _ _ ↦ abs_nonneg (x m)
      exact abs_eq_zero.mp (by linarith [abs_nonneg (x j)])

/-- The interior cloud `interiorCloud octahedralShellCloud` equals the six inner points
`octahedralInnerShell`. -/
theorem interiorCloud_octahedralShellCloud :
    interiorCloud octahedralShellCloud = octahedralInnerShell := by
  classical
  ext x
  simp only [interiorCloud_def, Finset.mem_sdiff, mem_octahedralShellCloud_iff,
    convexHullVertices_octahedralShellCloud]
  exact ⟨fun ⟨hx, hno⟩ ↦ hx.resolve_right hno,
    fun hx ↦ ⟨Or.inl hx, Finset.disjoint_left.mp disjoint_octahedralInner_outer hx⟩⟩

/-- The interior cloud of `octahedralShellCloud` is nonempty. -/
theorem interiorCloud_octahedralShellCloud_nonempty :
    (interiorCloud octahedralShellCloud).Nonempty := by
  rw [interiorCloud_octahedralShellCloud]
  exact ⟨EuclideanSpace.single 0 (1 : ℝ),
    mem_octahedralInnerShell_iff.mpr ⟨1, 0, Or.inl rfl, by simp⟩⟩

/-- The interior cloud of `octahedralShellCloud` has cardinality `6`. -/
theorem card_interiorCloud_octahedralShellCloud :
    (interiorCloud octahedralShellCloud).card = 6 := by
  rw [interiorCloud_octahedralShellCloud, card_octahedralInnerShell]

private lemma sq_sub_one_add_sq_lt_one {M u v : ℝ} (hM_pos : 0 < M) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (huM : u ≤ M) (hvM : v ≤ M) (hsum : M + u + v ≤ 6 / 5) :
    (M - 1) ^ 2 + u ^ 2 + v ^ 2 < 1 := by
  by_cases hM : M ≤ 3 / 5
  · have hu2 : u ^ 2 ≤ M ^ 2 := by nlinarith
    have hv2 : v ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith
  · have hM_gt : 3 / 5 < M := lt_of_not_ge hM
    have huv : u ^ 2 + v ^ 2 ≤ (6 / 5 - M) ^ 2 := by nlinarith
    nlinarith

private lemma exists_inner_dist_lt_one_of_l1_le {x : R3} (hl1 : |x 0| + |x 1| + |x 2| ≤ 6 / 5)
    (hx : x ≠ 0) : ∃ p ∈ octahedralInnerShell, dist x p < 1 := by
  obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j ↦ |x j|) ⟨0, Finset.mem_univ 0⟩
  have hM_pos : 0 < |x i| := by
    by_contra hle; have h0 : |x i| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hx; ext j
    exact abs_eq_zero.mp (le_antisymm ((hi_max j (Finset.mem_univ j)).trans h0.le) (abs_nonneg _))
  let σ : ℝ := if 0 ≤ x i then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  let p : R3 := axisPt 1 σ i
  refine ⟨p, mem_octahedralInnerShell_iff.mpr ⟨σ, i, hσ, by simp [p, axisPt]⟩,
    r3_dist_lt_of_sq zero_le_one ?_⟩
  have hcoord (k : Fin 3) : (x k - p k) ^ 2 = if k = i then (|x i| - 1) ^ 2 else |x k| ^ 2 := by
    simp only [p, axisPt_apply]; by_cases hk : k = i
    · subst hk; simp only [↓reduceIte, mul_one, σ]
      split_ifs with hs; · rw [abs_of_nonneg hs]
      · rw [abs_of_neg (not_le.mp hs)]; ring
    · simp only [hk, ↓reduceIte, sub_zero, sq_abs]
  rw [r3_dist_sq, hcoord 0, hcoord 1, hcoord 2, one_pow]
  have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi012 with rfl | rfl | rfl <;> simp only [↓reduceIte, Fin.reduceEq]
  · exact sq_sub_one_add_sq_lt_one hM_pos (abs_nonneg _) (abs_nonneg _)
      (hi_max 1 (Finset.mem_univ 1)) (hi_max 2 (Finset.mem_univ 2)) hl1
  · linarith [sq_sub_one_add_sq_lt_one hM_pos (abs_nonneg (x 0)) (abs_nonneg (x 2))
      (hi_max 0 (Finset.mem_univ 0)) (hi_max 2 (Finset.mem_univ 2)) (by linarith)]
  · linarith [sq_sub_one_add_sq_lt_one hM_pos (abs_nonneg (x 0)) (abs_nonneg (x 1))
      (hi_max 0 (Finset.mem_univ 0)) (hi_max 1 (Finset.mem_univ 1)) (by linarith)]

private lemma isFeasibleEmptySphere_octahedralShellCloud_zero_one :
    IsFeasibleEmptySphere octahedralShellCloud
      (convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3)))) ⟨0, 1⟩ := by
  refine (isFeasibleEmptySphere_iff).mpr
    ⟨interior_subset zero_mem_interior_convexHull_octahedralShellCloud, zero_le_one, ?_⟩
  refine EuclideanGeometry.isEmptyCircle_iff.mpr fun p hp ↦ r3_le_dist_of_sq ?_
  rw [r3_dist_sq]
  rcases mem_octahedralShellCloud_iff.mp hp with hpI | hpO
  · rcases mem_octahedralInnerShell_iff.mp hpI with ⟨σ, i, hσ, rfl⟩
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    fin_cases i <;> simp [PiLp.zero_apply, PiLp.smul_apply, hσ2]
  · rcases mem_octahedralOuterShell_iff.mp hpO with ⟨σ, i, hσ, rfl⟩
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    fin_cases i <;> simp [PiLp.zero_apply, PiLp.smul_apply, mul_pow, hσ2] <;> norm_num

/-- The unit sphere centered at the origin `⟨0, 1⟩` is a largest empty sphere for
`octahedralShellCloud` inside its convex hull. -/
theorem isLargestEmptySphere_octahedralShellCloud :
    IsLargestEmptySphere octahedralShellCloud
      (convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3)))) ⟨0, 1⟩ := by
  refine (isLargestEmptySphere_iff).mpr ⟨isFeasibleEmptySphere_octahedralShellCloud_zero_one, ?_⟩
  intro s hs; rcases (isFeasibleEmptySphere_iff).mp hs with ⟨hs_hull, -, hs_empty⟩
  by_cases hs0 : s.center = 0
  · have hmem : EuclideanSpace.single 0 (1 : ℝ) ∈ octahedralShellCloud :=
      mem_octahedralShellCloud_iff.mpr
        (Or.inl (mem_octahedralInnerShell_iff.mpr ⟨1, 0, Or.inl rfl, by simp⟩))
    have hle := EuclideanGeometry.isEmptyCircle_iff.mp hs_empty _ hmem
    have hdist1 : dist s.center (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
      rw [hs0]; refine r3_dist_eq_of_sq zero_le_one ?_; rw [r3_dist_sq]; simp [PiLp.zero_apply]
    linarith
  · obtain ⟨p, hpI, hdist⟩ :=
      exists_inner_dist_lt_one_of_l1_le (mem_convexHull_octahedralShellCloud_l1_le hs_hull) hs0
    exact (EuclideanGeometry.isEmptyCircle_iff.mp hs_empty p
      (mem_octahedralShellCloud_iff.mpr (Or.inl hpI))).trans hdist.le

/-- `⟨0, 1⟩` is the unique largest empty sphere for `octahedralShellCloud` inside its convex hull.
-/
theorem eq_zero_of_isLargestEmptySphere_octahedralShellCloud
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3))}
    (hs : IsLargestEmptySphere octahedralShellCloud
      (convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3)))) s) :
    s = ⟨0, 1⟩ := by
  have h1 : (1 : ℝ) ≤ s.radius :=
    ((isLargestEmptySphere_iff).mp hs).2 ⟨0, 1⟩ isFeasibleEmptySphere_octahedralShellCloud_zero_one
  have h2 : s.radius ≤ 1 :=
    ((isLargestEmptySphere_iff).mp isLargestEmptySphere_octahedralShellCloud).2 s
      ((isLargestEmptySphere_iff).mp hs).1
  have hr : s.radius = 1 := le_antisymm h2 h1
  have hc : s.center = 0 := by
    by_contra hc0
    obtain ⟨p, hpI, hdist⟩ := exists_inner_dist_lt_one_of_l1_le
      (mem_convexHull_octahedralShellCloud_l1_le
        (isFeasibleEmptySphere_iff.mp ((isLargestEmptySphere_iff).mp hs).1).1) hc0
    linarith [EuclideanGeometry.isEmptyCircle_iff.mp
      (isFeasibleEmptySphere_iff.mp ((isLargestEmptySphere_iff).mp hs).1).2.2 p
      (mem_octahedralShellCloud_iff.mpr (Or.inl hpI))]
  cases s; simp_all

private lemma sum_sq_fin3_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → ℝ) : f 0 + f 1 + f 2 = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

private lemma segDist_antipodal_same_axis (i : Fin 3) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    segDist ((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))
      (-((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ)))
      (σ • EuclideanSpace.single i (1 : ℝ)) = 0 := by
  rw [segDist_eq_zero_iff]
  rcases hσ with rfl | rfl
  · refine ⟨11 / 12, 1 / 12, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
      PiLp.single_apply]; split_ifs <;> ring
  · refine ⟨1 / 12, 11 / 12, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
      PiLp.single_apply]; split_ifs <;> ring

private lemma segDist_antipodal_perp_axis {i k : Fin 3} (hik : k ≠ i) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    segDist ((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))
      (-((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ)))
      (σ • EuclideanSpace.single k (1 : ℝ)) = 1 := by
  let u : R3 := (6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ)
  let v : R3 := -u; let p : R3 := σ • EuclideanSpace.single k (1 : ℝ)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine le_antisymm ?_ ?_
  · have h0_seg : (0 : R3) ∈ segment ℝ u v :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext j; simp [u, v]⟩
    refine (segDist_le_dist_of_mem h0_seg).trans_eq (r3_dist_eq_of_sq zero_le_one ?_)
    rw [r3_dist_sq]; fin_cases k <;> simp [PiLp.zero_apply, PiLp.smul_apply, hσ2]
  · rw [segDist_def]; refine (Metric.le_infDist ⟨u, left_mem_segment ℝ u v⟩).mpr fun x hx ↦ ?_
    rcases hx with ⟨a, b, -, -, -, rfl⟩
    have hxk : (a • u + b • v) k = 0 := by simp [u, v, hik]
    have hpk : p k = σ := by simp [p]
    refine r3_le_dist_of_sq ?_; rw [r3_dist_sq]
    have hterm : 1 ≤ (p k - (a • u + b • v) k) ^ 2 := by rw [hpk, hxk, sub_zero, hσ2]
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk012 with rfl | rfl | rfl <;> linarith [sq_nonneg (p 0 - (a • u + b • v) 0),
      sq_nonneg (p 1 - (a • u + b • v) 1), sq_nonneg (p 2 - (a • u + b • v) 2)]

/-- Every antipodal outer-hull segment `[ (6/5) e_i, -(6/5) e_i ]` has `mdsScore = 2 / 3`. -/
theorem mdsScore_antipodal_octahedralShellCloud (i : Fin 3) :
    mdsScore octahedralShellCloud interiorCloud_octahedralShellCloud_nonempty
      ((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))
      (-((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))) = 2 / 3 := by
  let u : R3 := (6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ); let v : R3 := -u
  rw [mdsScore_eq_sum, card_interiorCloud_octahedralShellCloud, interiorCloud_octahedralShellCloud]
  have hsum_eq : ∑ p ∈ octahedralInnerShell, segDist u v p =
      ∑ k : Fin 3, (segDist u v (axisPt 1 1 k) + segDist u v (axisPt 1 (-1) k)) := by
    rw [octahedralInnerShell_def]
    have hinj : Set.InjOn (fun p : ℝ × Fin 3 ↦ p.1 • (1 : ℝ) • EuclideanSpace.single p.2 (1 : ℝ))
        (({(1 : ℝ), -1} : Finset ℝ) ×ˢ (Finset.univ : Finset (Fin 3)) :
          Finset (ℝ × Fin 3)) := fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_univ, and_true] at ha hb
      exact Prod.ext (axisPt_inj one_ne_zero ha (by simpa [axisPt] using hab)).1
        (axisPt_inj one_ne_zero ha (by simpa [axisPt] using hab)).2
    rw [Finset.sum_image hinj, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_pair (by norm_num)]; simp [axisPt]
  rw [hsum_eq]
  have hterm : ∀ k : Fin 3, segDist u v (axisPt 1 1 k) + segDist u v (axisPt 1 (-1) k) =
      if k = i then 0 else 2 := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp only [↓reduceIte, axisPt]
      have h1 := segDist_antipodal_same_axis k (Or.inl rfl)
      have h2 := segDist_antipodal_same_axis k (Or.inr rfl)
      simp only [one_smul] at h1 h2 ⊢; linarith
    · simp only [hk, ↓reduceIte, axisPt]
      have h1 := segDist_antipodal_perp_axis hk (Or.inl rfl)
      have h2 := segDist_antipodal_perp_axis hk (Or.inr rfl)
      simp only [one_smul] at h1 h2 ⊢; linarith
  simp only [hterm]; fin_cases i <;> norm_num [Fin.sum_univ_three]

private lemma nonantipodal_segDist_lb {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {u v p : R3} (hlb : ∀ x ∈ segment ℝ u v, ∃ a b : ℝ, a + b = 1 ∧
      1 + (36 / 25 : ℝ) * (a ^ 2 + b ^ 2) ≤
        (p i - x i) ^ 2 + (p j - x j) ^ 2 + (p k - x k) ^ 2) :
    13 / 10 ≤ segDist u v p := by
  rw [segDist_def]
  refine (Metric.le_infDist ⟨u, left_mem_segment ℝ u v⟩).mpr fun x hx ↦ r3_le_dist_of_sq ?_
  obtain ⟨a, b, hab, hquad⟩ := hlb x hx
  rw [r3_dist_sq, sum_sq_fin3_perm hij hki.symm hkj.symm (fun m ↦ (p m - x m) ^ 2)]
  nlinarith [sq_nonneg (a - b)]

private lemma sum_four_distinct_ge {S : Finset R3} {f : R3 → ℝ} (hf : ∀ p, 0 ≤ f p)
    {p₁ p₂ p₃ p₄ : R3} (hsub : ({p₁, p₂, p₃, p₄} : Finset R3) ⊆ S)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄) (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄)
    (h34 : p₃ ≠ p₄) {c : ℝ} (h1 : c ≤ f p₁) (h2 : c ≤ f p₂) (h3 : c ≤ f p₃) (h4 : c ≤ f p₄) :
    4 * c ≤ ∑ p ∈ S, f p := by
  have hs : 4 * c ≤ ∑ p ∈ ({p₁, p₂, p₃, p₄} : Finset R3), f p := by
    rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton]; linarith
  exact hs.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hf p)

/-- Every non-antipodal outer-hull segment between `σ₁ (6/5) e_i` and `σ₂ (6/5) e_j` (`i ≠ j`)
has strictly greater `mdsScore` than `2 / 3`. -/
theorem two_thirds_lt_mdsScore_nonantipodal_octahedralShellCloud {i j : Fin 3} (hij : i ≠ j)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    2 / 3 < mdsScore octahedralShellCloud interiorCloud_octahedralShellCloud_nonempty
      (σ₁ • (6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))
      (σ₂ • (6 / 5 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
  have hex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by revert i j hij; decide
  obtain ⟨k, hki, hkj⟩ := hex
  let u : R3 := σ₁ • (6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ)
  let v : R3 := σ₂ • (6 / 5 : ℝ) • EuclideanSpace.single j (1 : ℝ)
  have hσ₁2 : σ₁ ^ 2 = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂2 : σ₂ ^ 2 = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hneg_σ₁ : -σ₁ = 1 ∨ -σ₁ = -1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hneg_σ₂ : -σ₂ = 1 ∨ -σ₂ = -1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  let p₁ := axisPt 1 1 k; let p₂ := axisPt 1 (-1) k
  let p₃ := axisPt 1 (-σ₁) i; let p₄ := axisPt 1 (-σ₂) j
  have hseg : ∀ x ∈ segment ℝ u v, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      x i = a * σ₁ * (6 / 5) ∧ x j = b * σ₂ * (6 / 5) ∧ x k = 0 := by
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, by simp [u, v, hij]; ring,
      by simp [u, v, hij.symm]; ring, by simp [u, v, hki, hkj]⟩
  have hperp : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → 13 / 10 ≤ segDist u v (axisPt 1 τ k) := fun τ hτ ↦
    nonantipodal_segDist_lb hij hki hkj fun x hx ↦ by
      obtain ⟨a, b, -, -, hab, hxi, hxj, hxk⟩ := hseg x hx
      have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
      refine ⟨a, b, hab, ?_⟩
      simp only [axisPt_apply, hki.symm, hkj.symm, ↓reduceIte, hxi, hxj, hxk, sub_zero]
      calc _ = (36 / 25 : ℝ) * (σ₁ ^ 2 * a ^ 2 + σ₂ ^ 2 * b ^ 2) + τ ^ 2 := by ring
        _ ≥ _ := by rw [hσ₁2, hσ₂2, hτ2]; ring_nf; rfl
  have hp3_lb : 13 / 10 ≤ segDist u v p₃ := nonantipodal_segDist_lb hij hki hkj fun x hx ↦ by
    obtain ⟨a, b, ha, -, hab, hxi, hxj, hxk⟩ := hseg x hx; refine ⟨a, b, hab, ?_⟩
    simp only [p₃, axisPt_apply, ↓reduceIte, hij.symm, hki, hxi, hxj, hxk, sub_zero]
    have hid : (-σ₁ * 1 - a * σ₁ * (6 / 5)) ^ 2 + (0 - b * σ₂ * (6 / 5)) ^ 2 + 0 ^ 2 =
        (1 + (6 / 5 : ℝ) * a) ^ 2 + (36 / 25 : ℝ) * b ^ 2 := by
      calc _ = σ₁ ^ 2 * (1 + (6 / 5 : ℝ) * a) ^ 2 + σ₂ ^ 2 * ((36 / 25 : ℝ) * b ^ 2) := by ring
        _ = _ := by rw [hσ₁2, hσ₂2]; ring
    rw [hid]; nlinarith
  have hp4_lb : 13 / 10 ≤ segDist u v p₄ := nonantipodal_segDist_lb hij hki hkj fun x hx ↦ by
    obtain ⟨a, b, -, hb, hab, hxi, hxj, hxk⟩ := hseg x hx; refine ⟨a, b, hab, ?_⟩
    simp only [p₄, axisPt_apply, hij, ↓reduceIte, hkj, hxi, hxj, hxk, sub_zero]
    have hid : (0 - a * σ₁ * (6 / 5)) ^ 2 + (-σ₂ * 1 - b * σ₂ * (6 / 5)) ^ 2 + 0 ^ 2 =
        (36 / 25 : ℝ) * a ^ 2 + (1 + (6 / 5 : ℝ) * b) ^ 2 := by
      calc _ = σ₁ ^ 2 * ((36 / 25 : ℝ) * a ^ 2) + σ₂ ^ 2 * (1 + (6 / 5 : ℝ) * b) ^ 2 := by ring
        _ = _ := by rw [hσ₁2, hσ₂2]; ring
    rw [hid]; nlinarith
  have hS₄_sub : ({p₁, p₂, p₃, p₄} : Finset R3) ⊆ octahedralInnerShell := fun q hq ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact mem_octahedralInnerShell_iff.mpr ⟨1, k, Or.inl rfl, by simp [p₁, axisPt]⟩
    · exact mem_octahedralInnerShell_iff.mpr ⟨-1, k, Or.inr rfl, by simp [p₂, axisPt]⟩
    · exact mem_octahedralInnerShell_iff.mpr ⟨-σ₁, i, hneg_σ₁, by simp [p₃, axisPt]⟩
    · exact mem_octahedralInnerShell_iff.mpr ⟨-σ₂, j, hneg_σ₂, by simp [p₄, axisPt]⟩
  have hsum_le : 4 * (13 / 10 : ℝ) ≤ ∑ p ∈ octahedralInnerShell, segDist u v p :=
    sum_four_distinct_ge (segDist_nonneg u v) hS₄_sub
      (fun h ↦ by have := (axisPt_inj one_ne_zero (Or.inl rfl) h).1; norm_num at this)
      (fun h ↦ hki (axisPt_inj one_ne_zero (Or.inl rfl) h).2)
      (fun h ↦ hkj (axisPt_inj one_ne_zero (Or.inl rfl) h).2)
      (fun h ↦ hki (axisPt_inj one_ne_zero (Or.inr rfl) h).2)
      (fun h ↦ hkj (axisPt_inj one_ne_zero (Or.inr rfl) h).2)
      (fun h ↦ hij (axisPt_inj one_ne_zero hneg_σ₁ h).2)
      (hperp 1 (Or.inl rfl)) (hperp (-1) (Or.inr rfl)) hp3_lb hp4_lb
  rw [mdsScore_eq_sum, card_interiorCloud_octahedralShellCloud, interiorCloud_octahedralShellCloud]
  linarith

/-- Every antipodal outer-hull segment `[ (6/5) e_i, -(6/5) e_i ]` is an optimal hull segment
(`IsBestHullSegment`) and has `0` at its midpoint. -/
theorem isBestHullSegment_antipodal_octahedralShellCloud (i : Fin 3) :
    IsBestHullSegment octahedralShellCloud interiorCloud_octahedralShellCloud_nonempty
      ((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))
      (-((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))) ∧
    midpoint ℝ ((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))
      (-((6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ))) = 0 := by
  let u : R3 := (6 / 5 : ℝ) • EuclideanSpace.single i (1 : ℝ); let v : R3 := -u
  refine ⟨(isBestHullSegment_iff _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [convexHullVertices_octahedralShellCloud]
    exact mem_octahedralOuterShell_iff.mpr ⟨1, i, Or.inl rfl, by simp⟩
  · rw [convexHullVertices_octahedralShellCloud]
    exact mem_octahedralOuterShell_iff.mpr ⟨-1, i, Or.inr rfl, by simp⟩
  · intro huv; have hc := congrArg (fun x : R3 ↦ x i) huv; simp at hc; norm_num at hc
  · intro u' hu' v' hv' huv'
    rw [convexHullVertices_octahedralShellCloud] at hu' hv'
    rcases mem_octahedralOuterShell_iff.mp hu' with ⟨σ₁, i₁, hσ₁, rfl⟩
    rcases mem_octahedralOuterShell_iff.mp hv' with ⟨σ₂, i₂, hσ₂, rfl⟩
    rw [mdsScore_antipodal_octahedralShellCloud i]
    by_cases haxis : i₁ = i₂
    · subst haxis; have hσ_ne : σ₁ ≠ σ₂ := fun heq ↦ huv' (by subst heq; rfl)
      rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> try exact absurd rfl hσ_ne
      · simpa using (mdsScore_antipodal_octahedralShellCloud i₁).ge
      · rw [mdsScore_symm]; simpa using (mdsScore_antipodal_octahedralShellCloud i₁).ge
    · exact (two_thirds_lt_mdsScore_nonantipodal_octahedralShellCloud haxis hσ₁ hσ₂).le
  · rw [midpoint_eq_smul_add, add_neg_cancel, smul_zero]

/-- Concrete 3D witness on `octahedralShellCloud`: `⟨0, 1⟩` is the unique largest empty sphere
with `auxPhi = 0`, whereas `⟨0, 0⟩` is feasible with `auxPhi = 1 > 0`, so `(0, 1)` does not
maximize `auxPhi` over feasible pairs `(c, r)`. -/
theorem argMax_auxPhi_fails_on_octahedralShellCloud :
    IsLargestEmptySphere octahedralShellCloud
      (convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3)))) ⟨0, 1⟩ ∧
    auxPhi octahedralShellCloud octahedralShellCloud_nonempty 0 1 = 0 ∧
    IsFeasibleEmptySphere octahedralShellCloud
      (convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3)))) ⟨0, 0⟩ ∧
    auxPhi octahedralShellCloud octahedralShellCloud_nonempty 0 0 = 1 ∧
    ¬ IsMaxOn
      (fun cr : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        auxPhi octahedralShellCloud octahedralShellCloud_nonempty cr.1 cr.2)
      {cr : EuclideanSpace ℝ (Fin 3) × ℝ |
        cr.1 ∈ convexHull ℝ (octahedralShellCloud : Set (EuclideanSpace ℝ (Fin 3))) ∧
        0 ≤ cr.2 ∧
        0 ≤ auxPhi octahedralShellCloud octahedralShellCloud_nonempty cr.1 cr.2}
      (0, 1) := by
  have hLES := isLargestEmptySphere_octahedralShellCloud
  have hFeas : IsFeasibleEmptySphere octahedralShellCloud
      (convexHull ℝ (octahedralShellCloud : Set R3)) ⟨0, 1⟩ :=
    (isLargestEmptySphere_iff.mp hLES).1
  have hclr : clearanceRadius octahedralShellCloud octahedralShellCloud_nonempty 0 = 1 :=
    (hLES.radius_eq_clearanceRadius octahedralShellCloud_nonempty).symm
  have hfeas0 : IsFeasibleEmptySphere octahedralShellCloud
      (convexHull ℝ (octahedralShellCloud : Set R3)) ⟨0, 0⟩ :=
    (isFeasibleEmptySphere_iff).mpr ⟨((isFeasibleEmptySphere_iff).mp hFeas).1, le_rfl,
      ((isFeasibleEmptySphere_iff).mp hFeas).2.2.anti_radius zero_le_one⟩
  refine ⟨hLES, hLES.auxPhi_eq_zero octahedralShellCloud_nonempty, hfeas0,
    by rw [auxPhi_zero, hclr], ?_⟩
  simpa using not_isMaxOn_auxPhi_of_radius_pos octahedralShellCloud_nonempty hFeas zero_lt_one

end OctahedralShell

/-! ### Section 2: Configuration 2 — Two Offset Congruent Spheres with Internal Cavity -/

section TwoOffsetSpheres

/-- Configuration 2: 14-point 3D cloud of two offset congruent unit spheres centered at
`(-3/5, 0, 0)` and `(3/5, 0, 0)` sharing four waist points `(0, ±4/5, 0)` and `(0, 0, ±4/5)`. -/
noncomputable def twoOffsetSpheresCloud : Finset (EuclideanSpace ℝ (Fin 3)) :=
  { WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0], WithLp.toLp 2 ![(-3 / 5 : ℝ), 1, 0],
    WithLp.toLp 2 ![(-3 / 5 : ℝ), -1, 0], WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 1],
    WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, -1], WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0],
    WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0], WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5],
    WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5], WithLp.toLp 2 ![(8 / 5 : ℝ), 0, 0],
    WithLp.toLp 2 ![(3 / 5 : ℝ), 1, 0], WithLp.toLp 2 ![(3 / 5 : ℝ), -1, 0],
    WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 1], WithLp.toLp 2 ![(3 / 5 : ℝ), 0, -1] }

/-- Definitional unfolding of `twoOffsetSpheresCloud`. -/
lemma twoOffsetSpheresCloud_def :
    twoOffsetSpheresCloud =
      { WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0], WithLp.toLp 2 ![(-3 / 5 : ℝ), 1, 0],
        WithLp.toLp 2 ![(-3 / 5 : ℝ), -1, 0], WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 1],
        WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, -1], WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0],
        WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0], WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5],
        WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5], WithLp.toLp 2 ![(8 / 5 : ℝ), 0, 0],
        WithLp.toLp 2 ![(3 / 5 : ℝ), 1, 0], WithLp.toLp 2 ![(3 / 5 : ℝ), -1, 0],
        WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 1], WithLp.toLp 2 ![(3 / 5 : ℝ), 0, -1] } := by rfl

private def osCoords : Fin 14 → ℤ × ℤ × ℤ :=
  ![(-8, 0, 0), (-3, 5, 0), (-3, -5, 0), (-3, 0, 5), (-3, 0, -5), (0, 4, 0), (0, -4, 0),
    (0, 0, 4), (0, 0, -4), (8, 0, 0), (3, 5, 0), (3, -5, 0), (3, 0, 5), (3, 0, -5)]

private noncomputable def osPt (k : Fin 14) : R3 :=
  WithLp.toLp 2 ![((osCoords k).1 : ℝ) / 5, ((osCoords k).2.1 : ℝ) / 5,
    ((osCoords k).2.2 : ℝ) / 5]

private lemma osPt_injective : Function.Injective osPt := by
  have hq : Function.Injective osCoords := by intro i j h; revert i j h; decide
  have hdiv : Function.Injective (fun z : ℤ ↦ (z : ℝ) / 5) := fun a b hab ↦ by
    have h : (a : ℝ) = (b : ℝ) := by dsimp only at hab; linear_combination 5 * hab
    exact Int.cast_injective h
  intro i j hij; exact hq (Prod.ext (hdiv (congrArg (fun v : R3 ↦ v 0) hij))
    (Prod.ext (hdiv (congrArg (fun v : R3 ↦ v 1) hij))
      (hdiv (congrArg (fun v : R3 ↦ v 2) hij))))

private lemma twoOffsetSpheresCloud_eq_image :
    twoOffsetSpheresCloud = (Finset.univ : Finset (Fin 14)).image osPt := by
  rw [twoOffsetSpheresCloud_def]; ext p
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by norm_num [osPt, osCoords]⟩, ⟨1, by norm_num [osPt, osCoords]⟩,
      ⟨2, by norm_num [osPt, osCoords]⟩, ⟨3, by norm_num [osPt, osCoords]⟩,
      ⟨4, by norm_num [osPt, osCoords]⟩, ⟨5, by norm_num [osPt, osCoords]⟩,
      ⟨6, by norm_num [osPt, osCoords]⟩, ⟨7, by norm_num [osPt, osCoords]⟩,
      ⟨8, by norm_num [osPt, osCoords]⟩, ⟨9, by norm_num [osPt, osCoords]⟩,
      ⟨10, by norm_num [osPt, osCoords]⟩, ⟨11, by norm_num [osPt, osCoords]⟩,
      ⟨12, by norm_num [osPt, osCoords]⟩, ⟨13, by norm_num [osPt, osCoords]⟩]
  · rintro ⟨k, rfl⟩; fin_cases k <;> norm_num [osPt, osCoords]

/-- Membership characterization of `twoOffsetSpheresCloud`. -/
@[simp, grind =]
lemma mem_twoOffsetSpheresCloud_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ twoOffsetSpheresCloud ↔
      x = WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0] ∨ x = WithLp.toLp 2 ![(-3 / 5 : ℝ), 1, 0] ∨
      x = WithLp.toLp 2 ![(-3 / 5 : ℝ), -1, 0] ∨ x = WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 1] ∨
      x = WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, -1] ∨ x = WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0] ∨
      x = WithLp.toLp 2 ![(0 : ℝ), -4 / 5, 0] ∨ x = WithLp.toLp 2 ![(0 : ℝ), 0, 4 / 5] ∨
      x = WithLp.toLp 2 ![(0 : ℝ), 0, -4 / 5] ∨ x = WithLp.toLp 2 ![(8 / 5 : ℝ), 0, 0] ∨
      x = WithLp.toLp 2 ![(3 / 5 : ℝ), 1, 0] ∨ x = WithLp.toLp 2 ![(3 / 5 : ℝ), -1, 0] ∨
      x = WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 1] ∨ x = WithLp.toLp 2 ![(3 / 5 : ℝ), 0, -1] := by
  rw [twoOffsetSpheresCloud_def]; simp

/-- `twoOffsetSpheresCloud` is nonempty. -/
theorem twoOffsetSpheresCloud_nonempty : twoOffsetSpheresCloud.Nonempty :=
  ⟨WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0], mem_twoOffsetSpheresCloud_iff.mpr (Or.inl rfl)⟩

/-- `twoOffsetSpheresCloud` has cardinality `14`. -/
theorem card_twoOffsetSpheresCloud : twoOffsetSpheresCloud.card = 14 := by
  rw [twoOffsetSpheresCloud_eq_image, Finset.card_image_of_injective _ osPt_injective,
    Finset.card_fin]

/-- The interior cloud of `twoOffsetSpheresCloud` is nonempty (e.g. `(0, 4 / 5, 0)`). -/
theorem interiorCloud_twoOffsetSpheresCloud_nonempty :
    (interiorCloud twoOffsetSpheresCloud).Nonempty := by
  let p : R3 := WithLp.toLp 2 ![(0 : ℝ), 4 / 5, 0]
  refine ⟨p, mem_interiorCloud_iff.mpr ⟨by simp [mem_twoOffsetSpheresCloud_iff, p], fun hpV ↦ ?_⟩⟩
  have hpExt := (mem_convexHullVertices_iff.mp hpV).2
  let m : R3 := WithLp.toLp 2 ![(0 : ℝ), 1, 0]
  have hmid : ∀ a b c : R3, a ∈ twoOffsetSpheresCloud → b ∈ twoOffsetSpheresCloud →
      c = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b → c ∈ convexHull ℝ (twoOffsetSpheresCloud : Set R3) :=
    fun a b c ha hb hc ↦ by
      rw [hc]; exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hb)) (by norm_num) (by norm_num) (by norm_num)
  have hm_mem := hmid (WithLp.toLp 2 ![(-3 / 5 : ℝ), 1, 0]) (WithLp.toLp 2 ![(3 / 5 : ℝ), 1, 0]) m
    (by simp [mem_twoOffsetSpheresCloud_iff]) (by simp [mem_twoOffsetSpheresCloud_iff])
    (r3_ext (by norm_num [m]) (by norm_num [m]) (by norm_num [m]))
  have h0_mem := hmid (WithLp.toLp 2 ![(-8 / 5 : ℝ), 0, 0]) (WithLp.toLp 2 ![(8 / 5 : ℝ), 0, 0]) 0
    (by simp [mem_twoOffsetSpheresCloud_iff]) (by simp [mem_twoOffsetSpheresCloud_iff])
    (r3_ext (by norm_num) (by norm_num) (by norm_num))
  have hseg : p ∈ openSegment ℝ m (0 : R3) := ⟨4 / 5, 1 / 5, by norm_num, by norm_num,
    by norm_num, r3_ext (by norm_num [p, m]) (by norm_num [p, m]) (by norm_num [p, m])⟩
  have hc := congrArg (fun v : R3 ↦ v 1) (hpExt.2 hm_mem h0_mem hseg); norm_num [p, m] at hc

private lemma offsetSphere_center_mem_convexHull (s : ℝ) (hs : s = -3 / 5 ∨ s = 3 / 5) :
    WithLp.toLp 2 ![s, 0, 0] ∈ convexHull ℝ (twoOffsetSpheresCloud : Set R3) := by
  have hmem (y : ℝ) (hy : y = 1 ∨ y = -1) :
      WithLp.toLp 2 ![s, y, 0] ∈ convexHull ℝ (twoOffsetSpheresCloud : Set R3) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (by
      rcases hs with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [mem_twoOffsetSpheresCloud_iff]))
  have hmid : WithLp.toLp 2 ![s, 0, 0] =
      (1 / 2 : ℝ) • WithLp.toLp 2 ![s, 1, 0] + (1 / 2 : ℝ) • WithLp.toLp 2 ![s, -1, 0] := by
    refine r3_ext ?_ ?_ ?_ <;> [simp; norm_num; norm_num]; ring
  rw [hmid]; exact (convex_convexHull ℝ _) (hmem 1 (Or.inl rfl)) (hmem (-1) (Or.inr rfl))
    (by norm_num) (by norm_num) (by norm_num)

private lemma offsetSphere_empty_and_contact (s : ℝ) (P : Fin 14 → Bool)
    (hs : (s = -3 / 5 ∧ ∀ k, P k = decide ((osCoords k).1 ≤ 0)) ∨
      (s = 3 / 5 ∧ ∀ k, P k = decide (0 ≤ (osCoords k).1)))
    (hcard : (Finset.univ.filter (fun k ↦ P k = true)).card = 9) :
    EuclideanGeometry.IsEmptyCircle twoOffsetSpheresCloud (WithLp.toLp 2 ![s, 0, 0]) 1 ∧
      (EuclideanGeometry.contactSites twoOffsetSpheresCloud
        (WithLp.toLp 2 ![s, 0, 0]) 1).card = 9 := by
  let c : R3 := WithLp.toLp 2 ![s, 0, 0]
  have hdist_k (k : Fin 14) : 1 ≤ dist c (osPt k) ∧ (dist c (osPt k) = 1 ↔ P k = true) := by
    have hsq : dist c (osPt k) ^ 2 = (s - ((osCoords k).1 : ℝ) / 5) ^ 2 +
        (((osCoords k).2.1 : ℝ) / 5) ^ 2 + (((osCoords k).2.2 : ℝ) / 5) ^ 2 := by
      rw [r3_dist_sq]; simp [c, osPt]
    refine ⟨r3_le_dist_of_sq (by rw [hsq]; rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      fin_cases k <;> norm_num [osCoords]), ?_⟩
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, hsq]
    rcases hs with ⟨rfl, hP⟩ | ⟨rfl, hP⟩ <;> · rw [hP k]; fin_cases k <;> norm_num [osCoords]
  have hempty : EuclideanGeometry.IsEmptyCircle twoOffsetSpheresCloud c 1 := by
    rw [EuclideanGeometry.isEmptyCircle_iff, twoOffsetSpheresCloud_eq_image]
    rintro p hp; rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩; exact (hdist_k k).1
  refine ⟨hempty, ?_⟩
  have hcs : EuclideanGeometry.contactSites twoOffsetSpheresCloud c 1 =
      (Finset.univ.filter (fun k : Fin 14 ↦ P k = true)).image osPt := by
    classical
    ext p
    simp only [EuclideanGeometry.mem_contactSites, twoOffsetSpheresCloud_eq_image, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, rfl⟩, hd⟩; exact ⟨k, (hdist_k k).2.mp hd, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, (hdist_k k).2.mpr hk⟩
  rw [show WithLp.toLp 2 ![s, 0, 0] = c from rfl, hcs,
    Finset.card_image_of_injective _ osPt_injective, hcard]

/-- The left offset unit sphere `⟨(-3/5, 0, 0), 1⟩` is feasible for `twoOffsetSpheresCloud`
inside its convex hull and touches `9` contact sites. -/
theorem leftOffsetSphere_isFeasibleEmptySphere :
    IsFeasibleEmptySphere twoOffsetSpheresCloud
      (convexHull ℝ (twoOffsetSpheresCloud : Set (EuclideanSpace ℝ (Fin 3))))
      ⟨WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0], 1⟩ ∧
    (EuclideanGeometry.contactSites twoOffsetSpheresCloud
      (WithLp.toLp 2 ![(-3 / 5 : ℝ), 0, 0]) 1).card = 9 := by
  have h := offsetSphere_empty_and_contact (-3 / 5) (fun k ↦ decide ((osCoords k).1 ≤ 0))
    (Or.inl ⟨rfl, fun _ ↦ rfl⟩) (by decide)
  exact ⟨(isFeasibleEmptySphere_iff).mpr
    ⟨offsetSphere_center_mem_convexHull (-3 / 5) (Or.inl rfl), zero_le_one, h.1⟩, h.2⟩

/-- The right offset unit sphere `⟨(3/5, 0, 0), 1⟩` is feasible for `twoOffsetSpheresCloud`
inside its convex hull and touches `9` contact sites. -/
theorem rightOffsetSphere_isFeasibleEmptySphere :
    IsFeasibleEmptySphere twoOffsetSpheresCloud
      (convexHull ℝ (twoOffsetSpheresCloud : Set (EuclideanSpace ℝ (Fin 3))))
      ⟨WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0], 1⟩ ∧
    (EuclideanGeometry.contactSites twoOffsetSpheresCloud
      (WithLp.toLp 2 ![(3 / 5 : ℝ), 0, 0]) 1).card = 9 := by
  have h := offsetSphere_empty_and_contact (3 / 5) (fun k ↦ decide (0 ≤ (osCoords k).1))
    (Or.inr ⟨rfl, fun _ ↦ rfl⟩) (by decide)
  exact ⟨(isFeasibleEmptySphere_iff).mpr
    ⟨offsetSphere_center_mem_convexHull (3 / 5) (Or.inr rfl), zero_le_one, h.1⟩, h.2⟩

private lemma mem_twoOffsetSpheresCloud_of_coord (k : Fin 14) {v : R3}
    (h0 : ((osCoords k).1 : ℝ) / 5 = v 0) (h1 : ((osCoords k).2.1 : ℝ) / 5 = v 1)
    (h2 : ((osCoords k).2.2 : ℝ) / 5 = v 2) : v ∈ (twoOffsetSpheresCloud : Set R3) := by
  rw [Finset.mem_coe, twoOffsetSpheresCloud_eq_image, Finset.mem_image]
  exact ⟨k, Finset.mem_univ k, r3_ext (by simpa [osPt] using h0) (by simpa [osPt] using h1)
    (by simpa [osPt] using h2)⟩

private lemma zero_mem_interior_convexHull_twoOffsetSpheresCloud :
    (0 : R3) ∈ interior (convexHull ℝ (twoOffsetSpheresCloud : Set R3)) := by
  refine zero_mem_interior_convexHull_of_axes ![8 / 5, 4 / 5, 4 / 5]
    (fun i ↦ by fin_cases i <;> norm_num) fun σ hσ i ↦ ?_
  have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi012 with rfl | rfl | rfl <;> rcases hσ with rfl | rfl <;>
    [refine mem_twoOffsetSpheresCloud_of_coord 9 ?_ ?_ ?_;
     refine mem_twoOffsetSpheresCloud_of_coord 0 ?_ ?_ ?_;
     refine mem_twoOffsetSpheresCloud_of_coord 5 ?_ ?_ ?_;
     refine mem_twoOffsetSpheresCloud_of_coord 6 ?_ ?_ ?_;
     refine mem_twoOffsetSpheresCloud_of_coord 7 ?_ ?_ ?_;
     refine mem_twoOffsetSpheresCloud_of_coord 8 ?_ ?_ ?_] <;>
    norm_num [osCoords, axisPt_apply]

/-- The waist sphere `⟨0, 4 / 5⟩` is a feasible empty sphere for `twoOffsetSpheresCloud` whose
center `0` lies strictly in the interior of the convex hull, with radius `4 / 5 < 1`. -/
theorem waistSphere_isFeasibleEmptySphere :
    IsFeasibleEmptySphere twoOffsetSpheresCloud
      (convexHull ℝ (twoOffsetSpheresCloud : Set (EuclideanSpace ℝ (Fin 3)))) ⟨0, 4 / 5⟩ ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈
      interior (convexHull ℝ (twoOffsetSpheresCloud : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (4 / 5 : ℝ) < 1 := by
  have h0 := zero_mem_interior_convexHull_twoOffsetSpheresCloud
  have hempty : EuclideanGeometry.IsEmptyCircle twoOffsetSpheresCloud (0 : R3) (4 / 5) := by
    rw [EuclideanGeometry.isEmptyCircle_iff, twoOffsetSpheresCloud_eq_image]
    rintro p hp; rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
    refine r3_le_dist_of_sq ?_; rw [r3_dist_sq]
    simp only [PiLp.zero_apply, zero_sub, neg_sq, osPt]; fin_cases k <;> norm_num [osCoords]
  exact ⟨(isFeasibleEmptySphere_iff).mpr ⟨interior_subset h0, by norm_num, hempty⟩, h0, by norm_num⟩

end TwoOffsetSpheres

/-! ### Section 3: Complexity Analysis (Sections 4.1.2 & 5.3) -/

section ComplexityAnalysis

/-- Convex-hull stage complexity term $n \log n$ from Section 4.1.2. -/
noncomputable def hullComplexity (n : ℕ) : ℝ := (n : ℝ) * Real.log (n : ℝ)
/-- Definitional unfolding of `hullComplexity`. -/
lemma hullComplexity_def (n : ℕ) : hullComplexity n = (n : ℝ) * Real.log (n : ℝ) := by rfl
/-- Convex-hull vertex pair-generation complexity term $n^2 / 100$ from Section 4.1.2. -/
noncomputable def pairGenComplexity (n : ℕ) : ℝ := (n : ℝ) ^ 2 / 100
/-- Definitional unfolding of `pairGenComplexity`. -/
lemma pairGenComplexity_def (n : ℕ) : pairGenComplexity n = (n : ℝ) ^ 2 / 100 := by rfl
/-- Overall MIE complexity $n \log n + 4 \cdot (n^2 / 100)$ from Sections 4.1.2 and 5.3. -/
noncomputable def overallComplexity (n : ℕ) : ℝ := hullComplexity n + 4 * pairGenComplexity n
/-- Definitional unfolding of `overallComplexity`. -/
lemma overallComplexity_def (n : ℕ) :
    overallComplexity n = hullComplexity n + 4 * pairGenComplexity n := by rfl
/-- `hullComplexity n` is nonnegative for all `n : ℕ`. -/
theorem hullComplexity_nonneg (n : ℕ) : 0 ≤ hullComplexity n := by
  rw [hullComplexity_def]; rcases n with _ | m
  · simp
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos m))
/-- `pairGenComplexity n` is nonnegative for all `n : ℕ`. -/
theorem pairGenComplexity_nonneg (n : ℕ) : 0 ≤ pairGenComplexity n := by
  rw [pairGenComplexity_def]; positivity
/-- `overallComplexity n` is nonnegative for all `n : ℕ`. -/
theorem overallComplexity_nonneg (n : ℕ) : 0 ≤ overallComplexity n := by
  rw [overallComplexity_def]; linarith [hullComplexity_nonneg n, pairGenComplexity_nonneg n]
/-- The convex-hull complexity term is bounded above by the overall complexity for all `n : ℕ`. -/
theorem hullComplexity_le_overallComplexity (n : ℕ) : hullComplexity n ≤ overallComplexity n := by
  rw [overallComplexity_def]; linarith [pairGenComplexity_nonneg n]

/-- The $O(n \log n)$ convex-hull term is strictly dominated asymptotically by `pairGenComplexity`.
-/
theorem hullComplexity_isLittleO_pairGenComplexity :
    (fun n : ℕ ↦ hullComplexity n) =o[atTop] (fun n : ℕ ↦ pairGenComplexity n) := by
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hmul := (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hlog
  have hsq : (fun n : ℕ ↦ hullComplexity n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    simpa only [hullComplexity_def, sq] using hmul
  exact hsq.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨100, Eventually.of_forall fun n ↦ by
    rw [pairGenComplexity_def, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    linarith⟩)

/-- The $O(n \log n)$ convex-hull term is strictly dominated asymptotically by `overallComplexity`.
-/
theorem hullComplexity_isLittleO_overallComplexity :
    (fun n : ℕ ↦ hullComplexity n) =o[atTop] (fun n : ℕ ↦ overallComplexity n) :=
  hullComplexity_isLittleO_pairGenComplexity.trans_isBigO (Asymptotics.isBigO_iff.mpr
    ⟨1, Eventually.of_forall fun n ↦ by
      rw [overallComplexity_def, one_mul, Real.norm_of_nonneg (pairGenComplexity_nonneg n),
        Real.norm_of_nonneg (add_nonneg (hullComplexity_nonneg n)
          (mul_nonneg (by norm_num) (pairGenComplexity_nonneg n)))]
      linarith [hullComplexity_nonneg n, pairGenComplexity_nonneg n]⟩)

section ConcreteAlgorithmComplexity

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Number of unordered pairs of distinct convex hull vertices generated in Table 1 Step 3. -/
noncomputable def hullPairCount (P : Finset E) : ℕ :=
  (convexHullVertices P).offDiag.card / 2

/-- Definitional equality for `hullPairCount`. -/
lemma hullPairCount_def (P : Finset E) :
    hullPairCount P = (convexHullVertices P).offDiag.card / 2 :=
  by rfl

/-- Number of point-to-segment distance evaluations required to score all convex hull pairs
against the interior cloud `interiorCloud P` in Table 1 Step 4. -/
noncomputable def mdsEvalCount (P : Finset E) : ℕ :=
  hullPairCount P * (interiorCloud P).card

/-- Definitional equality for `mdsEvalCount`. -/
lemma mdsEvalCount_def (P : Finset E) :
    mdsEvalCount P = hullPairCount P * (interiorCloud P).card :=
  by rfl

/-- Number of point-to-center distance evaluations when evaluating `k` sample centers along a
selected hull segment against a point cloud `P`. -/
def segmentScanEvalCount (P : Finset E) (k : ℕ) : ℕ :=
  k * P.card

omit [NormedAddCommGroup E] [Module ℝ E] in
/-- Definitional equality for `segmentScanEvalCount`. -/
lemma segmentScanEvalCount_def (P : Finset E) (k : ℕ) :
    segmentScanEvalCount P k = k * P.card :=
  by rfl

/-- Exact binomial identity `hullPairCount P = Nat.choose (convexHullVertices P).card 2`. -/
theorem hullPairCount_eq_choose (P : Finset E) :
    hullPairCount P = Nat.choose (convexHullVertices P).card 2 := by
  rw [hullPairCount, Finset.offDiag_card, Nat.choose_two_right, mul_comm]
  exact congrArg (· / 2) (by
    rcases Nat.eq_zero_or_pos (convexHullVertices P).card with h | h
    · simp [h]
    · rw [Nat.mul_sub_left_distrib, mul_one, mul_comm])

/-- Exact quadratic upper bound `(hullPairCount P : ℝ) ≤ (P.card : ℝ) ^ 2 / 2`. -/
theorem hullPairCount_le_card_sq (P : Finset E) :
    (hullPairCount P : ℝ) ≤ (P.card : ℝ) ^ 2 / 2 := by
  have hsub : (convexHullVertices P).card ≤ P.card :=
    Finset.card_le_card (convexHullVertices_subset P)
  have h1 : hullPairCount P * 2 ≤ (convexHullVertices P).card * (convexHullVertices P).card := by
    rw [hullPairCount, Finset.offDiag_card]
    have := Nat.div_mul_le_self
      ((convexHullVertices P).card * (convexHullVertices P).card - (convexHullVertices P).card) 2
    omega
  have h2 : ((hullPairCount P : ℝ) * 2) ≤ (P.card : ℝ) ^ 2 := by
    have : (convexHullVertices P).card * (convexHullVertices P).card ≤ P.card * P.card :=
      Nat.mul_le_mul hsub hsub
    exact_mod_cast (h1.trans this) |>.trans_eq (by ring)
  linarith

/-- Concrete realization of the Section 4.1.2 `n^2 / 100` bound: whenever at most a tenth of the
cloud points are convex hull vertices (`10 * |P_CH| ≤ |P|`),
`hullPairCount P ≤ pairGenComplexity P.card`. -/
theorem hullPairCount_le_pairGenComplexity_of_hull_fraction (P : Finset E)
    (hfrac : 10 * (convexHullVertices P).card ≤ P.card) :
    (hullPairCount P : ℝ) ≤ pairGenComplexity P.card := by
  have h1 : hullPairCount P * 2 ≤ (convexHullVertices P).card * (convexHullVertices P).card := by
    rw [hullPairCount, Finset.offDiag_card]
    have := Nat.div_mul_le_self
      ((convexHullVertices P).card * (convexHullVertices P).card - (convexHullVertices P).card) 2
    omega
  have h2 : (100 : ℕ) * (hullPairCount P * 2) ≤ P.card * P.card := by
    calc 100 * (hullPairCount P * 2)
        ≤ 100 * ((convexHullVertices P).card * (convexHullVertices P).card) :=
          Nat.mul_le_mul_left 100 h1
      _ = (10 * (convexHullVertices P).card) * (10 * (convexHullVertices P).card) := by ring
      _ ≤ P.card * P.card := Nat.mul_le_mul hfrac hfrac
  have h2r : (200 : ℝ) * (hullPairCount P : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast (by linarith : 200 * hullPairCount P ≤ P.card * P.card)
  rw [pairGenComplexity_def]
  linarith

/-- Unconditional constant-factor comparison `hullPairCount P ≤ 50 * pairGenComplexity P.card`. -/
theorem hullPairCount_le_fifty_pairGenComplexity (P : Finset E) :
    (hullPairCount P : ℝ) ≤ 50 * pairGenComplexity P.card := by
  rw [pairGenComplexity_def]
  linarith [hullPairCount_le_card_sq P]

/-- Cubic upper bound on total MDS evaluations `mdsEvalCount P ≤ P.card ^ 3`. -/
theorem mdsEvalCount_le_cube (P : Finset E) :
    mdsEvalCount P ≤ P.card ^ 3 := by
  have h1 : hullPairCount P ≤ P.card * P.card := by
    rw [hullPairCount, Finset.offDiag_card]
    have hsub := Finset.card_le_card (convexHullVertices_subset P)
    exact (Nat.div_le_self _ 2).trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul hsub hsub))
  have h2 : (interiorCloud P).card ≤ P.card := Finset.card_le_card (interiorCloud_subset P)
  calc mdsEvalCount P = hullPairCount P * (interiorCloud P).card := rfl
    _ ≤ (P.card * P.card) * P.card := Nat.mul_le_mul h1 h2
    _ = P.card ^ 3 := by ring

/-- The candidate sphere collection `candidateSpheres P hP (segmentSampleCenters u v k)` has
cardinality at most `k`. -/
theorem card_candidateSpheres_segmentSample_le {E' : Type*} [NormedAddCommGroup E'] [Module ℝ E']
    (P : Finset E') (hP : P.Nonempty) (u v : E') (k : ℕ) :
    (candidateSpheres P hP (segmentSampleCenters u v k)).card ≤ k := by
  classical
  rw [candidateSpheres_def, segmentSampleCenters_def]
  exact Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))

omit [NormedAddCommGroup E] [Module ℝ E] in
/-- In the `k ≤ P.card` regime (`3 ≤ k ≤ n`), `segmentScanEvalCount P k ≤ P.card ^ 2`. -/
theorem segmentScanEvalCount_le_sq (P : Finset E) {k : ℕ} (hk : k ≤ P.card) :
    segmentScanEvalCount P k ≤ P.card ^ 2 := by
  rw [segmentScanEvalCount, sq]
  exact Nat.mul_le_mul_right P.card hk

end ConcreteAlgorithmComplexity

/-- `pairGenComplexity` is asymptotically `Θ(n ^ 2)`. -/
theorem pairGenComplexity_isTheta_sq :
    (fun n : ℕ ↦ pairGenComplexity n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨1 / 100, Eventually.of_forall fun n ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨100, Eventually.of_forall fun n ↦ ?_⟩⟩
  · rw [pairGenComplexity_def, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (sq_nonneg _)]
    linarith
  · rw [pairGenComplexity_def, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    linarith

/-- `overallComplexity` is asymptotically `Θ(n ^ 2)`. -/
theorem overallComplexity_isTheta_sq :
    (fun n : ℕ ↦ overallComplexity n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have h1 : (fun n : ℕ ↦ overallComplexity n) =O[atTop] (fun n : ℕ ↦ pairGenComplexity n) := by
    have hlo : (fun n : ℕ ↦ hullComplexity n) =O[atTop] (fun n : ℕ ↦ pairGenComplexity n) :=
      hullComplexity_isLittleO_pairGenComplexity.isBigO
    simpa [overallComplexity] using hlo.add
      ((Asymptotics.isBigO_refl (fun n : ℕ ↦ pairGenComplexity n) atTop).const_mul_left 4)
  have h2 : (fun n : ℕ ↦ pairGenComplexity n) =O[atTop] (fun n : ℕ ↦ overallComplexity n) :=
    Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
      rw [one_mul, Real.norm_of_nonneg (pairGenComplexity_nonneg n),
        Real.norm_of_nonneg (overallComplexity_nonneg n), overallComplexity_def]
      linarith [hullComplexity_nonneg n, pairGenComplexity_nonneg n]⟩
  exact ⟨h1.trans pairGenComplexity_isTheta_sq.1, pairGenComplexity_isTheta_sq.2.trans h2⟩

/-- For any fixed step budget `K : ℕ`, the first-order segment-scan distance evaluations `K * n`
are strictly dominated asymptotically by `hullComplexity n = n log n` (Section 5.3). -/
theorem firstOrderSegmentScan_isLittleO_hullComplexity (K : ℕ) :
    (fun n : ℕ ↦ ((K * n : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ hullComplexity n) := by
  have hinv : (fun n : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr
      (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  have hmul := (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hinv
  have hbase : (fun n : ℕ ↦ (n : ℝ)) =o[atTop] (fun n : ℕ ↦ hullComplexity n) := by
    simpa only [hullComplexity_def, mul_one] using hmul
  simpa only [Nat.cast_mul, mul_comm (K : ℝ)] using hbase.const_mul_left (K : ℝ)

/-- Under first-order termination (`O(n log n)` convex hull plus `K * n` segment scan), the total
complexity matches `Θ(n log n)` and is strictly `o(overallComplexity)` (Section 5.3). -/
theorem firstOrderLes_isTheta_hullComplexity (K : ℕ) :
    (fun n : ℕ ↦ hullComplexity n + ((K * n : ℕ) : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ hullComplexity n) := by
  refine ⟨(Asymptotics.isBigO_refl _ atTop).add
      (firstOrderSegmentScan_isLittleO_hullComplexity K).isBigO,
    Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩⟩
  rw [one_mul, Real.norm_of_nonneg (hullComplexity_nonneg n),
    Real.norm_of_nonneg (add_nonneg (hullComplexity_nonneg n) (Nat.cast_nonneg _))]
  linarith [Nat.cast_nonneg (α := ℝ) (K * n)]

/-- First-order LES complexity `n log n + K * n` is strictly dominated by `overallComplexity`. -/
theorem firstOrderLes_isLittleO_overallComplexity (K : ℕ) :
    (fun n : ℕ ↦ hullComplexity n + ((K * n : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ overallComplexity n) :=
  (firstOrderLes_isTheta_hullComplexity K).1.trans_isLittleO
    hullComplexity_isLittleO_overallComplexity

/-- Exact convex-hull vertex pair count on `octahedralShellCloud` (`6` vertices give `15` pairs). -/
theorem hullPairCount_octahedralShellCloud : hullPairCount octahedralShellCloud = 15 := by
  rw [hullPairCount_eq_choose, convexHullVertices_octahedralShellCloud, card_octahedralOuterShell]
  decide

/-- Exact nonzero MDS evaluation count on `octahedralShellCloud` (`15 * 6 = 90`). -/
theorem mdsEvalCount_octahedralShellCloud : mdsEvalCount octahedralShellCloud = 90 := by
  rw [mdsEvalCount_def, hullPairCount_octahedralShellCloud, card_interiorCloud_octahedralShellCloud]

/-- Exact nonzero segment-scan evaluation count on `octahedralShellCloud` at `k = 5`
(`5 * 12 = 60`). -/
theorem segmentScanEvalCount_octahedralShellCloud :
    segmentScanEvalCount octahedralShellCloud 5 = 60 := by
  rw [segmentScanEvalCount_def, card_octahedralShellCloud]

end ComplexityAnalysis

end LargestEmptySphere

end Papers.arxiv_2401_07593
