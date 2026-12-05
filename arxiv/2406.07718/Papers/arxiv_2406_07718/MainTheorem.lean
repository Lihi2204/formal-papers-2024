module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jakob Führer, "Non-spherical
   sets versus lines in Euclidean Ramsey theory", arXiv:2406.07718,
   https://arxiv.org/abs/2406.07718v1, DOI: https://doi.org/10.4153/S0008439525101082. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07718.LineDiscrepancy

/-!
# Non-Spherical Sets Versus Lines in Euclidean Ramsey Theory

This module combines the explicit coloring construction and red-copy exclusion of
`Papers.arxiv_2406_07718.Construction` with the uniform quadratic discrepancy and box-hitting
estimates of `Papers.arxiv_2406_07718.LineDiscrepancy` to establish the main theorem of David
Conlon and Jakob Führer, *Non-spherical sets versus lines in Euclidean Ramsey theory*
(`arXiv:2406.07718`):

1. **No monochromatic blue unit-step line progression**: for any `p ≥ 1` and `ℚ`-linearly
   independent `a : Fin r → ℝ` whose `ℚ`-span excludes `1`, there exists a uniform threshold
   `m₀ ≥ 1` (independent of the ambient dimension `n` and line position) such that every isometric
   copy of `ℓ_m` (`m ≥ m₀`) in `𝔼^n` contains a point colored `0` (red) by
   `conlonFuhrerColoring a p n`.
2. **Explicit red/blue avoidance and the main Euclidean Ramsey arrow theorem**: for every finite
   non-cospherical set `X ⊆ 𝔼^d` (equivalently, every finite set not isometrically embeddable into
   a Euclidean sphere of any dimension), there exist parameters `r, p, m₀` and `a : Fin r → ℝ` such
   that `conlonFuhrerColoring a p n` avoids both red isometric copies of `X` and blue isometric
   copies of `ℓ_m` for every `m ≥ m₀` and every dimension `n`. Consequently,
   `∃ m, ∀ n, 𝔼^n ↛ (X, ℓ_m)`.
3. **Sphericity necessity and conditional Conlon–Wu conjecture**: any finite `X ⊆ 𝔼^d` satisfying
   `∀ m, ∃ n, 𝔼^n → (X, ℓ_m)` must be cospherical; assuming `SphericalSetsRamseyConjecture`, this
   settles `ConlonWuLineRamseyConjecture`.
4. **Non-vacuity and sharpness witnesses**: unconditional non-arrow results for `X = ℓ_k` (`k ≥ 3`),
   `X = ℓ_3`, and the non-collinear planar four-point configuration `planarNonSphericalFour` in
   `𝔼²`, together with the spherical two-point witness `ℓ_2` (`IsEuclideanRamsey (ℓ_2)`),
   demonstrating sharpness of the non-cospherical hypothesis.

## Main declarations

* `Papers.arxiv_2406_07718.exists_forall_not_areCongruent_lineProg_conlonFuhrerColoring_eq_one`
* `Papers.arxiv_2406_07718.exists_conlonFuhrerColoring_no_red_no_blue_lineProg`
* `Papers.arxiv_2406_07718.exists_threshold_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical`
* `Papers.arxiv_2406_07718.exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical`
* `Papers.arxiv_2406_07718.exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_sphereCopy`
* `Papers.arxiv_2406_07718.cospherical_of_forall_exists_euclideanRamseyArrow₂_lineProg`
* `Papers.arxiv_2406_07718.conlonWuLineRamseyConjecture_of_sphericalSetsRamseyConjecture`
* `Papers.arxiv_2406_07718.exists_forall_not_euclideanRamseyArrow₂_lineProg_of_three_le`
* `Papers.arxiv_2406_07718.exists_forall_not_euclideanRamseyArrow₂_lineProg_three`
* `Papers.arxiv_2406_07718.planarNonSphericalFour`,
  `Papers.arxiv_2406_07718.not_cospherical_planarNonSphericalFour`,
  `Papers.arxiv_2406_07718.exists_forall_not_euclideanRamseyArrow₂_planarNonSphericalFour`
* `Papers.arxiv_2406_07718.isEuclideanRamsey_euclideanLineProg_two`
* `Papers.arxiv_2406_07718.not_exists_forall_not_euclideanRamseyArrow₂_lineProg_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.07718`):
* Abstract (lines 135–137) and Section 2:
  `exists_conlonFuhrerColoring_no_red_no_blue_lineProg`.
* Section 2.3 ("No blue copy of $\ell_m$", lines 202–207):
  `exists_forall_not_areCongruent_lineProg_conlonFuhrerColoring_eq_one`.
* Section 1 Introduction and `\label{thm:main}` (lines 149, 155–157):
  `exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical`,
  `exists_threshold_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical`, and
  `exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_sphereCopy`.
* Section 1 Introduction (line 153):
  `cospherical_of_forall_exists_euclideanRamseyArrow₂_lineProg` and
  `conlonWuLineRamseyConjecture_of_sphericalSetsRamseyConjecture`.
* Section 1 Introduction (line 159) and intended-domain non-vacuity / sharpness witnesses:
  `exists_forall_not_euclideanRamseyArrow₂_lineProg_of_three_le`,
  `exists_forall_not_euclideanRamseyArrow₂_lineProg_three`, `planarNonSphericalFour`,
  `not_cospherical_planarNonSphericalFour`,
  `exists_forall_not_euclideanRamseyArrow₂_planarNonSphericalFour`,
  `isEuclideanRamsey_euclideanLineProg_two`, and
  `not_exists_forall_not_euclideanRamseyArrow₂_lineProg_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07718

open Combinatorics

/-! ### 1. Exclusion of Blue Unit-Step Line Progressions -/

/-- If `1 ≤ p` and `a : Fin r → ℝ` is `ℚ`-linearly independent with `1` outside its `ℚ`-span, then
there exists `m₀ ≥ 1` (independent of `n`) such that for all `m ≥ m₀` and all `n : ℕ`, no
isometric copy of `euclideanLineProg m` in `EuclideanSpace ℝ (Fin n)` is monochromatic of color
`1` (blue) under `conlonFuhrerColoring a p n`. -/
theorem exists_forall_not_areCongruent_lineProg_conlonFuhrerColoring_eq_one
    {r p : ℕ} {a : Fin r → ℝ} (hp : 1 ≤ p) (hli : LinearIndependent ℚ a)
    (h1 : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a)) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ n : ℕ,
      ¬ ∃ L : Set (EuclideanSpace ℝ (Fin n)),
        (euclideanLineProg m).AreCongruent L ∧ ∀ w ∈ L, conlonFuhrerColoring a p n w = 1 := by
  obtain ⟨m₀, hm₀, hdisc⟩ := exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt hp hli h1
  refine ⟨m₀, hm₀, fun m hm n ⟨L, hL_cong, hL_blue⟩ ↦ ?_⟩
  obtain ⟨w, β, γ, hw_img, _, hw_sq⟩ :=
    exists_sq_norm_eq_quadratic_of_areCongruent_lineProg hL_cong
  obtain ⟨_, _, j, hj_mem, hj_box⟩ := hdisc m hm β γ
  have hwj_mem : w j ∈ L := hw_img ▸ ⟨j, Finset.mem_coe.mpr hj_mem, rfl⟩
  have hwj_blue : conlonFuhrerColoring a p n (w j) = 1 := hL_blue (w j) hwj_mem
  have hwj_red : conlonFuhrerColoring a p n (w j) = 0 := by
    refine (conlonFuhrerColoring_eq_zero_iff_fract_lt hp).mpr fun k ↦ ?_
    have hk_ico := NumberTheory.Discrepancy.mem_axisBox.mp hj_box k
    have hk_lt : Int.fract (lineTorusSeq a p β γ j k) < 1 / (p : ℝ) := hk_ico.2
    rw [lineTorusSeq_apply, quadNormSeq_def, ← hw_sq j hj_mem] at hk_lt
    exact hk_lt
  rw [hwj_red] at hwj_blue
  exact absurd hwj_blue (by decide)

/-! ### 2. Explicit Two-Coloring and Main Non-Arrow Theorems -/

/-- For every finite non-cospherical subset `X` of `EuclideanSpace ℝ (Fin d)`, there exist
`r, p, m₀ : ℕ` with `1 ≤ r`, `Nat.Prime p`, and `1 ≤ m₀`, and `a : Fin r → ℝ` such that for all
`m ≥ m₀` and all `n : ℕ`, `conlonFuhrerColoring a p n` produces neither a color-`0` (red)
isometric copy of `X` nor a color-`1` (blue) isometric copy of `euclideanLineProg m`. -/
theorem exists_conlonFuhrerColoring_no_red_no_blue_lineProg
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite)
    (hns : ¬ EuclideanGeometry.Cospherical X) :
    ∃ (r p m₀ : ℕ) (a : Fin r → ℝ), 1 ≤ r ∧ Nat.Prime p ∧ 1 ≤ m₀ ∧
      ∀ m : ℕ, m₀ ≤ m → ∀ n : ℕ,
        ¬ HasIsometricCopyIn X (conlonFuhrerColoring a p n ⁻¹' {0}) ∧
        ¬ HasIsometricCopyIn (euclideanLineProg m) (conlonFuhrerColoring a p n ⁻¹' {1}) := by
  obtain ⟨_, r, _, p, _, a, _, hr_one, _, hp_prime, _, _, ha_li, h1_notMem, _, _, hno_red⟩ :=
    exists_conlonFuhrer_construction_of_not_cospherical hfin hns
  obtain ⟨m₀, hm₀, hno_blue⟩ :=
    exists_forall_not_areCongruent_lineProg_conlonFuhrerColoring_eq_one
      hp_prime.one_lt.le ha_li h1_notMem
  refine ⟨r, p, m₀, a, hr_one, hp_prime, hm₀, fun m hm n ↦ ⟨?_, ?_⟩⟩
  · rw [hasIsometricCopyIn_iff]
    rintro ⟨Y, hYsub, hXY⟩
    exact hno_red n ⟨Y, hXY, fun y hy ↦ Set.mem_singleton_iff.mp (hYsub hy)⟩
  · rw [hasIsometricCopyIn_iff]
    rintro ⟨L, hLsub, hLcong⟩
    exact hno_blue m hm n ⟨L, hLcong, fun w hw ↦ Set.mem_singleton_iff.mp (hLsub hw)⟩

/-- Threshold version of the main non-arrow theorem: for every finite non-cospherical set `X` in
`EuclideanSpace ℝ (Fin d)`, there exists `m₀ ≥ 1` such that `𝔼^n ↛ (X, ℓ_m)` for all `m ≥ m₀`
and all ambient dimensions `n : ℕ`. -/
theorem exists_threshold_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite)
    (hns : ¬ EuclideanGeometry.Cospherical X) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ n : ℕ,
      ¬ EuclideanRamseyArrow₂ n X (euclideanLineProg m) := by
  obtain ⟨r, p, m₀, a, _, _, hm₀, hcol⟩ :=
    exists_conlonFuhrerColoring_no_red_no_blue_lineProg hfin hns
  refine ⟨m₀, hm₀, fun m hm n hArrow ↦ ?_⟩
  rcases euclideanRamseyArrow₂_iff.mp hArrow (conlonFuhrerColoring a p n) with
    ⟨Y, hXY, hred⟩ | ⟨L, hLcong, hblue⟩
  · refine (hcol m hm n).1 (hasIsometricCopyIn_iff.mpr ⟨Y, fun y hy ↦ ?_, hXY⟩)
    exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (hred y hy))
  · refine (hcol m hm n).2 (hasIsometricCopyIn_iff.mpr ⟨L, fun w hw ↦ ?_, hLcong⟩)
    exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (hblue w hw))

/-- For every finite non-cospherical set `X ⊆ EuclideanSpace ℝ (Fin d)`, there exists `m : ℕ`
such that `𝔼^n ↛ (X, ℓ_m)` for every ambient dimension `n : ℕ`. -/
theorem exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite)
    (hns : ¬ EuclideanGeometry.Cospherical X) :
    ∃ m : ℕ, ∀ n : ℕ, ¬ EuclideanRamseyArrow₂ n X (euclideanLineProg m) := by
  obtain ⟨m₀, _, hm₀⟩ :=
    exists_threshold_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical hfin hns
  exact ⟨m₀, hm₀ m₀ le_rfl⟩

/-- Sphere-embeddability formulation of the main non-arrow theorem: if
`X ⊆ EuclideanSpace ℝ (Fin d)` is finite and admits no isometric copy in any Euclidean sphere
`Metric.sphere c r` of any ambient dimension `N`, then there exists `m : ℕ` such that
`𝔼^n ↛ (X, ℓ_m)` for all `n : ℕ`. -/
theorem exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_sphereCopy
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite)
    (hns : ¬ ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (r : ℝ),
      HasIsometricCopyIn X (Metric.sphere c r)) :
    ∃ m : ℕ, ∀ n : ℕ, ¬ EuclideanRamseyArrow₂ n X (euclideanLineProg m) := by
  refine exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical hfin fun hsph ↦ hns ?_
  obtain ⟨N, c, r, Y, _, hYsub, hXY⟩ :=
    (EuclideanGeometry.cospherical_iff_exists_sphere_congruent X).mp hsph
  exact ⟨N, c, r, Y, hYsub, hXY⟩

/-! ### 3. Sphericity Necessity and Conditional Conlon–Wu Resolution -/

/-- Any finite subset `X ⊆ EuclideanSpace ℝ (Fin d)` satisfying `∀ m, ∃ n, 𝔼^n → (X, ℓ_m)` must
be cospherical. -/
theorem cospherical_of_forall_exists_euclideanRamseyArrow₂_lineProg
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite)
    (hline : ∀ m : ℕ, ∃ n : ℕ, EuclideanRamseyArrow₂ n X (euclideanLineProg m)) :
    EuclideanGeometry.Cospherical X := by
  by_contra hns
  obtain ⟨m, hm⟩ := exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical hfin hns
  obtain ⟨n, hn⟩ := hline m
  exact hm n hn

/-- Assuming the Erdős–Graham–Montgomery–Rothschild–Spencer–Straus spherical sets conjecture, the
Conlon–Wu line-progression Ramsey conjecture holds. -/
theorem conlonWuLineRamseyConjecture_of_sphericalSetsRamseyConjecture
    (hSph : SphericalSetsRamseyConjecture) : ConlonWuLineRamseyConjecture := by
  rw [conlonWuLineRamseyConjecture_iff]
  intro d X hfin hline
  exact (sphericalSetsRamseyConjecture_iff.mp hSph) d X hfin
    (cospherical_of_forall_exists_euclideanRamseyArrow₂_lineProg hfin hline)

/-! ### 4. Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- For every `k ≥ 3`, the unit-step line progression `ℓ_k` admits `m : ℕ` with
`𝔼^n ↛ (ℓ_k, ℓ_m)` for all `n : ℕ`. -/
theorem exists_forall_not_euclideanRamseyArrow₂_lineProg_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ m : ℕ, ∀ n : ℕ, ¬ EuclideanRamseyArrow₂ n (euclideanLineProg k) (euclideanLineProg m) :=
  exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical
    (finite_euclideanLineProg k) (not_cospherical_euclideanLineProg hk)

/-- The three-term unit-step line progression `ℓ_3` admits `m : ℕ` with `𝔼^n ↛ (ℓ_3, ℓ_m)` for
all `n : ℕ`. -/
theorem exists_forall_not_euclideanRamseyArrow₂_lineProg_three :
    ∃ m : ℕ, ∀ n : ℕ, ¬ EuclideanRamseyArrow₂ n (euclideanLineProg 3) (euclideanLineProg m) :=
  exists_forall_not_euclideanRamseyArrow₂_lineProg_of_three_le le_rfl

/-- Concrete non-collinear four-point planar configuration
`{(0, 0), (1, 0), (2, 0), (0, 1)} ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarNonSphericalFour : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 2, EuclideanSpace.single 1 1}

theorem planarNonSphericalFour_def :
    planarNonSphericalFour =
      {0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 2, EuclideanSpace.single 1 1} := by
  rfl

/-- `planarNonSphericalFour` is finite. -/
theorem finite_planarNonSphericalFour : planarNonSphericalFour.Finite := by
  rw [planarNonSphericalFour_def]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- `planarNonSphericalFour` is not cospherical in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_cospherical_planarNonSphericalFour :
    ¬ EuclideanGeometry.Cospherical planarNonSphericalFour := by
  rw [EuclideanGeometry.cospherical_iff_isSpherical, Set.isSpherical_def]
  rintro ⟨q, t, hqt⟩
  rw [Set.isSphericalOn_def, planarNonSphericalFour_def] at hqt
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - q‖ ^ 2 = t := hqt 0 (by simp)
  have h1 : ‖EuclideanSpace.single 0 (1 : ℝ) - q‖ ^ 2 = t := hqt _ (by simp)
  have h2 : ‖EuclideanSpace.single 0 (2 : ℝ) - q‖ ^ 2 = t := hqt _ (by simp)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h0 h1 h2
  simp [EuclideanSpace.single] at h0 h1 h2
  nlinarith

/-- Non-collinear planar witness: `planarNonSphericalFour ⊆ 𝔼²` admits `m : ℕ` with
`𝔼^n ↛ (planarNonSphericalFour, ℓ_m)` for all `n : ℕ`. -/
theorem exists_forall_not_euclideanRamseyArrow₂_planarNonSphericalFour :
    ∃ m : ℕ, ∀ n : ℕ, ¬ EuclideanRamseyArrow₂ n planarNonSphericalFour (euclideanLineProg m) :=
  exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical
    finite_planarNonSphericalFour not_cospherical_planarNonSphericalFour

/-- The two-point unit-step progression `ℓ_2` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_euclideanLineProg_two : IsEuclideanRamsey (euclideanLineProg 2) := by
  have h2 : euclideanLineProg 2 =
      ({EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 1) (2 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [euclideanLineProg_def, show Finset.Icc 1 2 = {1, 2} by decide]
    ext y
    simp
  rw [h2]
  exact isEuclideanRamsey_pair _ _

/-- Sharpness of the non-cospherical hypothesis: for the cospherical two-point progression `ℓ_2`,
no `m : ℕ` satisfies `𝔼^n ↛ (ℓ_2, ℓ_m)` for all `n : ℕ`. -/
theorem not_exists_forall_not_euclideanRamseyArrow₂_lineProg_two :
    ¬ ∃ m : ℕ, ∀ n : ℕ, ¬ EuclideanRamseyArrow₂ n (euclideanLineProg 2) (euclideanLineProg m) := by
  rintro ⟨m, hm⟩
  obtain ⟨n, hn⟩ :=
    isEuclideanRamsey_euclideanLineProg_two.forall_exists_euclideanRamseyArrow₂_lineProg m
  exact hm n hn

end Papers.arxiv_2406_07718
