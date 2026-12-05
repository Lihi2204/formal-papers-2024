module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, "A problem of
   Erd\H{o}s about rich distances", arXiv:2407.01174, https://arxiv.org/abs/2407.01174v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01174.RegularPolygon

/-!
# Theorem 1.1 and Erdős's Rich Distance Problem

Formalization of Theorem 1.1 and the affirmative resolution of
Problem 1 from Bhowmick (`arXiv:2407.01174`), together with concrete
witnesses corresponding to Figures 1–3 (`n = 9`, `n = 11`, `n = 10`, plus `n = 4`). All proofs
use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_01174.reflPt`, `Papers.arxiv_2407_01174.oddRichSet`: point-reflection
  construction for odd `n = 2 * m + 1` (`2 ≤ m`), reflecting a regular `(m + 1)`-gon across a
  unique shared vertex.
* `Papers.arxiv_2407_01174.reflEdge`, `Papers.arxiv_2407_01174.evenRichSet`: edge-reflection
  construction for even `n = 2 * m` (`2 ≤ m`), reflecting a regular `(m + 1)`-gon across a
  vertical edge.
* `Papers.arxiv_2407_01174.linePoints`: collinear `n`-point witness for the trivial range
  `n < 4`.
* `Papers.arxiv_2407_01174.theorem_rich_distance`,
  `Papers.arxiv_2407_01174.theorem_rich_distance_card_eq`: Theorem 1.1 (`n / 4` distances each
  occurring at least `n + 1` times in an `n`-point planar set).
* `Papers.arxiv_2407_01174.erdos_rich_distance_problem`: affirmative solution to Problem 1 with
  constant `c = 1 / 7` for all `n ≥ 4`.
* `Papers.arxiv_2407_01174.figure_one_nine_points`,
  `Papers.arxiv_2407_01174.figure_two_eleven_points`,
  `Papers.arxiv_2407_01174.figure_three_ten_points`,
  `Papers.arxiv_2407_01174.rich_distance_four_points`: concrete configuration checks.

## Source correspondence

* Bhowmick, *A problem of Erd\H{o}s about rich distances*, `arXiv:2407.01174`
  (`main.tex`), Section 1 and Section 2 (Figures 1–3, Case 1 and Case 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_01174

section PlanarReflectionsAndLine

private lemma toLp2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma isometry_of_coord_sq
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ x y : EuclideanSpace ℝ (Fin 2),
      (f x 0 - f y 0) ^ 2 + (f x 1 - f y 1) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :
    Isometry f := by
  refine Isometry.of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simpa only [PiLp.sub_apply] using h x y

/-- Point reflection (180-degree rotation) of `x` around `v₀` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflPt (v₀ x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • v₀ - x

/-- Definitional expansion of `reflPt`. -/
theorem reflPt_def (v₀ : EuclideanSpace ℝ (Fin 2)) :
    reflPt v₀ = fun x ↦ (2 : ℝ) • v₀ - x := by rfl

/-- Evaluation of `reflPt` at a point `x`. -/
@[simp, grind =]
theorem reflPt_apply (v₀ x : EuclideanSpace ℝ (Fin 2)) : reflPt v₀ x = (2 : ℝ) • v₀ - x := by rfl

/-- Point reflection around `v₀` is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_reflPt (v₀ : EuclideanSpace ℝ (Fin 2)) : Isometry (reflPt v₀) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [reflPt_apply, reflPt_apply, dist_eq_norm,
    show ((2 : ℝ) • v₀ - x) - ((2 : ℝ) • v₀ - y) = y - x by abel, ← dist_eq_norm, dist_comm]

/-- Reflection of `x` across the vertical line `x 0 = h` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflEdge (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * h - x 0, x 1]

/-- Definitional expansion of `reflEdge`. -/
theorem reflEdge_def (h : ℝ) :
    reflEdge h = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * h - x 0, x 1] := by rfl

/-- Coordinate evaluation of `reflEdge`. -/
@[simp, grind =]
theorem reflEdge_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    reflEdge h x i = if i = 0 then 2 * h - x 0 else x 1 := by
  rw [reflEdge_def]
  fin_cases i <;> simp

/-- Reflection across a vertical line `x 0 = h` is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_reflEdge (h : ℝ) : Isometry (reflEdge h) := by
  refine isometry_of_coord_sq fun x y ↦ ?_
  simp only [reflEdge_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- `n` collinear points `(0, 0), ..., (n - 1, 0)` on the horizontal axis. -/
noncomputable def linePoints (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range n).image (fun i : ℕ ↦ WithLp.toLp 2 ![(i : ℝ), 0])

/-- Definitional expansion of `linePoints`. -/
theorem linePoints_def (n : ℕ) :
    linePoints n = (Finset.range n).image (fun i : ℕ ↦ WithLp.toLp 2 ![(i : ℝ), 0]) := by rfl

/-- Cardinality of `linePoints n` equals `n`. -/
theorem card_linePoints (n : ℕ) : (linePoints n).card = n := by
  rw [linePoints_def, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have h0 : (WithLp.toLp 2 ![(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 =
      (WithLp.toLp 2 ![(b : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun u ↦ u 0) hab
  simp only [Matrix.cons_val_zero] at h0
  exact_mod_cast h0

end PlanarReflectionsAndLine

section OddCase

/-- Pivot vertex `v₀ = Polygon.regular (m + 1) 0 1 0 0` for the odd-`n` reflection. -/
noncomputable def oddPivot (m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  Polygon.regular (m + 1) 0 1 0 ⟨0, Nat.succ_pos m⟩

/-- Definitional expansion of `oddPivot`. -/
theorem oddPivot_def (m : ℕ) :
    oddPivot m = Polygon.regular (m + 1) 0 1 0 ⟨0, Nat.succ_pos m⟩ := by rfl

/-- Coordinates of `oddPivot m` are `(1, 0)`. -/
theorem oddPivot_coord (m : ℕ) : oddPivot m 0 = 1 ∧ oddPivot m 1 = 0 := by
  rw [oddPivot_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [Polygon.regular_apply, h10]

/-- Union of two regular `(m + 1)`-gons reflected across `oddPivot m`, yielding `2 * m + 1`
points (`2 ≤ m`). -/
noncomputable def oddRichSet (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let P₁ := regularPolygonFinset (m + 1) 0 1 0
  P₁ ∪ P₁.image (reflPt (oddPivot m))

/-- Definitional expansion of `oddRichSet`. -/
theorem oddRichSet_def (m : ℕ) :
    oddRichSet m =
      regularPolygonFinset (m + 1) 0 1 0 ∪
        (regularPolygonFinset (m + 1) 0 1 0).image (reflPt (oddPivot m)) := by rfl

private lemma cos_two_pi_mul_div_lt_one {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    Real.cos (2 * Real.pi * (k : ℝ) / (p : ℕ)) < 1 := by
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / ((p : ℕ) : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (by omega : 0 < p)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < 2 * Real.pi := by
    have hkp' : (k : ℝ) < (p : ℕ) := by exact_mod_cast hkp
    exact (div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  rcases le_or_gt θ Real.pi with hpi | hpi
  · simpa [Real.cos_zero] using Real.strictAntiOn_cos h0 ⟨hθ_pos.le, hpi⟩ hθ_pos
  · set φ : ℝ := 2 * Real.pi - θ
    have hφ_pos : 0 < φ := sub_pos.mpr hθ_lt
    have hlt : Real.cos φ < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos h0 ⟨hφ_pos.le, by dsimp [φ]; linarith⟩
        hφ_pos
    simpa [φ, Real.cos_two_pi_sub] using hlt

private lemma odd_base_x_le_one (m : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regularPolygonFinset (m + 1) 0 1 0) : x 0 ≤ 1 := by
  obtain ⟨i, rfl⟩ := mem_regularPolygonFinset_iff.mp hx
  simp only [Polygon.regular_apply, PiLp.zero_apply, ↓reduceIte, zero_add, one_mul]
  exact Real.cos_le_one _

private lemma odd_base_x_eq_one_iff (m : ℕ) {x : EuclideanSpace ℝ (Fin 2)} :
    (x ∈ regularPolygonFinset (m + 1) 0 1 0 ∧ x 0 = 1) ↔ x = oddPivot m := by
  constructor
  · rintro ⟨hx, hx0⟩
    obtain ⟨i, rfl⟩ := mem_regularPolygonFinset_iff.mp hx
    by_cases hi : i.val = 0
    · rw [oddPivot_def]
      exact congrArg (Polygon.regular (m + 1) 0 1 0) (Fin.ext hi)
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi
      have hlt : Real.cos (2 * Real.pi * (i : ℕ) / ((m + 1 : ℕ) : ℝ)) < 1 :=
        cos_two_pi_mul_div_lt_one hi1 i.isLt
      simp only [Polygon.regular_apply, PiLp.zero_apply, ↓reduceIte, zero_add, one_mul] at hx0
      linarith
  · rintro rfl
    refine ⟨mem_regularPolygonFinset_iff.mpr ⟨⟨0, Nat.succ_pos m⟩, ?_⟩, (oddPivot_coord m).1⟩
    rw [oddPivot_def]

private lemma odd_refl_x_ge_one (m : ℕ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (regularPolygonFinset (m + 1) 0 1 0).image (reflPt (oddPivot m))) :
    1 ≤ y 0 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hxle := odd_base_x_le_one m hx
  simp only [reflPt_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, (oddPivot_coord m).1]
  linarith

private lemma odd_refl_x_eq_one_iff (m : ℕ) {y : EuclideanSpace ℝ (Fin 2)} :
    (y ∈ (regularPolygonFinset (m + 1) 0 1 0).image (reflPt (oddPivot m)) ∧ y 0 = 1) ↔
      y = oddPivot m := by
  constructor
  · rintro ⟨hy, hy0⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx0 : x 0 = 1 := by
      simp only [reflPt_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        (oddPivot_coord m).1] at hy0
      linarith
    have hxeq : x = oddPivot m := (odd_base_x_eq_one_iff m).mp ⟨hx, hx0⟩
    rw [hxeq, reflPt_apply, two_smul, add_sub_cancel_right]
  · rintro rfl
    refine ⟨Finset.mem_image.mpr ⟨oddPivot m, ?_, ?_⟩, (oddPivot_coord m).1⟩
    · exact (odd_base_x_eq_one_iff m).mpr rfl |>.1
    · rw [reflPt_apply, two_smul, add_sub_cancel_right]

/-- The two reflected regular `(m + 1)`-gons intersect solely at `oddPivot m`. -/
theorem oddRichSet_inter (m : ℕ) :
    regularPolygonFinset (m + 1) 0 1 0 ∩
        (regularPolygonFinset (m + 1) 0 1 0).image (reflPt (oddPivot m)) =
      {oddPivot m} := by
  ext z
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hz₁, hz₂⟩
    have hle := odd_base_x_le_one m hz₁
    have hge := odd_refl_x_ge_one m hz₂
    exact (odd_base_x_eq_one_iff m).mp ⟨hz₁, le_antisymm hle hge⟩
  · rintro rfl
    exact ⟨((odd_base_x_eq_one_iff m).mpr rfl).1, ((odd_refl_x_eq_one_iff m).mpr rfl).1⟩

/-- For `2 ≤ m`, `oddRichSet m` has cardinality `2 * m + 1`. -/
theorem card_oddRichSet {m : ℕ} (hm : 2 ≤ m) : (oddRichSet m).card = 2 * m + 1 := by
  have hp : 3 ≤ m + 1 := by omega
  let P₁ := regularPolygonFinset (m + 1) 0 1 0
  let P₂ := P₁.image (reflPt (oddPivot m))
  have hP₁ : P₁.card = m + 1 := card_regularPolygonFinset hp 0 one_pos 0
  have hP₂ : P₂.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (isometry_reflPt (oddPivot m)).injective, hP₁]
  have hinter : (P₁ ∩ P₂).card = 1 := by
    rw [oddRichSet_inter m, Finset.card_singleton]
  have hunion := Finset.card_union_add_card_inter P₁ P₂
  rw [oddRichSet_def]
  change (P₁ ∪ P₂).card = 2 * m + 1
  omega

/-- For `2 ≤ m`, `oddRichSet m` realizes `m / 2` distances each occurring at least
`2 * m + 2` times. -/
theorem richDistances_oddRichSet {m : ℕ} (hm : 2 ≤ m) :
    HasRichDistances (oddRichSet m) (m / 2) (2 * m + 2) := by
  have hp : 3 ≤ m + 1 := by omega
  let P₁ := regularPolygonFinset (m + 1) 0 1 0
  let P₂ := P₁.image (reflPt (oddPivot m))
  let D := regularPolygonDistances (m + 1) 1
  have hDcard : D.card = m / 2 := by
    simpa [D] using card_regularPolygonDistances hp one_pos
  have hinter : (P₁ ∩ P₂).card ≤ 1 := by
    rw [oddRichSet_inter m, Finset.card_singleton]
  refine hasRichDistances_iff.mpr ⟨D, hDcard.ge, fun d hd ↦ ?_⟩
  obtain ⟨k, hk1, hk2, rfl⟩ := mem_regularPolygonDistances_iff.mp hd
  have hm₁ : distMultiplicity P₁ (regularStepDist (m + 1) 1 k) = m + 1 :=
    distMultiplicity_regularPolygonFinset hp 0 one_pos 0 hk1 hk2
  have hm₂ : distMultiplicity P₂ (regularStepDist (m + 1) 1 k) = m + 1 := by
    rw [distMultiplicity_image_isometry (isometry_reflPt (oddPivot m)), hm₁]
  have hle := distMultiplicity_union_ge_of_inter_card_le_one hinter
    (regularStepDist (m + 1) 1 k)
  rw [oddRichSet_def]
  change 2 * m + 2 ≤ distMultiplicity (P₁ ∪ P₂) (regularStepDist (m + 1) 1 k)
  omega

end OddCase

section EvenCase

/-- Common `x`-coordinate `cos (π / (m + 1))` of the vertical shared edge in the even-`n`
construction. -/
noncomputable def evenEdgeX (m : ℕ) : ℝ :=
  Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ))

/-- Definitional expansion of `evenEdgeX`. -/
theorem evenEdgeX_def (m : ℕ) : evenEdgeX m = Real.cos (Real.pi / ((m + 1 : ℕ) : ℝ)) := by rfl

/-- Union of two regular `(m + 1)`-gons reflected across their shared vertical edge at
`x 0 = evenEdgeX m`, yielding `2 * m` points (`2 ≤ m`). -/
noncomputable def evenRichSet (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let P₁ := regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ))
  P₁ ∪ P₁.image (reflEdge (evenEdgeX m))

/-- Definitional expansion of `evenRichSet`. -/
theorem evenRichSet_def (m : ℕ) :
    evenRichSet m =
      regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ∪
        (regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ))).image
          (reflEdge (evenEdgeX m)) := by rfl

private lemma cos_neg_pi_add_two_pi_mul_div_lt {p k : ℕ} (hp : 3 ≤ p) (hk2 : 2 ≤ k)
    (hkp : k < p) :
    Real.cos (-Real.pi / (p : ℕ) + 2 * Real.pi * (k : ℝ) / (p : ℕ)) <
      Real.cos (Real.pi / (p : ℕ)) := by
  set δ : ℝ := Real.pi / ((p : ℕ) : ℝ)
  set α : ℝ := -Real.pi / ((p : ℕ) : ℝ) + 2 * Real.pi * (k : ℝ) / ((p : ℕ) : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (by omega : 0 < p)
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hp_pos
  have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hδ_mem : δ ∈ Set.Icc 0 Real.pi :=
    ⟨hδ_pos.le, (div_le_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have hδα : δ < α := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hpos : 0 < 2 * Real.pi * ((k : ℝ) - 1) / ((p : ℕ) : ℝ) :=
      div_pos (mul_pos (by positivity) (by linarith)) hp_pos
    linarith [show α - δ = 2 * Real.pi * ((k : ℝ) - 1) / ((p : ℕ) : ℝ) by dsimp [δ, α]; ring]
  have hα_lt : α < 2 * Real.pi - δ := by
    have hk_lt : (k : ℝ) < (p : ℕ) := by exact_mod_cast hkp
    have hpos : 0 < 2 * Real.pi * (((p : ℕ) : ℝ) - (k : ℝ)) / ((p : ℕ) : ℝ) :=
      div_pos (mul_pos (by positivity) (by linarith)) hp_pos
    have hdiff : (2 * Real.pi - δ) - α =
        2 * Real.pi * (((p : ℕ) : ℝ) - (k : ℝ)) / ((p : ℕ) : ℝ) := by
      dsimp [δ, α]; field_simp [hp_pos.ne']; ring
    linarith
  rcases le_or_gt α Real.pi with hpi | hpi
  · exact Real.strictAntiOn_cos hδ_mem ⟨(hδ_pos.trans hδα).le, hpi⟩ hδα
  · set β : ℝ := 2 * Real.pi - α
    have hδβ : δ < β := by dsimp [β]; linarith
    have hlt := Real.strictAntiOn_cos hδ_mem ⟨(hδ_pos.trans hδβ).le, by dsimp [β]; linarith⟩ hδβ
    simpa [β, Real.cos_two_pi_sub] using hlt

private lemma even_base_x_le {m : ℕ} (hm : 2 ≤ m) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ))) :
    x 0 ≤ evenEdgeX m := by
  obtain ⟨i, rfl⟩ := mem_regularPolygonFinset_iff.mp hx
  simp only [Polygon.regular_apply, PiLp.zero_apply, ↓reduceIte, zero_add, one_mul,
    evenEdgeX_def, Nat.cast_add, Nat.cast_one]
  rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
  · rw [show i.val = 0 by omega]; simp [neg_div]
  · rw [hi1]; simp [show -Real.pi / ((m : ℝ) + 1) + 2 * Real.pi / ((m : ℝ) + 1) =
      Real.pi / ((m : ℝ) + 1) by ring]
  · have hlt := cos_neg_pi_add_two_pi_mul_div_lt (by omega : 3 ≤ m + 1) (by omega) i.isLt
    simpa [Nat.cast_add, Nat.cast_one] using hlt.le

private lemma even_base_x_eq_iff {m : ℕ} (hm : 2 ≤ m) {x : EuclideanSpace ℝ (Fin 2)} :
    (x ∈ regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ∧
        x 0 = evenEdgeX m) ↔
      x = Polygon.regular (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ⟨0, by omega⟩ ∨
        x = Polygon.regular (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ⟨1, by omega⟩ := by
  let θ₀ : ℝ := -Real.pi / ((m + 1 : ℕ) : ℝ)
  constructor
  · rintro ⟨hx, hx0⟩
    obtain ⟨i, rfl⟩ := mem_regularPolygonFinset_iff.mp hx
    rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
    · exact Or.inl (congrArg (Polygon.regular (m + 1) 0 1 θ₀) (Fin.ext (Nat.lt_one_iff.mp hi0)))
    · exact Or.inr (congrArg (Polygon.regular (m + 1) 0 1 θ₀) (Fin.ext hi1))
    · have hlt := cos_neg_pi_add_two_pi_mul_div_lt (by omega : 3 ≤ m + 1) (by omega) i.isLt
      simp only [Polygon.regular_apply, PiLp.zero_apply, ↓reduceIte, zero_add, one_mul,
        evenEdgeX_def, Nat.cast_add, Nat.cast_one] at hx0 hlt
      linarith
  · rintro (rfl | rfl)
    · refine ⟨mem_regularPolygonFinset_iff.mpr ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
      simp [Polygon.regular_apply, evenEdgeX_def, neg_div]
    · refine ⟨mem_regularPolygonFinset_iff.mpr ⟨⟨1, by omega⟩, rfl⟩, ?_⟩
      simp only [Polygon.regular_apply, PiLp.zero_apply, ↓reduceIte, zero_add, one_mul,
        evenEdgeX_def, Nat.cast_add, Nat.cast_one, mul_one]
      rw [show -Real.pi / ((m : ℝ) + 1) + 2 * Real.pi / ((m : ℝ) + 1) =
        Real.pi / ((m : ℝ) + 1) by ring]

private lemma reflEdge_fix_of_x_eq {h : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = h) :
    reflEdge h x = x := by
  refine toLp2_ext ?_ ?_
  · simp [reflEdge_apply, hx]; ring
  · simp [reflEdge_apply]

private lemma even_refl_x_ge {m : ℕ} (hm : 2 ≤ m) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ))).image
      (reflEdge (evenEdgeX m))) :
    evenEdgeX m ≤ y 0 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hxle := even_base_x_le hm hx
  simp only [reflEdge_apply, ↓reduceIte]
  linarith

private lemma even_refl_x_eq_iff {m : ℕ} (hm : 2 ≤ m) {y : EuclideanSpace ℝ (Fin 2)} :
    (y ∈ (regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ))).image
        (reflEdge (evenEdgeX m)) ∧ y 0 = evenEdgeX m) ↔
      y = Polygon.regular (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ⟨0, by omega⟩ ∨
        y = Polygon.regular (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ⟨1, by omega⟩ := by
  constructor
  · rintro ⟨hy, hy0⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx0 : x 0 = evenEdgeX m := by
      simp only [reflEdge_apply, ↓reduceIte] at hy0
      linarith
    rw [reflEdge_fix_of_x_eq hx0]
    exact (even_base_x_eq_iff hm).mp ⟨hx, hx0⟩
  · intro hy
    have hmem : y ∈ regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ∧
        y 0 = evenEdgeX m := (even_base_x_eq_iff hm).mpr hy
    refine ⟨Finset.mem_image.mpr ⟨y, hmem.1, reflEdge_fix_of_x_eq hmem.2⟩, hmem.2⟩

/-- The two edge-reflected regular `(m + 1)`-gons intersect solely at their shared vertical
edge endpoints (`2 ≤ m`). -/
theorem evenRichSet_inter {m : ℕ} (hm : 2 ≤ m) :
    regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ∩
        (regularPolygonFinset (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ))).image
          (reflEdge (evenEdgeX m)) =
      {Polygon.regular (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ⟨0, by omega⟩,
       Polygon.regular (m + 1) 0 1 (-Real.pi / ((m + 1 : ℕ) : ℝ)) ⟨1, by omega⟩} := by
  ext z
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz₁, hz₂⟩
    have hz0 : z 0 = evenEdgeX m := le_antisymm (even_base_x_le hm hz₁) (even_refl_x_ge hm hz₂)
    exact (even_base_x_eq_iff hm).mp ⟨hz₁, hz0⟩
  · intro hz
    exact ⟨((even_base_x_eq_iff hm).mpr hz).1, ((even_refl_x_eq_iff hm).mpr hz).1⟩

/-- For `2 ≤ m`, `evenRichSet m` has cardinality `2 * m`. -/
theorem card_evenRichSet {m : ℕ} (hm : 2 ≤ m) : (evenRichSet m).card = 2 * m := by
  have hp : 3 ≤ m + 1 := by omega
  let θ₀ : ℝ := -Real.pi / ((m + 1 : ℕ) : ℝ)
  let P₁ := regularPolygonFinset (m + 1) 0 1 θ₀
  let P₂ := P₁.image (reflEdge (evenEdgeX m))
  have hP₁ : P₁.card = m + 1 := card_regularPolygonFinset hp 0 one_pos θ₀
  have hP₂ : P₂.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (isometry_reflEdge (evenEdgeX m)).injective, hP₁]
  have hne : Polygon.regular (m + 1) 0 1 θ₀ ⟨0, by omega⟩ ≠
      Polygon.regular (m + 1) 0 1 θ₀ ⟨1, by omega⟩ :=
    (injective_regular hp 0 one_pos θ₀).ne (Fin.ne_of_val_ne Nat.zero_ne_one)
  have hinter : (P₁ ∩ P₂).card = 2 := by
    rw [evenRichSet_inter hm, Finset.card_pair hne]
  have hunion := Finset.card_union_add_card_inter P₁ P₂
  rw [evenRichSet_def]
  change (P₁ ∪ P₂).card = 2 * m
  omega

/-- For `2 ≤ m`, `evenRichSet m` realizes `m / 2` distances each occurring at least
`2 * m + 1` times. -/
theorem richDistances_evenRichSet {m : ℕ} (hm : 2 ≤ m) :
    HasRichDistances (evenRichSet m) (m / 2) (2 * m + 1) := by
  have hp : 3 ≤ m + 1 := by omega
  let θ₀ : ℝ := -Real.pi / ((m + 1 : ℕ) : ℝ)
  let P₁ := regularPolygonFinset (m + 1) 0 1 θ₀
  let P₂ := P₁.image (reflEdge (evenEdgeX m))
  let D := regularPolygonDistances (m + 1) 1
  have hDcard : D.card = m / 2 := by
    simpa [D] using card_regularPolygonDistances hp one_pos
  have hinter : (P₁ ∩ P₂).card ≤ 2 := by
    rw [evenRichSet_inter hm]
    exact Finset.card_le_two
  refine hasRichDistances_iff.mpr ⟨D, hDcard.ge, fun d hd ↦ ?_⟩
  obtain ⟨k, hk1, hk2, rfl⟩ := mem_regularPolygonDistances_iff.mp hd
  have hm₁ : distMultiplicity P₁ (regularStepDist (m + 1) 1 k) = m + 1 :=
    distMultiplicity_regularPolygonFinset hp 0 one_pos θ₀ hk1 hk2
  have hm₂ : distMultiplicity P₂ (regularStepDist (m + 1) 1 k) = m + 1 := by
    rw [distMultiplicity_image_isometry (isometry_reflEdge (evenEdgeX m)), hm₁]
  have hle := distMultiplicity_union_ge_sub_one_of_inter_card_le_two hinter
    (regularStepDist (m + 1) 1 k)
  rw [evenRichSet_def]
  change 2 * m + 1 ≤ distMultiplicity (P₁ ∪ P₂) (regularStepDist (m + 1) 1 k)
  omega

end EvenCase

section MainTheoremsAndFigures

/-- Theorem 1.1: for every `n : ℕ`, there exists an `n`-point
set in the Euclidean plane in which `n / 4` distinct distances each occur at least `n + 1`
times. -/
theorem theorem_rich_distance (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧ HasRichDistances S (n / 4) (n + 1) := by
  by_cases hn : n < 4
  · refine ⟨linePoints n, card_linePoints n, ?_⟩
    rw [show n / 4 = 0 by omega]
    exact hasRichDistances_zero_left _ _
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 2 ≤ m := by omega
      refine ⟨evenRichSet m, card_evenRichSet hm, ?_⟩
      rw [show (2 * m) / 4 = m / 2 by omega]
      exact richDistances_evenRichSet hm
    · have hm : 2 ≤ m := by omega
      refine ⟨oddRichSet m, card_oddRichSet hm, ?_⟩
      rw [show (2 * m + 1) / 4 = m / 2 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      exact richDistances_oddRichSet hm

/-- Exact-cardinality formulation of Theorem 1.1: for every
`n : ℕ`, there exist an `n`-point set `S` and a finset `D` of `n / 4` distinct distances each
with `n + 1 ≤ distMultiplicity S d`. -/
theorem theorem_rich_distance_card_eq (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧
      ∃ D : Finset ℝ, D.card = n / 4 ∧ ∀ d ∈ D, n + 1 ≤ distMultiplicity S d := by
  obtain ⟨S, hcard, hrich⟩ := theorem_rich_distance n
  exact ⟨S, hcard, hasRichDistances_iff_card_eq.mp hrich⟩

/-- Affirmative answer to Problem 1: taking `c = 1 / 7`, every `n ≥ 4`
admits an `n`-point set in the Euclidean plane with at least `c * n` distinct distances each
occurring strictly more than `n` times. -/
theorem erdos_rich_distance_problem :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n →
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧
        ∃ D : Finset ℝ, c * (n : ℝ) ≤ (D.card : ℝ) ∧ ∀ d ∈ D, n < distMultiplicity S d := by
  refine ⟨1 / 7, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨S, hcard, D, hDcard, hDmult⟩ := theorem_rich_distance_card_eq n
  refine ⟨S, hcard, D, ?_, fun d hd ↦ Nat.lt_of_succ_le (hDmult d hd)⟩
  have hnat : n ≤ 7 * (n / 4) := by omega
  have hreal : (n : ℝ) ≤ 7 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [hDcard]
  linarith

/-- Figure 1 (`main.tex:178-217`): two pentagons reflected across a shared vertex form `9`
points with `2` distances occurring at least `10` times. -/
theorem figure_one_nine_points :
    (oddRichSet 4).card = 9 ∧ HasRichDistances (oddRichSet 4) 2 10 :=
  ⟨card_oddRichSet (by decide), richDistances_oddRichSet (by decide)⟩

/-- Figure 2 (`main.tex:220-255`): two hexagons reflected across a shared vertex form `11`
points with `2` distances occurring at least `12` times. -/
theorem figure_two_eleven_points :
    (oddRichSet 5).card = 11 ∧ HasRichDistances (oddRichSet 5) 2 12 :=
  ⟨card_oddRichSet (by decide), richDistances_oddRichSet (by decide)⟩

/-- Figure 3 (`main.tex:271-316`): two hexagons reflected across a shared edge form `10`
points with `2` distances occurring at least `11` times. -/
theorem figure_three_ten_points :
    (evenRichSet 5).card = 10 ∧ HasRichDistances (evenRichSet 5) 2 11 :=
  ⟨card_evenRichSet (by decide), richDistances_evenRichSet (by decide)⟩

/-- Smallest nontrivial case (`n = 4`): two equilateral triangles reflected across a shared
edge form `4` points with `1` distance occurring at least `5` times. -/
theorem rich_distance_four_points :
    (evenRichSet 2).card = 4 ∧ HasRichDistances (evenRichSet 2) 1 5 :=
  ⟨card_evenRichSet (by decide), richDistances_evenRichSet (by decide)⟩

end MainTheoremsAndFigures

end Papers.arxiv_2407_01174
