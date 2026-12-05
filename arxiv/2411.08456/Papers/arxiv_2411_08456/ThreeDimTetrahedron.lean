module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v1),
   https://arxiv.org/abs/2411.08456, DOI: https://doi.org/10.1214/YY-TN. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Papers.arxiv_2411_08456.TetraUpper

/-!
# Three-Dimensional Tetrahedron Lower Bound and Comparison (Section 4.2)

This module completes Section 4.2 of Marckert and Morin, *The Sylvester question in
$\mathbb{R}^d$: convex sets with a flat floor* (`arXiv:2411.08456v1`, `arkiv_version.tex:955-1109`)
by proving the lower bound and sequence comparison (and re-exporting `theo_tetra_upper_bound` from
`TetraUpper`):

- Inscribed sub-tetrahedra `tetraT1' = CH({A, B, π_t(q), B'})` and `tetraT2' = CH({A, C, π_t(q),
  C'})` using the true geometric vertices `B' = (x + y, 0, h)` and `C' = (0, x + y, h)` on segments
  `BD` and `CD` (`arkiv_version.tex:1063`, Figure `pitq.pdf`).
- **Theorem `theo:dqgrh`** (`theo_tetra_lower_bound`): `lSeq n ≤ Q stdTetra stdTetraFloor n` for
  all `n : ℕ`.
- **Comparison** (`ySeq_le_lSeq`): `ySeq n ≤ lSeq n` for all `n : ℕ` (`arkiv_version.tex:1057,
  1098-1108`).
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Interior barycentric coordinates for `stdTetra`, `T'_1`, and `T'_2` -/

private theorem mem_interior_stdTetra {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ interior stdTetra) :
    0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧ p 0 + p 1 + p 2 / 6 < 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < ε → p + v ∈ stdTetra := by
    intro v hv
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hv
  have he0 : ‖WithLp.toLp 2 ![-(ε / 2), (0 : ℝ), 0]‖ < ε := by
    suffices √((ε / 2) ^ 2) < ε by simpa [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    rw [Real.sqrt_sq (by linarith)]
    linarith
  have he1 : ‖WithLp.toLp 2 ![(0 : ℝ), -(ε / 2), 0]‖ < ε := by
    suffices √((ε / 2) ^ 2) < ε by simpa [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    rw [Real.sqrt_sq (by linarith)]
    linarith
  have he2 : ‖WithLp.toLp 2 ![(0 : ℝ), 0, -(ε / 2)]‖ < ε := by
    suffices √((ε / 2) ^ 2) < ε by simpa [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    rw [Real.sqrt_sq (by linarith)]
    linarith
  have he3 : ‖WithLp.toLp 2 ![(0 : ℝ), 0, ε / 2]‖ < ε := by
    suffices √((ε / 2) ^ 2) < ε by simpa [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    rw [Real.sqrt_sq (by linarith)]
    linarith
  have h0 := hmem _ he0
  have h1 := hmem _ he1
  have h2 := hmem _ he2
  have h3 := hmem _ he3
  rw [stdTetra_eq_set] at h0 h1 h2 h3
  have h0' : 0 ≤ p 0 + -(ε / 2) := by simpa using h0.1
  have h1' : 0 ≤ p 1 + -(ε / 2) := by simpa using h1.2.1
  have h2' : 0 ≤ p 2 + -(ε / 2) := by simpa using h2.2.2.2.1
  have h3' : p 2 + ε / 2 ≤ 6 * (1 - (p 0 + p 1)) := by
    simpa [tetraTopHeight_def] using h3.2.2.2.2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Vertex `B'(x, y) = (x + y, 0, h(x, y))` on segment `BD` (`arkiv_version.tex:1063`,
Figure `pitq.pdf`). -/
noncomputable def tetraB' (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x + y, 0, tetraTopHeight x y]

/-- Vertex `C'(x, y) = (0, x + y, h(x, y))` on segment `CD` (`arkiv_version.tex:1063`,
Figure `pitq.pdf`). -/
noncomputable def tetraC' (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, x + y, tetraTopHeight x y]

/-- Lower-bound inscribed sub-tetrahedron `T'_1(q) = CH({A, B, π_t(q), B'})`. -/
noncomputable def tetraT1' (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraB, tetraTopProj x y, tetraB' x y} : Set (EuclideanSpace ℝ (Fin 3)))

/-- Lower-bound inscribed sub-tetrahedron `T'_2(q) = CH({A, C, π_t(q), C'})`. -/
noncomputable def tetraT2' (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraC, tetraTopProj x y, tetraC' x y} : Set (EuclideanSpace ℝ (Fin 3)))

private noncomputable def linearEquivT1' {x y : ℝ} (hy : y ≠ 0) (h1xy : 1 - x - y ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap
    { toFun := fun p =>
        WithLp.toLp 2
          ![p 0 + x * p 1 + ((x + y) / 6) * p 2,
            y * p 1,
            tetraTopHeight x y * p 1 + (1 - x - y) * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
    { toFun := fun q =>
        WithLp.toLp 2
          ![q 0 - x * (q 1 / y) -
              ((x + y) / 6) * ((q 2 - tetraTopHeight x y * (q 1 / y)) / (1 - x - y)),
            q 1 / y,
            (q 2 - tetraTopHeight x y * (q 1 / y)) / (1 - x - y)]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
    (by
      ext q i
      fin_cases i
      · change (q 0 - x * (q 1 / y) -
            ((x + y) / 6) * ((q 2 - tetraTopHeight x y * (q 1 / y)) / (1 - x - y))) +
            x * (q 1 / y) +
            ((x + y) / 6) * ((q 2 - tetraTopHeight x y * (q 1 / y)) / (1 - x - y)) = q 0
        ring
      · change y * (q 1 / y) = q 1
        exact mul_div_cancel₀ (q 1) hy
      · change tetraTopHeight x y * (q 1 / y) +
            (1 - x - y) * ((q 2 - tetraTopHeight x y * (q 1 / y)) / (1 - x - y)) = q 2
        rw [mul_div_cancel₀ _ h1xy]; ring)
    (by
      ext p i
      fin_cases i
      · change p 0 + x * p 1 + ((x + y) / 6) * p 2 - x * (y * p 1 / y) -
            ((x + y) / 6) *
              ((tetraTopHeight x y * p 1 + (1 - x - y) * p 2 -
                tetraTopHeight x y * (y * p 1 / y)) / (1 - x - y)) = p 0
        rw [mul_div_cancel_left₀ (p 1) hy]
        have h : tetraTopHeight x y * p 1 + (1 - x - y) * p 2 - tetraTopHeight x y * p 1 =
            (1 - x - y) * p 2 := by ring
        rw [h, mul_div_cancel_left₀ (p 2) h1xy]; ring
      · change y * p 1 / y = p 1
        exact mul_div_cancel_left₀ (p 1) hy
      · change (tetraTopHeight x y * p 1 + (1 - x - y) * p 2 -
            tetraTopHeight x y * (y * p 1 / y)) / (1 - x - y) = p 2
        rw [mul_div_cancel_left₀ (p 1) hy]
        have h : tetraTopHeight x y * p 1 + (1 - x - y) * p 2 - tetraTopHeight x y * p 1 =
            (1 - x - y) * p 2 := by ring
        rw [h, mul_div_cancel_left₀ (p 2) h1xy])

private noncomputable def linearEquivT2' {x y : ℝ} (hx : x ≠ 0) (h1xy : 1 - x - y ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap
    { toFun := fun p =>
        WithLp.toLp 2
          ![x * p 0,
            y * p 0 + p 1 + ((x + y) / 6) * p 2,
            tetraTopHeight x y * p 0 + (1 - x - y) * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
    { toFun := fun q =>
        WithLp.toLp 2
          ![q 0 / x,
            q 1 - y * (q 0 / x) -
              ((x + y) / 6) * ((q 2 - tetraTopHeight x y * (q 0 / x)) / (1 - x - y)),
            (q 2 - tetraTopHeight x y * (q 0 / x)) / (1 - x - y)]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
    (by
      ext q i
      fin_cases i
      · change x * (q 0 / x) = q 0
        exact mul_div_cancel₀ (q 0) hx
      · change y * (q 0 / x) +
            (q 1 - y * (q 0 / x) -
              ((x + y) / 6) * ((q 2 - tetraTopHeight x y * (q 0 / x)) / (1 - x - y))) +
            ((x + y) / 6) * ((q 2 - tetraTopHeight x y * (q 0 / x)) / (1 - x - y)) = q 1
        ring
      · change tetraTopHeight x y * (q 0 / x) +
            (1 - x - y) * ((q 2 - tetraTopHeight x y * (q 0 / x)) / (1 - x - y)) = q 2
        rw [mul_div_cancel₀ _ h1xy]; ring)
    (by
      ext p i
      fin_cases i
      · change x * p 0 / x = p 0
        exact mul_div_cancel_left₀ (p 0) hx
      · change y * p 0 + p 1 + ((x + y) / 6) * p 2 - y * (x * p 0 / x) -
            ((x + y) / 6) *
              ((tetraTopHeight x y * p 0 + (1 - x - y) * p 2 -
                tetraTopHeight x y * (x * p 0 / x)) / (1 - x - y)) = p 1
        rw [mul_div_cancel_left₀ (p 0) hx]
        have h : tetraTopHeight x y * p 0 + (1 - x - y) * p 2 - tetraTopHeight x y * p 0 =
            (1 - x - y) * p 2 := by ring
        rw [h, mul_div_cancel_left₀ (p 2) h1xy]; ring
      · change (tetraTopHeight x y * p 0 + (1 - x - y) * p 2 -
            tetraTopHeight x y * (x * p 0 / x)) / (1 - x - y) = p 2
        rw [mul_div_cancel_left₀ (p 0) hx]
        have h : tetraTopHeight x y * p 0 + (1 - x - y) * p 2 - tetraTopHeight x y * p 0 =
            (1 - x - y) * p 2 := by ring
        rw [h, mul_div_cancel_left₀ (p 2) h1xy])

private theorem linearEquivT1'_apply {x y : ℝ} (hy : y ≠ 0) (h1xy : 1 - x - y ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    linearEquivT1' (x := x) hy h1xy p =
      WithLp.toLp 2
        ![p 0 + x * p 1 + ((x + y) / 6) * p 2,
          y * p 1,
          tetraTopHeight x y * p 1 + (1 - x - y) * p 2] := rfl

private theorem linearEquivT2'_apply {x y : ℝ} (hx : x ≠ 0) (h1xy : 1 - x - y ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    linearEquivT2' (y := y) hx h1xy p =
      WithLp.toLp 2
        ![x * p 0,
          y * p 0 + p 1 + ((x + y) / 6) * p 2,
          tetraTopHeight x y * p 0 + (1 - x - y) * p 2] := rfl

private theorem linearEquivT1'_images {x y : ℝ} (hy : y ≠ 0) (h1xy : 1 - x - y ≠ 0) :
    (linearEquivT1' (x := x) hy h1xy).toAffineEquiv '' stdTetra = tetraT1' x y ∧
    (linearEquivT1' (x := x) hy h1xy).toAffineEquiv '' stdTetraFloor = tetraF1 x y := by
  have hA : (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraA = tetraA := by
    ext i; fin_cases i <;> simp [linearEquivT1'_apply, tetraA_def]
  have hB : (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraB = tetraB := by
    ext i; fin_cases i <;> simp [linearEquivT1'_apply, tetraB_def]
  have hC : (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraC = tetraTopProj x y := by
    ext i; fin_cases i <;> simp [linearEquivT1'_apply, tetraC_def, tetraTopProj_def]
  have hD : (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraD = tetraB' x y := by
    ext i
    fin_cases i
    · simp [linearEquivT1'_apply, tetraD_def, tetraB']
    · simp [linearEquivT1'_apply, tetraD_def, tetraB']
    · simp [linearEquivT1'_apply, tetraD_def, tetraB', tetraTopHeight_def]; ring
  constructor
  · rw [stdTetra_def, tetraT1']
    change (linearEquivT1' (x := x) hy h1xy).toAffineEquiv.toAffineMap '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change convexHull ℝ {(linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraA,
      (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraB,
      (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraC,
      (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraD} = _
    rw [hA, hB, hC, hD]
  · rw [stdTetraFloor_def, tetraF1_def]
    change (linearEquivT1' (x := x) hy h1xy).toAffineEquiv.toAffineMap '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change convexHull ℝ {(linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraA,
      (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraB,
      (linearEquivT1' (x := x) hy h1xy).toAffineEquiv tetraC} = _
    rw [hA, hB, hC]

private theorem linearEquivT2'_images {x y : ℝ} (hx : x ≠ 0) (h1xy : 1 - x - y ≠ 0) :
    (linearEquivT2' (y := y) hx h1xy).toAffineEquiv '' stdTetra = tetraT2' x y ∧
    (linearEquivT2' (y := y) hx h1xy).toAffineEquiv '' stdTetraFloor = tetraF2 x y := by
  have hA : (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraA = tetraA := by
    ext i; fin_cases i <;> simp [linearEquivT2'_apply, tetraA_def]
  have hB : (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraB = tetraTopProj x y := by
    ext i; fin_cases i <;> simp [linearEquivT2'_apply, tetraB_def, tetraTopProj_def]
  have hC : (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraC = tetraC := by
    ext i; fin_cases i <;> simp [linearEquivT2'_apply, tetraC_def]
  have hD : (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraD = tetraC' x y := by
    ext i
    fin_cases i
    · simp [linearEquivT2'_apply, tetraD_def, tetraC']
    · simp [linearEquivT2'_apply, tetraD_def, tetraC']
    · simp [linearEquivT2'_apply, tetraD_def, tetraC', tetraTopHeight_def]; ring
  constructor
  · rw [stdTetra_def, tetraT2']
    change (linearEquivT2' (y := y) hx h1xy).toAffineEquiv.toAffineMap '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change convexHull ℝ {(linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraA,
      (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraB,
      (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraC,
      (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraD} = _
    rw [hA, hB, hC, hD]
    congr 1; ext p; simp; tauto
  · rw [stdTetraFloor_def, tetraF2_def]
    change (linearEquivT2' (y := y) hx h1xy).toAffineEquiv.toAffineMap '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change convexHull ℝ {(linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraA,
      (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraB,
      (linearEquivT2' (y := y) hx h1xy).toAffineEquiv tetraC} = _
    rw [hA, hB, hC]
    congr 1; ext p; simp; tauto

private theorem volume_tetraT1' {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior) :
    volume (tetraT1' x y) = ENNReal.ofReal (y * (1 - x - y)) := by
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨_, hy, hxy1⟩
  dsimp only at hy hxy1
  have h1xy : 0 < 1 - x - y := by linarith
  rw [← (linearEquivT1'_images (x := x) (ne_of_gt hy) (ne_of_gt h1xy)).1,
    volume_image_linearEquiv_stdTetra, det_linearMap_fin3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, LinearEquiv.coe_toLinearMap, linearEquivT1'_apply,
    Pi.single_apply, Fin.isValue]
  norm_num
  rw [abs_of_pos hy, abs_of_pos h1xy, ← ENNReal.ofReal_mul (le_of_lt hy)]

private theorem volume_tetraT2' {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior) :
    volume (tetraT2' x y) = ENNReal.ofReal (x * (1 - x - y)) := by
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, _, hxy1⟩
  dsimp only at hx hxy1
  have h1xy : 0 < 1 - x - y := by linarith
  rw [← (linearEquivT2'_images (y := y) (ne_of_gt hx) (ne_of_gt h1xy)).1,
    volume_image_linearEquiv_stdTetra, det_linearMap_fin3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, LinearEquiv.coe_toLinearMap, linearEquivT2'_apply,
    Pi.single_apply, Fin.isValue]
  norm_num
  rw [abs_of_pos hx, abs_of_pos h1xy, ← ENNReal.ofReal_mul (le_of_lt hx)]

private theorem Q_tetraT1' {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior) (k : ℕ) :
    Q (tetraT1' x y) (tetraF1 x y) k = Q stdTetra stdTetraFloor k := by
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨_, hy, hxy1⟩
  dsimp only at hy hxy1
  have himg := linearEquivT1'_images (x := x) (ne_of_gt hy) (by linarith)
  rw [← himg.1, ← himg.2]
  exact Q_image_affineEquiv _ (by rw [volume_stdTetra]; exact one_ne_zero)
    (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)

private theorem Q_tetraT2' {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior) (k : ℕ) :
    Q (tetraT2' x y) (tetraF2 x y) k = Q stdTetra stdTetraFloor k := by
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, _, hxy1⟩
  dsimp only at hx hxy1
  have himg := linearEquivT2'_images (y := y) (ne_of_gt hx) (by linarith)
  rw [← himg.1, ← himg.2]
  exact Q_image_affineEquiv _ (by rw [volume_stdTetra]; exact one_ne_zero)
    (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)

private theorem tetraT1'_subset_stdTetra {x y : ℝ} (hp : (x, y) ∈ tetraBase2D) :
    tetraT1' x y ⊆ stdTetra := by
  rw [tetraT1']
  refine convexHull_min ?_ (by rw [stdTetra_def]; exact convex_convexHull ℝ _)
  rw [mem_tetraBase2D_iff] at hp
  dsimp only at hp
  rintro p (rfl | rfl | rfl | rfl)
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)
  · rw [stdTetra_eq_set]
    simp only [Set.mem_ofPred_eq, tetraTopProj_zero, tetraTopProj_one, tetraTopProj_two,
      tetraTopHeight_def]
    exact ⟨hp.1, hp.2.1, hp.2.2, by linarith [hp.2.2], le_rfl⟩
  · rw [stdTetra_eq_set]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [tetraB'] using add_nonneg hp.1 hp.2.1
    · simp [tetraB']
    · simpa [tetraB'] using hp.2.2
    · have h6 : 0 ≤ 6 * (1 - (x + y)) := by linarith [hp.2.2]
      simpa [tetraB', tetraTopHeight_def] using h6
    · simp [tetraB', tetraTopHeight_def]

private theorem tetraT2'_subset_stdTetra {x y : ℝ} (hp : (x, y) ∈ tetraBase2D) :
    tetraT2' x y ⊆ stdTetra := by
  rw [tetraT2']
  refine convexHull_min ?_ (by rw [stdTetra_def]; exact convex_convexHull ℝ _)
  rw [mem_tetraBase2D_iff] at hp
  dsimp only at hp
  rintro p (rfl | rfl | rfl | rfl)
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)
  · rw [stdTetra_eq_set]
    simp only [Set.mem_ofPred_eq, tetraTopProj_zero, tetraTopProj_one, tetraTopProj_two,
      tetraTopHeight_def]
    exact ⟨hp.1, hp.2.1, hp.2.2, by linarith [hp.2.2], le_rfl⟩
  · rw [stdTetra_eq_set]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [tetraC']
    · simpa [tetraC'] using add_nonneg hp.1 hp.2.1
    · simpa [tetraC'] using hp.2.2
    · have h6 : 0 ≤ 6 * (1 - (x + y)) := by linarith [hp.2.2]
      simpa [tetraC', tetraTopHeight_def] using h6
    · simp [tetraC', tetraTopHeight_def]

private theorem mem_interior_tetraT1'_bary {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ interior (tetraT1' x y)) :
    ∃ w0 w1 w2 w3 : ℝ, 0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ w0 + w1 + w2 + w3 = 1 ∧
      p = w0 • tetraA + w1 • tetraB + w2 • tetraTopProj x y + w3 • tetraB' x y := by
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, hy, hxy1⟩
  dsimp only at hx hy hxy1
  have h1xy : 1 - x - y ≠ 0 := by linarith
  let L := linearEquivT1' (x := x) (ne_of_gt hy) h1xy
  have himg : L.toContinuousLinearEquiv.toHomeomorph '' stdTetra = tetraT1' x y :=
    (linearEquivT1'_images (x := x) (ne_of_gt hy) h1xy).1
  rw [← himg, ← L.toContinuousLinearEquiv.toHomeomorph.image_interior] at hp
  rcases hp with ⟨q, hq_int, rfl⟩
  have hq := mem_interior_stdTetra hq_int
  refine ⟨1 - q 0 - q 1 - q 2 / 6, q 0, q 1, q 2 / 6,
    by linarith [hq.2.2.2], hq.1, hq.2.1, by linarith [hq.2.2.1], by ring, ?_⟩
  ext i
  fin_cases i <;>
    simp [L, linearEquivT1'_apply, tetraA_def, tetraB_def, tetraTopProj_def, tetraB',
      tetraTopHeight_def] <;> ring

private theorem mem_interior_tetraT2'_bary {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ interior (tetraT2' x y)) :
    ∃ w0 w1 w2 w3 : ℝ, 0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ w0 + w1 + w2 + w3 = 1 ∧
      p = w0 • tetraA + w1 • tetraC + w2 • tetraTopProj x y + w3 • tetraC' x y := by
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, hy, hxy1⟩
  dsimp only at hx hy hxy1
  have h1xy : 1 - x - y ≠ 0 := by linarith
  let L := linearEquivT2' (y := y) (ne_of_gt hx) h1xy
  have himg : L.toContinuousLinearEquiv.toHomeomorph '' stdTetra = tetraT2' x y :=
    (linearEquivT2'_images (y := y) (ne_of_gt hx) h1xy).1
  rw [← himg, ← L.toContinuousLinearEquiv.toHomeomorph.image_interior] at hp
  rcases hp with ⟨q, hq_int, rfl⟩
  have hq := mem_interior_stdTetra hq_int
  refine ⟨1 - q 0 - q 1 - q 2 / 6, q 1, q 0, q 2 / 6,
    by linarith [hq.2.2.2], hq.2.1, hq.1, by linarith [hq.2.2.1], by ring, ?_⟩
  ext i
  fin_cases i <;>
    simp [L, linearEquivT2'_apply, tetraA_def, tetraC_def, tetraTopProj_def, tetraC',
      tetraTopHeight_def] <;> ring

private theorem disjoint_interior_tetraT1'_tetraT2' {x y : ℝ}
    (hxy : (x, y) ∈ tetraBase2DInterior) :
    Disjoint (interior (tetraT1' x y)) (interior (tetraT2' x y)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  obtain ⟨w0, w1, w2, w3, _, hw1, _, hw3, _, hp1_eq⟩ := mem_interior_tetraT1'_bary hxy hp1
  obtain ⟨z0, z1, z2, z3, _, hz1, _, hz3, _, hp2_eq⟩ := mem_interior_tetraT2'_bary hxy hp2
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, hy, _⟩
  dsimp only at hx hy
  have hpos : 0 < y * p 0 - x * p 1 := by
    rw [hp1_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tetraA_def, tetraB_def,
      tetraTopProj_def, tetraB', Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsimp :
        y * (w0 * 0 + w1 * 1 + w2 * x + w3 * (x + y)) -
          x * (w0 * 0 + w1 * 0 + w2 * y + w3 * 0) =
        y * w1 + y * w3 * (x + y) := by ring
    rw [hsimp]
    positivity
  have hneg : y * p 0 - x * p 1 < 0 := by
    rw [hp2_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tetraA_def, tetraC_def,
      tetraTopProj_def, tetraC', Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsimp :
        y * (z0 * 0 + z1 * 0 + z2 * x + z3 * 0) -
          x * (z0 * 0 + z1 * 1 + z2 * y + z3 * (x + y)) =
        -(x * z1 + x * z3 * (x + y)) := by ring
    rw [hsimp]
    have hpos' : 0 < x * z1 + x * z3 * (x + y) := by positivity
    linarith
  linarith

/-- Supporting-hyperplane sufficiency lemma (`arkiv_version.tex:1067-1073`). -/
private theorem lower_convex_position_sufficient {m : ℕ} (J : Finset (Fin m)) {x y : ℝ}
    (hxy : (x, y) ∈ tetraBase2DInterior) {u : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hu1 : ∀ i ∈ J, u i ∈ interior (tetraT1' x y))
    (hu2 : ∀ i ∉ J, u i ∈ interior (tetraT2' x y))
    (hcp1 : ∀ i ∈ J, u i ∈ frontier (convexHull ℝ ((u '' (J : Set (Fin m))) ∪ tetraF1 x y)))
    (hcp2 : ∀ i ∉ J, u i ∈ frontier
      (convexHull ℝ ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ tetraF2 x y))) :
    InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u) := by
  have hxy_mem := hxy
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, hy, hxy1⟩
  dsimp only at hx hy hxy1
  have hxy_pos : 0 < x + y := by linarith
  have hh_pos : 0 < tetraTopHeight x y := by rw [tetraTopHeight_def]; linarith
  let C := convexHull ℝ (Set.range (Fin.cons (tetraTopProj x y) u) ∪ stdTetraFloor)
  have hC_closed : IsClosed C := by
    have hcomp : IsCompact (Set.range (Fin.cons (tetraTopProj x y) u) ∪ stdTetraFloor) :=
      (isCompact_range continuous_of_discreteTopology).union isCompact_stdTetraFloor
    exact (isCompact_convexHull_of_isCompact hcomp).isClosed
  have hhalf_conv : ∀ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      Convex ℝ {z : EuclideanSpace ℝ (Fin 3) | ⟪v, z⟫ ≤ c} := by
    intro v c a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc s * ⟪v, a⟫ + t * ⟪v, b⟫
        ≤ s * c + t * c := add_le_add (mul_le_mul_of_nonneg_left ha hs)
          (mul_le_mul_of_nonneg_left hb ht)
      _ = c := by rw [← add_mul, hst, one_mul]
  have hpt_comb : tetraTopProj x y =
      (x / (x + y)) • tetraB' x y + (y / (x + y)) • tetraC' x y := by
    ext i
    fin_cases i
    · simp [tetraTopProj_def, tetraB', tetraC']
      field_simp [ne_of_gt hxy_pos]
    · simp [tetraTopProj_def, tetraB', tetraC']
      field_simp [ne_of_gt hxy_pos]
    · simp [tetraTopProj_def, tetraB', tetraC']
      field_simp [ne_of_gt hxy_pos]
  have hBC_rel : tetraC = tetraB - (x + y)⁻¹ • (tetraB' x y - tetraC' x y) := by
    ext i
    fin_cases i
    · suffices (0 : ℝ) = 1 - (x + y)⁻¹ * (x + y) by
        simpa [tetraB_def, tetraC_def, tetraB', tetraC']
      field_simp [ne_of_gt hxy_pos]; ring
    · suffices (1 : ℝ) = -((x + y)⁻¹ * -(x + y)) by
        simpa [tetraB_def, tetraC_def, tetraB', tetraC']
      field_simp [ne_of_gt hxy_pos]
    · simp [tetraB_def, tetraC_def, tetraB', tetraC']
  have hCB_rel : tetraB = tetraC - (x + y)⁻¹ • (tetraC' x y - tetraB' x y) := by
    ext i
    fin_cases i
    · suffices (1 : ℝ) = -((x + y)⁻¹ * -(x + y)) by
        simpa [tetraB_def, tetraC_def, tetraB', tetraC']
      field_simp [ne_of_gt hxy_pos]
    · suffices (0 : ℝ) = 1 - (x + y)⁻¹ * (x + y) by
        simpa [tetraB_def, tetraC_def, tetraB', tetraC']
      field_simp [ne_of_gt hxy_pos]; ring
    · simp [tetraB_def, tetraC_def, tetraB', tetraC']
  rw [inConvexPositionWithFloor_def]
  intro idx
  refine Fin.cases ?_ ?_ idx
  · simp only [Fin.cons_zero]
    have hmemC : tetraTopProj x y ∈ C := subset_convexHull ℝ _ (Or.inl ⟨0, by simp⟩)
    rw [mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 3)
      (convex_convexHull ℝ _) hC_closed hmemC]
    let w0 : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-tetraTopHeight x y, -tetraTopHeight x y, x + y]
    have hw0_ne : w0 ≠ 0 := by
      intro h0
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h0
      simp [w0] at h2
      linarith
    have hdot : ∀ p : EuclideanSpace ℝ (Fin 3),
        ⟪w0, p⟫ = -tetraTopHeight x y * (p 0 + p 1) + (x + y) * p 2 := by
      intro p
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_three, w0]
      ring
    have hdot_pt : ⟪w0, tetraTopProj x y⟫ = 0 := by
      rw [hdot]; simp; ring
    have hdot_le_zero : ∀ z ∈ stdTetraFloor ∪ tetraT1' x y ∪ tetraT2' x y, ⟪w0, z⟫ ≤ 0 := by
      intro z hz
      have hF_le : ∀ p ∈ stdTetraFloor, ⟪w0, p⟫ ≤ 0 := by
        intro p hp
        rw [stdTetraFloor_eq_set] at hp
        rw [hdot, hp.2.2.2]
        nlinarith only [hp.1, hp.2.1, hh_pos]
      have hT1'_le : ∀ p ∈ tetraT1' x y, ⟪w0, p⟫ ≤ 0 := by
        rw [tetraT1']
        refine convexHull_min ?_ (hhalf_conv w0 0)
        rintro p (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq]
        · rw [hdot]; simp [tetraA_def]
        · rw [hdot]; simp [tetraB_def]; linarith
        · rw [hdot_pt]
        · rw [hdot]; simp [tetraB']; ring_nf; exact le_rfl
      have hT2'_le : ∀ p ∈ tetraT2' x y, ⟪w0, p⟫ ≤ 0 := by
        rw [tetraT2']
        refine convexHull_min ?_ (hhalf_conv w0 0)
        rintro p (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq]
        · rw [hdot]; simp [tetraA_def]
        · rw [hdot]; simp [tetraC_def]; linarith
        · rw [hdot_pt]
        · rw [hdot]; simp [tetraC']; ring_nf; exact le_rfl
      rcases hz with (h | h) | h
      · exact hF_le z h
      · exact hT1'_le z h
      · exact hT2'_le z h
    refine ⟨‖w0‖⁻¹ • w0, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)], ?_⟩
    intro z hz
    simp only [inner_smul_left, RCLike.conj_to_real]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg w0))
    rw [hdot_pt]
    refine convexHull_min ?_ (hhalf_conv w0 0) hz
    rintro p (⟨k, rfl⟩ | hp)
    · refine Fin.cases ?_ ?_ k
      · simp [hdot_pt]
      · intro i
        simp only [Fin.cons_succ]
        by_cases hi : i ∈ J
        · exact hdot_le_zero _ (Or.inl (Or.inr (interior_subset (hu1 i hi))))
        · exact hdot_le_zero _ (Or.inr (interior_subset (hu2 i hi)))
    · exact hdot_le_zero _ (Or.inl (Or.inl hp))
  · intro i
    simp only [Fin.cons_succ]
    have hmemC : u i ∈ C := subset_convexHull ℝ _ (Or.inl ⟨i.succ, by simp⟩)
    rw [mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 3)
      (convex_convexHull ℝ _) hC_closed hmemC]
    by_cases hi : i ∈ J
    · have hC1_closed : IsClosed (convexHull ℝ ((u '' (J : Set (Fin m))) ∪ tetraF1 x y)) := by
        have hcomp : IsCompact ((u '' (J : Set (Fin m))) ∪ tetraF1 x y) :=
          ((J.finite_toSet.image u).isCompact).union
            (by rw [tetraF1_def]; exact isCompact_convexHull_of_isCompact (by simp))
        exact (isCompact_convexHull_of_isCompact hcomp).isClosed
      have hui_C1 : u i ∈ convexHull ℝ ((u '' (J : Set (Fin m))) ∪ tetraF1 x y) :=
        subset_convexHull ℝ _ (Or.inl ⟨i, hi, rfl⟩)
      obtain ⟨v, hv_norm, hv_supp⟩ := (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 3)
        (convex_convexHull ℝ _) hC1_closed hui_C1).mp (hcp1 i hi)
      have hvA : ⟪v, tetraA⟫ ≤ ⟪v, u i⟫ := hv_supp _ (subset_convexHull ℝ _
        (Or.inr (by rw [tetraF1_def]; exact subset_convexHull ℝ _ (by simp))))
      have hvB : ⟪v, tetraB⟫ ≤ ⟪v, u i⟫ := hv_supp _ (subset_convexHull ℝ _
        (Or.inr (by rw [tetraF1_def]; exact subset_convexHull ℝ _ (by simp))))
      have hvPt : ⟪v, tetraTopProj x y⟫ ≤ ⟪v, u i⟫ := hv_supp _ (subset_convexHull ℝ _
        (Or.inr (by rw [tetraF1_def]; exact subset_convexHull ℝ _ (by simp))))
      obtain ⟨w0, w1, w2, w3, hw0, hw1, hw2, hw3, hwsum, hui_bary⟩ :=
        mem_interior_tetraT1'_bary hxy_mem (hu1 i hi)
      have hvB' : ⟪v, u i⟫ ≤ ⟪v, tetraB' x y⟫ := by
        have hcomb : ⟪v, u i⟫ =
            w0 * ⟪v, tetraA⟫ + w1 * ⟪v, tetraB⟫ + w2 * ⟪v, tetraTopProj x y⟫ +
              w3 * ⟪v, tetraB' x y⟫ := by
          conv_lhs => rw [hui_bary]
          simp [inner_add_right, inner_smul_right]
        have h0 := mul_le_mul_of_nonneg_left hvA (le_of_lt hw0)
        have h1 := mul_le_mul_of_nonneg_left hvB (le_of_lt hw1)
        have h2 := mul_le_mul_of_nonneg_left hvPt (le_of_lt hw2)
        have htot : w0 * ⟪v, u i⟫ + w1 * ⟪v, u i⟫ + w2 * ⟪v, u i⟫ + w3 * ⟪v, u i⟫ =
            ⟪v, u i⟫ := by
          calc w0 * ⟪v, u i⟫ + w1 * ⟪v, u i⟫ + w2 * ⟪v, u i⟫ + w3 * ⟪v, u i⟫
              = (w0 + w1 + w2 + w3) * ⟪v, u i⟫ := by ring
            _ = ⟪v, u i⟫ := by rw [hwsum, one_mul]
        have h3 : w3 * ⟪v, u i⟫ ≤ w3 * ⟪v, tetraB' x y⟫ := by
          linarith only [hcomb, h0, h1, h2, htot]
        exact le_of_mul_le_mul_left h3 hw3
      have hvC' : ⟪v, tetraC' x y⟫ ≤ ⟪v, u i⟫ := by
        have hcomb : ⟪v, tetraTopProj x y⟫ =
            (x / (x + y)) * ⟪v, tetraB' x y⟫ + (y / (x + y)) * ⟪v, tetraC' x y⟫ := by
          conv_lhs => rw [hpt_comb]
          simp [inner_add_right, inner_smul_right]
        have h1 : x / (x + y) + y / (x + y) = 1 := by field_simp [ne_of_gt hxy_pos]
        have h2 : 0 < y / (x + y) := div_pos hy hxy_pos
        have h3 : 0 < x / (x + y) := div_pos hx hxy_pos
        have hB := mul_le_mul_of_nonneg_left hvB' (le_of_lt h3)
        have htot : (x / (x + y)) * ⟪v, u i⟫ + (y / (x + y)) * ⟪v, u i⟫ = ⟪v, u i⟫ := by
          rw [← add_mul, h1, one_mul]
        have hC : (y / (x + y)) * ⟪v, tetraC' x y⟫ ≤ (y / (x + y)) * ⟪v, u i⟫ := by
          linarith only [hcomb, htot, hB, hvPt]
        exact le_of_mul_le_mul_left hC h2
      have hvC : ⟪v, tetraC⟫ ≤ ⟪v, u i⟫ := by
        have hcomb : ⟪v, tetraC⟫ =
            ⟪v, tetraB⟫ - (x + y)⁻¹ * (⟪v, tetraB' x y⟫ - ⟪v, tetraC' x y⟫) := by
          conv_lhs => rw [hBC_rel]
          simp [inner_sub_right, inner_smul_right]
        have hinv : 0 < (x + y)⁻¹ := inv_pos.mpr hxy_pos
        nlinarith only [hcomb, hinv, hvB, hvB', hvC']
      have hv_T2' : ∀ z ∈ tetraT2' x y, ⟪v, z⟫ ≤ ⟪v, u i⟫ := by
        rw [tetraT2']
        refine convexHull_min ?_ (hhalf_conv v ⟪v, u i⟫)
        rintro p (rfl | rfl | rfl | rfl) <;> assumption
      have hv_F : ∀ z ∈ stdTetraFloor, ⟪v, z⟫ ≤ ⟪v, u i⟫ := by
        rw [stdTetraFloor_def]
        refine convexHull_min ?_ (hhalf_conv v ⟪v, u i⟫)
        rintro p (rfl | rfl | rfl) <;> assumption
      refine ⟨v, hv_norm, ?_⟩
      refine convexHull_min ?_ (hhalf_conv v ⟪v, u i⟫)
      rintro p (⟨k, rfl⟩ | hp)
      · refine Fin.cases ?_ ?_ k
        · simpa using hvPt
        · intro j
          simp only [Fin.cons_succ]
          by_cases hj : j ∈ J
          · exact hv_supp (u j) (subset_convexHull ℝ _ (Or.inl ⟨j, hj, rfl⟩))
          · exact hv_T2' (u j) (interior_subset (hu2 j hj))
      · exact hv_F p hp
    · have hC2_closed : IsClosed
          (convexHull ℝ ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ tetraF2 x y)) := by
        have hcomp : IsCompact ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ tetraF2 x y) :=
          (((Jᶜ).finite_toSet.image u).isCompact).union
            (by rw [tetraF2_def]; exact isCompact_convexHull_of_isCompact (by simp))
        exact (isCompact_convexHull_of_isCompact hcomp).isClosed
      have hui_C2 : u i ∈ convexHull ℝ
          ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ tetraF2 x y) :=
        subset_convexHull ℝ _ (Or.inl ⟨i, by simpa using hi, rfl⟩)
      obtain ⟨v, hv_norm, hv_supp⟩ := (mem_frontier_iff_exists_unit_supporting (by decide : 1 ≤ 3)
        (convex_convexHull ℝ _) hC2_closed hui_C2).mp (hcp2 i hi)
      have hvA : ⟪v, tetraA⟫ ≤ ⟪v, u i⟫ := hv_supp _ (subset_convexHull ℝ _
        (Or.inr (by rw [tetraF2_def]; exact subset_convexHull ℝ _ (by simp))))
      have hvC : ⟪v, tetraC⟫ ≤ ⟪v, u i⟫ := hv_supp _ (subset_convexHull ℝ _
        (Or.inr (by rw [tetraF2_def]; exact subset_convexHull ℝ _ (by simp))))
      have hvPt : ⟪v, tetraTopProj x y⟫ ≤ ⟪v, u i⟫ := hv_supp _ (subset_convexHull ℝ _
        (Or.inr (by rw [tetraF2_def]; exact subset_convexHull ℝ _ (by simp))))
      obtain ⟨w0, w1, w2, w3, hw0, hw1, hw2, hw3, hwsum, hui_bary⟩ :=
        mem_interior_tetraT2'_bary hxy_mem (hu2 i hi)
      have hvC' : ⟪v, u i⟫ ≤ ⟪v, tetraC' x y⟫ := by
        have hcomb : ⟪v, u i⟫ =
            w0 * ⟪v, tetraA⟫ + w1 * ⟪v, tetraC⟫ + w2 * ⟪v, tetraTopProj x y⟫ +
              w3 * ⟪v, tetraC' x y⟫ := by
          conv_lhs => rw [hui_bary]
          simp [inner_add_right, inner_smul_right]
        have h0 := mul_le_mul_of_nonneg_left hvA (le_of_lt hw0)
        have h1 := mul_le_mul_of_nonneg_left hvC (le_of_lt hw1)
        have h2 := mul_le_mul_of_nonneg_left hvPt (le_of_lt hw2)
        have htot : w0 * ⟪v, u i⟫ + w1 * ⟪v, u i⟫ + w2 * ⟪v, u i⟫ + w3 * ⟪v, u i⟫ =
            ⟪v, u i⟫ := by
          calc w0 * ⟪v, u i⟫ + w1 * ⟪v, u i⟫ + w2 * ⟪v, u i⟫ + w3 * ⟪v, u i⟫
              = (w0 + w1 + w2 + w3) * ⟪v, u i⟫ := by ring
            _ = ⟪v, u i⟫ := by rw [hwsum, one_mul]
        have h3 : w3 * ⟪v, u i⟫ ≤ w3 * ⟪v, tetraC' x y⟫ := by
          linarith only [hcomb, h0, h1, h2, htot]
        exact le_of_mul_le_mul_left h3 hw3
      have hvB' : ⟪v, tetraB' x y⟫ ≤ ⟪v, u i⟫ := by
        have hcomb : ⟪v, tetraTopProj x y⟫ =
            (x / (x + y)) * ⟪v, tetraB' x y⟫ + (y / (x + y)) * ⟪v, tetraC' x y⟫ := by
          conv_lhs => rw [hpt_comb]
          simp [inner_add_right, inner_smul_right]
        have h1 : x / (x + y) + y / (x + y) = 1 := by field_simp [ne_of_gt hxy_pos]
        have h2 : 0 < y / (x + y) := div_pos hy hxy_pos
        have h3 : 0 < x / (x + y) := div_pos hx hxy_pos
        have hC := mul_le_mul_of_nonneg_left hvC' (le_of_lt h2)
        have htot : (x / (x + y)) * ⟪v, u i⟫ + (y / (x + y)) * ⟪v, u i⟫ = ⟪v, u i⟫ := by
          rw [← add_mul, h1, one_mul]
        have hB : (x / (x + y)) * ⟪v, tetraB' x y⟫ ≤ (x / (x + y)) * ⟪v, u i⟫ := by
          linarith only [hcomb, htot, hC, hvPt]
        exact le_of_mul_le_mul_left hB h3
      have hvB : ⟪v, tetraB⟫ ≤ ⟪v, u i⟫ := by
        have hcomb : ⟪v, tetraB⟫ =
            ⟪v, tetraC⟫ - (x + y)⁻¹ * (⟪v, tetraC' x y⟫ - ⟪v, tetraB' x y⟫) := by
          conv_lhs => rw [hCB_rel]
          simp [inner_sub_right, inner_smul_right]
        have hinv : 0 < (x + y)⁻¹ := inv_pos.mpr hxy_pos
        nlinarith only [hcomb, hinv, hvC, hvC', hvB']
      have hv_T1' : ∀ z ∈ tetraT1' x y, ⟪v, z⟫ ≤ ⟪v, u i⟫ := by
        rw [tetraT1']
        refine convexHull_min ?_ (hhalf_conv v ⟪v, u i⟫)
        rintro p (rfl | rfl | rfl | rfl) <;> assumption
      have hv_F : ∀ z ∈ stdTetraFloor, ⟪v, z⟫ ≤ ⟪v, u i⟫ := by
        rw [stdTetraFloor_def]
        refine convexHull_min ?_ (hhalf_conv v ⟪v, u i⟫)
        rintro p (rfl | rfl | rfl) <;> assumption
      refine ⟨v, hv_norm, ?_⟩
      refine convexHull_min ?_ (hhalf_conv v ⟪v, u i⟫)
      rintro p (⟨k, rfl⟩ | hp)
      · refine Fin.cases ?_ ?_ k
        · simpa using hvPt
        · intro j
          simp only [Fin.cons_succ]
          by_cases hj : j ∈ J
          · exact hv_T1' (u j) (interior_subset (hu1 j hj))
          · exact hv_supp (u j) (subset_convexHull ℝ _ (Or.inl ⟨j, by simpa using hj, rfl⟩))
      · exact hv_F p hp

private theorem lower_cond_pointwise (m : ℕ) {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior) :
    ∑ k ∈ Finset.range (m + 1),
      ((Nat.choose m k : ℝ) * (y * (1 - x - y)) ^ k * (x * (1 - x - y)) ^ (m - k)) *
        Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) ≤
      (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u)} := by
  have hxy_mem := hxy
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, hy, hxy1⟩
  dsimp only at hx hy hxy1
  have h1xy : 0 < 1 - x - y := by linarith
  have hxy_base : (x, y) ∈ tetraBase2D := tetraBase2DInterior_subset hxy_mem
  have : IsProbabilityMeasure (uniformMeasureOn stdTetra) :=
    isProbabilityMeasure_uniformMeasureOn (by rw [volume_stdTetra]; exact one_ne_zero)
      (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)
  let μT := uniformMeasureOn stdTetra
  let S₁ := interior (tetraT1' x y)
  let S₂ := interior (tetraT2' x y)
  let Ev : Finset (Fin m) → Set (Fin m → EuclideanSpace ℝ (Fin 3)) := fun J =>
    {u | (∀ i ∈ J, u i ∈ S₁) ∧ (∀ i ∉ J, u i ∈ S₂) ∧
      (∀ i ∈ J, u i ∈ frontier (convexHull ℝ ((u '' (J : Set (Fin m))) ∪ tetraF1 x y))) ∧
      (∀ i ∉ J, u i ∈ frontier
        (convexHull ℝ ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ tetraF2 x y)))}
  have hT1'_comp : IsCompact (tetraT1' x y) := by
    rw [tetraT1']; exact isCompact_convexHull_of_isCompact (by simp)
  have hT2'_comp : IsCompact (tetraT2' x y) := by
    rw [tetraT2']; exact isCompact_convexHull_of_isCompact (by simp)
  have hT1'_conv : Convex ℝ (tetraT1' x y) := by rw [tetraT1']; exact convex_convexHull ℝ _
  have hT2'_conv : Convex ℝ (tetraT2' x y) := by rw [tetraT2']; exact convex_convexHull ℝ _
  have hF1_comp : IsCompact (tetraF1 x y) := by
    rw [tetraF1_def]; exact isCompact_convexHull_of_isCompact (by simp)
  have hF2_comp : IsCompact (tetraF2 x y) := by
    rw [tetraF2_def]; exact isCompact_convexHull_of_isCompact (by simp)
  have hvolS₁ : volume S₁ = ENNReal.ofReal (y * (1 - x - y)) := by
    rw [volume_interior_of_isCompact_convex hT1'_comp hT1'_conv, volume_tetraT1' hxy_mem]
  have hvolS₂ : volume S₂ = ENNReal.ofReal (x * (1 - x - y)) := by
    rw [volume_interior_of_isCompact_convex hT2'_comp hT2'_conv, volume_tetraT2' hxy_mem]
  have hEv_info : ∀ J : Finset (Fin m),
      MeasurableSet (Ev J) ∧
        (Measure.pi (fun _ : Fin m => μT)).real (Ev J) =
          (y * (1 - x - y)) ^ J.card * (x * (1 - x - y)) ^ (m - J.card) *
            Q stdTetra stdTetraFloor J.card * Q stdTetra stdTetraFloor (m - J.card) := by
    intro J
    have hsplit := measure_pi_split_subregions J
      (interior_subset.trans (tetraT1'_subset_stdTetra hxy_base))
      (interior_subset.trans (tetraT2'_subset_stdTetra hxy_base))
      isOpen_interior.measurableSet isOpen_interior.measurableSet
      (by rw [hvolS₁]; exact (ENNReal.ofReal_pos.mpr (mul_pos hy h1xy)).ne')
      (by rw [hvolS₁]; exact ENNReal.ofReal_ne_top)
      (by rw [hvolS₂]; exact (ENNReal.ofReal_pos.mpr (mul_pos hx h1xy)).ne')
      (by rw [hvolS₂]; exact ENNReal.ofReal_ne_top)
      hF1_comp hF2_comp
    dsimp only at hsplit
    refine ⟨hsplit.1, ?_⟩
    rw [hsplit.2, Measure.real, hvolS₁, ENNReal.toReal_ofReal (le_of_lt (mul_pos hy h1xy)),
      Measure.real, hvolS₂, ENNReal.toReal_ofReal (le_of_lt (mul_pos hx h1xy)),
      Q_interior_eq hT1'_comp hT1'_conv, Q_tetraT1' hxy_mem,
      Q_interior_eq hT2'_comp hT2'_conv, Q_tetraT2' hxy_mem]
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Finset (Fin m))) : Set (Finset (Fin m))) Ev := by
    intro J₁ _ J₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu1 hu2
    apply hne
    ext i
    constructor
    · intro hi1
      by_contra hi2
      exact Set.disjoint_left.mp (disjoint_interior_tetraT1'_tetraT2' hxy_mem)
        (hu1.1 i hi1) (hu2.2.1 i hi2)
    · intro hi2
      by_contra hi1
      exact Set.disjoint_left.mp (disjoint_interior_tetraT1'_tetraT2' hxy_mem)
        (hu2.1 i hi2) (hu1.2.1 i hi1)
  have hsub : ⋃ J ∈ (Finset.univ : Finset (Finset (Fin m))), Ev J ⊆
      {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u)} := by
    intro u hu
    rcases Set.mem_iUnion₂.mp hu with ⟨J, _, hJ⟩
    exact lower_convex_position_sufficient J hxy_mem hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2
  have hle_enn : ∑ J : Finset (Fin m), (Measure.pi (fun _ : Fin m => μT)) (Ev J) ≤
      (Measure.pi (fun _ : Fin m => μT))
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u)} := by
    rw [← measure_biUnion_finset hdisj (fun J _ => (hEv_info J).1)]
    exact measure_mono hsub
  have hle_real : ∑ J : Finset (Fin m), (Measure.pi (fun _ : Fin m => μT)).real (Ev J) ≤
      (Measure.pi (fun _ : Fin m => μT)).real
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u)} := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
    rwa [ENNReal.toReal_sum fun J _ => measure_ne_top _ _] at h
  calc ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℝ) * (y * (1 - x - y)) ^ k * (x * (1 - x - y)) ^ (m - k)) *
          Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k)
      = ∑ k ∈ Finset.range (m + 1),
          ∑ _J ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun J => J.card = k),
            (y * (1 - x - y)) ^ k * (x * (1 - x - y)) ^ (m - k) *
              Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ : Finset (Finset (Fin m))).filter (fun J => J.card = k)).card =
            Nat.choose m k := by
          have heq : (Finset.univ : Finset (Finset (Fin m))).filter (fun J => J.card = k) =
              Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
            ext J; simp [Finset.mem_powersetCard]
          rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hcard]
        ring
    _ = ∑ J : Finset (Fin m), (Measure.pi (fun _ : Fin m => μT)).real (Ev J) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun J : Finset (Fin m) => J.card)
          (fun J _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            simpa using Finset.card_le_univ J)))]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J hJ => ?_
        rw [(hEv_info J).2, (Finset.mem_filter.mp hJ).2]
    _ ≤ (Measure.pi (fun _ : Fin m => μT)).real
          {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u)} := hle_real

/-- Theorem `theo:dqgrh` (`arkiv_version.tex:1048-1109`): for every `n : ℕ`, `ℓ_n ≤ Q_T(n)`. -/
theorem theo_tetra_lower_bound (n : ℕ) :
    lSeq n ≤ Q stdTetra stdTetraFloor n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [Q_zero (by rw [volume_stdTetra]; exact one_ne_zero)
        (by rw [volume_stdTetra]; exact ENNReal.one_ne_top), lSeq_zero]
    · rw [Q_stdTetra_eq_cond (Nat.succ_pos m), Q_tetra_cond_def, lSeq_succ]
      let f : ℝ × ℝ → ℝ := fun p => tetraTopHeight p.1 p.2 *
        (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real
          {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj p.1 p.2) u)}
      let g : ℝ × ℝ → ℝ := fun p => tetraTopHeight p.1 p.2 *
        ∑ k ∈ Finset.range (m + 1),
          ((Nat.choose m k : ℝ) * (p.2 * (1 - p.1 - p.2)) ^ k *
            (p.1 * (1 - p.1 - p.2)) ^ (m - k)) *
            Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k)
      have hf_int : IntegrableOn f tetraBase2D volume := integrableOn_tetraCond_integrand m
      have hg_cont : Continuous g := by
        dsimp only [g]
        simp_rw [tetraTopHeight_def]
        fun_prop
      have hg_int : IntegrableOn g tetraBase2D volume :=
        hg_cont.continuousOn.integrableOn_compact isCompact_tetraBase2D
      have hgf_le : ∫ p in tetraBase2D, g p ≤ ∫ p in tetraBase2D, f p := by
        rw [setIntegral_tetraBase2D_eq_interior f, setIntegral_tetraBase2D_eq_interior g]
        refine setIntegral_mono_on (hg_int.mono_set tetraBase2DInterior_subset)
          (hf_int.mono_set tetraBase2DInterior_subset)
          isOpen_tetraBase2DInterior.measurableSet fun p hp => ?_
        have hh0 : 0 ≤ tetraTopHeight p.1 p.2 := by
          rw [tetraTopHeight_def]
          rw [mem_tetraBase2DInterior_iff] at hp
          linarith [hp.2.2]
        exact mul_le_mul_of_nonneg_left (lower_cond_pointwise m hp) hh0
      have hg_eval : ∫ p in tetraBase2D, g p =
          (6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) *
            ∑ k ∈ Finset.range (m + 1),
              Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) := by
        have hrew : g = fun p : ℝ × ℝ => ∑ k ∈ Finset.range (m + 1),
            (6 * (Nat.choose m k : ℝ) * Q stdTetra stdTetraFloor k *
              Q stdTetra stdTetraFloor (m - k)) *
              (p.1 ^ (m - k) * p.2 ^ k * (1 - p.1 - p.2) ^ (m + 1)) := by
          funext p
          dsimp only [g]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hexp : k + (m - k) + 1 = m + 1 := by omega
          rw [tetraTopHeight_def, mul_pow, mul_pow]
          have hpow : (1 - p.1 - p.2) ^ k * (1 - p.1 - p.2) ^ (m - k) * (1 - p.1 - p.2) =
              (1 - p.1 - p.2) ^ (m + 1) := by
            rw [← pow_add, ← pow_succ, hexp]
          have h1 : 1 - (p.1 + p.2) = 1 - p.1 - p.2 := by ring
          rw [h1]
          calc 6 * (1 - p.1 - p.2) *
                ((Nat.choose m k : ℝ) * (p.2 ^ k * (1 - p.1 - p.2) ^ k) *
                  (p.1 ^ (m - k) * (1 - p.1 - p.2) ^ (m - k)) *
                  Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k))
              = (6 * (Nat.choose m k : ℝ) * Q stdTetra stdTetraFloor k *
                  Q stdTetra stdTetraFloor (m - k)) *
                  (p.1 ^ (m - k) * p.2 ^ k *
                    ((1 - p.1 - p.2) ^ k * (1 - p.1 - p.2) ^ (m - k) * (1 - p.1 - p.2))) := by
                ring
            _ = _ := by rw [hpow]
        have hterm_int : ∀ k ∈ Finset.range (m + 1),
            IntegrableOn (fun p : ℝ × ℝ =>
              (6 * (Nat.choose m k : ℝ) * Q stdTetra stdTetraFloor k *
                Q stdTetra stdTetraFloor (m - k)) *
                (p.1 ^ (m - k) * p.2 ^ k * (1 - p.1 - p.2) ^ (m + 1)))
              tetraBase2D volume := fun k _ =>
          ((continuous_const.mul
            (((continuous_fst.pow (m - k)).mul (continuous_snd.pow k)).mul
              (((continuous_const.sub continuous_fst).sub continuous_snd).pow
                (m + 1)))).continuousOn).integrableOn_compact
            isCompact_tetraBase2D
        rw [hrew, (setIntegral_finset_sum _ hterm_int).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [integral_const_mul, setIntegral_tetraBase2D_pow (m - k) k (m + 1)]
        have hsum : m - k + k + (m + 1) + 2 = 2 * (m + 1) + 1 := by omega
        rw [hsum]
        have hchoose_r : (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) *
            (Nat.factorial (m - k) : ℝ) = (Nat.factorial m : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        calc 6 * (Nat.choose m k : ℝ) * Q stdTetra stdTetraFloor k *
              Q stdTetra stdTetraFloor (m - k) *
              ((Nat.factorial (m - k) : ℝ) * (Nat.factorial k : ℝ) *
                (Nat.factorial (m + 1) : ℝ) / (Nat.factorial (2 * (m + 1) + 1) : ℝ))
            = 6 * (((Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) *
                  (Nat.factorial (m - k) : ℝ)) * (Nat.factorial (m + 1) : ℝ)) /
                (Nat.factorial (2 * (m + 1) + 1) : ℝ) *
                (Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k)) := by ring
          _ = 6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
                (Nat.factorial (2 * (m + 1) + 1) : ℝ) *
                (Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k)) := by
              rw [hchoose_r]
      have hl_nonneg : ∀ k : ℕ, 0 ≤ lSeq k := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          rcases k with _ | r
          · rw [lSeq_zero]; norm_num
          · rw [lSeq_succ]
            exact mul_nonneg (by positivity)
              (Finset.sum_nonneg fun j hj => mul_nonneg
                (ihk j (Finset.mem_range.mp hj))
                (ihk (r - j) (by have := Finset.mem_range.mp hj; omega)))
      calc (6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) *
            ∑ k ∈ Finset.range (m + 1), lSeq k * lSeq (m - k)
          ≤ (6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) *
            ∑ k ∈ Finset.range (m + 1),
              Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
            have hkm : k < m + 1 := Finset.mem_range.mp hk
            have hmk : m - k < m + 1 := by omega
            exact mul_le_mul (ih k hkm) (ih (m - k) hmk) (hl_nonneg (m - k)) (Q_nonneg_stdTetra k)
        _ = ∫ p in tetraBase2D, g p := hg_eval.symm
        _ ≤ ∫ p in tetraBase2D, f p := hgf_le

/-! ### Comparison `Y_n ≤ ℓ_n` (`arkiv_version.tex:1057, 1098-1108`) -/

private theorem ySeq_nonneg (n : ℕ) : 0 ≤ ySeq n := by
  rw [ySeq_def]
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => ?_)
  positivity

private theorem ySeq_succ_eq (m : ℕ) :
    ySeq (m + 1) = (2 / (((m + 1 : ℕ) : ℝ) * ((3 * (m + 1) - 1 : ℕ) : ℝ))) * ySeq m := by
  rw [ySeq_def, ySeq_def, pow_succ, Nat.factorial_succ m]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((3 * (m + 1) - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast at h1 ⊢
  field_simp [h1, h2, h3]

private theorem factor_comparison (k d : ℕ) :
    (Nat.choose (k + d) k : ℝ) ≤
      (∏ r ∈ Finset.Icc 1 d, (((3 * (k + r) - 1 : ℕ) : ℝ))) /
        (∏ r ∈ Finset.Icc 1 d, (((3 * r - 1 : ℕ) : ℝ))) := by
  have hprod_d : ∏ r ∈ Finset.Icc 1 d, r = Nat.factorial d := by
    induction d with
    | zero => simp
    | succ d ihd =>
      have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ihd, Nat.factorial_succ]
  have hprod_kd : (Nat.factorial k) * ∏ r ∈ Finset.Icc 1 d, (k + r) =
      Nat.factorial (k + d) := by
    clear hprod_d
    induction d with
    | zero => simp
    | succ d ihd =>
      have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      calc Nat.factorial k * ((k + (d + 1)) * ∏ r ∈ Finset.Icc 1 d, (k + r))
          = (k + (d + 1)) * (Nat.factorial k * ∏ r ∈ Finset.Icc 1 d, (k + r)) := by ring
        _ = (k + d + 1) * Nat.factorial (k + d) := by rw [ihd]; ring
        _ = Nat.factorial (k + (d + 1)) := by
            rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.factorial_succ]
  have hnat_choose : Nat.choose (k + d) k * (∏ r ∈ Finset.Icc 1 d, r) =
      ∏ r ∈ Finset.Icc 1 d, (k + r) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k d)
    rw [Nat.add_sub_cancel_left] at hc
    have h1 : Nat.factorial k * (Nat.choose (k + d) k * ∏ r ∈ Finset.Icc 1 d, r) =
        Nat.factorial k * ∏ r ∈ Finset.Icc 1 d, (k + r) := by
      rw [hprod_d, hprod_kd, ← hc]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) h1
  have hnat_ineq :
      (∏ r ∈ Finset.Icc 1 d, (k + r)) * (∏ r ∈ Finset.Icc 1 d, (3 * r - 1)) ≤
        (∏ r ∈ Finset.Icc 1 d, (3 * (k + r) - 1)) * (∏ r ∈ Finset.Icc 1 d, r) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    zify [show 1 ≤ 3 * r by omega, show 1 ≤ 3 * (k + r) by omega]
    nlinarith
  have hnat_main :
      Nat.choose (k + d) k * (∏ r ∈ Finset.Icc 1 d, (3 * r - 1)) ≤
        ∏ r ∈ Finset.Icc 1 d, (3 * (k + r) - 1) := by
    have hpos_r : 0 < ∏ r ∈ Finset.Icc 1 d, r := by
      rw [hprod_d]; exact Nat.factorial_pos d
    have hmul :
        (Nat.choose (k + d) k * ∏ r ∈ Finset.Icc 1 d, (3 * r - 1)) *
          (∏ r ∈ Finset.Icc 1 d, r) ≤
        (∏ r ∈ Finset.Icc 1 d, (3 * (k + r) - 1)) * (∏ r ∈ Finset.Icc 1 d, r) := by
      calc (Nat.choose (k + d) k * ∏ r ∈ Finset.Icc 1 d, (3 * r - 1)) *
              (∏ r ∈ Finset.Icc 1 d, r)
          = (Nat.choose (k + d) k * ∏ r ∈ Finset.Icc 1 d, r) *
              (∏ r ∈ Finset.Icc 1 d, (3 * r - 1)) := by ring
        _ = (∏ r ∈ Finset.Icc 1 d, (k + r)) * (∏ r ∈ Finset.Icc 1 d, (3 * r - 1)) := by
            rw [hnat_choose]
        _ ≤ _ := hnat_ineq
    exact Nat.le_of_mul_le_mul_right hmul hpos_r
  have hden_pos : 0 < ∏ r ∈ Finset.Icc 1 d, (((3 * r - 1 : ℕ) : ℝ)) := by
    refine Finset.prod_pos fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    exact Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hden_pos]
  have hreal : ((Nat.choose (k + d) k * ∏ r ∈ Finset.Icc 1 d, (3 * r - 1) : ℕ) : ℝ) ≤
      ((∏ r ∈ Finset.Icc 1 d, (3 * (k + r) - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat_main
  simpa [Nat.cast_mul, Nat.cast_prod] using hreal

/-- Comparison (`arkiv_version.tex:1057, 1098-1108`): for every `n : ℕ`, `Y_n ≤ ℓ_n`. -/
theorem ySeq_le_lSeq (n : ℕ) : ySeq n ≤ lSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [ySeq_def, lSeq_zero]; simp
    · rw [lSeq_succ, ySeq_succ_eq]
      have hsum_ge : ∑ k ∈ Finset.range (m + 1), ySeq k * ySeq (m - k) ≤
          ∑ k ∈ Finset.range (m + 1), lSeq k * lSeq (m - k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        have hmk : m - k < m + 1 := by omega
        exact mul_le_mul (ih k hkm) (ih (m - k) hmk)
          (ySeq_nonneg (m - k)) (le_trans (ySeq_nonneg k) (ih k hkm))
      have hterm_ge : ∀ k ∈ Finset.range (m + 1),
          ((Nat.choose m k : ℝ) ^ 2) * ySeq m ≤ ySeq k * ySeq (m - k) := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hprod_split :
            ∏ j ∈ Finset.Icc 1 m, (1 / ((3 * j - 1 : ℕ) : ℝ)) =
              (∏ j ∈ Finset.Icc 1 k, (1 / ((3 * j - 1 : ℕ) : ℝ))) *
                (∏ r ∈ Finset.Icc 1 (m - k), (1 / ((3 * (k + r) - 1 : ℕ) : ℝ))) := by
          have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) m) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_Icc] at hj1 hj2; omega
          have hunion : Finset.Icc 1 m = Finset.Icc 1 k ∪ Finset.Icc (k + 1) m := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          rw [hunion, Finset.prod_union hdisj]
          congr 1
          refine Finset.prod_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro r hr
            refine ⟨k + r, ?_, by omega⟩
            simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            congr 3; omega
        have hfc := factor_comparison k (m - k)
        rw [Nat.add_sub_of_le hkm] at hfc
        have hden1_pos : 0 < ∏ r ∈ Finset.Icc 1 (m - k), (((3 * (k + r) - 1 : ℕ) : ℝ)) := by
          refine Finset.prod_pos fun r hr => Nat.cast_pos.mpr (by
            have := (Finset.mem_Icc.mp hr).1; omega)
        have hden2_pos : 0 < ∏ r ∈ Finset.Icc 1 (m - k), (((3 * r - 1 : ℕ) : ℝ)) := by
          refine Finset.prod_pos fun r hr => Nat.cast_pos.mpr (by
            have := (Finset.mem_Icc.mp hr).1; omega)
        have hchoose_r : (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) *
            (Nat.factorial (m - k) : ℝ) = (Nat.factorial m : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        have hy_ratio : ySeq k * ySeq (m - k) =
            (Nat.choose m k : ℝ) *
              ((∏ r ∈ Finset.Icc 1 (m - k), (((3 * (k + r) - 1 : ℕ) : ℝ))) /
                (∏ r ∈ Finset.Icc 1 (m - k), (((3 * r - 1 : ℕ) : ℝ)))) * ySeq m := by
          rw [ySeq_def, ySeq_def, ySeq_def, hprod_split]
          have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) = (2 : ℝ) ^ m := by
            rw [← pow_add, Nat.add_sub_of_le hkm]
          have hinv1 : ∏ r ∈ Finset.Icc 1 (m - k), (1 / ((3 * (k + r) - 1 : ℕ) : ℝ)) =
              1 / ∏ r ∈ Finset.Icc 1 (m - k), (((3 * (k + r) - 1 : ℕ) : ℝ)) := by
            rw [Finset.prod_div_distrib, Finset.prod_const_one]
          have hinv2 : ∏ r ∈ Finset.Icc 1 (m - k), (1 / ((3 * r - 1 : ℕ) : ℝ)) =
              1 / ∏ r ∈ Finset.Icc 1 (m - k), (((3 * r - 1 : ℕ) : ℝ)) := by
            rw [Finset.prod_div_distrib, Finset.prod_const_one]
          rw [hinv1, hinv2]
          have hk_ne : (Nat.factorial k : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hmk_ne : (Nat.factorial (m - k) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
          have hch_ne : (Nat.choose m k : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
          rw [← hpow, ← hchoose_r]
          field_simp [hk_ne, hmk_ne, hch_ne, ne_of_gt hden1_pos, ne_of_gt hden2_pos]
        rw [hy_ratio, sq]
        have hprod_le : (Nat.choose m k : ℝ) * (Nat.choose m k : ℝ) ≤
            (Nat.choose m k : ℝ) *
              ((∏ r ∈ Finset.Icc 1 (m - k), (((3 * (k + r) - 1 : ℕ) : ℝ))) /
                (∏ r ∈ Finset.Icc 1 (m - k), (((3 * r - 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hfc (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hprod_le (ySeq_nonneg m)
      have hvander : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) ^ 2 =
          (Nat.choose (2 * m) m : ℝ) := by
        have hnat : ∑ k ∈ Finset.range (m + 1), Nat.choose m k ^ 2 = Nat.choose (2 * m) m := by
          have h := Nat.add_choose_eq m m m
          rw [show m + m = 2 * m by omega] at h
          rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => Nat.choose m i * Nat.choose m j)]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), sq]
        exact_mod_cast hnat
      have hcoeff_ge :
          2 / (((m + 1 : ℕ) : ℝ) * ((3 * (m + 1) - 1 : ℕ) : ℝ)) ≤
            (6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) * (Nat.choose (2 * m) m : ℝ) := by
        have hch2m : (Nat.choose (2 * m) m : ℝ) * (Nat.factorial m : ℝ) *
            (Nat.factorial m : ℝ) = (Nat.factorial (2 * m) : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
          rw [show 2 * m - m = m by omega] at h
          exact_mod_cast h
        have hfac2m : (Nat.factorial (2 * (m + 1) + 1) : ℝ) =
            ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) *
              (Nat.factorial (2 * m) : ℝ) := by
          rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
            Nat.factorial_succ (2 * m + 2), Nat.factorial_succ (2 * m + 1),
            Nat.factorial_succ (2 * m)]
          push_cast; ring
        have hsimp : (6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) * (Nat.choose (2 * m) m : ℝ) =
            3 / (((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) := by
          rw [hfac2m, Nat.factorial_succ m]
          have hm_ne : (Nat.factorial m : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hch2m_ne : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m ≤ 2 * m)).ne'
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hd1 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
          have hd3 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2m2 : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [← hch2m, h2m2]
          push_cast at hm1_ne ⊢
          field_simp [hm_ne, hch2m_ne, hm1_ne, hd1, hd3]
          ring
        rw [hsimp]
        have h3m : ((3 * (m + 1) - 1 : ℕ) : ℝ) = 3 * (m : ℝ) + 2 := by
          have : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
          rw [this]; push_cast; ring
        rw [h3m, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have hquad : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
          rcases m with _ | r
          · simp
          · push_cast; nlinarith
        nlinarith only [hquad]
      calc (2 / (((m + 1 : ℕ) : ℝ) * ((3 * (m + 1) - 1 : ℕ) : ℝ))) * ySeq m
          ≤ ((6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) * (Nat.choose (2 * m) m : ℝ)) * ySeq m :=
            mul_le_mul_of_nonneg_right hcoeff_ge (ySeq_nonneg m)
        _ = (6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) *
            ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) ^ 2 * ySeq m := by
            rw [← Finset.sum_mul, hvander, mul_assoc]
        _ ≤ (6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) *
            ∑ k ∈ Finset.range (m + 1), ySeq k * ySeq (m - k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (by positivity)
        _ ≤ (6 * ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) /
              (Nat.factorial (2 * (m + 1) + 1) : ℝ)) *
            ∑ k ∈ Finset.range (m + 1), lSeq k * lSeq (m - k) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)

end

end Papers.arxiv_2411_08456
