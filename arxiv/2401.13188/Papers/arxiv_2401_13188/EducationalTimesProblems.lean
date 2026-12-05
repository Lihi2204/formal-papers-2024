module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Rudenko, "Joseph Wolstenholme and
   the Trigonometry of Tetrahedra", arXiv:2401.13188 (v1), https://arxiv.org/abs/2401.13188v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13188.OrthogonalWitnesses

import PaperLib.Geometry.Euclidean.TetrahedronTrigonometry.SolidAngle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Educational Times Problems in Tetrahedral Trigonometry

Formalization of the four Educational Times problems (Problems 7425, 7509, 13521, and 13605)
reproduced in Daniil Rudenko, *Joseph Wolstenholme and the Trigonometry of Tetrahedra*,
`arXiv:2401.13188v1`, together with the explicit face-area formula for Wolstenholme's constant $k$
and concrete non-vacuity witnesses for all conditional problem statements, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2401_13188.problem7425`, `Papers.arxiv_2401_13188.problem7425_mp`,
  `Papers.arxiv_2401_13188.exists_problem7425_non_vacuous`
* `Papers.arxiv_2401_13188.problem7509_iff`, `Papers.arxiv_2401_13188.problem7509`,
  `Papers.arxiv_2401_13188.exists_problem7509_non_vacuous`
* `Papers.arxiv_2401_13188.problem13521_cleared`, `Papers.arxiv_2401_13188.problem13521_add`,
  `Papers.arxiv_2401_13188.problem13521`,
  `Papers.arxiv_2401_13188.exists_problem13521_non_vacuous`
* `Papers.arxiv_2401_13188.wolstenholmeK`, `Papers.arxiv_2401_13188.wolstenholmeK_def`,
  `Papers.arxiv_2401_13188.wolstenholmeK_map`,
  `Papers.arxiv_2401_13188.wolstenholmeK_reindex`,
  `Papers.arxiv_2401_13188.wolstenholmeK_eq_zero_iff`,
  `Papers.arxiv_2401_13188.wolstenholmeK_eq_faceVolumes`,
  `Papers.arxiv_2401_13188.problem13605_identity`,
  `Papers.arxiv_2401_13188.problem13605_cleared`,
  `Papers.arxiv_2401_13188.problem13605_add`, `Papers.arxiv_2401_13188.problem13605`,
  `Papers.arxiv_2401_13188.exists_problem13605_non_vacuous`

## Source correspondence

* `Version1.tex:114`: `problem7425`, `problem7425_mp`,
  `exists_problem7425_non_vacuous`.
* `Version1.tex:116`: `problem7509_iff`, `problem7509`,
  `exists_problem7509_non_vacuous`.
* `Version1.tex:143`: `problem13521_cleared`, `problem13521_add`,
  `problem13521`, `exists_problem13521_non_vacuous`.
* `Version1.tex:206`: `wolstenholmeK`, `wolstenholmeK_eq_zero_iff`,
  `wolstenholmeK_eq_faceVolumes`, `problem13605_identity`, `problem13605_cleared`,
  `problem13605_add`, `problem13605`, `exists_problem13605_non_vacuous`.
-/

public section

namespace Papers.arxiv_2401_13188

open Affine.Simplex EuclideanGeometry

/-! ### 1. Educational Times Problems 7425, 7509, 13521, and 13605 -/

section EducationalTimes

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma sq_add_sub_sin_sq_of_distinct (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (dist (T.points i) (T.points j) + dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle i j + T.edgeDihedralAngle k l) / 2) ^ 2 ∧
    (dist (T.points i) (T.points j) - dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) / 2) ^ 2 :=
  ⟨T.sq_edge_add_wolstenholmeShift_eq hij hik hil hjk hjl hkl,
    T.sq_edge_sub_wolstenholmeShift_eq hij hik hil hjk hjl hkl⟩

/-- Edge-angle symmetry relation: for pairwise distinct vertices $a, b, c, d$,
$l_{ab} + l_{ac} = l_{db} + l_{dc}$ holds if and only if
$\alpha_{ab} + \alpha_{ac} = \alpha_{db} + \alpha_{dc}$. -/
theorem problem7425 (T : Affine.Simplex ℝ P 3) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    dist (T.points a) (T.points b) + dist (T.points a) (T.points c) =
        dist (T.points d) (T.points b) + dist (T.points d) (T.points c) ↔
      T.edgeDihedralAngle a b + T.edgeDihedralAngle a c =
        T.edgeDihedralAngle d b + T.edgeDihedralAngle d c := by
  have hsa := T.vertexEdgeSum_eq_add hab hac had hbc hbd hcd
  have hsd := T.vertexEdgeSum_eq_add had.symm hbd.symm hcd.symm hab hac hbc
  have hsad : dist (T.points d) (T.points a) = dist (T.points a) (T.points d) := dist_comm _ _
  have hda := T.vertexDihedralSum_eq_add hab hac had hbc hbd hcd
  have hdd := T.vertexDihedralSum_eq_add had.symm hbd.symm hcd.symm hab hac hbc
  have hdad : T.edgeDihedralAngle d a = T.edgeDihedralAngle a d := T.edgeDihedralAngle_comm d a
  have hiff := T.vertexEdgeSum_eq_iff_vertexDihedralSum_eq a d
  rw [hsa, hsd, hsad, hda, hdd, hdad] at hiff
  constructor <;> intro h
  · have : T.edgeDihedralAngle a b + T.edgeDihedralAngle a c + T.edgeDihedralAngle a d =
        T.edgeDihedralAngle a d + T.edgeDihedralAngle d b + T.edgeDihedralAngle d c :=
      hiff.mp (by linarith)
    linarith
  · have : dist (T.points a) (T.points b) + dist (T.points a) (T.points c) +
        dist (T.points a) (T.points d) =
        dist (T.points a) (T.points d) + dist (T.points d) (T.points b) +
          dist (T.points d) (T.points c) :=
      hiff.mpr (by linarith)
    linarith

/-- Forward direction of `problem7425`: $l_{ab} + l_{ac} = l_{db} + l_{dc}$ implies
$\alpha_{ab} + \alpha_{ac} = \alpha_{db} + \alpha_{dc}$. -/
theorem problem7425_mp (T : Affine.Simplex ℝ P 3) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : dist (T.points a) (T.points b) + dist (T.points a) (T.points c) =
      dist (T.points d) (T.points b) + dist (T.points d) (T.points c)) :
    T.edgeDihedralAngle a b + T.edgeDihedralAngle a c =
      T.edgeDihedralAngle d b + T.edgeDihedralAngle d c :=
  (problem7425 T hab hac had hbc hbd hcd).mp h

/-- Pairwise vertex edge-sum vs. vertex dihedral-sum order reversal:
$s_j > s_k \iff S_j < S_k$. -/
theorem problem7509_iff (T : Affine.Simplex ℝ P 3) (j k : Fin 4) :
    T.vertexEdgeSum k < T.vertexEdgeSum j ↔ T.vertexDihedralSum j < T.vertexDihedralSum k :=
  T.vertexEdgeSum_gt_iff_vertexDihedralSum_lt j k

/-- Four-vertex order reversal between vertex edge sums and vertex dihedral sums:
$s_0 > s_1 > s_2 > s_3$ implies $S_3 > S_2 > S_1 > S_0$. -/
theorem problem7509 (T : Affine.Simplex ℝ P 3)
    (h01 : T.vertexEdgeSum 1 < T.vertexEdgeSum 0)
    (h12 : T.vertexEdgeSum 2 < T.vertexEdgeSum 1)
    (h23 : T.vertexEdgeSum 3 < T.vertexEdgeSum 2) :
    T.vertexDihedralSum 2 < T.vertexDihedralSum 3 ∧
      T.vertexDihedralSum 1 < T.vertexDihedralSum 2 ∧
      T.vertexDihedralSum 0 < T.vertexDihedralSum 1 :=
  ⟨(problem7509_iff T 2 3).mp h23,
    (problem7509_iff T 1 2).mp h12,
    (problem7509_iff T 0 1).mp h01⟩

/-- Unconditional cleared-denominator half-angle sine identities relating opposite-edge lengths
and dihedral angles via $u = T.\mathrm{wolstenholmeScale}$ and
$u' = T.\mathrm{wolstenholmeShift}$. -/
theorem problem13521_cleared (T : Affine.Simplex ℝ P 3) :
    (dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / 2) ^ 2 ∧
    (dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) / 2) ^ 2 ∧
    (dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) / 2) ^ 2 ∧
    (dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) / 2) ^ 2 ∧
    (dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) / 2) ^ 2 ∧
    (dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 +
        T.wolstenholmeShift =
      T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) / 2) ^ 2 := by
  obtain ⟨s1p, s1m⟩ := sq_add_sub_sin_sq_of_distinct T (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s2p, s2m⟩ := sq_add_sub_sin_sq_of_distinct T (i := 0) (j := 2) (k := 1) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s3p, s3m⟩ := sq_add_sub_sin_sq_of_distinct T (i := 0) (j := 3) (k := 1) (l := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨s1p, s1m, s2p, s2m, s3p, s3m⟩

private lemma sin_half_add_ne_zero (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hkl : k ≠ l) :
    Real.sin ((T.edgeDihedralAngle i j + T.edgeDihedralAngle k l) / 2) ≠ 0 := by
  have hp : 0 < (T.edgeDihedralAngle i j + T.edgeDihedralAngle k l) / 2 :=
    half_pos (add_pos (T.edgeDihedralAngle_pos hij) (T.edgeDihedralAngle_pos hkl))
  have hlt : (T.edgeDihedralAngle i j + T.edgeDihedralAngle k l) / 2 < Real.pi := by
    linarith [T.edgeDihedralAngle_lt_pi i j, T.edgeDihedralAngle_lt_pi k l]
  exact (Real.sin_pos_of_pos_of_lt_pi hp hlt).ne'

private lemma sin_half_sub_ne_zero (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hne : T.edgeDihedralAngle i j ≠ T.edgeDihedralAngle k l) :
    Real.sin ((T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) / 2) ≠ 0 := by
  have h1 := T.edgeDihedralAngle_nonneg i j
  have h2 := T.edgeDihedralAngle_lt_pi i j
  have h3 := T.edgeDihedralAngle_nonneg k l
  have h4 := T.edgeDihedralAngle_lt_pi k l
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : 0 < (T.edgeDihedralAngle k l - T.edgeDihedralAngle i j) / 2 := by linarith
    have hltpi : (T.edgeDihedralAngle k l - T.edgeDihedralAngle i j) / 2 < Real.pi := by linarith
    have hsin := Real.sin_pos_of_pos_of_lt_pi hp hltpi
    rw [show (T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) / 2 =
        -((T.edgeDihedralAngle k l - T.edgeDihedralAngle i j) / 2) by ring, Real.sin_neg]
    linarith
  · have hp : 0 < (T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) / 2 := by linarith
    have hltpi : (T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) / 2 < Real.pi := by linarith
    exact (Real.sin_pos_of_pos_of_lt_pi hp hltpi).ne'

/-- Unconditional half-angle sine sum fractions equal `T.wolstenholmeScale` for every
nondegenerate tetrahedron `T`. -/
theorem problem13521_add (T : Affine.Simplex ℝ P 3) :
    ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / 2) ^ 2 =
      T.wolstenholmeScale ∧
    ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) / 2) ^ 2 =
      T.wolstenholmeScale ∧
    ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) / 2) ^ 2 =
      T.wolstenholmeScale := by
  obtain ⟨s1p, _, s2p, _, s3p, _⟩ := problem13521_cleared T
  refine ⟨?_, ?_, ?_⟩
  · rw [s1p, mul_div_cancel_right₀ _
      (pow_ne_zero 2 (sin_half_add_ne_zero T (by decide) (by decide)))]
  · rw [s2p, mul_div_cancel_right₀ _
      (pow_ne_zero 2 (sin_half_add_ne_zero T (by decide) (by decide)))]
  · rw [s3p, mul_div_cancel_right₀ _
      (pow_ne_zero 2 (sin_half_add_ne_zero T (by decide) (by decide)))]

/-- Wolstenholme-Richardson half-angle sine fractions: all six expressions
$((l_{ij} \pm l_{kl})^2 + u') / \sin^2((\alpha_{ij} \pm \alpha_{kl})/2)$ equal $u$ whenever the
three opposite dihedral pairs are distinct ($\alpha_{01} \ne \alpha_{23}$,
$\alpha_{02} \ne \alpha_{13}$, $\alpha_{03} \ne \alpha_{12}$). -/
theorem problem13521 (T : Affine.Simplex ℝ P 3)
    (h01 : T.edgeDihedralAngle 0 1 ≠ T.edgeDihedralAngle 2 3)
    (h02 : T.edgeDihedralAngle 0 2 ≠ T.edgeDihedralAngle 1 3)
    (h03 : T.edgeDihedralAngle 0 3 ≠ T.edgeDihedralAngle 1 2) :
    ((dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / 2) ^ 2 =
      T.wolstenholmeScale ∧
    ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) / 2) ^ 2 =
      T.wolstenholmeScale ∧
    ((dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) / 2) ^ 2 =
      T.wolstenholmeScale ∧
    ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) / 2) ^ 2 =
      T.wolstenholmeScale ∧
    ((dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) / 2) ^ 2 =
      T.wolstenholmeScale ∧
    ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 +
        T.wolstenholmeShift) /
        Real.sin ((T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) / 2) ^ 2 =
      T.wolstenholmeScale := by
  obtain ⟨p1, p2, p3⟩ := problem13521_add T
  obtain ⟨_, s1m, _, s2m, _, s3m⟩ := problem13521_cleared T
  refine ⟨p1, ?_, p2, ?_, p3, ?_⟩
  · rw [s1m, mul_div_cancel_right₀ _ (pow_ne_zero 2 (sin_half_sub_ne_zero T h01))]
  · rw [s2m, mul_div_cancel_right₀ _ (pow_ne_zero 2 (sin_half_sub_ne_zero T h02))]
  · rw [s3m, mul_div_cancel_right₀ _ (pow_ne_zero 2 (sin_half_sub_ne_zero T h03))]

/-- The normalized Wolstenholme shift constant $k = -u' / u$. -/
noncomputable def wolstenholmeK (T : Affine.Simplex ℝ P 3) : ℝ :=
  -T.wolstenholmeShift / T.wolstenholmeScale

/-- Definitional unfolding of `wolstenholmeK`. -/
theorem wolstenholmeK_def (T : Affine.Simplex ℝ P 3) :
    wolstenholmeK T = -T.wolstenholmeShift / T.wolstenholmeScale := by
  rw [wolstenholmeK]

/-- Affine isometries preserve `wolstenholmeK`. -/
@[simp]
theorem wolstenholmeK_map {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) :
    wolstenholmeK (T.map f.toAffineMap f.injective) = wolstenholmeK T := by
  simp [wolstenholmeK_def]

/-- Reindexing vertices preserves `wolstenholmeK`. -/
@[simp]
theorem wolstenholmeK_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) :
    wolstenholmeK (T.reindex e) = wolstenholmeK T := by
  simp [wolstenholmeK_def]

/-- The constant $k = -u' / u$ vanishes if and only if the four face areas split into two pairs
of equal sum: $\Delta_0 + \Delta_1 = \Delta_2 + \Delta_3$, or
$\Delta_0 + \Delta_2 = \Delta_3 + \Delta_1$, or $\Delta_0 + \Delta_3 = \Delta_1 + \Delta_2$. -/
theorem wolstenholmeK_eq_zero_iff (T : Affine.Simplex ℝ P 3) :
    wolstenholmeK T = 0 ↔
      (T.faceOpposite 0).volume + (T.faceOpposite 1).volume =
          (T.faceOpposite 2).volume + (T.faceOpposite 3).volume ∨
        (T.faceOpposite 0).volume + (T.faceOpposite 2).volume =
          (T.faceOpposite 3).volume + (T.faceOpposite 1).volume ∨
        (T.faceOpposite 0).volume + (T.faceOpposite 3).volume =
          (T.faceOpposite 1).volume + (T.faceOpposite 2).volume := by
  have hu : T.wolstenholmeScale ≠ 0 := T.wolstenholmeScale_pos.ne'
  rw [wolstenholmeK_def, div_eq_zero_iff, or_iff_left hu, neg_eq_zero,
    T.wolstenholmeShift_eq_zero_iff,
    add_comm ((T.faceOpposite 1).volume) ((T.faceOpposite 3).volume)]

/-- Exact expression for `wolstenholmeK` in terms of the four face areas $\Delta_0, \dots,
\Delta_3$:
$k = -\frac{(\Delta_0 + \Delta_1 + \Delta_2 + \Delta_3)(\Delta_0 + \Delta_1 - \Delta_2 - \Delta_3)
(\Delta_0 + \Delta_2 - \Delta_1 - \Delta_3)(\Delta_0 + \Delta_3 - \Delta_1 - \Delta_2)}
{16 \Delta_0 \Delta_1 \Delta_2 \Delta_3}$. -/
theorem wolstenholmeK_eq_faceVolumes (T : Affine.Simplex ℝ P 3) :
    wolstenholmeK T =
      let Δ : Fin 4 → ℝ := fun m ↦ (T.faceOpposite m).volume;
      -((Δ 0 + Δ 1 + Δ 2 + Δ 3) * (Δ 0 + Δ 1 - Δ 2 - Δ 3) *
          (Δ 0 + Δ 2 - Δ 1 - Δ 3) * (Δ 0 + Δ 3 - Δ 1 - Δ 2)) /
        (16 * (Δ 0 * Δ 1 * Δ 2 * Δ 3)) := by
  have hv : T.volume ≠ 0 := T.volume_pos.ne'
  have h0 : (T.faceOpposite 0).volume ≠ 0 := (T.faceOpposite 0).volume_pos.ne'
  have h1 : (T.faceOpposite 1).volume ≠ 0 := (T.faceOpposite 1).volume_pos.ne'
  have h2 : (T.faceOpposite 2).volume ≠ 0 := (T.faceOpposite 2).volume_pos.ne'
  have h3 : (T.faceOpposite 3).volume ≠ 0 := (T.faceOpposite 3).volume_pos.ne'
  rw [wolstenholmeK_def, T.wolstenholmeShift_def, T.wolstenholmeScale_def, Fin.prod_univ_four]
  dsimp only
  field_simp

private lemma wolstenholme_scale_sign_sin_sq (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {s : ℝ} (hs : s ^ 2 = 1) :
    T.wolstenholmeScale *
        Real.sin ((T.edgeDihedralAngle i j + s * T.edgeDihedralAngle k l) / 2) ^ 2 =
      (dist (T.points i) (T.points j) + s * dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift := by
  have hs_cases : s = 1 ∨ s = -1 := by
    have hfac : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hs_cases with rfl | rfl
  · simp [T.sq_edge_add_wolstenholmeShift_eq hij hik hil hjk hjl hkl]
  · rw [show (dist (T.points i) (T.points j) + -1 * dist (T.points k) (T.points l)) ^ 2 =
        (dist (T.points i) (T.points j) - dist (T.points k) (T.points l)) ^ 2 by ring,
      show (T.edgeDihedralAngle i j + -1 * T.edgeDihedralAngle k l) / 2 =
        (T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) / 2 by ring,
      T.sq_edge_sub_wolstenholmeShift_eq hij hik hil hjk hjl hkl]

/-- Cyclic homogeneous identity across all eight sign choices $s_1, s_2, s_3 \in \{\pm 1\}$:
$\sum_{\mathrm{cyc}} \bigl((l_{02} + s_2 l_{13})^2 - (l_{03} + s_3 l_{12})^2\bigr)
\sin^2\bigl((\alpha_{01} + s_1 \alpha_{23})/2\bigr) = 0$. -/
theorem problem13605_identity (T : Affine.Simplex ℝ P 3) {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    ((dist (T.points 0) (T.points 2) + s₂ * dist (T.points 1) (T.points 3)) ^ 2 -
        (dist (T.points 0) (T.points 3) + s₃ * dist (T.points 1) (T.points 2)) ^ 2) *
        Real.sin ((T.edgeDihedralAngle 0 1 + s₁ * T.edgeDihedralAngle 2 3) / 2) ^ 2 +
      ((dist (T.points 0) (T.points 3) + s₃ * dist (T.points 1) (T.points 2)) ^ 2 -
        (dist (T.points 0) (T.points 1) + s₁ * dist (T.points 2) (T.points 3)) ^ 2) *
        Real.sin ((T.edgeDihedralAngle 0 2 + s₂ * T.edgeDihedralAngle 1 3) / 2) ^ 2 +
      ((dist (T.points 0) (T.points 1) + s₁ * dist (T.points 2) (T.points 3)) ^ 2 -
        (dist (T.points 0) (T.points 2) + s₂ * dist (T.points 1) (T.points 3)) ^ 2) *
        Real.sin ((T.edgeDihedralAngle 0 3 + s₃ * T.edgeDihedralAngle 1 2) / 2) ^ 2 = 0 := by
  have hu : T.wolstenholmeScale ≠ 0 := T.wolstenholmeScale_pos.ne'
  have h1 := wolstenholme_scale_sign_sin_sq T (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs₁
  have h2 := wolstenholme_scale_sign_sin_sq T (i := 0) (j := 2) (k := 1) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs₂
  have h3 := wolstenholme_scale_sign_sin_sq T (i := 0) (j := 3) (k := 1) (l := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs₃
  refine (mul_right_inj' hu).mp ?_
  rw [mul_zero]
  set d₁ := (dist (T.points 0) (T.points 1) + s₁ * dist (T.points 2) (T.points 3)) ^ 2
  set d₂ := (dist (T.points 0) (T.points 2) + s₂ * dist (T.points 1) (T.points 3)) ^ 2
  set d₃ := (dist (T.points 0) (T.points 3) + s₃ * dist (T.points 1) (T.points 2)) ^ 2
  linear_combination (d₂ - d₃) * h1 + (d₃ - d₁) * h2 + (d₁ - d₂) * h3

/-- Unconditional cleared-denominator identities for `wolstenholmeK`:
$(l_{ij} \pm l_{kl})^2 = u \bigl(k + \sin^2((\alpha_{ij} \pm \alpha_{kl})/2)\bigr)$. -/
theorem problem13605_cleared (T : Affine.Simplex ℝ P 3) :
    (dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 =
      T.wolstenholmeScale * (wolstenholmeK T +
        Real.sin ((T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / 2) ^ 2) ∧
    (dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 =
      T.wolstenholmeScale * (wolstenholmeK T +
        Real.sin ((T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) / 2) ^ 2) ∧
    (dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 =
      T.wolstenholmeScale * (wolstenholmeK T +
        Real.sin ((T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) / 2) ^ 2) ∧
    (dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 =
      T.wolstenholmeScale * (wolstenholmeK T +
        Real.sin ((T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) / 2) ^ 2) ∧
    (dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 =
      T.wolstenholmeScale * (wolstenholmeK T +
        Real.sin ((T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) / 2) ^ 2) ∧
    (dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 =
      T.wolstenholmeScale * (wolstenholmeK T +
        Real.sin ((T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) / 2) ^ 2) := by
  have hu : T.wolstenholmeScale ≠ 0 := T.wolstenholmeScale_pos.ne'
  have hk : T.wolstenholmeScale * wolstenholmeK T = -T.wolstenholmeShift := by
    rw [wolstenholmeK_def]
    field_simp
  obtain ⟨s1p, s1m, s2p, s2m, s3p, s3m⟩ := problem13521_cleared T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma div_wolstenholmeScale_of_mul_eq {u d a : ℝ} (ha : a ≠ 0)
    (heq : a ^ 2 = u * d) : a ^ 2 / d = u := by
  have hd : d ≠ 0 := by
    intro h
    rw [h, mul_zero] at heq
    exact (pow_ne_zero 2 ha) heq
  rw [heq, mul_div_cancel_right₀ u hd]

/-- Unconditional sum-form fractions with `wolstenholmeK`: the three ratios
$(l_{ij} + l_{kl})^2 / (k + \sin^2((\alpha_{ij} + \alpha_{kl})/2))$ equal $u$. -/
theorem problem13605_add (T : Affine.Simplex ℝ P 3) :
    (dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / 2) ^ 2) =
      T.wolstenholmeScale ∧
    (dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) / 2) ^ 2) =
      T.wolstenholmeScale ∧
    (dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) / 2) ^ 2) =
      T.wolstenholmeScale := by
  obtain ⟨c1p, _, c2p, _, c3p, _⟩ := problem13605_cleared T
  have ha1 : dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3) ≠ 0 :=
    (add_pos (dist_pos.mpr (T.independent.injective.ne (by decide)))
      (dist_pos.mpr (T.independent.injective.ne (by decide)))).ne'
  have ha2 : dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3) ≠ 0 :=
    (add_pos (dist_pos.mpr (T.independent.injective.ne (by decide)))
      (dist_pos.mpr (T.independent.injective.ne (by decide)))).ne'
  have ha3 : dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2) ≠ 0 :=
    (add_pos (dist_pos.mpr (T.independent.injective.ne (by decide)))
      (dist_pos.mpr (T.independent.injective.ne (by decide)))).ne'
  exact ⟨div_wolstenholmeScale_of_mul_eq ha1 c1p,
    div_wolstenholmeScale_of_mul_eq ha2 c2p,
    div_wolstenholmeScale_of_mul_eq ha3 c3p⟩

/-- Rational Wolstenholme edge-angle relations with normalized shift `wolstenholmeK`: all six
fractions $(l_{ij} \pm l_{kl})^2 / (k + \sin^2((\alpha_{ij} \pm \alpha_{kl})/2))$ equal $u$
whenever opposite edge lengths are distinct ($l_{01} \ne l_{23}$, $l_{02} \ne l_{13}$,
$l_{03} \ne l_{12}$). -/
theorem problem13605 (T : Affine.Simplex ℝ P 3)
    (h01 : dist (T.points 0) (T.points 1) ≠ dist (T.points 2) (T.points 3))
    (h02 : dist (T.points 0) (T.points 2) ≠ dist (T.points 1) (T.points 3))
    (h03 : dist (T.points 0) (T.points 3) ≠ dist (T.points 1) (T.points 2)) :
    (dist (T.points 0) (T.points 1) + dist (T.points 2) (T.points 3)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 2 3) / 2) ^ 2) =
      T.wolstenholmeScale ∧
    (dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 3) / 2) ^ 2) =
      T.wolstenholmeScale ∧
    (dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 2)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 2) / 2) ^ 2) =
      T.wolstenholmeScale ∧
    (dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) / 2) ^ 2) =
      T.wolstenholmeScale ∧
    (dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) / 2) ^ 2) =
      T.wolstenholmeScale ∧
    (dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 /
        (wolstenholmeK T +
          Real.sin ((T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) / 2) ^ 2) =
      T.wolstenholmeScale := by
  obtain ⟨p1, p2, p3⟩ := problem13605_add T
  obtain ⟨_, c1m, _, c2m, _, c3m⟩ := problem13605_cleared T
  exact ⟨p1, p2, p3,
    div_wolstenholmeScale_of_mul_eq (sub_ne_zero.mpr h01) c1m,
    div_wolstenholmeScale_of_mul_eq (sub_ne_zero.mpr h02) c2m,
    div_wolstenholmeScale_of_mul_eq (sub_ne_zero.mpr h03) c3m⟩

end EducationalTimes

/-! ### 2. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `problem7425`: the unit orthogonal corner tetrahedron
`EuclideanGeometry.orthogonalCornerTetrahedron` with vertices $(a, b, c, d) = (1, 0, 2, 3)$
satisfies $l_{ab} + l_{ac} = l_{db} + l_{dc}$. -/
theorem exists_problem7425_non_vacuous :
    ∃ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (a b c d : Fin 4),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        dist (T.points a) (T.points b) + dist (T.points a) (T.points c) =
          dist (T.points d) (T.points b) + dist (T.points d) (T.points c) :=
  ⟨orthogonalCornerTetrahedron, 1, 0, 2, 3,
    by decide, by decide, by decide, by decide, by decide, by decide,
    orthogonalCornerTetrahedron_edgeSum_eq⟩

/-- Non-vacuity witness for `problem7509`: reversing the vertex order of
`orthogonal123Tetrahedron` yields strictly decreasing vertex edge sums
$s_0 > s_1 > s_2 > s_3$. -/
theorem exists_problem7509_non_vacuous :
    ∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      T.vertexEdgeSum 1 < T.vertexEdgeSum 0 ∧
        T.vertexEdgeSum 2 < T.vertexEdgeSum 1 ∧
        T.vertexEdgeSum 3 < T.vertexEdgeSum 2 := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 3 * Equiv.swap 1 2
  refine ⟨orthogonal123Tetrahedron.reindex e, ?_⟩
  obtain ⟨h01, h12, h23⟩ := orthogonal123Tetrahedron_vertexEdgeSum_strictMono
  have he0 : e.symm 0 = 3 := by decide
  have he1 : e.symm 1 = 2 := by decide
  have he2 : e.symm 2 = 1 := by decide
  have he3 : e.symm 3 = 0 := by decide
  simp only [vertexEdgeSum_reindex, he0, he1, he2, he3]
  exact ⟨h23, h12, h01⟩

/-- Non-vacuity witness for `problem13521`: `orthogonal123Tetrahedron` has pairwise distinct
opposite dihedral angles. -/
theorem exists_problem13521_non_vacuous :
    ∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      T.edgeDihedralAngle 0 1 ≠ T.edgeDihedralAngle 2 3 ∧
        T.edgeDihedralAngle 0 2 ≠ T.edgeDihedralAngle 1 3 ∧
        T.edgeDihedralAngle 0 3 ≠ T.edgeDihedralAngle 1 2 :=
  ⟨orthogonal123Tetrahedron, orthogonal123Tetrahedron_edgeDihedralAngle_ne_opp⟩

/-- Non-vacuity witness for `problem13605`: `orthogonal123Tetrahedron` has pairwise distinct
opposite edge lengths. -/
theorem exists_problem13605_non_vacuous :
    ∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      dist (T.points 0) (T.points 1) ≠ dist (T.points 2) (T.points 3) ∧
        dist (T.points 0) (T.points 2) ≠ dist (T.points 1) (T.points 3) ∧
        dist (T.points 0) (T.points 3) ≠ dist (T.points 1) (T.points 2) :=
  ⟨orthogonal123Tetrahedron, orthogonal123Tetrahedron_dist_ne_opp⟩

end NonVacuityWitnesses

end Papers.arxiv_2401_13188

end
