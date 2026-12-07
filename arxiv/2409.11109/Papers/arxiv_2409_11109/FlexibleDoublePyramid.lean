module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v4,
   https://arxiv.org/abs/2409.11109v4, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2409_11109.CubeAndDoublePyramid
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Flexible Double Pyramid: Convex and Concave 3D Ising Zeros

Formalizes Section II (`\label{sec:doubleP}`, Figures 11–12) of Iñaki Garay and Etera R. Livine,
*Geometric Formula for 2d Ising Zeros: Examples & Numerics* (`arXiv:2409.11109v4`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Dihedral-sign sensitivity (Section III.C,
Figure 18) is proved in `Papers/arxiv_2409_11109/FlexibleDoublePyramidSigns.lean`.

## Source correspondence
- Section II (`\label{sec:doubleP}`, lines 1429–1833) of `arXiv:2409.11109v4`
  (`IsingCheck-arxiv-vf.tex`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2409_11109
open Finset Function Set Graph
open scoped EuclideanGeometry InnerProductSpace Matrix

/-! ### 1. 3D Flexible Double Pyramid Vertices, Edge Lengths, and Inverse Formulas -/

/-- Square-base vertex `A = (0, 0, 0)` of the flexible double pyramid (line 1437). -/
def flexA : EuclideanSpace ℝ (Fin 3) := vec3 0 0 0
theorem flexA_def : flexA = vec3 0 0 0 := by rfl
/-- Square-base vertex `B = (0, 0, 2)` of the flexible double pyramid (line 1437). -/
def flexB : EuclideanSpace ℝ (Fin 3) := vec3 0 0 2
theorem flexB_def : flexB = vec3 0 0 2 := by rfl
/-- Square-base vertex `C = (2, 0, 2)` of the flexible double pyramid (line 1437). -/
def flexC : EuclideanSpace ℝ (Fin 3) := vec3 2 0 2
theorem flexC_def : flexC = vec3 2 0 2 := by rfl
/-- Square-base vertex `D = (2, 0, 0)` of the flexible double pyramid (line 1437). -/
def flexD : EuclideanSpace ℝ (Fin 3) := vec3 2 0 0
theorem flexD_def : flexD = vec3 2 0 0 := by rfl
/-- Positive-`y` summit vertex `E(h, z) = (1, h, z)` of the flexible double pyramid. -/
def flexE (h z : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 1 h z
theorem flexE_def (h z : ℝ) : flexE h z = vec3 1 h z := by rfl
/-- Mirror negative-`y` summit vertex `F(h, z) = (1, -h, z)` of the flexible double pyramid. -/
def flexF (h z : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 1 (-h) z
theorem flexF_def (h z : ℝ) : flexF h z = vec3 1 (-h) z := by rfl
/-- Interior base-square center `(1, 0, 1)` used to test outward face-normal orientation. -/
def flexCenter : EuclideanSpace ℝ (Fin 3) := vec3 1 0 1
theorem flexCenter_def : flexCenter = vec3 1 0 1 := by rfl
/-- Lower summit edge length `l(h, z) = √(1 + h² + z²)` (equations (1578–1583)). -/
noncomputable def flexLowerLen (h z : ℝ) : ℝ := Real.sqrt (1 + h ^ 2 + z ^ 2)
theorem flexLowerLen_def (h z : ℝ) :
    flexLowerLen h z = Real.sqrt (1 + h ^ 2 + z ^ 2) := by rfl
/-- Upper summit edge length `L(h, z) = √(1 + h² + (2 - z)²)` (equations (1585–1590)). -/
noncomputable def flexUpperLen (h z : ℝ) : ℝ := Real.sqrt (1 + h ^ 2 + (2 - z) ^ 2)
theorem flexUpperLen_def (h z : ℝ) :
    flexUpperLen h z = Real.sqrt (1 + h ^ 2 + (2 - z) ^ 2) := by rfl
@[simp, grind =] theorem flexLowerLen_sq (h z : ℝ) : flexLowerLen h z ^ 2 = 1 + h ^ 2 + z ^ 2 :=
  Real.sq_sqrt (by positivity)
@[simp, grind =] theorem flexUpperLen_sq (h z : ℝ) :
    flexUpperLen h z ^ 2 = 1 + h ^ 2 + (2 - z) ^ 2 := Real.sq_sqrt (by positivity)
theorem flexLowerLen_pos (h z : ℝ) : 0 < flexLowerLen h z := Real.sqrt_pos.mpr (by positivity)
theorem flexUpperLen_pos (h z : ℝ) : 0 < flexUpperLen h z := Real.sqrt_pos.mpr (by positivity)
private lemma sqrt4 : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
private lemma dc {x y : EuclideanSpace ℝ (Fin 3)} {d : ℝ} (h : dist x y = d) : dist y x = d :=
  (dist_comm y x).trans h
@[simp, grind =] theorem dist_flexA_flexB : dist flexA flexB = 2 := by
  rw [flexA_def, flexB_def, dist_vec3]; norm_num [sqrt4]
@[simp, grind =] theorem dist_flexB_flexC : dist flexB flexC = 2 := by
  rw [flexB_def, flexC_def, dist_vec3]; norm_num [sqrt4]
@[simp, grind =] theorem dist_flexC_flexD : dist flexC flexD = 2 := by
  rw [flexC_def, flexD_def, dist_vec3]; norm_num [sqrt4]
@[simp, grind =] theorem dist_flexD_flexA : dist flexD flexA = 2 := by
  rw [flexD_def, flexA_def, dist_vec3]; norm_num [sqrt4]
@[simp, grind =] theorem dist_flexA_flexE (h z : ℝ) : dist flexA (flexE h z) = flexLowerLen h z
  := by rw [flexA_def, flexE_def, flexLowerLen_def, dist_vec3]; congr 1; ring
@[simp, grind =] theorem dist_flexD_flexE (h z : ℝ) : dist flexD (flexE h z) = flexLowerLen h z
  := by rw [flexD_def, flexE_def, flexLowerLen_def, dist_vec3]; congr 1; ring
@[simp, grind =] theorem dist_flexA_flexF (h z : ℝ) : dist flexA (flexF h z) = flexLowerLen h z
  := by rw [flexA_def, flexF_def, flexLowerLen_def, dist_vec3]; congr 1; ring
@[simp, grind =] theorem dist_flexD_flexF (h z : ℝ) : dist flexD (flexF h z) = flexLowerLen h z
  := by rw [flexD_def, flexF_def, flexLowerLen_def, dist_vec3]; congr 1; ring
@[simp, grind =] theorem dist_flexB_flexE (h z : ℝ) : dist flexB (flexE h z) = flexUpperLen h z
  := by rw [flexB_def, flexE_def, flexUpperLen_def, dist_vec3]; congr 1; ring
@[simp, grind =] theorem dist_flexC_flexE (h z : ℝ) : dist flexC (flexE h z) = flexUpperLen h z
  := by rw [flexC_def, flexE_def, flexUpperLen_def, dist_vec3]; congr 1; ring
@[simp, grind =] theorem dist_flexB_flexF (h z : ℝ) : dist flexB (flexF h z) = flexUpperLen h z
  := by rw [flexB_def, flexF_def, flexUpperLen_def, dist_vec3]; congr 1; ring
@[simp, grind =] theorem dist_flexC_flexF (h z : ℝ) : dist flexC (flexF h z) = flexUpperLen h z
  := by rw [flexC_def, flexF_def, flexUpperLen_def, dist_vec3]; congr 1; ring
/-- First inverse coordinate formula recovering `z` from `l` and `L` (equations (1595–1598)). -/
theorem flex_z_eq_of_lengths (h z : ℝ) :
    z = (1 / 4 : ℝ) * (flexLowerLen h z ^ 2 - flexUpperLen h z ^ 2 + 4) := by
  rw [flexLowerLen_sq, flexUpperLen_sq]; ring
/-- Second inverse formula expressing `1 + h²` in factored Heron form (equations (1600–1603)). -/
theorem flex_one_add_sq_eq_of_lengths (h z : ℝ) : 1 + h ^ 2 =
    (1 / 16 : ℝ) * (flexLowerLen h z - flexUpperLen h z + 2) *
      (flexUpperLen h z + flexLowerLen h z + 2) * (flexUpperLen h z + flexLowerLen h z - 2) *
      (flexUpperLen h z - flexLowerLen h z + 2) := by
  rw [show (1 / 16 : ℝ) * (flexLowerLen h z - flexUpperLen h z + 2) *
        (flexUpperLen h z + flexLowerLen h z + 2) * (flexUpperLen h z + flexLowerLen h z - 2) *
        (flexUpperLen h z - flexLowerLen h z + 2) = (1 / 16 : ℝ) * (4 * flexLowerLen h z ^ 2 *
        flexUpperLen h z ^ 2 - (flexLowerLen h z ^ 2 + flexUpperLen h z ^ 2 - 4) ^ 2) by ring,
    flexLowerLen_sq, flexUpperLen_sq]; ring
private lemma flex_heron_prod (h z : ℝ) : (4 - (flexLowerLen h z - flexUpperLen h z) ^ 2) *
    ((flexUpperLen h z + flexLowerLen h z + 2) * (flexUpperLen h z + flexLowerLen h z - 2)) =
    16 * (1 + h ^ 2) := by linear_combination -16 * flex_one_add_sq_eq_of_lengths h z
/-- When `0 < h`, `1 < flexLowerLen h z`. -/
theorem one_lt_flexLowerLen {h : ℝ} (hh : 0 < h) (z : ℝ) : 1 < flexLowerLen h z :=
  Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hh, sq_nonneg z])
/-- When `0 < h`, `1 < flexUpperLen h z`. -/
theorem one_lt_flexUpperLen {h : ℝ} (hh : 0 < h) (z : ℝ) : 1 < flexUpperLen h z :=
  Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hh, sq_nonneg (2 - z)])
/-- Strict triangle inequality `2 < l + L` for `0 < h`. -/
theorem two_lt_flexLowerLen_add_flexUpperLen {h : ℝ} (hh : 0 < h) (z : ℝ) :
    2 < flexLowerLen h z + flexUpperLen h z := by
  linarith [one_lt_flexLowerLen hh z, one_lt_flexUpperLen hh z]
/-- Strict difference bound `|l - L| < 2` for `0 < h`. -/
theorem abs_flexLowerLen_sub_flexUpperLen_lt_two {h : ℝ} (hh : 0 < h) (z : ℝ) :
    |flexLowerLen h z - flexUpperLen h z| < 2 := by
  have h2 := two_lt_flexLowerLen_add_flexUpperLen hh z
  have hsum : 0 < (flexUpperLen h z + flexLowerLen h z + 2) *
      (flexUpperLen h z + flexLowerLen h z - 2) := mul_pos (by linarith) (by linarith)
  have hdiff : 0 < 4 - (flexLowerLen h z - flexUpperLen h z) ^ 2 := by
    nlinarith [sq_nonneg h, flex_heron_prod h z]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-! ### 2. Outward Face Normals, Non-Collinearity, and Seven Planar Half-Angle Tangents -/

private lemma flexFaces_normals (h z : ℝ) :
    triangleNormal flexB flexC (flexE h z) = vec3 0 (2 - z) h ∧
      triangleNormal flexA flexB (flexE h z) = vec3 (-h) 1 0 ∧
      triangleNormal flexD flexA (flexE h z) = vec3 0 z (-h) ∧
      triangleNormal flexC flexD (flexE h z) = vec3 h 1 0 ∧
      triangleNormal flexC flexB (flexF h z) = vec3 0 (z - 2) h ∧
      triangleNormal flexB flexA (flexF h z) = vec3 (-h) (-1) 0 ∧
      triangleNormal flexA flexD (flexF h z) = vec3 0 (-z) (-h) ∧
      triangleNormal flexD flexC (flexF h z) = vec3 h (-1) 0 := by
  simp only [flexA_def, flexB_def, flexC_def, flexD_def, flexE_def, flexF_def,
    triangleNormal_vec3, vec3_inj]
  repeat' constructor <;> (ring_nf; trivial)
/-- Consistent anti-clockwise exterior orientation of all eight triangular faces around
`flexCenter = (1, 0, 1)` for `0 < h` and all `z : ℝ` (line 1439). -/
theorem flexFaces_outward_oriented {h : ℝ} (hh : 0 < h) (z : ℝ) :
    0 < ⟪triangleNormal flexA flexB (flexE h z), flexA - flexCenter⟫_ℝ ∧
      0 < ⟪triangleNormal flexB flexC (flexE h z), flexB - flexCenter⟫_ℝ ∧
      0 < ⟪triangleNormal flexC flexD (flexE h z), flexC - flexCenter⟫_ℝ ∧
      0 < ⟪triangleNormal flexD flexA (flexE h z), flexD - flexCenter⟫_ℝ ∧
      0 < ⟪triangleNormal flexB flexA (flexF h z), flexB - flexCenter⟫_ℝ ∧
      0 < ⟪triangleNormal flexC flexB (flexF h z), flexC - flexCenter⟫_ℝ ∧
      0 < ⟪triangleNormal flexD flexC (flexF h z), flexD - flexCenter⟫_ℝ ∧
      0 < ⟪triangleNormal flexA flexD (flexF h z), flexA - flexCenter⟫_ℝ := by
  obtain ⟨hBCE, hABE, hADE, hCDE, hBCF, hABF, hADF, hCDF⟩ := flexFaces_normals h z
  rw [hABE, hBCE, hCDE, hADE, hABF, hBCF, hCDF, hADF,
    flexA_def, flexB_def, flexC_def, flexD_def, flexCenter_def]
  simp only [vec3_sub, inner_vec3]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩
private lemma nc_of_norm {P Q R : EuclideanSpace ℝ (Fin 3)} {x y w : ℝ}
    (hN : triangleNormal P Q R = vec3 x y w) (hpos : 0 < x ^ 2 + y ^ 2 + w ^ 2) :
    ¬Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← triangleNormal_ne_zero_iff, hN, Ne, vec3_eq_zero_iff]
  rintro ⟨rfl, rfl, rfl⟩; norm_num at hpos
private lemma nc_ab {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ¬Collinear ℝ ({B, A, C} : Set (EuclideanSpace ℝ (Fin 3))) := by rwa [Set.insert_comm B A {C}]
private lemma nc_cab {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ¬Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rwa [show ({C, A, B} : Set (EuclideanSpace ℝ (Fin 3))) = {A, B, C} from by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
private lemma nc_bca {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ¬Collinear ℝ ({B, C, A} : Set (EuclideanSpace ℝ (Fin 3))) := nc_cab (nc_cab h)
/-- Non-collinearity of all eight triangular faces whenever `0 < h`. -/
theorem flexFaces_not_collinear {h : ℝ} (hh : 0 < h) (z : ℝ) :
    ¬Collinear ℝ ({flexA, flexD, flexE h z} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬Collinear ℝ ({flexB, flexC, flexE h z} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬Collinear ℝ ({flexA, flexB, flexE h z} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬Collinear ℝ ({flexC, flexD, flexE h z} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬Collinear ℝ ({flexA, flexD, flexF h z} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬Collinear ℝ ({flexC, flexB, flexF h z} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬Collinear ℝ ({flexB, flexA, flexF h z} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬Collinear ℝ ({flexD, flexC, flexF h z} : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨hBCE, hABE, hADE, hCDE, hBCF, hABF, hADF, hCDF⟩ := flexFaces_normals h z
  have hp : 0 < h ^ 2 := sq_pos_of_pos hh
  exact ⟨nc_ab (nc_of_norm hADE (by nlinarith [sq_nonneg z])), nc_of_norm hBCE (by positivity),
    nc_of_norm hABE (by positivity), nc_of_norm hCDE (by positivity),
    nc_of_norm hADF (by nlinarith [sq_nonneg z]), nc_of_norm hBCF (by positivity),
    nc_of_norm hABF (by positivity), nc_of_norm hCDF (by positivity)⟩
private lemma tan_half_sq_iso_apex {P Q R : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hs : 1 < s)
    (hnc : ¬Collinear ℝ ({R, P, Q} : Set (EuclideanSpace ℝ (Fin 3))))
    (hPR : dist P R = s) (hQR : dist Q R = s) (hPQ : dist P Q = 2) :
    Real.tan (∠ P R Q / 2) ^ 2 = 1 / (s ^ 2 - 1) := by
  rw [tan_half_angle_sq_eq_side_lengths hnc, dist_comm R P, dist_comm R Q, hPR, hQR, hPQ,
    sub_self, zero_pow two_ne_zero, sub_zero, show (s + s) ^ 2 - 2 ^ 2 = 4 * (s ^ 2 - 1) by ring]
  norm_num; field_simp [(by nlinarith : s ^ 2 - 1 ≠ 0)]
private lemma tan_half_sq_iso_base {P Q R : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hs : 1 < s)
    (hnc : ¬Collinear ℝ ({Q, P, R} : Set (EuclideanSpace ℝ (Fin 3))))
    (hPQ : dist P Q = 2) (hPR : dist P R = s) (hQR : dist Q R = s) :
    Real.tan (∠ P Q R / 2) ^ 2 = (s - 1) / (s + 1) := by
  rw [tan_half_angle_sq_eq_side_lengths hnc, dist_comm Q P, hPQ, hPR, hQR]
  field_simp [(by linarith : s + 1 ≠ 0), (by linarith : (2 + s) ^ 2 - s ^ 2 ≠ 0)]; ring
/-- Half-angle tangent squared `tan²(α/2) = 1 / (l² - 1)` at summit `E` in `ADE` (eq. (1607)). -/
theorem tan_half_angle_flexA_flexE_flexD_sq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.tan (∠ flexA (flexE h z) flexD / 2) ^ 2 = 1 / (flexLowerLen h z ^ 2 - 1) :=
  tan_half_sq_iso_apex (one_lt_flexLowerLen hh z) (nc_cab (flexFaces_not_collinear hh z).1)
    (dist_flexA_flexE h z) (dist_flexD_flexE h z) (dc dist_flexD_flexA)
/-- Half-angle tangent squared `tan²(a/2) = (l - 1) / (l + 1)` at `A` in `ADE` (eq. (1609)). -/
theorem tan_half_angle_flexD_flexA_flexE_sq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.tan (∠ flexD flexA (flexE h z) / 2) ^ 2 =
      (flexLowerLen h z - 1) / (flexLowerLen h z + 1) :=
  tan_half_sq_iso_base (one_lt_flexLowerLen hh z) (flexFaces_not_collinear hh z).1
    dist_flexD_flexA (dist_flexD_flexE h z) (dist_flexA_flexE h z)
/-- Half-angle tangent squared `tan²(β/2) = 1 / (L² - 1)` at summit `E` in `BCE` (eq. (1611)). -/
theorem tan_half_angle_flexB_flexE_flexC_sq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.tan (∠ flexB (flexE h z) flexC / 2) ^ 2 = 1 / (flexUpperLen h z ^ 2 - 1) :=
  tan_half_sq_iso_apex (one_lt_flexUpperLen hh z) (nc_cab (flexFaces_not_collinear hh z).2.1)
    (dist_flexB_flexE h z) (dist_flexC_flexE h z) dist_flexB_flexC
/-- Half-angle tangent squared `tan²(b/2) = (L - 1) / (L + 1)` at `B` in `BCE` (eq. (1613)). -/
theorem tan_half_angle_flexC_flexB_flexE_sq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.tan (∠ flexC flexB (flexE h z) / 2) ^ 2 =
      (flexUpperLen h z - 1) / (flexUpperLen h z + 1) :=
  tan_half_sq_iso_base (one_lt_flexUpperLen hh z) (flexFaces_not_collinear hh z).2.1
    (dc dist_flexB_flexC) (dist_flexC_flexE h z) (dist_flexB_flexE h z)
/-- Half-angle tangent squared `tan²(γ/2)` at summit `E` in side triangle `ABE` (eq. (1617)). -/
theorem tan_half_angle_flexA_flexE_flexB_sq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.tan (∠ flexA (flexE h z) flexB / 2) ^ 2 =
      (4 - (flexLowerLen h z - flexUpperLen h z) ^ 2) /
        ((flexLowerLen h z + flexUpperLen h z) ^ 2 - 4) := by
  rw [tan_half_angle_sq_eq_side_lengths (nc_cab (flexFaces_not_collinear hh z).2.2.1),
    dist_comm (flexE h z) flexA, dist_comm (flexE h z) flexB,
    dist_flexA_flexE, dist_flexB_flexE, dist_flexA_flexB]; norm_num
/-- Half-angle tangent squared `tan²(φ/2)` at `A` in side triangle `ABE` (eq. (1620)). -/
theorem tan_half_angle_flexB_flexA_flexE_sq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.tan (∠ flexB flexA (flexE h z) / 2) ^ 2 =
      (flexUpperLen h z ^ 2 - (flexLowerLen h z - 2) ^ 2) /
        ((flexLowerLen h z + 2) ^ 2 - flexUpperLen h z ^ 2) := by
  rw [tan_half_angle_sq_eq_side_lengths (flexFaces_not_collinear hh z).2.2.1, dist_flexA_flexB,
    dist_flexA_flexE, dist_flexB_flexE]; congr 1 <;> ring
/-- Half-angle tangent squared `tan²(ϕ/2)` at `B` in side triangle `ABE` (eq. (1623)). -/
theorem tan_half_angle_flexA_flexB_flexE_sq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.tan (∠ flexA flexB (flexE h z) / 2) ^ 2 =
      (flexLowerLen h z ^ 2 - (flexUpperLen h z - 2) ^ 2) /
        ((flexUpperLen h z + 2) ^ 2 - flexLowerLen h z ^ 2) := by
  rw [tan_half_angle_sq_eq_side_lengths (nc_ab (flexFaces_not_collinear hh z).2.2.1),
    dist_comm flexB flexA, dist_flexA_flexB, dist_flexB_flexE, dist_flexA_flexE]; congr 1 <;> ring
/-- Side-triangle law of half-tangents in `ABE` (equations (1629–1631)). -/
theorem sum_tan_half_flexSide_eq_one {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.tan (∠ flexA (flexE h z) flexB / 2) * Real.tan (∠ flexB flexA (flexE h z) / 2) +
      Real.tan (∠ flexB flexA (flexE h z) / 2) * Real.tan (∠ flexA flexB (flexE h z) / 2) +
      Real.tan (∠ flexA flexB (flexE h z) / 2) *
        Real.tan (∠ flexA (flexE h z) flexB / 2) = 1 := by
  have hlaw := sum_tan_half_triangle_angles_eq_one (flexFaces_not_collinear hh z).2.2.1
  rw [EuclideanGeometry.angle_comm (flexE h z) flexA flexB,
    EuclideanGeometry.angle_comm flexB (flexE h z) flexA] at hlaw; linarith

/-! ### 3. Twelve-Edge Convex/Concave Regimes and All Five Dihedral Angles -/

/-- First shared-edge endpoint `P(e)` on the 3D flexible double pyramid for `e : Fin 12`. -/
def flexEdgeP (h z : ℝ) : Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 | 6 => flexB | 1 | 11 => flexD | 2 | 10 => flexA | 3 | 7 => flexC
  | 4 | 5 | 8 | 9 => flexE h z
theorem flexEdgeP_def (h z : ℝ) (e : Fin 12) : flexEdgeP h z e = match e with
  | 0 | 6 => flexB | 1 | 11 => flexD | 2 | 10 => flexA | 3 | 7 => flexC
  | 4 | 5 | 8 | 9 => flexE h z := by rfl
/-- Second shared-edge endpoint `Q(e)` for `e : Fin 12`. -/
def flexEdgeQ (h z : ℝ) : Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 | 5 => flexC | 1 | 8 => flexA | 2 | 4 => flexB | 3 | 9 => flexD
  | 6 | 7 | 10 | 11 => flexF h z
theorem flexEdgeQ_def (h z : ℝ) (e : Fin 12) : flexEdgeQ h z e = match e with
  | 0 | 5 => flexC | 1 | 8 => flexA | 2 | 4 => flexB | 3 | 9 => flexD
  | 6 | 7 | 10 | 11 => flexF h z := by rfl
/-- Opposite vertex `R(e)` in the source triangle `(P(e), Q(e), R(e))` dual to `cubeSrc e`. -/
def flexEdgeR (h z : ℝ) : Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 | 1 | 2 | 3 => flexE h z | 4 | 6 => flexC | 5 | 7 => flexD
  | 8 | 10 => flexB | 9 | 11 => flexA
theorem flexEdgeR_def (h z : ℝ) (e : Fin 12) : flexEdgeR h z e = match e with
  | 0 | 1 | 2 | 3 => flexE h z | 4 | 6 => flexC | 5 | 7 => flexD
  | 8 | 10 => flexB | 9 | 11 => flexA := by rfl
/-- Opposite vertex `S(e)` in the target triangle `(Q(e), P(e), S(e))` dual to `cubeTgt e`. -/
def flexEdgeS (h z : ℝ) : Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 | 1 | 2 | 3 => flexF h z | 4 | 6 => flexA | 5 | 7 => flexB
  | 8 | 10 => flexD | 9 | 11 => flexC
theorem flexEdgeS_def (h z : ℝ) (e : Fin 12) : flexEdgeS h z e = match e with
  | 0 | 1 | 2 | 3 => flexF h z | 4 | 6 => flexA | 5 | 7 => flexB
  | 8 | 10 => flexD | 9 | 11 => flexC := by rfl
/-- Exact triple product across upper base edge `BC`: `4 * h * (2 - z)` (line 1439). -/
theorem dihedralTripleProduct_flexBC (h z : ℝ) :
    dihedralTripleProduct flexB flexC (flexE h z) (flexF h z) = 4 * h * (2 - z) := by
  obtain ⟨hBCE, _, _, _, hBCF, _, _, _⟩ := flexFaces_normals h z
  rw [dihedralTripleProduct_def, hBCE, hBCF, flexC_def, flexB_def, vec3_sub, cross3_vec3,
    inner_vec3]; ring
/-- Exact triple product across lower base edge `AD`: `4 * h * z` (line 1439). -/
theorem dihedralTripleProduct_flexAD (h z : ℝ) :
    dihedralTripleProduct flexD flexA (flexE h z) (flexF h z) = 4 * h * z := by
  obtain ⟨_, _, hADE, _, _, _, hADF, _⟩ := flexFaces_normals h z
  rw [dihedralTripleProduct_def, hADE, hADF, flexA_def, flexD_def, vec3_sub, cross3_vec3,
    inner_vec3]; ring
private lemma mul_pos_trichotomy {a u : ℝ} (ha : 0 < a) :
    (0 < a * u ↔ 0 < u) ∧ (a * u = 0 ↔ u = 0) ∧ (a * u < 0 ↔ u < 0) :=
  ⟨⟨fun h ↦ (mul_pos_iff_of_pos_left ha).mp h, mul_pos ha⟩,
   ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left ha.ne', fun h ↦ by rw [h, mul_zero]⟩,
   ⟨fun h ↦ by nlinarith, mul_neg_of_pos_of_neg ha⟩⟩
/-- Convex/coplanar/concave trichotomy on upper edge `BC` for `0 < h` (line 1439). -/
theorem dihedralTripleProduct_flexBC_signs {h : ℝ} (hh : 0 < h) (z : ℝ) :
    (0 < dihedralTripleProduct flexB flexC (flexE h z) (flexF h z) ↔ z < 2) ∧
      (dihedralTripleProduct flexB flexC (flexE h z) (flexF h z) = 0 ↔ z = 2) ∧
      (dihedralTripleProduct flexB flexC (flexE h z) (flexF h z) < 0 ↔ 2 < z) := by
  rw [dihedralTripleProduct_flexBC]
  have t := mul_pos_trichotomy (show 0 < 4 * h by positivity) (u := 2 - z)
  exact ⟨t.1.trans sub_pos, t.2.1.trans sub_eq_zero |>.trans eq_comm, t.2.2.trans sub_neg⟩
/-- Convex/coplanar/concave trichotomy on lower edge `AD` for `0 < h` (line 1439). -/
theorem dihedralTripleProduct_flexAD_signs {h : ℝ} (hh : 0 < h) (z : ℝ) :
    (0 < dihedralTripleProduct flexD flexA (flexE h z) (flexF h z) ↔ 0 < z) ∧
      (dihedralTripleProduct flexD flexA (flexE h z) (flexF h z) = 0 ↔ z = 0) ∧
      (dihedralTripleProduct flexD flexA (flexE h z) (flexF h z) < 0 ↔ z < 0) := by
  rw [dihedralTripleProduct_flexAD]; exact mul_pos_trichotomy (by positivity)
/-- Every edge other than `BC` (`e = 0`) and `AD` (`e = 1`) is strictly convex for all `0 < h` and
`z : ℝ`. -/
theorem dihedralTripleProduct_flexOtherEdges_pos {h : ℝ} (hh : 0 < h) (z : ℝ)
    (e : Fin 12) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    0 < dihedralTripleProduct (flexEdgeP h z e) (flexEdgeQ h z e)
      (flexEdgeR h z e) (flexEdgeS h z e) := by
  fin_cases e
  · exact absurd rfl he0
  · exact absurd rfl he1
  all_goals
    dsimp only [flexEdgeP, flexEdgeQ, flexEdgeR, flexEdgeS]; rw [dihedralTripleProduct_def]
    simp only [flexA_def, flexB_def, flexC_def, flexD_def, flexE_def, flexF_def,
      triangleNormal_vec3, vec3_sub, cross3_vec3, inner_vec3]
    nlinarith [sq_pos_of_pos hh, sq_nonneg z, sq_nonneg (2 - z)]
/-- All twelve edges have nonnegative triple product iff `z ∈ [0, 2]` (line 1439). -/
theorem flexAllEdges_convex_iff_mem_Icc {h : ℝ} (hh : 0 < h) (z : ℝ) :
    (∀ e : Fin 12, 0 ≤ dihedralTripleProduct (flexEdgeP h z e) (flexEdgeQ h z e)
        (flexEdgeR h z e) (flexEdgeS h z e)) ↔ z ∈ Set.Icc 0 2 := by
  refine ⟨fun hall ↦ ?_, fun ⟨hz0, hz2⟩ e ↦ ?_⟩
  · have h0 := hall 0; have h1 := hall 1
    dsimp only [flexEdgeP, flexEdgeQ, flexEdgeR, flexEdgeS] at h0 h1
    rw [dihedralTripleProduct_flexBC] at h0; rw [dihedralTripleProduct_flexAD] at h1
    exact ⟨by nlinarith, by nlinarith⟩
  · fin_cases e
    · rw [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def,
        dihedralTripleProduct_flexBC]; nlinarith
    · rw [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def,
        dihedralTripleProduct_flexAD]; nlinarith
    all_goals exact (dihedralTripleProduct_flexOtherEdges_pos hh z _ (by decide) (by decide)).le
private lemma half_unsigned_mem_Icc (P Q R S : EuclideanSpace ℝ (Fin 3)) :
    unsignedDihedralAngle P Q R S / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [Real.pi_pos, unsignedDihedralAngle_nonneg P Q R S],
   by linarith [unsignedDihedralAngle_le_pi P Q R S]⟩
private lemma cos_sin_half_signedDihedralAngle_of_symm {P Q R S : EuclideanSpace ℝ (Fin 3)}
    {h u d : ℝ} (hh : 0 < h) (hd : d = h ^ 2 + u ^ 2) (hn1 : ‖triangleNormal P Q R‖ ^ 2 = d)
    (hn2 : ‖triangleNormal Q P S‖ ^ 2 = d)
    (hin : ⟪triangleNormal P Q R, triangleNormal Q P S⟫_ℝ = h ^ 2 - u ^ 2)
    (hT : dihedralTripleProduct P Q R S = 4 * h * u) :
    Real.cos (signedDihedralAngle P Q R S / 2) = h / Real.sqrt d ∧
      Real.sin (signedDihedralAngle P Q R S / 2) = u / Real.sqrt d := by
  have hd_pos : 0 < d := by rw [hd]; nlinarith [sq_pos_of_pos hh, sq_nonneg u]
  have hn_mul : ‖triangleNormal P Q R‖ * ‖triangleNormal Q P S‖ = d := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (triangleNormal Q P S)),
      hn1, hn2, Real.mul_self_sqrt hd_pos.le]
  set θ := unsignedDihedralAngle P Q R S
  have hcos_u : Real.cos θ = (h ^ 2 - u ^ 2) / d := by rw [cos_unsignedDihedralAngle, hin, hn_mul]
  have hcos2 : 2 * Real.cos (θ / 2) ^ 2 = 1 + (h ^ 2 - u ^ 2) / d := by
    have hc := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hc; linarith
  have hcos_half : Real.cos (θ / 2) = h / Real.sqrt d := by
    rw [← Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc (half_unsigned_mem_Icc P Q R S)),
      show Real.cos (θ / 2) ^ 2 = (h / Real.sqrt d) ^ 2 by
        rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne'] at hcos2 ⊢; linarith,
      Real.sqrt_sq (by positivity)]
  have hsin_half : Real.sin (θ / 2) = |u| / Real.sqrt d := by
    rw [← Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (unsignedDihedralAngle_nonneg P Q R S) zero_le_two)
        (by linarith [Real.pi_pos, unsignedDihedralAngle_le_pi P Q R S])),
      show Real.sin (θ / 2) ^ 2 = (|u| / Real.sqrt d) ^ 2 by
        rw [div_pow, sq_abs, Real.sq_sqrt hd_pos.le, Real.sin_sq]
        field_simp [hd_pos.ne'] at hcos2 ⊢; linarith, Real.sqrt_sq (by positivity)]
  rw [signedDihedralAngle_def, hT]; split_ifs with hTu
  · rw [hcos_half, hsin_half, abs_of_nonneg (by nlinarith)]; exact ⟨rfl, rfl⟩
  · rw [neg_div, Real.cos_neg, Real.sin_neg, hcos_half, hsin_half,
      abs_of_neg (by nlinarith : u < 0), neg_div]; exact ⟨rfl, by ring⟩
/-- Half-angle cosine and sine across `BC` for all `0 < h, z : ℝ` (equations (1702–1708)). -/
theorem cos_sin_half_signedDihedralAngle_BC {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.cos (signedDihedralAngle flexB flexC (flexE h z) (flexF h z) / 2) =
        h / Real.sqrt (flexUpperLen h z ^ 2 - 1) ∧
      Real.sin (signedDihedralAngle flexB flexC (flexE h z) (flexF h z) / 2) =
        (2 - z) / Real.sqrt (flexUpperLen h z ^ 2 - 1) := by
  obtain ⟨hBCE, _, _, _, hBCF, _, _, _⟩ := flexFaces_normals h z
  exact cos_sin_half_signedDihedralAngle_of_symm hh (by rw [flexUpperLen_sq]; ring)
    (by rw [hBCE, norm_sq_vec3, flexUpperLen_sq]; ring)
    (by rw [hBCF, norm_sq_vec3, flexUpperLen_sq]; ring)
    (by rw [hBCE, hBCF, inner_vec3]; ring) (dihedralTripleProduct_flexBC h z)
/-- Half-angle cosine and sine across `AD` for all `0 < h, z : ℝ` (equations (1709–1714)). -/
theorem cos_sin_half_signedDihedralAngle_AD {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.cos (signedDihedralAngle flexD flexA (flexE h z) (flexF h z) / 2) =
        h / Real.sqrt (flexLowerLen h z ^ 2 - 1) ∧
      Real.sin (signedDihedralAngle flexD flexA (flexE h z) (flexF h z) / 2) =
        z / Real.sqrt (flexLowerLen h z ^ 2 - 1) := by
  obtain ⟨_, _, hADE, _, _, _, hADF, _⟩ := flexFaces_normals h z
  exact cos_sin_half_signedDihedralAngle_of_symm hh (by rw [flexLowerLen_sq]; ring)
    (by rw [hADE, norm_sq_vec3, flexLowerLen_sq]; ring)
    (by rw [hADF, norm_sq_vec3, flexLowerLen_sq]; ring)
    (by rw [hADE, hADF, inner_vec3]; ring) (dihedralTripleProduct_flexAD h z)
/-- Half-angle cosine and sine across `AB` for all `0 < h, z : ℝ` (equations (1720–1725)). -/
theorem cos_sin_half_signedDihedralAngle_AB {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Real.cos (signedDihedralAngle flexA flexB (flexE h z) (flexF h z) / 2) =
        h / Real.sqrt (1 + h ^ 2) ∧
      Real.sin (signedDihedralAngle flexA flexB (flexE h z) (flexF h z) / 2) =
        1 / Real.sqrt (1 + h ^ 2) := by
  obtain ⟨_, hABE, _, _, _, hABF, _, _⟩ := flexFaces_normals h z
  exact cos_sin_half_signedDihedralAngle_of_symm hh (by ring)
    (by rw [hABE, norm_sq_vec3]; ring) (by rw [hABF, norm_sq_vec3]; ring)
    (by rw [hABE, hABF, inner_vec3]; ring)
    (by rw [dihedralTripleProduct_def, hABE, hABF, flexB_def, flexA_def, vec3_sub,
      cross3_vec3, inner_vec3]; ring)
private lemma cos_dihedral_eq_of_vec3 {P Q R S : EuclideanSpace ℝ (Fin 3)} {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h1 : triangleNormal P Q R = vec3 x₁ y₁ z₁) (h2 : triangleNormal Q P S = vec3 x₂ y₂ z₂) :
    Real.cos (signedDihedralAngle P Q R S) = (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) /
      (Real.sqrt (x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2)) := by
  rw [cos_signedDihedralAngle, h1, h2, inner_vec3, norm_vec3, norm_vec3]
/-- Dihedral cosine across lower lateral edge `AE` (equations (1729–1732)). -/
theorem cos_signedDihedralAngle_AE {h : ℝ} (_hh : 0 < h) (z : ℝ) :
    Real.cos (signedDihedralAngle flexA (flexE h z) flexD flexB) =
      z / (Real.sqrt (1 + h ^ 2) * Real.sqrt (flexLowerLen h z ^ 2 - 1)) := by
  obtain ⟨_, hABE, hADE, _, _, _, _, _⟩ := flexFaces_normals h z
  rw [cos_dihedral_eq_of_vec3 ((triangleNormal_perm_BCA _ _ _).trans hADE)
    ((triangleNormal_perm_CAB _ _ _).trans hABE), flexLowerLen_sq, mul_comm (Real.sqrt _)]
  congr 1; · ring
  · congr 1 <;> congr 1 <;> ring
/-- Dihedral cosine across upper lateral edge `BE` (equations (1734–1737)). -/
theorem cos_signedDihedralAngle_BE {h : ℝ} (_hh : 0 < h) (z : ℝ) :
    Real.cos (signedDihedralAngle flexB (flexE h z) flexA flexC) =
      (2 - z) / (Real.sqrt (1 + h ^ 2) * Real.sqrt (flexUpperLen h z ^ 2 - 1)) := by
  obtain ⟨hBCE, hABE, _, _, _, _, _, _⟩ := flexFaces_normals h z
  rw [cos_dihedral_eq_of_vec3 ((triangleNormal_perm_BCA _ _ _).trans hABE)
    ((triangleNormal_perm_CAB _ _ _).trans hBCE), flexUpperLen_sq]
  congr 1; · ring
  · congr 1 <;> congr 1 <;> ring

/-! ### 4. Closed-Form Couplings, Vanishing of `loopPolynomial`, and Dihedral-Sign Sensitivity -/

/-- Genuine 3D `edgeGeometricCoupling` edge-weight assignment on `cubeGraph` at `(h, z)`. -/
noncomputable def flexDoublePyramidEdgeWeight (h z : ℝ) (e : E(cubeGraph)) : ℂ :=
  edgeGeometricCoupling (flexEdgeP h z e.1) (flexEdgeQ h z e.1)
    (flexEdgeR h z e.1) (flexEdgeS h z e.1)
theorem flexDoublePyramidEdgeWeight_def (h z : ℝ) (e : E(cubeGraph)) :
    flexDoublePyramidEdgeWeight h z e = edgeGeometricCoupling (flexEdgeP h z e.1)
      (flexEdgeQ h z e.1) (flexEdgeR h z e.1) (flexEdgeS h z e.1) := by rfl
@[simp, grind =] theorem flexDoublePyramidEdgeWeight_apply (h z : ℝ) (e : Fin 12)
    (he : e ∈ E(cubeGraph)) : flexDoublePyramidEdgeWeight h z ⟨e, he⟩ =
      edgeGeometricCoupling (flexEdgeP h z e) (flexEdgeQ h z e)
        (flexEdgeR h z e) (flexEdgeS h z e) := by rfl
/-- Upper base-edge coupling `Yu(h, z)` across `BC`. -/
noncomputable def flexYu (h z : ℝ) : ℂ :=
  edgeGeometricCoupling flexB flexC (flexE h z) (flexF h z)
theorem flexYu_def (h z : ℝ) :
    flexYu h z = edgeGeometricCoupling flexB flexC (flexE h z) (flexF h z) := by rfl
/-- Lower base-edge coupling `Yd(h, z)` across `AD`. -/
noncomputable def flexYd (h z : ℝ) : ℂ :=
  edgeGeometricCoupling flexD flexA (flexE h z) (flexF h z)
theorem flexYd_def (h z : ℝ) :
    flexYd h z = edgeGeometricCoupling flexD flexA (flexE h z) (flexF h z) := by rfl
/-- Side base-edge coupling `Ys(h, z)` across `AB`. -/
noncomputable def flexYs (h z : ℝ) : ℂ :=
  edgeGeometricCoupling flexA flexB (flexE h z) (flexF h z)
theorem flexYs_def (h z : ℝ) :
    flexYs h z = edgeGeometricCoupling flexA flexB (flexE h z) (flexF h z) := by rfl
/-- Upper lateral-edge coupling `Ysu(h, z)` across `BE`. -/
noncomputable def flexYsu (h z : ℝ) : ℂ := edgeGeometricCoupling (flexE h z) flexB flexC flexA
theorem flexYsu_def (h z : ℝ) :
    flexYsu h z = edgeGeometricCoupling (flexE h z) flexB flexC flexA := by rfl
/-- Lower lateral-edge coupling `Ysd(h, z)` across `AE`. -/
noncomputable def flexYsd (h z : ℝ) : ℂ := edgeGeometricCoupling (flexE h z) flexA flexB flexD
theorem flexYsd_def (h z : ℝ) :
    flexYsd h z = edgeGeometricCoupling (flexE h z) flexA flexB flexD := by rfl
private lemma angle_eq_of_dists {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h1 : dist X₁ Y₁ = a) (h2 : dist Z₁ Y₁ = b) (h3 : dist X₁ Z₁ = c)
    (h4 : dist X₂ Y₂ = a) (h5 : dist Z₂ Y₂ = b) (h6 : dist X₂ Z₂ = c) :
    ∠ X₁ Y₁ Z₁ = ∠ X₂ Y₂ Z₂ := by
  have hc1 := EuclideanGeometry.law_cos X₁ Y₁ Z₁; have hc2 := EuclideanGeometry.law_cos X₂ Y₂ Z₂
  rw [h1, h2, h3] at hc1; rw [h4, h5, h6] at hc2
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    (mul_left_cancel₀ (show 2 * a * b ≠ 0 by positivity) (by linarith))
private lemma edge_eq_of_angles {P Q R S P₀ Q₀ R₀ S₀ : EuclideanSpace ℝ (Fin 3)}
    (hTp : 0 ≤ dihedralTripleProduct P Q R S) (hT0 : 0 ≤ dihedralTripleProduct P₀ Q₀ R₀ S₀)
    (hcos : Real.cos (signedDihedralAngle P Q R S) = Real.cos (signedDihedralAngle P₀ Q₀ R₀ S₀))
    (hsw : (∠ P R Q = ∠ P₀ R₀ Q₀ ∧ ∠ Q S P = ∠ Q₀ S₀ P₀) ∨
      (∠ P R Q = ∠ Q₀ S₀ P₀ ∧ ∠ Q S P = ∠ P₀ R₀ Q₀)) :
    edgeGeometricCoupling P Q R S = edgeGeometricCoupling P₀ Q₀ R₀ S₀ := by
  have hsig : signedDihedralAngle P Q R S = signedDihedralAngle P₀ Q₀ R₀ S₀ := by
    rw [signedDihedralAngle_of_nonneg hTp, signedDihedralAngle_of_nonneg hT0] at hcos ⊢
    exact Real.injOn_cos
      ⟨unsignedDihedralAngle_nonneg _ _ _ _, unsignedDihedralAngle_le_pi _ _ _ _⟩
      ⟨unsignedDihedralAngle_nonneg _ _ _ _, unsignedDihedralAngle_le_pi _ _ _ _⟩ hcos
  rw [edgeGeometricCoupling_def, edgeGeometricCoupling_def, hsig]
  rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, geometricCoupling_swap_angles]
private lemma ang_eq_symm {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h1 : dist X₁ Y₁ = a) (h2 : dist Z₁ Y₁ = b) (h3 : dist X₁ Z₁ = c)
    (h4 : dist X₂ Y₂ = a) (h5 : dist Z₂ Y₂ = b) (h6 : dist X₂ Z₂ = c) :
    ∠ X₁ Y₁ Z₁ = ∠ Z₂ Y₂ X₂ :=
  (angle_eq_of_dists ha hb h1 h2 h3 h4 h5 h6).trans (EuclideanGeometry.angle_comm _ _ _)
/-- Mirror and base-square symmetries equate the 12 genuine 3D `edgeGeometricCoupling`s of
`flexDoublePyramidEdgeWeight h z` with `cubeEdgeWeight (flexYu h z) (flexYd h z) (flexYs h z)
(flexYsu h z) (flexYsd h z)` for all `0 < h` and `z : ℝ`. -/
theorem flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight {h : ℝ} (hh : 0 < h) (z : ℝ)
    (e : E(cubeGraph)) : flexDoublePyramidEdgeWeight h z e =
      cubeEdgeWeight (flexYu h z) (flexYd h z) (flexYs h z) (flexYsu h z) (flexYsd h z) e.1 := by
  rcases e with ⟨e, he⟩; have hl := flexLowerLen_pos h z; have hL := flexUpperLen_pos h z
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  obtain ⟨hBCE, hABE, hADE, hCDE, hBCF, hABF, hADF, hCDF⟩ := flexFaces_normals h z
  have hT (k : Fin 12) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :=
    (dihedralTripleProduct_flexOtherEdges_pos hh z k hk0 hk1).le
  have hT4 : 0 ≤ dihedralTripleProduct (flexE h z) flexB flexC flexA := by
    simpa [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def] using
      hT 4 (by decide) (by decide)
  have hT8 : 0 ≤ dihedralTripleProduct (flexE h z) flexA flexB flexD := by
    simpa [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def] using
      hT 8 (by decide) (by decide)
  have hAB := cos_dihedral_eq_of_vec3 hABE hABF
  have hBE := cos_dihedral_eq_of_vec3 ((triangleNormal_perm_CAB _ _ _).trans hBCE)
    ((triangleNormal_perm_BCA _ _ _).trans hABE)
  have hAE := cos_dihedral_eq_of_vec3 ((triangleNormal_perm_CAB _ _ _).trans hABE)
    ((triangleNormal_perm_BCA _ _ _).trans hADE)
  have dAB := dist_flexA_flexB; have dBC := dist_flexB_flexC
  have dCD := dist_flexC_flexD; have dDA := dist_flexD_flexA
  have dCE := dist_flexC_flexE h z; have dDE := dist_flexD_flexE h z
  have dAE := dist_flexA_flexE h z; have dBE := dist_flexB_flexE h z
  have dCF := dist_flexC_flexF h z; have dDF := dist_flexD_flexF h z
  have dAF := dist_flexA_flexF h z; have dBF := dist_flexB_flexF h z
  fin_cases e <;> simp only [flexDoublePyramidEdgeWeight_apply, flexEdgeP_def, flexEdgeQ_def,
    flexEdgeR_def, flexEdgeS_def, cubeEdgeWeight_def]
  · rw [flexYu_def]
  · rw [flexYd_def]
  · rw [flexYs_def]
  · rw [flexYs_def]; exact edge_eq_of_angles (hT 3 (by decide) (by decide))
      (hT 2 (by decide) (by decide)) (by rw [cos_dihedral_eq_of_vec3 hCDE hCDF, hAB]; ring_nf)
      (.inl ⟨ang_eq_symm hL hl dCE dDE dCD dBE dAE (dc dAB),
        ang_eq_symm hl hL dDF dCF (dc dCD) dAF dBF dAB⟩)
  · rw [flexYsu_def]
  · rw [flexYsu_def]; exact edge_eq_of_angles (hT 5 (by decide) (by decide)) hT4
      (by rw [cos_dihedral_eq_of_vec3 ((triangleNormal_perm_CAB _ _ _).trans hCDE)
        ((triangleNormal_perm_BCA _ _ _).trans hBCE), hBE]; ring_nf)
      (.inr ⟨ang_eq_symm hl h2 (dc dDE) dCD (dc dCE) (dc dAE) (dc dAB) (dc dBE),
        ang_eq_symm h2 hL (dc dBC) (dc dBE) dCE dBC (dc dCE) dBE⟩)
  · rw [flexYsu_def]; exact edge_eq_of_angles (hT 6 (by decide) (by decide)) hT4
      (by rw [cos_dihedral_eq_of_vec3 ((triangleNormal_perm_BCA _ _ _).trans hBCF)
        ((triangleNormal_perm_CAB _ _ _).trans hABF), hBE]; ring_nf)
      (.inl ⟨ang_eq_symm h2 hL dBC (dc dCF) dBF dBC (dc dCE) dBE,
        ang_eq_symm hl h2 (dc dAF) (dc dAB) (dc dBF) (dc dAE) (dc dAB) (dc dBE)⟩)
  · rw [flexYsu_def]; exact edge_eq_of_angles (hT 7 (by decide) (by decide)) hT4
      (by rw [cos_dihedral_eq_of_vec3 ((triangleNormal_perm_BCA _ _ _).trans hCDF)
        ((triangleNormal_perm_CAB _ _ _).trans hBCF), hBE]; ring_nf)
      (.inr ⟨angle_eq_of_dists h2 hl dCD (dc dDF) dCF (dc dAB) (dc dAE) dBE,
        angle_eq_of_dists hL h2 (dc dBF) (dc dBC) (dc dCF) (dc dCE) dBC (dc dBE)⟩)
  · rw [flexYsd_def]
  · rw [flexYsd_def]; exact edge_eq_of_angles (hT 9 (by decide) (by decide)) hT8
      (by rw [cos_dihedral_eq_of_vec3 ((triangleNormal_perm_CAB _ _ _).trans hADE)
        ((triangleNormal_perm_BCA _ _ _).trans hCDE), hAE]; ring_nf)
      (.inr ⟨ang_eq_symm hl h2 (dc dAE) dDA (dc dDE) (dc dDE) (dc dDA) (dc dAE),
        ang_eq_symm h2 hL (dc dCD) (dc dCE) dDE dAB (dc dBE) dAE⟩)
  · rw [flexYsd_def]; exact edge_eq_of_angles (hT 10 (by decide) (by decide)) hT8
      (by rw [cos_dihedral_eq_of_vec3 ((triangleNormal_perm_BCA _ _ _).trans hABF)
        ((triangleNormal_perm_CAB _ _ _).trans hADF), hAE]; ring_nf)
      (.inl ⟨ang_eq_symm h2 hL dAB (dc dBF) dAF dAB (dc dBE) dAE,
        ang_eq_symm hl h2 (dc dDF) (dc dDA) (dc dAF) (dc dDE) (dc dDA) (dc dAE)⟩)
  · rw [flexYsd_def]; exact edge_eq_of_angles (hT 11 (by decide) (by decide)) hT8
      (by rw [cos_dihedral_eq_of_vec3 ((triangleNormal_perm_BCA _ _ _).trans hADF)
        ((triangleNormal_perm_CAB _ _ _).trans hCDF), hAE]; ring_nf)
      (.inr ⟨angle_eq_of_dists h2 hl dDA (dc dAF) dDF (dc dDA) (dc dDE) dAE,
        angle_eq_of_dists hL h2 (dc dCF) (dc dCD) (dc dDF) (dc dBE) dAB (dc dAE)⟩)
private lemma edgeCoupling_symm_base {P Q R S : EuclideanSpace ℝ (Fin 3)} {c s d : ℝ}
    (hR : ¬Collinear ℝ ({R, P, Q} : Set (EuclideanSpace ℝ (Fin 3))))
    (hang : ∠ Q S P = ∠ P R Q) (hd : 0 < d)
    (hcos : Real.cos (signedDihedralAngle P Q R S / 2) = c / Real.sqrt d)
    (hsin : Real.sin (signedDihedralAngle P Q R S / 2) = s / Real.sqrt d)
    (htval : Real.tan (∠ P R Q / 2) = 1 / Real.sqrt d) :
    edgeGeometricCoupling P Q R S = ((c : ℂ) + Complex.I * (s : ℂ)) / (d : ℂ) := by
  rw [edgeGeometricCoupling_def, geometricCoupling_def, hang, Real.sqrt_mul_self
    (tan_half_angle_pos_of_not_collinear hR).le, htval, mul_comm Complex.I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  have hsC : (Real.sqrt d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hd)
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  push_cast; field_simp [hsC, hdC]; ring_nf
  have hsd : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hd.le]
  simp only [hsd]
/-- Closed form for `flexYu h z` (equations (1742–1746)). -/
theorem flexYu_eq {h : ℝ} (hh : 0 < h) (z : ℝ) : flexYu h z =
    ((h : ℂ) + Complex.I * ((2 - z : ℝ) : ℂ)) / ((flexUpperLen h z ^ 2 - 1 : ℝ) : ℂ) := by
  have hnc := nc_cab (flexFaces_not_collinear hh z).2.1
  have hang := angle_eq_of_dists (flexUpperLen_pos h z) (flexUpperLen_pos h z)
    (dist_flexC_flexF h z) (dist_flexB_flexF h z) (dc dist_flexB_flexC)
    (dist_flexB_flexE h z) (dist_flexC_flexE h z) dist_flexB_flexC
  obtain ⟨hcos, hsin⟩ := cos_sin_half_signedDihedralAngle_BC hh z
  exact edgeCoupling_symm_base hnc hang (by nlinarith [one_lt_flexUpperLen hh z]) hcos hsin
    (by rw [← Real.sqrt_sq (tan_half_angle_pos_of_not_collinear hnc).le,
      tan_half_angle_flexB_flexE_flexC_sq hh z, one_div, Real.sqrt_inv, ← one_div])
/-- Closed form for `flexYd h z` (equations (1748–1752)). -/
theorem flexYd_eq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    flexYd h z = ((h : ℂ) + Complex.I * (z : ℂ)) / ((flexLowerLen h z ^ 2 - 1 : ℝ) : ℂ) := by
  have hnc := nc_ab (nc_bca (flexFaces_not_collinear hh z).1)
  have hang := ang_eq_symm (flexLowerLen_pos h z) (flexLowerLen_pos h z) (dist_flexA_flexF h z)
    (dist_flexD_flexF h z) (dc dist_flexD_flexA) (dist_flexA_flexE h z)
    (dist_flexD_flexE h z) (dc dist_flexD_flexA)
  obtain ⟨hcos, hsin⟩ := cos_sin_half_signedDihedralAngle_AD hh z
  exact edgeCoupling_symm_base hnc hang (by nlinarith [one_lt_flexLowerLen hh z]) hcos hsin
    (by rw [← Real.sqrt_sq (tan_half_angle_pos_of_not_collinear hnc).le,
      EuclideanGeometry.angle_comm flexD _ flexA, tan_half_angle_flexA_flexE_flexD_sq hh z,
      one_div, Real.sqrt_inv, ← one_div])
/-- Intermediate radical closed form for `flexYs h z` (lines 1761–1762). -/
theorem flexYs_eq_sqrt {h : ℝ} (hh : 0 < h) (z : ℝ) :
    flexYs h z = (((h : ℂ) + Complex.I) / (Real.sqrt (1 + h ^ 2) : ℂ)) *
      (Real.sqrt (((flexLowerLen h z - flexUpperLen h z + 2) *
        (flexUpperLen h z - flexLowerLen h z + 2)) / ((flexUpperLen h z + flexLowerLen h z + 2) *
        (flexUpperLen h z + flexLowerLen h z - 2))) : ℂ) := by
  have hnc := nc_cab (flexFaces_not_collinear hh z).2.2.1
  have hang := ang_eq_symm (flexUpperLen_pos h z) (flexLowerLen_pos h z) (dist_flexB_flexF h z)
    (dist_flexA_flexF h z) (dc dist_flexA_flexB) (dist_flexB_flexE h z)
    (dist_flexA_flexE h z) (dc dist_flexA_flexB)
  have htan : Real.tan (∠ flexA (flexE h z) flexB / 2) =
      Real.sqrt (((flexLowerLen h z - flexUpperLen h z + 2) *
        (flexUpperLen h z - flexLowerLen h z + 2)) / ((flexUpperLen h z + flexLowerLen h z + 2) *
        (flexUpperLen h z + flexLowerLen h z - 2))) := by
    rw [← Real.sqrt_sq (tan_half_angle_pos_of_not_collinear hnc).le,
      tan_half_angle_flexA_flexE_flexB_sq hh z]; congr 1; ring
  obtain ⟨hcos, hsin⟩ := cos_sin_half_signedDihedralAngle_AB hh z
  rw [flexYs_def, edgeGeometricCoupling_def, geometricCoupling_def, hang,
    Real.sqrt_mul_self (tan_half_angle_pos_of_not_collinear hnc).le, htan,
    mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring
/-- Rational closed form for `flexYs h z` (equation (1764)). -/
theorem flexYs_eq {h : ℝ} (hh : 0 < h) (z : ℝ) : flexYs h z = (4 * ((h : ℂ) + Complex.I)) /
    (((flexUpperLen h z + flexLowerLen h z + 2) *
      (flexUpperLen h z + flexLowerLen h z - 2) : ℝ) : ℂ) := by
  set l := flexLowerLen h z; set L := flexUpperLen h z
  have h2 := two_lt_flexLowerLen_add_flexUpperLen hh z
  have hd_pos : 0 < (L + l + 2) * (L + l - 2) := mul_pos (by linarith) (by linarith)
  have hs : Real.sqrt (((l - L + 2) * (L - l + 2)) / ((L + l + 2) * (L + l - 2))) =
      4 * Real.sqrt (1 + h ^ 2) / ((L + l + 2) * (L + l - 2)) := by
    rw [← Real.sqrt_sq (by positivity :
      0 ≤ 4 * Real.sqrt (1 + h ^ 2) / ((L + l + 2) * (L + l - 2)))]
    congr 1; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
      div_eq_div_iff hd_pos.ne' (pow_ne_zero 2 hd_pos.ne'),
      show (4 : ℝ) ^ 2 * (1 + h ^ 2) = 16 * (1 + h ^ 2) by ring, ← flex_heron_prod h z]; ring
  rw [flexYs_eq_sqrt hh z, hs]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt (1 + h ^ 2) ≠ 0)]
private lemma lateral_coupling_sq {P Q R S : EuclideanSpace ℝ (Fin 3)} {a b h c : ℝ}
    (ha : 1 < a) (hb : 0 < b) (hh : 0 < h) (hab : |b - a| < 2)
    (h16 : 1 + h ^ 2 = (1 / 16 : ℝ) * (b - a + 2) * (a + b + 2) * (a + b - 2) * (a - b + 2))
    (hnc1 : ¬Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 3))))
    (hnc2 : ¬Collinear ℝ ({Q, P, S} : Set (EuclideanSpace ℝ (Fin 3)))) (hPQ : ‖Q - P‖ = a)
    (hinn : ⟪triangleNormal P Q R, triangleNormal Q P S⟫_ℝ = c)
    (hn_prod : ‖triangleNormal P Q R‖ * ‖triangleNormal Q P S‖ =
      Real.sqrt (a ^ 2 - 1) * Real.sqrt (1 + h ^ 2))
    (hT : dihedralTripleProduct P Q R S = h * a ^ 2)
    (htsq_prod : Real.tan (∠ P R Q / 2) ^ 2 * Real.tan (∠ Q S P / 2) ^ 2 =
      ((a - 1) / (a + 1)) * ((a ^ 2 - (b - 2) ^ 2) / ((b + 2) ^ 2 - a ^ 2))) :
    edgeGeometricCoupling P Q R S ^ 2 = (4 * ((c : ℂ) + Complex.I * ((h * a : ℝ) : ℂ))) /
      (((a + 1) * (b + a + 2) * (b - a + 2) : ℝ) : ℂ) := by
  have hab_b := abs_lt.mp hab; have ha1 : 0 < a ^ 2 - 1 := by nlinarith
  have ht1 := (tan_half_angle_pos_of_not_collinear (nc_cab hnc1)).le
  have ht2 := (tan_half_angle_pos_of_not_collinear (nc_cab hnc2)).le
  have hexp : Complex.exp (Complex.I * (signedDihedralAngle P Q R S : ℂ)) =
      ((c : ℂ) + Complex.I * ((h * a : ℝ) : ℂ)) /
        ((Real.sqrt (a ^ 2 - 1) * Real.sqrt (1 + h ^ 2) : ℝ) : ℂ) := by
    rw [exp_I_signedDihedralAngle (triangleNormal_ne_zero_iff.mpr hnc1)
      (triangleNormal_ne_zero_iff.mpr hnc2), hinn, hn_prod, hT, hPQ,
      show h * a ^ 2 / a = h * a by field_simp [show a ≠ 0 by linarith]]
  have htan : Real.tan (∠ P R Q / 2) * Real.tan (∠ Q S P / 2) = 4 * Real.sqrt (1 + h ^ 2) *
      Real.sqrt (a ^ 2 - 1) / ((a + 1) * (b + a + 2) * (b - a + 2)) := by
    rw [← Real.sqrt_sq (mul_nonneg ht1 ht2), mul_pow, htsq_prod, ← Real.sqrt_sq (div_nonneg
      (by positivity) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)))]
    congr 1; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha1.le,
      show ((b + 2) ^ 2 - a ^ 2) = (b + a + 2) * (b - a + 2) by ring]
    field_simp [show a + 1 ≠ 0 by linarith, show b + a + 2 ≠ 0 by linarith,
      show b - a + 2 ≠ 0 by linarith]
    rw [show (4 : ℝ) ^ 2 * (1 + h ^ 2) = 16 * (1 + h ^ 2) by ring, h16]; ring
  rw [edgeGeometricCoupling_sq hnc1 hnc2, hexp, htan]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt (1 + h ^ 2) ≠ 0),
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ha1)]
/-- Rational closed form for `flexYsu h z ^ 2` (equations (1768–1772)). -/
theorem flexYsu_sq_eq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    flexYsu h z ^ 2 = (4 * (((2 - z : ℝ) : ℂ) + Complex.I * ((h * flexUpperLen h z : ℝ) : ℂ))) /
      (((flexUpperLen h z + 1) * (flexLowerLen h z + flexUpperLen h z + 2) *
        (flexLowerLen h z - flexUpperLen h z + 2) : ℝ) : ℂ) := by
  obtain ⟨hBCE, hABE, _, _, _, _, _, _⟩ := flexFaces_normals h z
  have hN1 := (triangleNormal_perm_CAB _ _ _).trans hBCE
  have hN2 := (triangleNormal_perm_BCA _ _ _).trans hABE
  have hang1_sq : Real.tan (∠ (flexE h z) flexC flexB / 2) ^ 2 =
      (flexUpperLen h z - 1) / (flexUpperLen h z + 1) := by
    rw [(EuclideanGeometry.angle_comm _ _ _).trans <| angle_eq_of_dists zero_lt_two
      (flexUpperLen_pos h z) dist_flexB_flexC (dc (dist_flexC_flexE h z))
      (dist_flexB_flexE h z) (dc dist_flexB_flexC) (dc (dist_flexB_flexE h z))
      (dist_flexC_flexE h z), tan_half_angle_flexC_flexB_flexE_sq hh z]
  rw [flexYsu_def]
  exact lateral_coupling_sq (one_lt_flexUpperLen hh z) (flexLowerLen_pos h z) hh
    (abs_flexLowerLen_sub_flexUpperLen_lt_two hh z) (flex_one_add_sq_eq_of_lengths h z)
    (nc_cab (flexFaces_not_collinear hh z).2.1) (nc_bca (flexFaces_not_collinear hh z).2.2.1)
    (by rw [← dist_eq_norm, dist_flexB_flexE])
    (by
      rw [hN1, hN2, inner_vec3]
      ring)
    (by
      rw [hN1, hN2, norm_vec3, norm_vec3, flexUpperLen_sq]
      congr 1
      · congr 1
        ring
      · congr 1
        ring)
    (by
      rw [dihedralTripleProduct_def, hN1, hN2, flexB_def, flexE_def, vec3_sub, cross3_vec3,
        inner_vec3, flexUpperLen_sq]
      ring)
    (by rw [hang1_sq, tan_half_angle_flexB_flexA_flexE_sq hh z])
/-- Rational closed form for `flexYsd h z ^ 2` (equations (1777–1781)). -/
theorem flexYsd_sq_eq {h : ℝ} (hh : 0 < h) (z : ℝ) :
    flexYsd h z ^ 2 = (4 * ((z : ℂ) + Complex.I * ((h * flexLowerLen h z : ℝ) : ℂ))) /
      (((flexLowerLen h z + 1) * (flexUpperLen h z + flexLowerLen h z + 2) *
        (flexUpperLen h z - flexLowerLen h z + 2) : ℝ) : ℂ) := by
  obtain ⟨_, hABE, hADE, _, _, _, _, _⟩ := flexFaces_normals h z
  have hN1 := (triangleNormal_perm_CAB _ _ _).trans hABE
  have hN2 := (triangleNormal_perm_BCA _ _ _).trans hADE
  have hang_eq : ∠ flexA flexD (flexE h z) = ∠ flexD flexA (flexE h z) := angle_eq_of_dists
    zero_lt_two (flexLowerLen_pos h z) (dc dist_flexD_flexA) (dc (dist_flexD_flexE h z))
    (dist_flexA_flexE h z) dist_flexD_flexA (dc (dist_flexA_flexE h z)) (dist_flexD_flexE h z)
  have hab : |flexUpperLen h z - flexLowerLen h z| < 2 := by
    rw [abs_sub_comm]
    exact abs_flexLowerLen_sub_flexUpperLen_lt_two hh z
  rw [flexYsd_def]
  exact lateral_coupling_sq (one_lt_flexLowerLen hh z) (flexUpperLen_pos h z) hh hab
    (by linear_combination flex_one_add_sq_eq_of_lengths h z)
    (nc_cab (flexFaces_not_collinear hh z).2.2.1)
    (nc_ab (nc_cab (flexFaces_not_collinear hh z).1))
    (by rw [← dist_eq_norm, dist_flexA_flexE])
    (by
      rw [hN1, hN2, inner_vec3]
      ring)
    (by
      rw [hN1, hN2, norm_vec3, norm_vec3, flexLowerLen_sq, mul_comm (Real.sqrt _)]
      congr 1
      · congr 1
        ring
      · congr 1
        ring)
    (by
      rw [dihedralTripleProduct_def, hN1, hN2, flexA_def, flexE_def, vec3_sub, cross3_vec3,
        inner_vec3, flexLowerLen_sq]
      ring)
    (by rw [EuclideanGeometry.angle_comm (flexE h z), hang_eq,
      tan_half_angle_flexA_flexB_flexE_sq hh z, tan_half_angle_flexD_flexA_flexE_sq hh z,
      mul_comm])

lemma flex_c_add_Iw_ne {r h : ℝ} (hh : 0 < h) :
    (r : ℂ) + Complex.I * (h : ℂ) ≠ 0 := fun h0 ↦ by
  have him := congrArg Complex.im h0
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
  linarith

/-- Sum-and-difference length parametrization `(ur, vr)` of the 5 flexible double-pyramid
couplings for `0 < h` and `z : ℝ`. -/
theorem flex_uv_params_aux {h : ℝ} (hh : 0 < h) (z : ℝ) :
    let ur := (flexLowerLen h z + flexUpperLen h z) / 2
    let vr := (flexLowerLen h z - flexUpperLen h z) / 2
    1 < ur ∧ |vr| < 1 ∧ (Complex.I * (h : ℂ)) ^ 2 = 1 - ((ur : ℂ) ^ 2 - 1) * (1 - (vr : ℂ) ^ 2) ∧
      flexYu h z = Complex.I / (1 - (ur : ℂ) * (vr : ℂ) + Complex.I * (h : ℂ)) ∧
      flexYd h z = Complex.I / (1 + (ur : ℂ) * (vr : ℂ) + Complex.I * (h : ℂ)) ∧
      flexYs h z = Complex.I * (1 - (vr : ℂ) ^ 2) / (1 + Complex.I * (h : ℂ)) ∧
      flexYs h z = Complex.I * (1 - Complex.I * (h : ℂ)) / ((ur : ℂ) ^ 2 - 1) ∧
      flexYsu h z ^ 2 = (1 - (ur : ℂ) * (vr : ℂ) + Complex.I * (h : ℂ) * ((ur : ℂ) - (vr : ℂ))) /
        (((ur : ℂ) + 1) * (1 + (vr : ℂ)) * ((ur : ℂ) - (vr : ℂ) + 1)) ∧
      flexYsd h z ^ 2 = (1 + (ur : ℂ) * (vr : ℂ) + Complex.I * (h : ℂ) * ((ur : ℂ) + (vr : ℂ))) /
        (((ur : ℂ) + 1) * (1 - (vr : ℂ)) * ((ur : ℂ) + (vr : ℂ) + 1)) := by
  intro ur vr; set u : ℂ := (ur : ℂ); set v : ℂ := (vr : ℂ); set w : ℂ := Complex.I * (h : ℂ)
  have hur : 1 < ur := by dsimp only [ur]; linarith [two_lt_flexLowerLen_add_flexUpperLen hh z]
  have hvr : |vr| < 1 := by
    have := abs_flexLowerLen_sub_flexUpperLen_lt_two hh z
    dsimp only [vr]; rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; linarith
  have hvr_b := abs_lt.mp hvr; have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hl_eq : (flexLowerLen h z : ℂ) = u + v := by push_cast [u, v, ur, vr]; ring
  have hL_eq : (flexUpperLen h z : ℂ) = u - v := by push_cast [u, v, ur, vr]; ring
  have hz_eq : (z : ℂ) = 1 + u * v := by
    have hz := congrArg ((↑) : ℝ → ℂ) (flex_z_eq_of_lengths h z)
    push_cast at hz; rw [hl_eq, hL_eq] at hz; linear_combination hz
  have hw2 : w ^ 2 = 1 - (u ^ 2 - 1) * (1 - v ^ 2) := by
    have hlC : (flexLowerLen h z : ℂ) ^ 2 = 1 + (h : ℂ) ^ 2 + (z : ℂ) ^ 2 := by
      exact_mod_cast flexLowerLen_sq h z
    rw [hl_eq, hz_eq] at hlC; dsimp only [w]; linear_combination hlC + (h : ℂ) ^ 2 * hI2
  have hDu : 1 - u * v + w ≠ 0 := by
    simpa [u, v, w, add_comm] using flex_c_add_Iw_ne (r := 1 - ur * vr) hh
  have hDd : 1 + u * v + w ≠ 0 := by
    simpa [u, v, w, add_comm] using flex_c_add_Iw_ne (r := 1 + ur * vr) hh
  have hDw : 1 + w ≠ 0 := by simpa [w] using flex_c_add_Iw_ne (r := 1) hh
  have hDsu : (u + 1) * (1 + v) * (u - v + 1) ≠ 0 := by
    push_cast [u, v]
    exact_mod_cast mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have hDsd : (u + 1) * (1 - v) * (u + v + 1) ≠ 0 := by
    push_cast [u, v]
    exact_mod_cast mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have hus : u ^ 2 - 1 ≠ 0 := by push_cast [u]; exact_mod_cast (by nlinarith : ur ^ 2 - 1 ≠ 0)
  have hYu : flexYu h z = Complex.I / (1 - u * v + w) := by
    have h0r : flexUpperLen h z ^ 2 - 1 = h ^ 2 + (2 - z) ^ 2 := by rw [flexUpperLen_sq]; ring
    have hr : ((flexUpperLen h z ^ 2 - 1 : ℝ) : ℂ) = (h : ℂ) ^ 2 + (1 - u * v) ^ 2 := by
      have h0 : ((flexUpperLen h z ^ 2 - 1 : ℝ) : ℂ) = (h : ℂ) ^ 2 + (2 - (z : ℂ)) ^ 2 := by
        exact_mod_cast h0r
      rw [h0, hz_eq]; ring
    rw [flexYu_eq hh z, hr, show ((2 - z : ℝ) : ℂ) = 1 - u * v by push_cast; rw [hz_eq]; ring,
      div_eq_div_iff (hr ▸ Complex.ofReal_ne_zero.mpr (by nlinarith [one_lt_flexUpperLen hh z]))
        hDu]
    dsimp only [w]; linear_combination (h : ℂ) * (1 - u * v) * hI2
  have hYd : flexYd h z = Complex.I / (1 + u * v + w) := by
    have hr : ((flexLowerLen h z ^ 2 - 1 : ℝ) : ℂ) = (h : ℂ) ^ 2 + (1 + u * v) ^ 2 := by
      have h0 : ((flexLowerLen h z ^ 2 - 1 : ℝ) : ℂ) = (h : ℂ) ^ 2 + (z : ℂ) ^ 2 := by
        exact_mod_cast show flexLowerLen h z ^ 2 - 1 = h ^ 2 + z ^ 2 by rw [flexLowerLen_sq]; ring
      rw [h0, hz_eq]
    rw [flexYd_eq hh z, hr, hz_eq, div_eq_div_iff
      (hr ▸ Complex.ofReal_ne_zero.mpr (by nlinarith [one_lt_flexLowerLen hh z])) hDd]
    dsimp only [w]; linear_combination (h : ℂ) * (1 + u * v) * hI2
  have hYs2 : flexYs h z = Complex.I * (1 - w) / (u ^ 2 - 1) := by
    have h4u : (((flexUpperLen h z + flexLowerLen h z + 2) *
        (flexUpperLen h z + flexLowerLen h z - 2) : ℝ) : ℂ) = 4 * (u ^ 2 - 1) := by
      push_cast; rw [hl_eq, hL_eq]; ring
    rw [flexYs_eq hh z, h4u, div_eq_div_iff (mul_ne_zero (by norm_num) hus) hus]
    dsimp only [w]; linear_combination 4 * (u ^ 2 - 1) * (h : ℂ) * hI2
  have hYs1 : flexYs h z = Complex.I * (1 - v ^ 2) / (1 + w) := by
    rw [hYs2, div_eq_div_iff hus hDw]; linear_combination -Complex.I * hw2
  have hYsu : flexYsu h z ^ 2 = (1 - u * v + w * (u - v)) / ((u + 1) * (1 + v) * (u - v + 1)) :=
    by rw [flexYsu_sq_eq hh z]; push_cast; rw [hl_eq, hL_eq, hz_eq,
      show ((u - v + 1) * (u + v + (u - v) + 2) * (u + v - (u - v) + 2)) =
        4 * ((u + 1) * (1 + v) * (u - v + 1)) by ring,
      div_eq_div_iff (mul_ne_zero (by norm_num) hDsu) hDsu]; dsimp only [w]; ring
  have hYsd : flexYsd h z ^ 2 = (1 + u * v + w * (u + v)) / ((u + 1) * (1 - v) * (u + v + 1)) :=
    by rw [flexYsd_sq_eq hh z]; push_cast; rw [hl_eq, hL_eq, hz_eq,
      show ((u + v + 1) * (u - v + (u + v) + 2) * (u - v - (u + v) + 2)) =
        4 * ((u + 1) * (1 - v) * (u + v + 1)) by ring,
      div_eq_div_iff (mul_ne_zero (by norm_num) hDsd) hDsd]; dsimp only [w]; ring
  exact ⟨hur, hvr, hw2, hYu, hYd, hYs1, hYs2, hYsu, hYsd⟩
private lemma uv_piece_3 {Ys Yu Ysu2 Ysd2 u v Dw Du Dd Dsu Dsd Nsu Nsd S Msu : ℂ}
    (hDw : Dw ≠ 0) (hDu : Du ≠ 0) (hDsu : Dsu ≠ 0) (hDsd : Dsd ≠ 0)
    (hYs : Ys = Complex.I * (1 - v ^ 2) / Dw) (hYu : Yu = Complex.I / Du)
    (hYsu : Ysu2 = Nsu / Dsu) (hYsd : Ysd2 = Nsd / Dsd)
    (hNsuDw : Nsu * Dw = (1 - v) * (u + 1) * Msu)
    (hDsuDsd : Dsu * Dsd = (u + 1) ^ 2 * (1 - v ^ 2) * S)
    (hDsd_mul : Dsd * (u - v + 1) = (u + 1) * (1 - v) * S) :
    (2 * Ys * Yu * Ysu2 * (1 + Ysd2) ^ 2) * (Dw ^ 2 * (u + 1) ^ 2 * S ^ 2 * Du * Dd) =
      -2 * (u - v + 1) * Msu * (Dsd + Nsd) ^ 2 * Dd := by
  rw [hYs, hYu, hYsu, hYsd, one_add_div hDsd, div_pow,
    show (2 * (Complex.I * (1 - v ^ 2) / Dw) * (Complex.I / Du) * (Nsu / Dsu) *
        ((Dsd + Nsd) ^ 2 / Dsd ^ 2)) * (Dw ^ 2 * (u + 1) ^ 2 * S ^ 2 * Du * Dd) =
      (2 * Complex.I ^ 2 * (1 - v ^ 2) * (Nsu * Dw) * (Dsd + Nsd) ^ 2 * Dw * (u + 1) ^ 2 * S ^ 2 *
        Du * Dd) / (Dw * Du * Dsu * Dsd ^ 2) by ring,
    div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hDw hDu) hDsu) (pow_ne_zero 2 hDsd)),
    Complex.I_sq, hNsuDw]
  have hL : 2 * (-1 : ℂ) * (1 - v ^ 2) * ((1 - v) * (u + 1) * Msu) * (Dsd + Nsd) ^ 2 * Dw *
        (u + 1) ^ 2 * S ^ 2 * Du * Dd = (-2 * ((u + 1) * (1 - v) * S) * Msu *
          (Dsd + Nsd) ^ 2 * Dd * Dw * Du) * ((u + 1) ^ 2 * (1 - v ^ 2) * S) := by ring
  have hR : -2 * (u - v + 1) * Msu * (Dsd + Nsd) ^ 2 * Dd * (Dw * Du * Dsu * Dsd ^ 2) =
      (-2 * (Dsd * (u - v + 1)) * Msu * (Dsd + Nsd) ^ 2 * Dd * Dw * Du) * (Dsu * Dsd) := by ring
  rw [hL, hR, hDsuDsd, hDsd_mul]
private lemma uv_piece_12 {Ys Ysu2 Ysd2 A0 B1 Dw S u Du Dd : ℂ}
    (hDw : Dw ≠ 0) (hS : S ≠ 0) (hu1 : u + 1 ≠ 0)
    (hsum : Ys * (Ysd2 + Ysu2) = 2 * Complex.I * A0 / (Dw * S))
    (hprod : 1 + Ysd2 * Ysu2 = 2 * B1 / (Dw * (u + 1) * S)) :
    ((Ys * (Ysd2 + Ysu2)) ^ 2 + (1 + Ysd2 * Ysu2) ^ 2) *
        (Dw ^ 2 * (u + 1) ^ 2 * S ^ 2 * Du * Dd) =
      4 * (B1 ^ 2 - A0 ^ 2 * (u + 1) ^ 2) * (Du * Dd) := by
  have hd1 := pow_ne_zero 2 (mul_ne_zero hDw hS)
  have hd2 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hDw hu1) hS)
  rw [hsum, hprod, div_pow, div_pow, div_add_div _ _ hd1 hd2, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero hd1 hd2), show ((2 * Complex.I * A0) ^ 2 * (Dw * (u + 1) * S) ^ 2 +
      (Dw * S) ^ 2 * (2 * B1) ^ 2) * (Dw ^ 2 * (u + 1) ^ 2 * S ^ 2 * Du * Dd) =
      4 * (B1 ^ 2 + Complex.I ^ 2 * A0 ^ 2 * (u + 1) ^ 2) * (Du * Dd) *
        ((Dw * S) ^ 2 * (Dw * (u + 1) * S) ^ 2) by ring, Complex.I_sq]; ring
private lemma uv_piece_56 {Yu Yd Ys Ysu2 Ysd2 v w Dw Du Dd Dsu Dsd Nsu Nsd S Msu Msd u : ℂ}
    (hDw : Dw ≠ 0) (hDu : Du ≠ 0) (hDd : Dd ≠ 0) (hDsu : Dsu ≠ 0) (hDsd : Dsd ≠ 0)
    (hYu : Yu = Complex.I / Du) (hYd : Yd = Complex.I / Dd)
    (hYs : Ys = Complex.I * (1 - v ^ 2) / Dw) (hYsu : Ysu2 = Nsu / Dsu) (hYsd : Ysd2 = Nsd / Dsd)
    (hNsuDw : Nsu * Dw = (1 - v) * (u + 1) * Msu) (hNsdDw : Nsd * Dw = (1 + v) * (u + 1) * Msd)
    (hNsuNsd : Nsu * Nsd =
      (1 - v ^ 2) * (1 - v ^ 2 + 2 * u ^ 2 + u ^ 2 * v ^ 2 - u ^ 4 + 2 * u * w))
    (hDsuDsd : Dsu * Dsd = (u + 1) ^ 2 * (1 - v ^ 2) * S) :
    (4 * Yu * Yd * Ysu2 * Ysd2 + 4 * Yu * Yd * Ys ^ 2 * Ysu2 * Ysd2) *
        (Dw ^ 2 * (u + 1) ^ 2 * S ^ 2 * Du * Dd) =
      4 * S * ((1 - v ^ 2 + 2 * u ^ 2 + u ^ 2 * v ^ 2 - u ^ 4 + 2 * u * w) * (1 - v ^ 2) ^ 2 -
        Msu * Msd * (u + 1) ^ 2) := by
  rw [hYu, hYd, hYsu, hYsd, hYs]; apply mul_right_cancel₀ (mul_ne_zero hDsu hDsd)
  have hcanc : (4 * (Complex.I / Du) * (Complex.I / Dd) * (Nsu / Dsu) * (Nsd / Dsd) +
        4 * (Complex.I / Du) * (Complex.I / Dd) * (Complex.I * (1 - v ^ 2) / Dw) ^ 2 *
          (Nsu / Dsu) * (Nsd / Dsd)) * (Dw ^ 2 * (u + 1) ^ 2 * S ^ 2 * Du * Dd) * (Dsu * Dsd) =
      4 * Complex.I ^ 2 * ((Nsu * Dw) * (Nsd * Dw) + Complex.I ^ 2 * (1 - v ^ 2) ^ 2 *
        (Nsu * Nsd)) * (u + 1) ^ 2 * S ^ 2 := by
    rw [div_pow]; field_simp [hDw, hDu, hDd, hDsu, hDsd]
  rw [hcanc, Complex.I_sq, hNsuDw, hNsdDw, hNsuNsd, hDsuDsd]; ring
/-- Analytic vanishing of the 5-parameter cubic loop polynomial on the flexible double pyramid
for ALL heights `h > 0` and ALL summit tilts `z : ℝ` (equations (1814–1817)). -/
theorem cubeLoopPoly5_flex_eq_zero {h : ℝ} (hh : 0 < h) (z : ℝ) :
    cubeLoopPoly5 (flexYu h z) (flexYd h z) (flexYs h z) (flexYsu h z) (flexYsd h z) = 0 := by
  obtain ⟨hur, hvr, hw2, hYu, hYd, hYs, _, hYsu, hYsd⟩ := flex_uv_params_aux hh z
  set ur := (flexLowerLen h z + flexUpperLen h z) / 2
  set vr := (flexLowerLen h z - flexUpperLen h z) / 2
  set u : ℂ := (ur : ℂ); set v : ℂ := (vr : ℂ); set w : ℂ := Complex.I * (h : ℂ)
  have hvr_b := abs_lt.mp hvr
  let Du := 1 - u * v + w; let Dd := 1 + u * v + w; let Dw := 1 + w
  let Dsu := (u + 1) * (1 + v) * (u - v + 1); let Dsd := (u + 1) * (1 - v) * (u + v + 1)
  let Nsu := 1 - u * v + w * (u - v); let Nsd := 1 + u * v + w * (u + v)
  let S := (u - v + 1) * (u + v + 1); let A0 := 1 + u * w + (u - 1) * v ^ 2
  let B0 := 2 * u ^ 3 + 4 * u ^ 2 + 2 * u + 1 - (u + 1) * v ^ 2 + u * w
  let B1 := 2 * u ^ 2 + 2 * u - v ^ 2 + 1 - u * (u - 1) * (1 - v ^ 2) +
    (2 * u ^ 2 + 2 * u - v ^ 2 + 1) * w
  let Msu := 1 - (u - v) * (u - 1) * (1 + v) + w; let Msd := 1 - (u + v) * (u - 1) * (1 - v) + w
  have hDu : Du ≠ 0 := by simpa [Du, u, v, w, add_comm] using flex_c_add_Iw_ne (r := 1 - ur * vr) hh
  have hDd : Dd ≠ 0 := by simpa [Dd, u, v, w, add_comm] using flex_c_add_Iw_ne (r := 1 + ur * vr) hh
  have hDw : Dw ≠ 0 := by simpa [Dw, w] using flex_c_add_Iw_ne (r := 1) hh
  have hu1 : u + 1 ≠ 0 := by push_cast [u]; exact_mod_cast (by linarith : ur + 1 ≠ 0)
  have hS : S ≠ 0 := by
    push_cast [S, u, v]; exact_mod_cast mul_ne_zero (by linarith) (by linarith)
  have hDsu : Dsu ≠ 0 := by
    push_cast [Dsu, u, v]
    exact_mod_cast mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have hDsd : Dsd ≠ 0 := by
    push_cast [Dsd, u, v]
    exact_mod_cast mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have hDsuDsd : Dsu * Dsd = (u + 1) ^ 2 * (1 - v ^ 2) * S := by dsimp only [Dsu, Dsd, S]; ring
  have hDsd_mul : Dsd * (u - v + 1) = (u + 1) * (1 - v) * S := by dsimp only [Dsd, S]; ring
  have hDsu_mul : Dsu * (u - (-v) + 1) = (u + 1) * (1 - (-v)) * S := by dsimp only [Dsu, S]; ring
  have hB0Dw : B0 * Dw = (u + 1) * B1 := by dsimp only [B0, Dw, B1]; linear_combination u * hw2
  have hNsuDw : Nsu * Dw = (1 - v) * (u + 1) * Msu := by
    dsimp only [Nsu, Dw, Msu]; linear_combination (u - v) * hw2
  have hNsdDw : Nsd * Dw = (1 + v) * (u + 1) * Msd := by
    dsimp only [Nsd, Dw, Msd]; linear_combination (u + v) * hw2
  have hNsuNsd : Nsu * Nsd =
      (1 - v ^ 2) * (1 - v ^ 2 + 2 * u ^ 2 + u ^ 2 * v ^ 2 - u ^ 4 + 2 * u * w) := by
    dsimp only [Nsu, Nsd]; linear_combination (u ^ 2 - v ^ 2) * hw2
  have hsum : flexYs h z * (flexYsd h z ^ 2 + flexYsu h z ^ 2) =
      2 * Complex.I * A0 / (Dw * S) := by
    rw [hYs, hYsd, hYsu]; change (Complex.I * (1 - v ^ 2) / Dw) * (Nsd / Dsd + Nsu / Dsu) = _
    have hnum : Nsd * Dsu + Dsd * Nsu = 2 * A0 * (u + 1) ^ 2 := by
      dsimp only [Nsd, Dsu, Dsd, Nsu, A0]; ring
    rw [div_add_div _ _ hDsd hDsu, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hDw (mul_ne_zero hDsd hDsu)) (mul_ne_zero hDw hS),
      hnum, mul_assoc (Complex.I * (1 - v ^ 2)), mul_comm Dsd Dsu, hDsuDsd]; ring
  have hprod : 1 + flexYsd h z ^ 2 * flexYsu h z ^ 2 = 2 * B1 / (Dw * (u + 1) * S) := by
    rw [hYsd, hYsu]; change 1 + (Nsd / Dsd) * (Nsu / Dsu) = _
    rw [div_mul_div_comm, one_add_div (mul_ne_zero hDsd hDsu),
      div_eq_div_iff (mul_ne_zero hDsd hDsu) (mul_ne_zero (mul_ne_zero hDw hu1) hS),
      show Dsd * Dsu + Nsd * Nsu = 2 * B0 * (1 - v ^ 2) by
        dsimp only [B0, Dsu, Dsd, Nsu, Nsd]; linear_combination (u ^ 2 - v ^ 2) * hw2,
      mul_comm Dsd Dsu, hDsuDsd]
    linear_combination 2 * (u + 1) * (1 - v ^ 2) * S * hB0Dw
  let D : ℂ := Dw ^ 2 * (u + 1) ^ 2 * S ^ 2 * Du * Dd
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 hDw) (pow_ne_zero 2 hu1)) (pow_ne_zero 2 hS)) hDu) hDd
  have h12 := uv_piece_12 (Du := Du) (Dd := Dd) hDw hS hu1 hsum hprod
  have ht3 := uv_piece_3 (Dd := Dd) hDw hDu hDsu hDsd hYs hYu hYsu hYsd hNsuDw hDsuDsd hDsd_mul
  have ht4 : (2 * flexYs h z * flexYd h z * flexYsd h z ^ 2 * (1 + flexYsu h z ^ 2) ^ 2) * D =
      -2 * (u + v + 1) * Msd * (Dsu + Nsu) ^ 2 * Du := by
    have hraw : (2 * flexYs h z * flexYd h z * flexYsd h z ^ 2 * (1 + flexYsu h z ^ 2) ^ 2) *
          (Dw ^ 2 * (u + 1) ^ 2 * S ^ 2 * Dd * Du) =
        -2 * (u - -v + 1) * Msd * (Dsu + Nsu) ^ 2 * Du :=
      uv_piece_3 hDw hDd hDsd hDsu (by rw [neg_sq]; exact hYs) hYd hYsd hYsu
        (by rw [sub_neg_eq_add]; exact hNsdDw) (by rw [neg_sq, mul_comm]; exact hDsuDsd) hDsu_mul
    rw [sub_neg_eq_add] at hraw; linear_combination hraw
  have ht56 :=
    uv_piece_56 hDw hDu hDd hDsu hDsd hYu hYd hYs hYsu hYsd hNsuDw hNsdDw hNsuNsd hDsuDsd
  have hred : 2 * (B1 ^ 2 - A0 ^ 2 * (u + 1) ^ 2) * (Du * Dd) -
      (u - v + 1) * Msu * (Dsd + Nsd) ^ 2 * Dd - (u + v + 1) * Msd * (Dsu + Nsu) ^ 2 * Du +
      2 * S * ((1 - v ^ 2 + 2 * u ^ 2 + u ^ 2 * v ^ 2 - u ^ 4 + 2 * u * w) * (1 - v ^ 2) ^ 2 -
        Msu * Msd * (u + 1) ^ 2) = 0 := by
    let q0 := (2 + 8 * u + 13 * u ^ 2 + 12 * u ^ 3 + 4 * u ^ 4 - u ^ 5 - u ^ 6) +
      v ^ 2 * (-1 - 12 * u - 10 * u ^ 2 - 3 * u ^ 3 + u ^ 4 - 2 * u ^ 5 - u ^ 6) +
      v ^ 4 * (-1 + 4 * u + 2 * u ^ 2 + u ^ 3 + 2 * u ^ 4) + v ^ 6 * (1 - u - u ^ 2)
    let q1 := (4 + 12 * u + 18 * u ^ 2 + 17 * u ^ 3 + 8 * u ^ 4 + u ^ 5) +
      v ^ 2 * (-6 - 9 * u - 8 * u ^ 2 - 2 * u ^ 3 + 2 * u ^ 4) + v ^ 4 * (2 + u - 2 * u ^ 2)
    let q2 := (1 + 4 * u + 6 * u ^ 2 + 5 * u ^ 3 + 3 * u ^ 4) + v ^ 2 * (-3 - 3 * u - 4 * u ^ 2) +
      v ^ 4
    linear_combination 2 * (q0 + w * q1 + w ^ 2 * q2) * hw2
  refine eq_zero_of_ne_zero_of_mul_right_eq_zero hD ?_; rw [cubeLoopPoly5_def]
  calc (flexYs h z ^ 2 * (flexYsd h z ^ 2 + flexYsu h z ^ 2) ^ 2 +
        (1 + flexYsd h z ^ 2 * flexYsu h z ^ 2) ^ 2 +
        2 * flexYs h z * flexYu h z * flexYsu h z ^ 2 * (1 + flexYsd h z ^ 2) ^ 2 +
        2 * flexYs h z * flexYd h z * flexYsd h z ^ 2 * (1 + flexYsu h z ^ 2) ^ 2 +
        4 * flexYu h z * flexYd h z * flexYsu h z ^ 2 * flexYsd h z ^ 2 +
        4 * flexYu h z * flexYd h z * flexYs h z ^ 2 * flexYsu h z ^ 2 * flexYsd h z ^ 2) * D
      = ((flexYs h z * (flexYsd h z ^ 2 + flexYsu h z ^ 2)) ^ 2 +
            (1 + flexYsd h z ^ 2 * flexYsu h z ^ 2) ^ 2) * D +
          (2 * flexYs h z * flexYu h z * flexYsu h z ^ 2 * (1 + flexYsd h z ^ 2) ^ 2) * D +
          (2 * flexYs h z * flexYd h z * flexYsd h z ^ 2 * (1 + flexYsu h z ^ 2) ^ 2) * D +
          (4 * flexYu h z * flexYd h z * flexYsu h z ^ 2 * flexYsd h z ^ 2 +
            4 * flexYu h z * flexYd h z * flexYs h z ^ 2 *
              flexYsu h z ^ 2 * flexYsd h z ^ 2) * D := by ring
    _ = 2 * (2 * (B1 ^ 2 - A0 ^ 2 * (u + 1) ^ 2) * (Du * Dd) -
          (u - v + 1) * Msu * (Dsd + Nsd) ^ 2 * Dd - (u + v + 1) * Msd * (Dsu + Nsu) ^ 2 * Du +
          2 * S * ((1 - v ^ 2 + 2 * u ^ 2 + u ^ 2 * v ^ 2 - u ^ 4 + 2 * u * w) * (1 - v ^ 2) ^ 2 -
            Msu * Msd * (u + 1) ^ 2)) := by rw [h12, ht3, ht4, ht56]; ring
    _ = 0 := by rw [hred, mul_zero]
/-- Vanishing of `loopPolynomial cubeGraph` on the genuine 3D flexible double pyramid for ALL
`0 < h` and `z : ℝ` (covering convex `0 ≤ z ≤ 2` and concave `z > 2` and `z < 0`, eq. (1814)). -/
theorem loopPolynomial_cubeGraph_flexDoublePyramid {h : ℝ} (hh : 0 < h) (z : ℝ) :
    loopPolynomial cubeGraph (flexDoublePyramidEdgeWeight h z) = 0 := by
  rw [loopPolynomial_cubeGraph_of_weights (flexDoublePyramidEdgeWeight h z)
    (flexYu h z) (flexYd h z) (flexYs h z) (flexYsu h z) (flexYsd h z)
    (flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight hh z)]
  exact cubeLoopPoly5_flex_eq_zero hh z
/-- Vanishing of the inhomogeneous Ising partition function `isingPartition cubeGraph y` whenever
`tanh (y e) = flexDoublePyramidEdgeWeight h z e` for `0 < h` and `z : ℝ`. -/
theorem isingPartition_cubeGraph_flexDoublePyramid {h : ℝ} (hh : 0 < h) (z : ℝ)
    (y : E(cubeGraph) → ℂ) (hc : ∀ e : E(cubeGraph), Complex.cosh (y e) ≠ 0)
    (ht : ∀ e : E(cubeGraph), Complex.tanh (y e) = flexDoublePyramidEdgeWeight h z e) :
    isingPartition cubeGraph y = 0 := by
  rw [isingPartition_eq_zero_iff_loopPolynomial_eq_zero cubeGraph y hc, funext ht]
  exact loopPolynomial_cubeGraph_flexDoublePyramid hh z
private lemma eq_regularOctahedron_of_sq {P Q R S : EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ dihedralTripleProduct P Q R S)
    (hcos : Real.cos (signedDihedralAngle P Q R S) = 1 / 3)
    (hnc1 : ¬Collinear ℝ ({R, P, Q} : Set (EuclideanSpace ℝ (Fin 3))))
    (hnc2 : ¬Collinear ℝ ({S, Q, P} : Set (EuclideanSpace ℝ (Fin 3))))
    (hsq : edgeGeometricCoupling P Q R S ^ 2 = regularOctahedronCoupling ^ 2) :
    edgeGeometricCoupling P Q R S = regularOctahedronCoupling := by
  have hθ : signedDihedralAngle P Q R S = unsignedDihedralAngle P Q R S :=
    signedDihedralAngle_of_nonneg hT
  have hre_pos : 0 < (edgeGeometricCoupling P Q R S).re := by
    rw [edgeGeometricCoupling_def, geometricCoupling_def, hθ]
    have hmul : (Complex.exp (Complex.I * ((unsignedDihedralAngle P Q R S / 2 : ℝ) : ℂ)) *
        (Real.sqrt (Real.tan (∠ P R Q / 2) * Real.tan (∠ Q S P / 2)) : ℂ)).re =
        Real.cos (unsignedDihedralAngle P Q R S / 2) *
          Real.sqrt (Real.tan (∠ P R Q / 2) * Real.tan (∠ Q S P / 2)) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]; ring
    rw [hmul]
    have hcos_pos : 0 < Real.cos (unsignedDihedralAngle P Q R S / 2) := by
      have hnn := Real.cos_nonneg_of_mem_Icc (half_unsigned_mem_Icc P Q R S)
      have hc2 : 2 * Real.cos (unsignedDihedralAngle P Q R S / 2) ^ 2 = 1 + 1 / 3 := by
        have hc := Real.cos_two_mul (unsignedDihedralAngle P Q R S / 2)
        rw [mul_div_cancel₀ _ two_ne_zero] at hc; rw [hθ, hc] at hcos; linarith
      exact lt_of_le_of_ne hnn fun h0 ↦ by rw [← h0] at hc2; norm_num at hc2
    exact mul_pos hcos_pos (Real.sqrt_pos.mpr (mul_pos
      (tan_half_angle_pos_of_not_collinear hnc1) (tan_half_angle_pos_of_not_collinear hnc2)))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hro : regularOctahedronCoupling.re = Real.sqrt 2 / 3 := by
      rw [regularOctahedronCoupling_def, show (((Real.sqrt 2 : ℂ) + Complex.I) / 3) =
        (((Real.sqrt 2 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      simp
    rw [h, Complex.neg_re, hro] at hre_pos; linarith [Real.sqrt_pos.mpr zero_lt_two]
/-- Regular octahedron specialization at `h = √2, z = 1`: all 12 genuine 3D couplings equal
`regularOctahedronCoupling = (√2 + i) / 3` (lines 1822–1831). -/
theorem flexDoublePyramidEdgeWeight_regular (e : E(cubeGraph)) :
    flexDoublePyramidEdgeWeight (Real.sqrt 2) 1 e = regularOctahedronCoupling := by
  have hh : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hl : flexLowerLen (Real.sqrt 2) 1 = 2 := by
    rw [flexLowerLen_def, Real.sq_sqrt zero_le_two]; norm_num [sqrt4]
  have hL : flexUpperLen (Real.sqrt 2) 1 = 2 := by
    rw [flexUpperLen_def, Real.sq_sqrt zero_le_two]; norm_num [sqrt4]
  have hsq3 : Real.sqrt (1 + Real.sqrt 2 ^ 2) = Real.sqrt 3 := by
    rw [Real.sq_sqrt zero_le_two]; norm_num
  have hm3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hro_sq : regularOctahedronCoupling ^ 2 = (1 + 2 * (Real.sqrt 2 : ℂ) * Complex.I) / 9 := by
    rw [regularOctahedronCoupling_def, div_pow, add_sq,
      show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt zero_le_two, Complex.I_sq]
    ring
  have hnc := flexFaces_not_collinear hh 1
  have hYu : flexYu (Real.sqrt 2) 1 = regularOctahedronCoupling := by
    rw [flexYu_eq hh 1, hL, regularOctahedronCoupling_def]; norm_num
  have hYd : flexYd (Real.sqrt 2) 1 = regularOctahedronCoupling := by
    rw [flexYd_eq hh 1, hl, regularOctahedronCoupling_def]; norm_num
  have hYs : flexYs (Real.sqrt 2) 1 = regularOctahedronCoupling := by
    rw [flexYs_eq hh 1, hl, hL, regularOctahedronCoupling_def]; norm_num; ring
  have hYsu : flexYsu (Real.sqrt 2) 1 = regularOctahedronCoupling := by
    rw [flexYsu_def]; refine eq_regularOctahedron_of_sq (by
      simpa [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def] using
        (dihedralTripleProduct_flexOtherEdges_pos hh 1 4 (by decide) (by decide)).le)
      (by rw [signedDihedralAngle_swap, cos_signedDihedralAngle_BE hh 1, hL, hsq3,
            show Real.sqrt (2 ^ 2 - 1) = Real.sqrt 3 by norm_num, hm3]; norm_num)
      (nc_bca hnc.2.1) hnc.2.2.1
      (by rw [← flexYsu_def, flexYsu_sq_eq hh 1, hl, hL, hro_sq]; push_cast; ring)
  have hYsd : flexYsd (Real.sqrt 2) 1 = regularOctahedronCoupling := by
    rw [flexYsd_def]; refine eq_regularOctahedron_of_sq (by
      simpa [flexEdgeP_def, flexEdgeQ_def, flexEdgeR_def, flexEdgeS_def] using
        (dihedralTripleProduct_flexOtherEdges_pos hh 1 8 (by decide) (by decide)).le)
      (by rw [signedDihedralAngle_swap, cos_signedDihedralAngle_AE hh 1, hl, hsq3,
            show Real.sqrt (2 ^ 2 - 1) = Real.sqrt 3 by norm_num, hm3])
      (nc_bca hnc.2.2.1) (nc_ab hnc.1)
      (by rw [← flexYsd_def, flexYsd_sq_eq hh 1, hl, hL, hro_sq]; push_cast; ring)
  rw [flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight hh 1 e, hYu, hYd, hYs, hYsu, hYsd,
    cubeEdgeWeight_const]

private lemma tanh_ne_one_and_neg_one {y : ℂ} (hc : Complex.cosh y ≠ 0) :
    Complex.tanh y ≠ 1 ∧ Complex.tanh y ≠ -1 := by
  have hid := Complex.cosh_sq_sub_sinh_sq y
  refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · have hsh : Complex.sinh y = Complex.cosh y := by
      rw [Complex.tanh_eq_sinh_div_cosh, div_eq_one_iff_eq hc] at h1
      exact h1
    rw [hsh, sub_self] at hid
    exact zero_ne_one hid
  · have hsh : Complex.sinh y = -Complex.cosh y := by
      rw [Complex.tanh_eq_sinh_div_cosh, div_eq_iff hc] at hm1
      linear_combination hm1
    rw [hsh, neg_sq, sub_self] at hid
    exact zero_ne_one hid

/-- Exact criterion for realizing `flexDoublePyramidEdgeWeight h z` via finite complex Ising
couplings `y : E(cubeGraph) → ℂ` with `cosh(y_e) ≠ 0` and `isingPartition cubeGraph y = 0`:
every parameter pair `(h, z)` with `0 < h` except the two coplanar-right-angle degeneracies
`(1, 2)` and `(1, 0)` (where `Yu = 1` or `Yd = 1`, corresponding to infinite coupling) admits an
explicit non-singular partition-function zero. -/
theorem exists_isingPartition_cubeGraph_flexDoublePyramid_iff {h : ℝ} (hh : 0 < h) (z : ℝ) :
    (∃ y : E(cubeGraph) → ℂ,
      (∀ e : E(cubeGraph), Complex.cosh (y e) ≠ 0) ∧
      (∀ e : E(cubeGraph), Complex.tanh (y e) = flexDoublePyramidEdgeWeight h z e) ∧
      isingPartition cubeGraph y = 0) ↔
    ¬(h = 1 ∧ z = 2) ∧ ¬(h = 1 ∧ z = 0) := by
  constructor
  · rintro ⟨y, hc, ht, _⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      let e0 : E(cubeGraph) := ⟨0, edgeSet_cubeGraph.symm ▸ Set.mem_univ 0⟩
      have h0 := ht e0
      rw [flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight zero_lt_one 2 e0,
        cubeEdgeWeight_zero, flexYu_eq zero_lt_one 2, flexUpperLen_sq] at h0
      norm_num at h0
      exact (tanh_ne_one_and_neg_one (hc e0)).1 h0
    · rintro ⟨rfl, rfl⟩
      let e1 : E(cubeGraph) := ⟨1, edgeSet_cubeGraph.symm ▸ Set.mem_univ 1⟩
      have h1 := ht e1
      rw [flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight zero_lt_one 0 e1,
        cubeEdgeWeight_one, flexYd_eq zero_lt_one 0, flexLowerLen_sq] at h1
      norm_num at h1
      exact (tanh_ne_one_and_neg_one (hc e1)).1 h1
  · rintro ⟨hnu, hnd⟩
    have hL1 : 0 < flexUpperLen h z ^ 2 - 1 := by nlinarith [one_lt_flexUpperLen hh z]
    have hl1 : 0 < flexLowerLen h z ^ 2 - 1 := by nlinarith [one_lt_flexLowerLen hh z]
    have hYu_m1 : flexYu h z ≠ -1 := fun hEq ↦ by
      have hre : (flexYu h z).re = h / (flexUpperLen h z ^ 2 - 1) := by
        rw [flexYu_eq hh z, Complex.div_ofReal_re]
        simp
      rw [hEq, Complex.neg_re, Complex.one_re] at hre
      linarith [div_pos hh hL1]
    have hYu_1 : flexYu h z ≠ 1 := fun hEq ↦ hnu <| by
      have him : (flexYu h z).im = (2 - z) / (flexUpperLen h z ^ 2 - 1) := by
        rw [flexYu_eq hh z, Complex.div_ofReal_im]
        simp
      have hre : (flexYu h z).re = h / (flexUpperLen h z ^ 2 - 1) := by
        rw [flexYu_eq hh z, Complex.div_ofReal_re]
        simp
      rw [hEq, Complex.one_im] at him
      have hz2 : z = 2 := by
        have hsub : 2 - z = 0 := (div_eq_zero_iff.mp him.symm).resolve_right hL1.ne'
        linarith
      rw [hEq, Complex.one_re, eq_div_iff hL1.ne', flexUpperLen_sq, hz2] at hre
      exact ⟨mul_right_cancel₀ hh.ne' (by linarith : h * h = 1 * h), hz2⟩
    have hYd_m1 : flexYd h z ≠ -1 := fun hEq ↦ by
      have hre : (flexYd h z).re = h / (flexLowerLen h z ^ 2 - 1) := by
        rw [flexYd_eq hh z, Complex.div_ofReal_re]
        simp
      rw [hEq, Complex.neg_re, Complex.one_re] at hre
      linarith [div_pos hh hl1]
    have hYd_1 : flexYd h z ≠ 1 := fun hEq ↦ hnd <| by
      have him : (flexYd h z).im = z / (flexLowerLen h z ^ 2 - 1) := by
        rw [flexYd_eq hh z, Complex.div_ofReal_im]
        simp
      have hre : (flexYd h z).re = h / (flexLowerLen h z ^ 2 - 1) := by
        rw [flexYd_eq hh z, Complex.div_ofReal_re]
        simp
      rw [hEq, Complex.one_im] at him
      have hz0 : z = 0 := (div_eq_zero_iff.mp him.symm).resolve_right hl1.ne'
      rw [hEq, Complex.one_re, eq_div_iff hl1.ne', flexLowerLen_sq, hz0] at hre
      exact ⟨mul_right_cancel₀ hh.ne' (by linarith : h * h = 1 * h), hz0⟩
    have hsum_gt2 := two_lt_flexLowerLen_add_flexUpperLen hh z
    have habs_lt2 := abs_lt.mp (abs_flexLowerLen_sub_flexUpperLen_lt_two hh z)
    have hYs_im : 0 < (flexYs h z).im := by
      rw [flexYs_eq hh z, Complex.div_ofReal_im]
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
        Complex.ofReal_im, Complex.I_im, zero_add]
      exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
    have hYs_1 : flexYs h z ≠ 1 := fun hEq ↦ by
      rw [hEq, Complex.one_im] at hYs_im
      linarith
    have hYs_m1 : flexYs h z ≠ -1 := fun hEq ↦ by
      rw [hEq, Complex.neg_im, Complex.one_im, neg_zero] at hYs_im
      linarith
    have hYsu2_im : 0 < (flexYsu h z ^ 2).im := by
      rw [flexYsu_sq_eq hh z, Complex.div_ofReal_im]
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, add_zero,
        one_mul, zero_add]
      exact div_pos (mul_pos (by norm_num) (mul_pos hh (flexUpperLen_pos h z)))
        (mul_pos (mul_pos (by linarith [flexUpperLen_pos h z]) (by linarith)) (by linarith))
    have hYsu_1 : flexYsu h z ≠ 1 := fun hEq ↦ by
      rw [hEq, one_pow, Complex.one_im] at hYsu2_im
      linarith
    have hYsu_m1 : flexYsu h z ≠ -1 := fun hEq ↦ by
      rw [hEq, neg_one_sq, Complex.one_im] at hYsu2_im
      linarith
    have hYsd2_im : 0 < (flexYsd h z ^ 2).im := by
      rw [flexYsd_sq_eq hh z, Complex.div_ofReal_im]
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, add_zero,
        one_mul, zero_add]
      exact div_pos (mul_pos (by norm_num) (mul_pos hh (flexLowerLen_pos h z)))
        (mul_pos (mul_pos (by linarith [flexLowerLen_pos h z]) (by linarith)) (by linarith))
    have hYsd_1 : flexYsd h z ≠ 1 := fun hEq ↦ by
      rw [hEq, one_pow, Complex.one_im] at hYsd2_im
      linarith
    have hYsd_m1 : flexYsd h z ≠ -1 := fun hEq ↦ by
      rw [hEq, neg_one_sq, Complex.one_im] at hYsd2_im
      linarith
    obtain ⟨yu, hyu_c, hyu_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYu_1 hYu_m1
    obtain ⟨yd, hyd_c, hyd_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYd_1 hYd_m1
    obtain ⟨ys, hys_c, hys_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYs_1 hYs_m1
    obtain ⟨ysu, hysu_c, hysu_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYsu_1 hYsu_m1
    obtain ⟨ysd, hysd_c, hysd_t⟩ := exists_cosh_ne_zero_and_tanh_eq hYsd_1 hYsd_m1
    let y : E(cubeGraph) → ℂ := fun e ↦ cubeEdgeWeight yu yd ys ysu ysd e.1
    have hc : ∀ e : E(cubeGraph), Complex.cosh (y e) ≠ 0 := fun ⟨e, _⟩ ↦ by
      fin_cases e
      all_goals
        simp only [y, cubeEdgeWeight_def]
        first | exact hyu_c | exact hyd_c | exact hys_c | exact hysu_c | exact hysd_c
    have ht : ∀ e : E(cubeGraph), Complex.tanh (y e) = flexDoublePyramidEdgeWeight h z e :=
      fun e ↦ by
        rw [flexDoublePyramidEdgeWeight_eq_cubeEdgeWeight hh z e]
        rcases e with ⟨e, _⟩
        fin_cases e
        all_goals
          simp only [y, cubeEdgeWeight_def]
          first | exact hyu_t | exact hyd_t | exact hys_t | exact hysu_t | exact hysd_t
    exact ⟨y, hc, ht, isingPartition_cubeGraph_flexDoublePyramid hh z y hc ht⟩

end Papers.arxiv_2409_11109
