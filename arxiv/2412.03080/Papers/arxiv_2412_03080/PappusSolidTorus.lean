module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.PappusSolidTorusDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Section 5.4.1: Non-Euclidean Solid Torus Volumes

Realization of spherical and hyperbolic solid tori `solidTorus G R r` around
`torusCenterCircle G R` in $\mathbb{S}^3$ and $\mathbb{H}^3$ as genuine
`NonEuclideanPappusSolid G 2` instances (`torusNonEuclideanPappusSolid`) and evaluation via
`totalMass_solid_eq_intervalIntegral` (Theorem 5) to obtain
$2\pi^2 \sin R \sin^2 r$ and $2\pi^2 \sinh R \sinh^2 r$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.torusNonEuclideanCurve`,
  `Papers.arxiv_2412_03080.torusNonEuclideanFrame`,
  `Papers.arxiv_2412_03080.torusNonEuclideanFrameDeriv`:
  arclength center circle and moving $J_4$-orthonormal frame in $\mathbb{S}^3$ and $\mathbb{H}^3$.
* `Papers.arxiv_2412_03080.torusNonEuclideanPappusSolid`,
  `Papers.arxiv_2412_03080.torusPappusSolid_nonEuclidean`,
  `Papers.arxiv_2412_03080.leaf_torusNonEuclideanPappusSolid`,
  `Papers.arxiv_2412_03080.solid_torusNonEuclideanPappusSolid`:
  non-Euclidean `PappusSolid G 2` realization matching `solidTorus G R r`.
* `Papers.arxiv_2412_03080.manifoldTotalMass_solidTorus_spherical`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_solidTorus_hyperbolic`:
  spherical ($2\pi^2 \sin R \sin^2 r$) and hyperbolic ($2\pi^2 \sinh R \sinh^2 r$) torus volumes.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  5.4.1 (lines 2295–2311).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Spherical and Hyperbolic Solid Tori -/

/-- Arclength-parametrized center circle $\mathbf{c}(t)$ of radius `R` in non-Euclidean
$\mathbb{X}^3$. -/
def torusNonEuclideanCurve (G : GeometryKind) (R t : ℝ) : ModelSpace G 3 :=
  ⟨WithLp.toLp 2 ![sinX G R * Real.cos (t / sinX G R),
      sinX G R * Real.sin (t / sinX G R), 0, cosX G R],
    torusPoint_mem_modelSet G R _ _ (Real.cos_sq_add_sin_sq (t / sinX G R))⟩

/-- Moving $J_4$-orthonormal frame $F_t$ along `torusNonEuclideanCurve G R t`. -/
def torusNonEuclideanFrame (G : GeometryKind) (R t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let sR := sinX G R; let cR := cosX G R; let θ := t / sR
  !![-Real.sin θ, cR * Real.cos θ, 0, sR * Real.cos θ;
      Real.cos θ, cR * Real.sin θ, 0, sR * Real.sin θ;
      0,          0,               1, 0;
      0,         -deltaSign G * sR, 0, cR]

/-- Entrywise derivative matrix $F_t'$ of `torusNonEuclideanFrame G R`. -/
def torusNonEuclideanFrameDeriv (G : GeometryKind) (R t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let sR := sinX G R; let cR := cosX G R; let θ := t / sR
  !![-Real.cos θ / sR, -cR * Real.sin θ / sR, 0, -Real.sin θ;
     -Real.sin θ / sR,  cR * Real.cos θ / sR, 0,  Real.cos θ;
      0,                0,                    0,  0;
      0,                0,                    0,  0]

private def torusLeafUpper (r : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then r else 2 * Real.pi

@[simp] private lemma torusLeafUpper_zero (r : ℝ) : torusLeafUpper r 0 = r := by
  simp [torusLeafUpper]

@[simp] private lemma torusLeafUpper_one (r : ℝ) : torusLeafUpper r 1 = 2 * Real.pi := by
  simp [torusLeafUpper]

private def torusSolidUpper (G : GeometryKind) (R r : ℝ) : Fin 3 → ℝ :=
  Fin.cases (2 * Real.pi * sinX G R) (torusLeafUpper r)

@[simp] private lemma torusSolidUpper_zero (G : GeometryKind) (R r : ℝ) :
    torusSolidUpper G R r 0 = 2 * Real.pi * sinX G R := by simp [torusSolidUpper]

@[simp] private lemma torusSolidUpper_succ (G : GeometryKind) (R r : ℝ) (i : Fin 2) :
    torusSolidUpper G R r i.succ = torusLeafUpper r i := by simp [torusSolidUpper]

private lemma sinX_pos_of_torus {G : GeometryKind} (hG : G ≠ .euclidean) {R r : ℝ}
    (hr : 0 < r) (hRr : r < R) (hπ : G = .spherical → R + r < Real.pi) : 0 < sinX G R := by
  cases G
  · exact False.elim (hG rfl)
  · rw [sinX_spherical]
    exact Real.sin_pos_of_pos_of_lt_pi (lt_trans hr hRr) (by linarith [hπ rfl])
  · rw [sinX_hyperbolic]
    exact Real.sinh_pos_iff.mpr (lt_trans hr hRr)

private lemma sinX_pos_of_mem_Ioo {G : GeometryKind} (hG : G ≠ .euclidean) {r u : ℝ}
    (hu : u ∈ Ioo 0 r) (hπr : G = .spherical → r < Real.pi) : 0 < sinX G u := by
  cases G
  · exact False.elim (hG rfl)
  · rw [sinX_spherical]
    exact Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans (hπr rfl))
  · rw [sinX_hyperbolic]
    exact Real.sinh_pos_iff.mpr hu.1

private lemma colVec_torusNonEuclideanFrame_last (G : GeometryKind) (R t : ℝ) :
    colVec (torusNonEuclideanFrame G R t) (Fin.last 3) = (torusNonEuclideanCurve G R t).val := by
  ext i; fin_cases i <;> simp [torusNonEuclideanFrame, torusNonEuclideanCurve, colVec_apply]

private lemma colVec_torusNonEuclideanFrameDeriv_last (G : GeometryKind) (R t : ℝ) :
    colVec (torusNonEuclideanFrameDeriv G R t) (Fin.last 3) =
      colVec (torusNonEuclideanFrame G R t) 0 := by
  ext i; fin_cases i <;> simp [torusNonEuclideanFrameDeriv, torusNonEuclideanFrame, colVec_apply]

private lemma hasDerivAt_torusNonEuclideanFrame (G : GeometryKind) {R : ℝ}
    (hsR : sinX G R ≠ 0) (t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s ↦ torusNonEuclideanFrame G R s i j)
      (torusNonEuclideanFrameDeriv G R t i j) t := by
  have hd : HasDerivAt (fun s ↦ s / sinX G R) (1 / sinX G R) t :=
    (hasDerivAt_id t).div_const (sinX G R)
  have h00 : HasDerivAt (fun s ↦ -Real.sin (s / sinX G R))
      (-Real.cos (t / sinX G R) / sinX G R) t := by
    refine (((Real.hasDerivAt_sin (t / sinX G R)).comp t hd).neg).congr_deriv ?_; ring
  have h01 : HasDerivAt (fun s ↦ cosX G R * Real.cos (s / sinX G R))
      (-cosX G R * Real.sin (t / sinX G R) / sinX G R) t := by
    refine (((Real.hasDerivAt_cos (t / sinX G R)).comp t hd).const_mul (cosX G R)).congr_deriv ?_
    ring
  have h03 : HasDerivAt (fun s ↦ sinX G R * Real.cos (s / sinX G R))
      (-Real.sin (t / sinX G R)) t := by
    refine (((Real.hasDerivAt_cos (t / sinX G R)).comp t hd).const_mul (sinX G R)).congr_deriv ?_
    field_simp [hsR]
  have h10 : HasDerivAt (fun s ↦ Real.cos (s / sinX G R))
      (-Real.sin (t / sinX G R) / sinX G R) t := by
    refine ((Real.hasDerivAt_cos (t / sinX G R)).comp t hd).congr_deriv ?_; ring
  have h11 : HasDerivAt (fun s ↦ cosX G R * Real.sin (s / sinX G R))
      (cosX G R * Real.cos (t / sinX G R) / sinX G R) t := by
    refine (((Real.hasDerivAt_sin (t / sinX G R)).comp t hd).const_mul (cosX G R)).congr_deriv ?_
    ring
  have h13 : HasDerivAt (fun s ↦ sinX G R * Real.sin (s / sinX G R))
      (Real.cos (t / sinX G R)) t := by
    refine (((Real.hasDerivAt_sin (t / sinX G R)).comp t hd).const_mul (sinX G R)).congr_deriv ?_
    field_simp [hsR]
  fin_cases i <;> fin_cases j <;>
    dsimp [torusNonEuclideanFrame, torusNonEuclideanFrameDeriv] <;>
    first | exact h00 | exact h01 | exact h03 | exact h10 | exact h11 | exact h13 |
      exact hasDerivAt_const t (_ : ℝ)

private lemma isJOrthonormal_torusNonEuclideanFrame {G : GeometryKind} (hG : G ≠ .euclidean)
    (R t : ℝ) : IsJOrthonormal G (torusNonEuclideanFrame G R t) := by
  rw [isJOrthonormal_iff_cols]
  have hpy := cosX_sq_add_deltaSign_mul_sinX_sq hG R
  have hd2 := deltaSign_sq G
  have hg00 : gramMatrix G 3 0 0 = 1 := gramMatrix_apply_castSucc_castSucc G 0
  have hg11 : gramMatrix G 3 1 1 = 1 := gramMatrix_apply_castSucc_castSucc G 1
  have hg22 : gramMatrix G 3 2 2 = 1 := gramMatrix_apply_castSucc_castSucc G 2
  have hg33 : gramMatrix G 3 3 3 = deltaSign G := gramMatrix_apply_last_last G 3
  have he (i j : Fin 4) : (colVec (torusNonEuclideanFrame G R t) j).ofLp i =
      torusNonEuclideanFrame G R t i j := colVec_apply _ _ _
  have h0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  have h1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
  have h2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  have h3 : Fin.last 3 = (3 : Fin 4) := rfl
  intro i j
  rw [ambientBilin_apply, Fin.sum_univ_three]
  simp only [he]
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
    rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
      rfl | rfl | rfl | rfl
  all_goals
    simp only [torusNonEuclideanFrame, h0, h1, h2, h3, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    try rw [gramMatrix_apply_of_ne G (by decide)]
  · rw [hg00]; linear_combination Real.sin_sq_add_cos_sq (t / sinX G R)
  · ring
  · ring
  · ring
  · ring
  · rw [hg11]
    linear_combination hpy + cosX G R ^ 2 * Real.cos_sq_add_sin_sq (t / sinX G R) +
      sinX G R ^ 2 * deltaSign G * hd2
  · ring
  · linear_combination cosX G R * sinX G R * Real.cos_sq_add_sin_sq (t / sinX G R) -
      cosX G R * sinX G R * hd2
  · ring
  · ring
  · rw [hg22]; ring
  · ring
  · ring
  · linear_combination cosX G R * sinX G R * Real.cos_sq_add_sin_sq (t / sinX G R) -
      cosX G R * sinX G R * hd2
  · ring
  · rw [hg33]
    linear_combination deltaSign G * hpy +
      sinX G R ^ 2 * Real.cos_sq_add_sin_sq (t / sinX G R) - sinX G R ^ 2 * hd2

private lemma torusNonEuclidean_frameNormalSpeed_eq {G : GeometryKind} (hG : G ≠ .euclidean)
    {R : ℝ} (hsR : sinX G R ≠ 0) (t : ℝ) (φ : Fin 2 → ℝ) :
    frameNormalSpeed G (torusNonEuclideanFrame G R t) (torusNonEuclideanFrameDeriv G R t) φ =
      (cosX G R * sinX G (φ 0) * Real.sin (φ 1) + sinX G R * cosX G (φ 0)) / sinX G R := by
  rw [frameNormalSpeed_def, Fin.sum_univ_two, frameAlpha_eq_ambientBilin,
    frameAlpha_eq_ambientBilin]
  have he (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : (colVec M j).ofLp i = M i j :=
    colVec_apply M j i
  have h0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  have h1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
  have h2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  have h3 : Fin.last 3 = (3 : Fin 4) := rfl
  have ha0 : ambientBilin G 3 (colVec (torusNonEuclideanFrameDeriv G R t) 1)
      (colVec (torusNonEuclideanFrame G R t) 0) = cosX G R / sinX G R := by
    rw [ambientBilin_apply, Fin.sum_univ_three]
    simp only [he, torusNonEuclideanFrame, torusNonEuclideanFrameDeriv, h0, h1, h2, h3,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero]
    linear_combination (cosX G R / sinX G R) * Real.sin_sq_add_cos_sq (t / sinX G R)
  have ha1 : ambientBilin G 3 (colVec (torusNonEuclideanFrameDeriv G R t) 2)
      (colVec (torusNonEuclideanFrame G R t) 0) = 0 := by
    rw [ambientBilin_apply, Fin.sum_univ_three]
    simp only [he, torusNonEuclideanFrame, torusNonEuclideanFrameDeriv, h0, h1, h2, h3,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero]
    ring
  have hcos : ambientBilin G 3 (colVec (torusNonEuclideanFrameDeriv G R t) 3)
      (colVec (torusNonEuclideanFrame G R t) 0) = 1 := by
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, colVec_torusNonEuclideanFrameDeriv_last]
    exact ((isJOrthonormal_iff_cols G _).mp
      (isJOrthonormal_torusNonEuclideanFrame hG R t) 0 0).trans
      (gramMatrix_apply_castSucc_castSucc G 0)
  have hs0 : stdParam G 2 φ 0 = sinX G (φ 0) * Real.sin (φ 1) := by
    change stdParam G 2 φ (0 : Fin 2).castSucc = _
    rw [stdParam_ne_euclidean_castSucc hG]
    change sinX G (φ 0) * unitSphereParam 1 (fun j ↦ φ j.succ) (0 : Fin 1).castSucc = _
    rw [unitSphereParam_succ_castSucc, unitSphereParam_zero]
    simp
  have hs2 : stdParam G 2 φ (Fin.last 2) = cosX G (φ 0) := stdParam_ne_euclidean_last hG φ
  change ambientBilin G 3 (colVec (torusNonEuclideanFrameDeriv G R t) 1)
      (colVec (torusNonEuclideanFrame G R t) 0) * stdParam G 2 φ 0 +
    ambientBilin G 3 (colVec (torusNonEuclideanFrameDeriv G R t) 2)
      (colVec (torusNonEuclideanFrame G R t) 0) * stdParam G 2 φ 1 +
    ambientBilin G 3 (colVec (torusNonEuclideanFrameDeriv G R t) 3)
      (colVec (torusNonEuclideanFrame G R t) 0) * stdParam G 2 φ (Fin.last 2) = _
  rw [ha0, ha1, hcos, hs0, hs2, zero_mul, add_zero, one_mul]
  field_simp [hsR]

private lemma torusNonEuclidean_normalSpeed_pos {G : GeometryKind} (hG : G ≠ .euclidean)
    {R r : ℝ} (hr : 0 < r) (hRr : r < R) (hπ : G = .spherical → R + r < Real.pi) (t : ℝ)
    {φ : Fin 2 → ℝ} (hφ0 : φ 0 ∈ Icc 0 r) :
    0 < frameNormalSpeed G (torusNonEuclideanFrame G R t)
      (torusNonEuclideanFrameDeriv G R t) φ := by
  have hsR := sinX_pos_of_torus hG hr hRr hπ
  rw [torusNonEuclidean_frameNormalSpeed_eq hG hsR.ne']
  refine div_pos ?_ hsR
  cases G
  · exact False.elim (hG rfl)
  · rw [sinX_spherical, cosX_spherical, sinX_spherical, cosX_spherical]
    have hpi := hπ rfl
    have hsφ : 0 ≤ Real.sin (φ 0) := Real.sin_nonneg_of_mem_Icc ⟨hφ0.1, by linarith [hφ0.2]⟩
    have hcs : |Real.cos R * Real.sin (φ 1)| ≤ |Real.cos R| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have h1 := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hcs) hsφ
    have hpos_num : 0 < Real.sin R * Real.cos (φ 0) - |Real.cos R| * Real.sin (φ 0) := by
      by_cases hc : 0 ≤ Real.cos R
      · rw [abs_of_nonneg hc, ← Real.sin_sub]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ0.2]) (by linarith [hφ0.1])
      · push Not at hc; rw [abs_of_neg hc]
        rw [show Real.sin R * Real.cos (φ 0) - -Real.cos R * Real.sin (φ 0) =
          Real.sin (R + φ 0) by rw [Real.sin_add]; ring]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ0.1]) (by linarith [hφ0.2])
    linarith
  · rw [sinX_hyperbolic, cosX_hyperbolic, sinX_hyperbolic, cosX_hyperbolic]
    have hsφ : 0 ≤ Real.sinh (φ 0) := Real.sinh_nonneg_iff.mpr hφ0.1
    have hbd : -Real.cosh R ≤ Real.cosh R * Real.sin (φ 1) := by
      nlinarith [Real.cosh_pos R, (abs_le.mp (Real.abs_sin_le_one (φ 1))).1]
    have h1 : -(Real.cosh R * Real.sinh (φ 0)) ≤
        Real.cosh R * Real.sin (φ 1) * Real.sinh (φ 0) := by
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right hbd hsφ
    have hpos_num : 0 < Real.sinh R * Real.cosh (φ 0) - Real.cosh R * Real.sinh (φ 0) := by
      rw [← Real.sinh_sub]; exact Real.sinh_pos_iff.mpr (sub_pos.mpr (lt_of_le_of_lt hφ0.2 hRr))
    linarith

private def torusPolarVec {G : GeometryKind} (hG : G ≠ .euclidean) (R t : ℝ) :
    PolarVector (torusNonEuclideanCurve G R t) where
  vec := colVec (torusNonEuclideanFrame G R t) 0
  mem_tangent := by
    have horth := (isJOrthonormal_iff_cols G _).mp (isJOrthonormal_torusNonEuclideanFrame hG R t)
      0 (Fin.last 3)
    rw [colVec_torusNonEuclideanFrame_last, ← Fin.castSucc_zero,
      gramMatrix_apply_of_ne G (Fin.castSucc_ne_last 0)] at horth
    cases G <;> [exact False.elim (hG rfl); exact (mem_tangentSpaceAt_spherical _ _).mpr horth;
      exact (mem_tangentSpaceAt_hyperbolic _ _).mpr horth]
  unit_bilin := ((isJOrthonormal_iff_cols G _).mp (isJOrthonormal_torusNonEuclideanFrame hG R t)
    0 0).trans (gramMatrix_apply_castSucc_castSucc G 0)

private lemma leftInv_isJOrthonormal {G : GeometryKind} {n : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F) :
    (gramMatrix G n * Fᵀ * gramMatrix G n) * F = 1 := by
  have h1 : gramMatrix G n * (Fᵀ * gramMatrix G n * F) = gramMatrix G n * gramMatrix G n := by
    rw [(isJOrthonormal_def G F).mp hF]
  rw [gramMatrix_mul_self] at h1; simpa [Matrix.mul_assoc] using h1

private lemma paramVolumeElem_stdParam_two {G : GeometryKind} (hG : G ≠ .euclidean)
    {φ : Fin 2 → ℝ} (h0 : (G = .spherical ∧ φ 0 ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ φ 0)) :
    paramVolumeElem G (jacobianMatrix (stdParam G 2) φ) = sinX G (φ 0) := by
  have hprod : ∏ j : Fin 1, Real.sin (φ j.succ) ^ (1 - 1 - j.1) = 1 := by
    rw [Fin.prod_univ_one]; simp
  rcases h0 with ⟨rfl, hI⟩ | ⟨rfl, hnn⟩
  · rw [paramVolumeElem_stdParam_spherical_of_mem_Icc (m := 1) hI
        (fun j h ↦ False.elim (h (by have := Fin.isLt j; omega))),
      hprod, pow_one, mul_one, sinX_spherical]
  · rw [paramVolumeElem_stdParam_hyperbolic_of_nonneg_mem_Icc (m := 1) hnn
        (fun j h ↦ False.elim (h (by have := Fin.isLt j; omega))),
      hprod, pow_one, mul_one, sinX_hyperbolic]

private lemma paramVolumeElem_hyperplaneParam_two {G : GeometryKind}
    {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : IsJOrthonormal G F) (φ : Fin 2 → ℝ) :
    paramVolumeElem G (jacobianMatrix (hyperplaneParam G F) φ) =
      paramVolumeElem G (jacobianMatrix (stdParam G 2) φ) := by
  let L : Ambient 2 →L[ℝ] Ambient 3 := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (F *ᵥ Fin.cons (0 : ℝ) (WithLp.ofLp v))
      map_add' := fun x y ↦ by
        ext i; change (F *ᵥ Fin.cons (0 : ℝ) (WithLp.ofLp x + WithLp.ofLp y)) i = _
        rw [show Fin.cons (0 : ℝ) (WithLp.ofLp x + WithLp.ofLp y) =
          (Fin.cons (0 : ℝ) (WithLp.ofLp x) : Fin 4 → ℝ) + Fin.cons (0 : ℝ) (WithLp.ofLp y)
          by ext k; exact Fin.cases (by simp) (fun _ ↦ rfl) k, Matrix.mulVec_add]; rfl
      map_smul' := fun r x ↦ by
        ext i; change (F *ᵥ Fin.cons (0 : ℝ) (r • WithLp.ofLp x)) i = _
        rw [show Fin.cons (0 : ℝ) (r • WithLp.ofLp x) =
          r • (Fin.cons (0 : ℝ) (WithLp.ofLp x) : Fin 4 → ℝ) by
            ext k; exact Fin.cases (by simp) (fun _ ↦ rfl) k, Matrix.mulVec_smul]; rfl }
  have hcomp : hyperplaneParam G F = L ∘ stdParam G 2 := by ext ψ i; simp [hyperplaneParam_def, L]
  have hd_std := (contDiff_stdParam G 2).differentiable (by simp) φ
  have hcol (j : Fin 2) : jacobianCol (jacobianMatrix (hyperplaneParam G F) φ) j =
      L (jacobianCol (jacobianMatrix (stdParam G 2) φ) j) := by
    rw [jacobianCol_jacobianMatrix_eq_fderiv_single, jacobianCol_jacobianMatrix_eq_fderiv_single,
      hcomp, fderiv_comp φ L.differentiableAt hd_std, ContinuousLinearMap.comp_apply, L.fderiv]
  have hgram : paramGramMatrix G (jacobianMatrix (hyperplaneParam G F) φ) =
      paramGramMatrix G (jacobianMatrix (stdParam G 2) φ) := by
    ext i j; rw [paramGramMatrix_apply, paramGramMatrix_apply, hcol i, hcol j]
    let u : Fin 2 → Ambient 3 := fun r ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0
      (WithLp.ofLp (jacobianCol (jacobianMatrix (stdParam G 2) φ) r)))
    change ambientBilin G 3 (WithLp.toLp 2 (F *ᵥ WithLp.ofLp (u i)))
        (WithLp.toLp 2 (F *ᵥ WithLp.ofLp (u j))) = _
    rw [ambientBilin_mulVec_of_isJOrthonormal hF (u i) (u j), ambientBilin_apply,
      ambientBilin_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    dsimp only [u]
    have hc0 (r : Fin 2) : Fin.cons (α := fun _ ↦ ℝ) 0
        (WithLp.ofLp (jacobianCol (jacobianMatrix (stdParam G 2) φ) r))
        (0 : Fin 3).castSucc = 0 := by rw [Fin.castSucc_zero, Fin.cons_zero]
    have hc1 (r : Fin 2) : Fin.cons (α := fun _ ↦ ℝ) 0
        (WithLp.ofLp (jacobianCol (jacobianMatrix (stdParam G 2) φ) r))
        (1 : Fin 3).castSucc = WithLp.ofLp (jacobianCol (jacobianMatrix (stdParam G 2) φ) r)
        (0 : Fin 2).castSucc := by
      rw [show (1 : Fin 3).castSucc = Fin.succ (0 : Fin 2).castSucc from rfl, Fin.cons_succ]
    have hc2 (r : Fin 2) : Fin.cons (α := fun _ ↦ ℝ) 0
        (WithLp.ofLp (jacobianCol (jacobianMatrix (stdParam G 2) φ) r))
        (2 : Fin 3).castSucc = WithLp.ofLp (jacobianCol (jacobianMatrix (stdParam G 2) φ) r)
        (1 : Fin 2).castSucc := by
      rw [show (2 : Fin 3).castSucc = Fin.succ (1 : Fin 2).castSucc from rfl, Fin.cons_succ]
    have hc3 (r : Fin 2) : Fin.cons (α := fun _ ↦ ℝ) 0
        (WithLp.ofLp (jacobianCol (jacobianMatrix (stdParam G 2) φ) r)) (Fin.last 3) =
        WithLp.ofLp (jacobianCol (jacobianMatrix (stdParam G 2) φ) r) (Fin.last 2) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [hc0, hc0, hc1, hc1, hc2, hc2, hc3, hc3]; ring
  rw [paramVolumeElem_def, paramVolumeElem_def, hgram]

private lemma recover_stdParam_of_hyperplaneParam_eq {G : GeometryKind}
    {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : IsJOrthonormal G F) {φ₁ φ₂ : Fin 2 → ℝ}
    (hv : hyperplaneParam G F φ₁ = hyperplaneParam G F φ₂) :
    stdParamModel G 2 φ₁ = stdParamModel G 2 φ₂ := by
  rw [hyperplaneParam_def, hyperplaneParam_def] at hv
  have hmul := congrArg ((gramMatrix G 3 * Fᵀ * gramMatrix G 3) *ᵥ ·) (congrArg WithLp.ofLp hv)
  simp only [Matrix.mulVec_mulVec, leftInv_isJOrthonormal hF, Matrix.one_mulVec] at hmul
  exact ModelSpace.ext (by rw [val_stdParamModel, val_stdParamModel]; ext j
                           simpa using congrFun hmul j.succ)

private lemma torusNonEuclidean_leaf_injOn {G : GeometryKind} (hG : G ≠ .euclidean)
    {r : ℝ} (hπ : G = .spherical → r < Real.pi) :
    InjOn (stdParamModel G 2) (Set.univ.pi fun i ↦ Ioo 0 (torusLeafUpper r i)) := by
  intro φ₁ h₁ φ₂ h₂ heq
  have hv := congrArg ModelSpace.val heq; rw [val_stdParamModel, val_stdParamModel] at hv
  have h₁0 : φ₁ 0 ∈ Ioo 0 r := by simpa using h₁ 0 trivial
  have h₂0 : φ₂ 0 ∈ Ioo 0 r := by simpa using h₂ 0 trivial
  have h₁1 : φ₁ 1 ∈ Ioo 0 (2 * Real.pi) := by simpa using h₁ 1 trivial
  have h₂1 : φ₂ 1 ∈ Ioo 0 (2 * Real.pi) := by simpa using h₂ 1 trivial
  have hcos0 : cosX G (φ₁ 0) = cosX G (φ₂ 0) := by
    have hl := congrArg (fun v : Ambient 2 ↦ v (Fin.last 2)) hv
    rwa [stdParam_ne_euclidean_last hG, stdParam_ne_euclidean_last hG] at hl
  have h0_eq : φ₁ 0 = φ₂ 0 := by
    cases G
    · exact False.elim (hG rfl)
    · rw [cosX_spherical, cosX_spherical] at hcos0
      exact Real.injOn_cos ⟨h₁0.1.le, h₁0.2.le.trans (hπ rfl).le⟩
        ⟨h₂0.1.le, h₂0.2.le.trans (hπ rfl).le⟩ hcos0
    · rw [cosX_hyperbolic, cosX_hyperbolic] at hcos0
      rw [← Real.arcosh_cosh h₁0.1.le, hcos0, Real.arcosh_cosh h₂0.1.le]
  have hs0 : sinX G (φ₁ 0) ≠ 0 := (sinX_pos_of_mem_Ioo hG h₁0 hπ).ne'
  have hsin1 : Real.sin (φ₁ 1) = Real.sin (φ₂ 1) := by
    have hi := congrArg (fun v : Ambient 2 ↦ v 0) hv
    change stdParam G 2 φ₁ (0 : Fin 2).castSucc = stdParam G 2 φ₂ (0 : Fin 2).castSucc at hi
    rw [stdParam_ne_euclidean_castSucc hG, stdParam_ne_euclidean_castSucc hG, ← h0_eq] at hi
    have hi' := mul_left_cancel₀ hs0 hi
    change unitSphereParam 1 (fun j ↦ φ₁ j.succ) (0 : Fin 1).castSucc =
      unitSphereParam 1 (fun j ↦ φ₂ j.succ) (0 : Fin 1).castSucc at hi'
    rw [unitSphereParam_succ_castSucc, unitSphereParam_succ_castSucc,
      unitSphereParam_zero, unitSphereParam_zero] at hi'
    simpa only [Fin.succ_zero_eq_one, mul_one] using hi'
  have hcos1 : Real.cos (φ₁ 1) = Real.cos (φ₂ 1) := by
    have hi := congrArg (fun v : Ambient 2 ↦ v 1) hv
    change stdParam G 2 φ₁ (1 : Fin 2).castSucc = stdParam G 2 φ₂ (1 : Fin 2).castSucc at hi
    rw [stdParam_ne_euclidean_castSucc hG, stdParam_ne_euclidean_castSucc hG, ← h0_eq] at hi
    have hi' := mul_left_cancel₀ hs0 hi
    change unitSphereParam 1 (fun j ↦ φ₁ j.succ) (Fin.last 1) =
      unitSphereParam 1 (fun j ↦ φ₂ j.succ) (Fin.last 1) at hi'
    rw [unitSphereParam_succ_last, unitSphereParam_succ_last] at hi'
    simpa only [Fin.succ_zero_eq_one] using hi'
  ext j; fin_cases j; exacts [h0_eq, eq_of_sin_eq_cos_eq_of_mem_Ioo_two_pi h₁1 h₂1 hsin1 hcos1]

private lemma torusNonEuclidean_solid_injOn {G : GeometryKind} (hG : G ≠ .euclidean)
    {R r : ℝ} (hr : 0 < r) (hRr : r < R) (hπ : G = .spherical → R + r < Real.pi) :
    InjOn (pappusSolidParam hG (torusNonEuclideanFrame G R))
      (Set.univ.pi fun k ↦ Ioo 0 (torusSolidUpper G R r k)) := by
  have hsR := sinX_pos_of_torus hG hr hRr hπ
  have hπr : G = .spherical → r < Real.pi := fun h ↦ by linarith [hπ h, hr, hRr]
  intro u₁ hu₁ u₂ hu₂ heq
  have hv := congrArg ModelSpace.val heq
  have hlast (t : ℝ) : colVec (torusNonEuclideanFrame G R t) (Fin.last 3) ∈ modelSet G 3 :=
    colVec_torusNonEuclideanFrame_last G R t ▸ (torusNonEuclideanCurve G R t).property
  rw [pappusSolidParam_def, pappusSolidParam_def,
    val_pappusLeafParam_of_isJOrthonormal hG (isJOrthonormal_torusNonEuclideanFrame hG R _)
      (hlast _),
    val_pappusLeafParam_of_isJOrthonormal hG (isJOrthonormal_torusNonEuclideanFrame hG R _)
      (hlast _)] at hv
  let A (u : Fin 3 → ℝ) : ℝ := sinX G R *
    frameNormalSpeed G (torusNonEuclideanFrame G R (u 0))
      (torusNonEuclideanFrameDeriv G R (u 0)) (fun i ↦ u i.succ)
  have hA_pos : ∀ u ∈ Set.univ.pi (fun k ↦ Ioo 0 (torusSolidUpper G R r k)), 0 < A u := fun u hu ↦
    mul_pos hsR (torusNonEuclidean_normalSpeed_pos hG hr hRr hπ (u 0)
      ⟨(hu 1 trivial).1.le, by
        have h1 := (hu 1 trivial).2.le
        change u 1 ≤ torusSolidUpper G R r (0 : Fin 2).succ at h1
        rwa [torusSolidUpper_succ, torusLeafUpper_zero] at h1⟩)
  have hcoord01 (u : Fin 3 → ℝ) :
      hyperplaneParam G (torusNonEuclideanFrame G R (u 0)) (fun i ↦ u i.succ) 0 =
        A u * Real.cos (u 0 / sinX G R) ∧
      hyperplaneParam G (torusNonEuclideanFrame G R (u 0)) (fun i ↦ u i.succ) 1 =
        A u * Real.sin (u 0 / sinX G R) := by
    have hA_eq : A u = cosX G R * sinX G (u 1) * Real.sin (u 2) + sinX G R * cosX G (u 1) := by
      dsimp only [A]; rw [torusNonEuclidean_frameNormalSpeed_eq hG hsR.ne']
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      field_simp [hsR.ne']
    have hs0 : stdParam G 2 (fun i ↦ u i.succ) 0 = sinX G (u 1) * Real.sin (u 2) := by
      change stdParam G 2 (fun i ↦ u i.succ) (0 : Fin 2).castSucc = _
      rw [stdParam_ne_euclidean_castSucc hG]
      change sinX G (u (0 : Fin 2).succ) *
        unitSphereParam 1 (fun j ↦ u j.succ.succ) (0 : Fin 1).castSucc = _
      rw [unitSphereParam_succ_castSucc, unitSphereParam_zero]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_one]
    have hs2 : stdParam G 2 (fun i ↦ u i.succ) 2 = cosX G (u 1) := by
      change stdParam G 2 (fun i ↦ u i.succ) (Fin.last 2) = cosX G (u (0 : Fin 2).succ)
      exact stdParam_ne_euclidean_last hG (fun i ↦ u i.succ)
    rw [hA_eq, hyperplaneParam_def]
    change (torusNonEuclideanFrame G R (u 0) *ᵥ Fin.cons 0 (stdParam G 2 fun i ↦ u i.succ).ofLp) 0 =
        _ ∧
      (torusNonEuclideanFrame G R (u 0) *ᵥ Fin.cons 0 (stdParam G 2 fun i ↦ u i.succ).ofLp) 1 = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    dsimp [torusNonEuclideanFrame]
    change _ * 0 + _ * (stdParam G 2 fun i ↦ u i.succ) 0 +
        0 * (stdParam G 2 fun i ↦ u i.succ) 1 +
        _ * (stdParam G 2 fun i ↦ u i.succ) 2 = _ ∧
      _ * 0 + _ * (stdParam G 2 fun i ↦ u i.succ) 0 +
        0 * (stdParam G 2 fun i ↦ u i.succ) 1 +
        _ * (stdParam G 2 fun i ↦ u i.succ) 2 = _
    rw [hs0, hs2]
    constructor <;> ring
  obtain ⟨h10, h11⟩ := hcoord01 u₁; obtain ⟨h20, h21⟩ := hcoord01 u₂
  have hv0 := congrArg (fun v : Ambient 3 ↦ v 0) hv
  have hv1 := congrArg (fun v : Ambient 3 ↦ v 1) hv
  rw [h10, h20] at hv0; rw [h11, h21] at hv1
  obtain ⟨_, hu0_eq⟩ := eq_of_scaled_cos_sin_div_eq hsR (hA_pos u₁ hu₁) (hA_pos u₂ hu₂)
    (by simpa using hu₁ 0 trivial) (by simpa using hu₂ 0 trivial) hv0 hv1
  rw [← hu0_eq] at hv
  have htail_eq := torusNonEuclidean_leaf_injOn hG hπr
    (fun j _ ↦ by simpa using hu₁ j.succ trivial)
    (fun j _ ↦ by simpa using hu₂ j.succ trivial)
    (recover_stdParam_of_hyperplaneParam_eq
      (isJOrthonormal_torusNonEuclideanFrame hG R (u₁ 0)) hv)
  ext k; refine Fin.cases hu0_eq (fun j ↦ congrFun htail_eq j) k

private lemma torusNonEuclidean_leaf_props {G : GeometryKind} (hG : G ≠ .euclidean)
    {R r : ℝ} (hr : 0 < r) (hπ : G = .spherical → r < Real.pi) (t : ℝ) :
    let F := torusNonEuclideanFrame G R t
    let c := torusNonEuclideanCurve G R t
    let D := Set.univ.pi fun i : Fin 2 ↦ Icc 0 (torusLeafUpper r i)
    let L := pappusLeafParam hG F '' D
    μHE[2] L ≠ ⊤ ∧ pointInvolution c '' L = L ∧
      manifoldIntegralVec G 2 L 1 = (Real.pi * sinX G r ^ 2) • c.val ∧
      L = Metric.closedBall c r ∩ hyperplaneAt hG (torusPolarVec hG R t) := by
  intro F c D L
  have hF := isJOrthonormal_torusNonEuclideanFrame hG R t
  have hlast := colVec_torusNonEuclideanFrame_last G R t
  have hD_meas : MeasurableSet D := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hval_pt : ∀ φ : Fin 2 → ℝ, (pappusLeafParam hG F φ).val = hyperplaneParam G F φ :=
    fun φ ↦ val_pappusLeafParam_of_isJOrthonormal hG hF (hlast ▸ c.property) φ
  have hval_eq : (fun φ ↦ (pappusLeafParam hG F φ).val) = hyperplaneParam G F := funext hval_pt
  have hcd : ContDiff ℝ ⊤ (fun φ ↦ (pappusLeafParam hG F φ).val) := by
    rw [hval_eq]
    have hcomp : hyperplaneParam G F = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm ∘
        fun φ ↦ F *ᵥ Fin.cons 0 (WithLp.ofLp (stdParam G 2 φ)) := by
      ext φ i; simp [hyperplaneParam_def]
    rw [hcomp]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    simp_rw [Matrix.mulVec, dotProduct]
    refine ContDiff.sum fun k _ ↦ ContDiff.mul contDiff_const ?_
    refine Fin.cases ?_ (fun a ↦ ?_) k
    · simp only [Fin.cons_zero]
      exact contDiff_const
    · simp only [Fin.cons_succ]
      exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (contDiff_stdParam G 2)
  have hhyp : ∀ φ : Fin 2 → ℝ, φ 0 ∈ Icc 0 r →
      (G = .spherical ∧ φ 0 ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ φ 0) := fun φ hφ0 ↦ by
    cases G <;> [exact False.elim (hG rfl); exact Or.inl ⟨rfl, hφ0.1, hφ0.2.trans (hπ rfl).le⟩;
      exact Or.inr ⟨rfl, hφ0.1⟩]
  have hpv_on : ∀ φ ∈ D,
      paramVolumeElem G (jacobianMatrix (fun ψ ↦ (pappusLeafParam hG F ψ).val) φ) =
        sinX G (φ 0) := fun φ hφ ↦ by
    rw [hval_eq, paramVolumeElem_hyperplaneParam_two hF]
    exact paramVolumeElem_stdParam_two hG (hhyp φ (by simpa using hφ 0 trivial))
  have hpv_ne : ∀ φ ∈ Set.univ.pi (fun i ↦ Ioo 0 (torusLeafUpper r i)),
      paramVolumeElem G (jacobianMatrix (fun ψ ↦ (pappusLeafParam hG F ψ).val) φ) ≠ 0 :=
    fun φ hφ ↦ by
      rw [hpv_on φ (Set.pi_mono (fun _ _ ↦ Ioo_subset_Icc_self) hφ)]
      exact (sinX_pos_of_mem_Ioo hG (by simpa using hφ 0 trivial) hπ).ne'
  have hinj : InjOn (pappusLeafParam hG F) (Set.univ.pi fun i ↦ Ioo 0 (torusLeafUpper r i)) :=
    fun φ₁ h₁ φ₂ h₂ heq ↦ torusNonEuclidean_leaf_injOn hG hπ h₁ h₂
      (recover_stdParam_of_hyperplaneParam_eq hF (by
        have hv := congrArg ModelSpace.val heq; rwa [hval_pt, hval_pt] at hv))
  obtain ⟨hmeas_eq, hint_eq⟩ :=
    box_measure_and_setIntegral_eq G 0 (torusLeafUpper r) hcd hpv_ne hinj
  have hD_box : D = Set.univ.pi fun i : Fin 2 ↦ Icc ((0 : Fin 2 → ℝ) i) (torusLeafUpper r i) :=
    rfl
  have hfin : μHE[2] L ≠ ⊤ := by
    change μHE[2] (pappusLeafParam hG F '' D) ≠ ⊤; rw [hD_box, hmeas_eq]
    refine setLIntegral_ofReal_ne_top_of_le (C := max 1 (sinX G r)) hD_meas
      (volume_pi_Icc_lt_top _ _) fun φ hφ ↦ ?_
    rw [hpv_on φ hφ]
    have hφ0 : φ 0 ∈ Icc 0 r := by simpa using hφ 0 trivial
    cases G
    · exact False.elim (hG rfl)
    · rw [sinX_spherical]; exact (Real.sin_le_one _).trans (le_max_left _ _)
    · rw [sinX_hyperbolic, sinX_hyperbolic]
      exact (Real.sinh_le_sinh.mpr hφ0.2).trans (le_max_right _ _)
  have hbilin_c : ∀ φ : Fin 2 → ℝ,
      ambientBilin G 3 (pappusLeafParam hG F φ).val c.val = deltaSign G * cosX G (φ 0) :=
    fun φ ↦ by
      rw [hval_pt, hyperplaneParam_def]
      have hc_eq : c.val = WithLp.toLp 2 (F *ᵥ Pi.single (Fin.last 3) (1 : ℝ)) := by
        ext i; rw [← hlast, colVec_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
      conv_lhs => rw [hc_eq]
      change ambientBilin G 3 (WithLp.toLp 2 (F *ᵥ WithLp.ofLp (WithLp.toLp 2 (Fin.cons 0
        (WithLp.ofLp (stdParam G 2 φ)))))) (WithLp.toLp 2 (F *ᵥ WithLp.ofLp (WithLp.toLp 2
          (Pi.single (Fin.last 3) (1 : ℝ))))) = _
      rw [ambientBilin_mulVec_of_isJOrthonormal hF, ambientBilin_apply, Fin.sum_univ_three]
      simp only [Pi.single_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_add]
      change deltaSign G * (stdParam G 2 φ (Fin.last 2) * 1) = _
      rw [stdParam_ne_euclidean_last hG, mul_one]
  have hdist_pt : ∀ φ ∈ D, dist (pappusLeafParam hG F φ) c = φ 0 := fun φ hφ ↦ by
    have hcos := ModelSpace.cosX_dist_of_ne_euclidean hG (pappusLeafParam hG F φ) c
    rw [hbilin_c φ, ← mul_assoc, deltaSign_mul_self, one_mul] at hcos
    have hφ0 : φ 0 ∈ Icc 0 r := by simpa using hφ 0 trivial
    cases G
    · exact False.elim (hG rfl)
    · rw [cosX_spherical, cosX_spherical] at hcos
      exact Real.injOn_cos (ModelSpace.dist_spherical_mem_Icc _ _)
        ⟨hφ0.1, hφ0.2.trans (hπ rfl).le⟩ hcos
    · simp only [cosX_hyperbolic] at hcos
      rw [← Real.arcosh_cosh dist_nonneg, hcos, Real.arcosh_cosh hφ0.1]
  have hinv : pointInvolution c '' L = L := by
    let reflect (φ : Fin 2 → ℝ) : Fin 2 → ℝ :=
      ![φ 0, if φ 1 ≤ Real.pi then φ 1 + Real.pi else φ 1 - Real.pi]
    have hmem_ref : ∀ φ ∈ D, reflect φ ∈ D := fun φ hφ k _ ↦ by
      fin_cases k
      · simpa [reflect] using hφ 0 trivial
      · have h1 : φ 1 ∈ Icc 0 (2 * Real.pi) := by simpa using hφ 1 trivial
        change (if φ 1 ≤ Real.pi then φ 1 + Real.pi else φ 1 - Real.pi) ∈
          Icc 0 (torusLeafUpper r 1)
        rw [torusLeafUpper_one]
        split_ifs <;> exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hpt_ref : ∀ φ : Fin 2 → ℝ,
        pointInvolution c (pappusLeafParam hG F φ) = pappusLeafParam hG F (reflect φ) := fun φ ↦ by
      refine ModelSpace.ext ?_
      have hstd : Fin.cons 0 (WithLp.ofLp (stdParam G 2 (reflect φ))) =
          ![0, -(stdParam G 2 φ 0), -(stdParam G 2 φ 1), cosX G (φ 0)] := by
        have hs0 (ψ : Fin 2 → ℝ) : stdParam G 2 ψ 0 = sinX G (ψ 0) * Real.sin (ψ 1) := by
          change stdParam G 2 ψ (0 : Fin 2).castSucc = _
          rw [stdParam_ne_euclidean_castSucc hG]
          change sinX G (ψ 0) * unitSphereParam 1 (fun j ↦ ψ j.succ) (0 : Fin 1).castSucc = _
          rw [unitSphereParam_succ_castSucc, unitSphereParam_zero]; simp
        have hs1 (ψ : Fin 2 → ℝ) : stdParam G 2 ψ 1 = sinX G (ψ 0) * Real.cos (ψ 1) := by
          change stdParam G 2 ψ (1 : Fin 2).castSucc = _
          rw [stdParam_ne_euclidean_castSucc hG]
          change sinX G (ψ 0) * unitSphereParam 1 (fun j ↦ ψ j.succ) (Fin.last 1) = _
          rw [unitSphereParam_succ_last]; rfl
        have hsin_r : Real.sin (reflect φ 1) = -Real.sin (φ 1) := by
          dsimp [reflect]; split_ifs <;> [rw [Real.sin_add_pi]; rw [Real.sin_sub_pi]]
        have hcos_r : Real.cos (reflect φ 1) = -Real.cos (φ 1) := by
          dsimp [reflect]; split_ifs <;> [rw [Real.cos_add_pi]; rw [Real.cos_sub_pi]]
        ext k; fin_cases k
        · simp
        · change (stdParam G 2 (reflect φ)) 0 = -((stdParam G 2 φ) 0)
          rw [hs0, hs0, hsin_r]; dsimp [reflect]; ring
        · change (stdParam G 2 (reflect φ)) 1 = -((stdParam G 2 φ) 1)
          rw [hs1, hs1, hcos_r]; dsimp [reflect]; ring
        · change (stdParam G 2 (reflect φ)) (Fin.last 2) = cosX G (φ 0)
          rw [stdParam_ne_euclidean_last hG]; rfl
      have hinv_val : (pointInvolution c (pappusLeafParam hG F φ)).val =
          (2 * cosX G (φ 0)) • c.val - (pappusLeafParam hG F φ).val := by
        cases G
        · exact False.elim (hG rfl)
        · rw [val_pointInvolution_spherical, hbilin_c φ, deltaSign_spherical, one_mul]
        · rw [val_pointInvolution_hyperbolic, hbilin_c φ, deltaSign_hyperbolic]; ring_nf
      rw [hinv_val, hval_pt, hval_pt, hyperplaneParam_def, hyperplaneParam_def, hstd]
      have hci (i : Fin 4) : c.val i = F i 3 := by
        have hcl := congrArg (fun v : Ambient 3 ↦ v i) hlast.symm
        exact hcl.trans (colVec_apply F (Fin.last 3) i)
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change 2 * cosX G (φ 0) * c.val i -
          (F *ᵥ Fin.cons 0 (WithLp.ofLp (stdParam G 2 φ))) i =
        (F *ᵥ ![0, -(stdParam G 2 φ 0), -(stdParam G 2 φ 1), cosX G (φ 0)]) i
      have ha0 : Fin.cons (α := fun _ ↦ ℝ) 0 (WithLp.ofLp (stdParam G 2 φ)) 0 = 0 := by simp
      have ha1 : Fin.cons (α := fun _ ↦ ℝ) 0 (WithLp.ofLp (stdParam G 2 φ)) 1 =
          stdParam G 2 φ 0 := by
        rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) from rfl, Fin.cons_succ]
      have ha2 : Fin.cons (α := fun _ ↦ ℝ) 0 (WithLp.ofLp (stdParam G 2 φ)) 2 =
          stdParam G 2 φ 1 := by
        rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) from rfl, Fin.cons_succ]
      have ha3 : Fin.cons (α := fun _ ↦ ℝ) 0 (WithLp.ofLp (stdParam G 2 φ)) 3 = cosX G (φ 0) := by
        rw [show (3 : Fin 4) = Fin.succ (Fin.last 2) from rfl, Fin.cons_succ]
        exact stdParam_ne_euclidean_last hG φ
      have kb0 : (![0, -(stdParam G 2 φ 0), -(stdParam G 2 φ 1), cosX G (φ 0)] : Fin 4 → ℝ) 0 =
          0 := rfl
      have kb1 : (![0, -(stdParam G 2 φ 0), -(stdParam G 2 φ 1), cosX G (φ 0)] : Fin 4 → ℝ) 1 =
          -(stdParam G 2 φ 0) := rfl
      have kb2 : (![0, -(stdParam G 2 φ 0), -(stdParam G 2 φ 1), cosX G (φ 0)] : Fin 4 → ℝ) 2 =
          -(stdParam G 2 φ 1) := rfl
      have kb3 : (![0, -(stdParam G 2 φ 0), -(stdParam G 2 φ 1), cosX G (φ 0)] : Fin 4 → ℝ) 3 =
          cosX G (φ 0) := rfl
      rw [hci, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, ha0, ha1, ha2, ha3, kb0, kb1, kb2, kb3]
      ring
    have himg : ∀ {y}, y ∈ L → pointInvolution c y ∈ L :=
      fun ⟨φ, hφ, hfy⟩ ↦ hfy ▸ hpt_ref φ ▸ mem_image_of_mem _ (hmem_ref φ hφ)
    exact Subset.antisymm (fun _ ⟨y, hy, hyz⟩ ↦ hyz ▸ himg hy)
      (fun y hy ↦ ⟨pointInvolution c y, himg hy, pointInvolution_apply_pointInvolution c y⟩)
  have hset : L = Metric.closedBall c r ∩ hyperplaneAt hG (torusPolarVec hG R t) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      refine ⟨mem_closedBall.mpr ((hdist_pt φ hφ).symm ▸ by simpa using (hφ 0 trivial).2), ?_⟩
      rw [pappusLeafParam_eq_hyperplaneParamModel hG hF (hlast ▸ c.property)]
      exact hyperplaneParamModel_mem_hyperplaneAt hG (torusPolarVec hG R t) hF rfl hlast φ
    · rintro q ⟨hq_ball, hq_hyp⟩
      rw [mem_closedBall] at hq_ball; rw [mem_hyperplaneAt hG] at hq_hyp
      set w : Fin 4 → ℝ := (gramMatrix G 3 * Fᵀ * gramMatrix G 3) *ᵥ WithLp.ofLp q.val
      have hentry (j : Fin 4) : (Fᵀ *ᵥ (gramMatrix G 3 *ᵥ WithLp.ofLp q.val)) j =
          ambientBilin G 3 q.val (colVec F j) := by
        rw [ambientBilin_eq_dotProduct_mulVec, colVec_def]; rfl
      have hmul_eq : w = gramMatrix G 3 *ᵥ (Fᵀ *ᵥ (gramMatrix G 3 *ᵥ WithLp.ofLp q.val)) := by
        simp [w, ← Matrix.mulVec_mulVec]
      have hw0 : w 0 = 0 := by
        rw [hmul_eq]; change (gramMatrix G 3 *ᵥ _) (0 : Fin 3).castSucc = _
        rw [gramMatrix_def, Matrix.mulVec_diagonal, Fin.snoc_castSucc, ← gramMatrix_def, one_mul,
          Fin.castSucc_zero, hentry 0]
        exact hq_hyp
      have hw3 : w 3 = cosX G (dist q c) := by
        rw [hmul_eq]; change (gramMatrix G 3 *ᵥ _) (Fin.last 3) = _
        rw [gramMatrix_def, Matrix.mulVec_diagonal, Fin.snoc_last, ← gramMatrix_def,
          hentry (Fin.last 3), hlast]
        exact (ModelSpace.cosX_dist_of_ne_euclidean hG q c).symm
      have hq_rec : WithLp.toLp 2 (F *ᵥ w) = q.val := by
        ext i; dsimp only [w]
        rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mpr (leftInv_isJOrthonormal hF),
          Matrix.one_mulVec]
      have hw_sq : w 1 ^ 2 + w 2 ^ 2 = sinX G (dist q c) ^ 2 := by
        have hbil := ambientBilin_mulVec_of_isJOrthonormal hF (WithLp.toLp 2 w) (WithLp.toLp 2 w)
        rw [hq_rec, q.ambientBilin_val_self_of_ne_euclidean hG, ambientBilin_apply,
          Fin.sum_univ_three] at hbil
        change deltaSign G = w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + deltaSign G * (w 3 * w 3) at hbil
        rw [hw0, hw3, mul_zero, zero_add] at hbil
        have hpy := cosX_sq_add_deltaSign_mul_sinX_sq hG (dist q c)
        rw [pow_two, pow_two] at hpy ⊢
        cases G
        · exact False.elim (hG rfl)
        · rw [deltaSign_spherical] at hbil hpy; linarith
        · rw [deltaSign_hyperbolic] at hbil hpy; linarith
      obtain ⟨θ, hθ, hcosθ, hsinθ⟩ := exists_polar_xy (w 2) (w 1)
      have hρ : Real.sqrt (w 2 ^ 2 + w 1 ^ 2) = sinX G (dist q c) := by
        rw [show w 2 ^ 2 + w 1 ^ 2 = sinX G (dist q c) ^ 2 by linarith,
          Real.sqrt_sq (sinX_dist_nonneg hG q c)]
      rw [hρ] at hcosθ hsinθ
      refine ⟨![dist q c, θ], fun k _ ↦ Fin.cases
          (by dsimp only; rw [torusLeafUpper_zero]; exact ⟨dist_nonneg, hq_ball⟩)
          (fun j ↦ by
            dsimp only; rw [Fin.eq_zero j, Fin.succ_zero_eq_one, torusLeafUpper_one]; exact hθ)
          k,
        ModelSpace.ext ?_⟩
      rw [hval_pt, hyperplaneParam_def,
        show Fin.cons 0 (WithLp.ofLp (stdParam G 2 ![dist q c, θ])) = w by
        ext k; fin_cases k
        · exact hw0.symm
        · change stdParam G 2 ![dist q c, θ] (0 : Fin 2).castSucc = w 1
          rw [stdParam_ne_euclidean_castSucc hG]
          change sinX G (dist q c) * unitSphereParam 1 (fun j ↦ ![dist q c, θ] j.succ)
            (0 : Fin 1).castSucc = w 1
          rw [unitSphereParam_succ_castSucc, unitSphereParam_zero, mul_one]; exact hsinθ
        · change stdParam G 2 ![dist q c, θ] (1 : Fin 2).castSucc = w 2
          rw [stdParam_ne_euclidean_castSucc hG]
          change sinX G (dist q c) * unitSphereParam 1 (fun j ↦ ![dist q c, θ] j.succ)
            (Fin.last 1) = w 2
          rw [unitSphereParam_succ_last]; exact hcosθ
        · exact (stdParam_ne_euclidean_last hG _).trans hw3.symm, hq_rec]
  refine ⟨hfin, hinv, ?_, hset⟩
  have hbdd : IsBounded L := hset ▸ Metric.isBounded_closedBall.subset inter_subset_left
  rw [manifoldIntegralVec_eq_integral_cosX_smul_of_pointInvolution hinv hbdd hfin,
    show L = pappusLeafParam hG F '' (Set.univ.pi fun i ↦
      Icc ((0 : Fin 2 → ℝ) i) (torusLeafUpper r i)) from rfl, hint_eq]
  let f : Fin 2 → ℝ → ℝ := Fin.cases (fun u ↦ cosX G u * sinX G u ^ 1) (fun _ _ ↦ 1)
  have hf0 (x : ℝ) : f 0 x = cosX G x * sinX G x ^ 1 := rfl
  have hf1 (x : ℝ) : f 1 x = 1 := rfl
  have hcongr : (∫ φ in D, paramVolumeElem G
      (jacobianMatrix (fun ψ ↦ (pappusLeafParam hG F ψ).val) φ) •
        cosX G (dist (pappusLeafParam hG F φ) c)) =
      ∫ φ in D, ∏ i : Fin 2, f i (φ i) :=
    setIntegral_congr_fun hD_meas fun φ hφ ↦ by
      rw [hpv_on φ hφ, hdist_pt φ hφ, smul_eq_mul, Fin.prod_univ_two, hf0, hf1]; ring
  have hpi : (∫ φ in D, ∏ i : Fin 2, f i (φ i)) = Real.pi * sinX G r ^ 2 := by
    rw [show D = Set.univ.pi (fun i ↦ Icc 0 (torusLeafUpper r i)) from rfl, volume_pi,
      Measure.restrict_pi_pi, MeasureTheory.integral_fin_nat_prod_eq_prod f, Fin.prod_univ_two,
      torusLeafUpper_zero, torusLeafUpper_one]
    simp_rw [hf0, hf1]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le,
      integral_cosX_mul_sinX_pow G 1 r, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * Real.pi)]
    simp; ring
  rw [← hD_box, hcongr, hpi]

private lemma contDiff_torusNonEuclideanSolidParam {G : GeometryKind} (hG : G ≠ .euclidean)
    (R : ℝ) : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦
      (pappusSolidParam hG (torusNonEuclideanFrame G R) u).val) := by
  have hval : (fun u : Fin 3 → ℝ ↦ (pappusSolidParam hG (torusNonEuclideanFrame G R) u).val) =
      fun u ↦ WithLp.toLp 2 (torusNonEuclideanFrame G R (u 0) *ᵥ
        Fin.cons 0 (WithLp.ofLp (stdParam G 2 (fun j ↦ u j.succ)))) :=
    funext fun u ↦ by
      rw [pappusSolidParam_def, val_pappusLeafParam_of_isJOrthonormal hG
        (isJOrthonormal_torusNonEuclideanFrame hG R (u 0))
        (colVec_torusNonEuclideanFrame_last G R (u 0) ▸
          (torusNonEuclideanCurve G R (u 0)).property), hyperplaneParam_def]
  rw [hval]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  simp_rw [Matrix.mulVec, dotProduct]
  refine ContDiff.sum fun k _ ↦ ContDiff.mul ?_ ?_
  · have hdiv : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ u 0 / sinX G R) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).div_const _
    have hns : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ -Real.sin (u 0 / sinX G R)) :=
      (Real.contDiff_sin.comp hdiv).neg
    have hc : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ Real.cos (u 0 / sinX G R)) :=
      Real.contDiff_cos.comp hdiv
    have hcc : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ cosX G R * Real.cos (u 0 / sinX G R)) :=
      contDiff_const.mul hc
    have hcs : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ cosX G R * Real.sin (u 0 / sinX G R)) :=
      contDiff_const.mul (Real.contDiff_sin.comp hdiv)
    have hsc : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ sinX G R * Real.cos (u 0 / sinX G R)) :=
      contDiff_const.mul hc
    have hss : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ sinX G R * Real.sin (u 0 / sinX G R)) :=
      contDiff_const.mul (Real.contDiff_sin.comp hdiv)
    fin_cases i <;> fin_cases k <;> simp only [torusNonEuclideanFrame, Matrix.of_apply] <;>
      first | exact hns | exact hcc | exact hsc | exact hc | exact hcs | exact hss |
        exact contDiff_const
  · refine Fin.cases contDiff_const (fun a ↦ ?_) k
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp ((contDiff_stdParam G 2).comp
      (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j.succ))

private lemma torusNonEuclidean_solid_eq_image {G : GeometryKind} (hG : G ≠ .euclidean)
    (R r : ℝ) : (⋃ t ∈ Icc 0 (2 * Real.pi * sinX G R),
      pappusLeafParam hG (torusNonEuclideanFrame G R t) ''
        (Set.univ.pi fun i : Fin 2 ↦ Icc 0 (torusLeafUpper r i))) =
      pappusSolidParam hG (torusNonEuclideanFrame G R) ''
        (Set.univ.pi fun k : Fin 3 ↦ Icc 0 (torusSolidUpper G R r k)) := by
  ext q; simp only [mem_iUnion, mem_image, pappusSolidParam_def, Set.mem_univ_pi,
    Fin.forall_fin_succ]
  exact ⟨by rintro ⟨t, ht, φ, hφ, rfl⟩; exact ⟨Fin.cons t φ, ⟨ht, hφ⟩, rfl⟩,
    by rintro ⟨u, ⟨hu0, htail⟩, rfl⟩; exact ⟨u 0, hu0, fun i ↦ u i.succ, htail, rfl⟩⟩

private lemma mem_pi_Ioo_of_sdiff {G : GeometryKind} (R r : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ {u : Fin 3 → ℝ | u 0 ∈ Ioo 0 (2 * Real.pi * sinX G R) ∧
      (fun i : Fin 2 ↦ u i.succ) ∈ Set.univ.pi fun i ↦ Icc 0 (torusLeafUpper r i)} \
        ((Set.univ.pi fun k : Fin 3 ↦ Icc 0 (torusSolidUpper G R r k)) \
          (Set.univ.pi fun k : Fin 3 ↦ Ioo 0 (torusSolidUpper G R r k)))) :
    u ∈ Set.univ.pi fun k ↦ Ioo 0 (torusSolidUpper G R r k) := by
  rcases hu with ⟨⟨hu0, htail⟩, hnz⟩
  exact Set.mem_univ_pi.mpr fun k ↦ by_contra fun hnot ↦ hnz
    ⟨Set.mem_univ_pi.mpr (Fin.cases (Ioo_subset_Icc_self hu0) (fun i ↦ htail i trivial)),
      fun hall ↦ hnot (hall k trivial)⟩

/-- Genuine `NonEuclideanPappusSolid G 2` realizing spherical and hyperbolic solid tori. -/
def torusNonEuclideanPappusSolid {G : GeometryKind} (hG : G ≠ .euclidean) {R r : ℝ}
    (hr : 0 < r) (hRr : r < R) (hπ : G = .spherical → R + r < Real.pi) :
    NonEuclideanPappusSolid G 2 where
  hG := hG
  a := 0
  b := 2 * Real.pi * sinX G R
  hab := mul_nonneg (by positivity) (sinX_pos_of_torus hG hr hRr hπ).le
  c := torusNonEuclideanCurve G R
  hc_inj t₁ ht₁ t₂ ht₂ heq := by
    have hsR := sinX_pos_of_torus hG hr hRr hπ
    have hv := congrArg ModelSpace.val heq
    have hv0 := congrArg (fun v : Ambient 3 ↦ v 0) hv
    have hv1 := congrArg (fun v : Ambient 3 ↦ v 1) hv
    simp only [torusNonEuclideanCurve, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv0 hv1
    exact (eq_of_scaled_cos_sin_div_eq hsR hsR hsR ht₁ ht₂ hv0 hv1).2
  F := torusNonEuclideanFrame G R
  FDeriv := torusNonEuclideanFrameDeriv G R
  hF_deriv t _ i j :=
    (hasDerivAt_torusNonEuclideanFrame G (sinX_pos_of_torus hG hr hRr hπ).ne' t i
      j).hasDerivWithinAt
  hFDeriv_cont := by
    refine Continuous.continuousOn (continuous_matrix fun i j ↦ ?_)
    have hθ : Continuous fun s : ℝ ↦ s / sinX G R := continuous_id.div_const _
    have h00 : Continuous fun s : ℝ ↦ -Real.cos (s / sinX G R) / sinX G R :=
      (Real.continuous_cos.comp hθ).neg.div_const _
    have h01 : Continuous fun s : ℝ ↦ -cosX G R * Real.sin (s / sinX G R) / sinX G R :=
      ((continuous_const : Continuous fun _ : ℝ ↦ -cosX G R).mul
        (Real.continuous_sin.comp hθ)).div_const _
    have h03 : Continuous fun s : ℝ ↦ -Real.sin (s / sinX G R) :=
      (Real.continuous_sin.comp hθ).neg
    have h10 : Continuous fun s : ℝ ↦ -Real.sin (s / sinX G R) / sinX G R :=
      (Real.continuous_sin.comp hθ).neg.div_const _
    have h11 : Continuous fun s : ℝ ↦ cosX G R * Real.cos (s / sinX G R) / sinX G R :=
      (continuous_const.mul (Real.continuous_cos.comp hθ)).div_const _
    have h13 : Continuous fun s : ℝ ↦ Real.cos (s / sinX G R) :=
      Real.continuous_cos.comp hθ
    fin_cases i <;> fin_cases j <;>
      dsimp only [torusNonEuclideanFrameDeriv, Matrix.of_apply] <;>
      first | exact h00 | exact h01 | exact h03 | exact h10 | exact h11 | exact h13 |
        exact continuous_const
  hF_orth t _ := isJOrthonormal_torusNonEuclideanFrame hG R t
  hF_last t _ := colVec_torusNonEuclideanFrame_last G R t
  ht_tan t _ := by
    have horth := (isJOrthonormal_iff_cols G _).mp (isJOrthonormal_torusNonEuclideanFrame hG R t) 0
      (Fin.last 3)
    rw [colVec_torusNonEuclideanFrame_last, ← colVec_torusNonEuclideanFrameDeriv_last,
      gramMatrix_apply_of_ne G (by decide)] at horth
    cases G <;> [exact False.elim (hG rfl); exact (mem_tangentSpaceAt_spherical _ _).mpr horth;
      exact (mem_tangentSpaceAt_hyperbolic _ _).mpr horth]
  ht_unit t _ := by
    rw [colVec_torusNonEuclideanFrameDeriv_last]
    exact ((isJOrthonormal_iff_cols G _).mp
      (isJOrthonormal_torusNonEuclideanFrame hG R t) 0 0).trans
      (gramMatrix_apply_castSucc_castSucc G 0)
  hpolar_nonneg t _ := by
    rw [colVec_torusNonEuclideanFrameDeriv_last, ((isJOrthonormal_iff_cols G _).mp
      (isJOrthonormal_torusNonEuclideanFrame hG R t) 0 0).trans
      (gramMatrix_apply_castSucc_castSucc G 0)]
    exact zero_le_one
  D _ := Set.univ.pi fun i : Fin 2 ↦ Icc 0 (torusLeafUpper r i)
  hΩ_meas := by
    rw [show {u : Fin 3 → ℝ | u 0 ∈ Icc 0 (2 * Real.pi * sinX G R) ∧
        (fun i : Fin 2 ↦ u i.succ) ∈ Set.univ.pi fun i ↦ Icc 0 (torusLeafUpper r i)} =
        Set.univ.pi fun k ↦ Icc 0 (torusSolidUpper G R r k) by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_succ]; rfl]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  Z_leaf _ := (Set.univ.pi fun i : Fin 2 ↦ Icc 0 (torusLeafUpper r i)) \
    (Set.univ.pi fun i : Fin 2 ↦ Ioo 0 (torusLeafUpper r i))
  hZ_leaf_meas _ _ := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).diff
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  hZ_leaf_vol _ _ := by
    rw [inter_eq_right.mpr sdiff_subset]
    exact (MeasureTheory.measure_sdiff (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
      ((measure_mono (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)).trans_lt
        (volume_pi_Icc_lt_top 0 (torusLeafUpper r))).ne).trans (by
      rw [volume_pi, Measure.pi_pi, Measure.pi_pi]
      simp [Real.volume_Icc, Real.volume_Ioo])
  hleaf_reg t _ φ hφ := by
    rw [Set.sdiff_sdiff_right_self,
      inter_eq_right.mpr (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)] at hφ
    have h0 : φ 0 ∈ Ioo 0 r := by
      have hφ0 := hφ 0 trivial
      change φ 0 ∈ Ioo 0 (torusLeafUpper r 0) at hφ0
      rwa [torusLeafUpper_zero] at hφ0
    have hπr : G = .spherical → r < Real.pi := fun h ↦ by linarith [hπ h, hr, hRr]
    rw [injective_fderiv_stdParam_iff_paramVolumeElem_ne_zero]
    rw [paramVolumeElem_stdParam_two hG (by
      cases G with
      | euclidean => exact False.elim (hG rfl)
      | spherical => exact Or.inl ⟨rfl, h0.1.le, h0.2.le.trans (hπr rfl).le⟩
      | hyperbolic => exact Or.inr ⟨rfl, h0.1.le⟩)]
    exact (sinX_pos_of_mem_Ioo hG h0 hπr).ne'
  hleaf_inj t _ := by
    rw [Set.sdiff_sdiff_right_self,
      inter_eq_right.mpr (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)]
    exact torusNonEuclidean_leaf_injOn hG fun h ↦ by linarith [hπ h, hr, hRr]
  Z_solid := (Set.univ.pi fun k : Fin 3 ↦ Icc 0 (torusSolidUpper G R r k)) \
    (Set.univ.pi fun k : Fin 3 ↦ Ioo 0 (torusSolidUpper G R r k))
  hZ_solid_meas := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).diff
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  hZ_solid_vol := by
    rw [show {u : Fin 3 → ℝ | u 0 ∈ Icc 0 (2 * Real.pi * sinX G R) ∧
        (fun i : Fin 2 ↦ u i.succ) ∈ Set.univ.pi fun i ↦ Icc 0 (torusLeafUpper r i)} =
        Set.univ.pi fun k ↦ Icc 0 (torusSolidUpper G R r k) by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_succ]; rfl,
      inter_eq_right.mpr sdiff_subset]
    exact (MeasureTheory.measure_sdiff (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
      ((measure_mono (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)).trans_lt
        (volume_pi_Icc_lt_top 0 (torusSolidUpper G R r))).ne).trans (by
      rw [volume_pi, Measure.pi_pi, Measure.pi_pi]
      simp [Real.volume_Icc, Real.volume_Ioo])
  hsolid_reg u hu := by
    have hsR := sinX_pos_of_torus hG hr hRr hπ
    have hmem := mem_pi_Ioo_of_sdiff R r hu
    have hu1 : Fin.tail u 0 ∈ Ioo 0 r := by
      have h1 := hmem (0 : Fin 2).succ trivial
      change Fin.tail u 0 ∈ Ioo 0 (torusSolidUpper G R r (0 : Fin 2).succ) at h1
      rwa [torusSolidUpper_succ, torusLeafUpper_zero] at h1
    have hπr : G = .spherical → r < Real.pi := fun h ↦ by linarith [hπ h, hr, hRr]
    rw [← Fin.cons_self_tail u]
    refine (injective_fderiv_pappusAmbientParam_cons_iff hG (I := univ) Filter.univ_mem
      (fun s _ ↦ isJOrthonormal_torusNonEuclideanFrame hG R s)
      (fun s _ ↦ colVec_torusNonEuclideanFrame_last G R s ▸
        (torusNonEuclideanCurve G R s).property)
      (hasDerivAt_torusNonEuclideanFrame G hsR.ne' (u 0)) (Fin.tail u)).mpr ⟨?_, ?_⟩
    · exact (torusNonEuclidean_normalSpeed_pos hG hr hRr hπ (u 0) (Ioo_subset_Icc_self hu1)).ne'
    · rw [injective_fderiv_stdParam_iff_paramVolumeElem_ne_zero]
      rw [paramVolumeElem_stdParam_two hG (by
        cases G with
        | euclidean => exact False.elim (hG rfl)
        | spherical => exact Or.inl ⟨rfl, hu1.1.le, hu1.2.le.trans (hπr rfl).le⟩
        | hyperbolic => exact Or.inr ⟨rfl, hu1.1.le⟩)]
      exact (sinX_pos_of_mem_Ioo hG hu1 hπr).ne'
  hsolid_inj := (torusNonEuclidean_solid_injOn hG hr hRr hπ).mono fun _ hu ↦
    mem_pi_Ioo_of_sdiff R r hu
  hspeed_sign t _ := Or.inl fun φ hφ ↦ by
    have hφ0 : φ 0 ∈ Icc 0 r := by
      have h0 := hφ.1 0 trivial
      change φ 0 ∈ Icc 0 (torusLeafUpper r 0) at h0
      rwa [torusLeafUpper_zero] at h0
    exact (torusNonEuclidean_normalSpeed_pos hG hr hRr hπ t hφ0).le
  ρ := 1
  hρ_nonneg _ _ := zero_le_one
  hsolid_bdd := by
    rw [torusNonEuclidean_solid_eq_image hG R r]
    exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (ModelSpace.isInducing_val.continuous_iff.mpr
        (contDiff_torusNonEuclideanSolidParam hG R).continuous)).isBounded
  hρ_solid_int := by
    have hsR := sinX_pos_of_torus hG hr hRr hπ
    have hπr : G = .spherical → r < Real.pi := fun h ↦ by linarith [hπ h, hr, hRr]
    set Ω := Set.univ.pi fun k : Fin 3 ↦ Icc 0 (torusSolidUpper G R r k)
    have hval_amb : (fun u : Fin 3 → ℝ ↦
        (pappusSolidParam hG (torusNonEuclideanFrame G R) u).val) =
        pappusAmbientParam G (torusNonEuclideanFrame G R) := funext fun u ↦ by
      rw [pappusSolidParam_def, val_pappusLeafParam_of_isJOrthonormal hG
        (isJOrthonormal_torusNonEuclideanFrame hG R (u 0))
        (colVec_torusNonEuclideanFrame_last G R (u 0) ▸
          (torusNonEuclideanCurve G R (u 0)).property), pappusAmbientParam_def]
    have hpv_on : ∀ u ∈ Ω, paramVolumeElem G (jacobianMatrix (fun v ↦
        (pappusSolidParam hG (torusNonEuclideanFrame G R) v).val) u) =
        frameNormalSpeed G (torusNonEuclideanFrame G R (u 0))
          (torusNonEuclideanFrameDeriv G R (u 0)) (Fin.tail u) * sinX G (u 1) := fun u hu ↦ by
      have hskew : (frameConnMatrix G (torusNonEuclideanFrame G R (u 0))
          (torusNonEuclideanFrameDeriv G R (u 0)))ᵀ =
          -frameConnMatrix G (torusNonEuclideanFrame G R (u 0))
            (torusNonEuclideanFrameDeriv G R (u 0)) :=
        transpose_frameConnMatrix (mem_univ (u 0)) (isOpen_univ.uniqueDiffWithinAt (mem_univ (u 0)))
          (fun s _ ↦ isJOrthonormal_torusNonEuclideanFrame hG R s)
          (fun i k ↦ (hasDerivAt_torusNonEuclideanFrame G hsR.ne' (u 0) i k).hasDerivWithinAt)
      rw [hval_amb, ← Fin.cons_self_tail u, paramVolumeElem_pappusAmbientParam_cons hG
        (isJOrthonormal_torusNonEuclideanFrame hG R (u 0))
        (hasDerivAt_torusNonEuclideanFrame G hsR.ne' (u 0)) hskew (Fin.tail u)]
      have hu1 : u 1 ∈ Icc 0 r := by
        have h1 := hu (0 : Fin 2).succ trivial
        change u (0 : Fin 2).succ ∈ Icc 0 (torusSolidUpper G R r (0 : Fin 2).succ) at h1
        rwa [torusSolidUpper_succ, torusLeafUpper_zero] at h1
      rw [abs_of_pos (torusNonEuclidean_normalSpeed_pos hG hr hRr hπ (u 0) hu1)]
      congr 1
      refine paramVolumeElem_stdParam_two hG ?_
      cases G with
      | euclidean => exact False.elim (hG rfl)
      | spherical => exact Or.inl ⟨rfl, hu1.1, hu1.2.trans (hπr rfl).le⟩
      | hyperbolic => exact Or.inr ⟨rfl, hu1.1⟩
    have hpv_ne : ∀ u ∈ Set.univ.pi (fun k ↦ Ioo 0 (torusSolidUpper G R r k)),
        paramVolumeElem G (jacobianMatrix (fun v ↦
          (pappusSolidParam hG (torusNonEuclideanFrame G R) v).val) u) ≠ 0 := fun u hu ↦ by
      rw [hpv_on u (Set.pi_mono (fun _ _ ↦ Ioo_subset_Icc_self) hu)]
      have h1 : u 1 ∈ Ioo 0 r := by
        have h1' := hu (0 : Fin 2).succ trivial
        change u (0 : Fin 2).succ ∈ Ioo 0 (torusSolidUpper G R r (0 : Fin 2).succ) at h1'
        rwa [torusSolidUpper_succ, torusLeafUpper_zero] at h1'
      exact mul_ne_zero (torusNonEuclidean_normalSpeed_pos hG hr hRr hπ (u 0)
        (Ioo_subset_Icc_self h1)).ne' (sinX_pos_of_mem_Ioo hG h1 hπr).ne'
    obtain ⟨hmeas_eq, _⟩ := box_measure_and_setIntegral_eq.{0} G 0 (torusSolidUpper G R r)
      (contDiff_torusNonEuclideanSolidParam hG R) hpv_ne
      (torusNonEuclidean_solid_injOn hG hr hRr hπ)
    have hC : ∃ C : ℝ, ∀ u ∈ Ω, paramVolumeElem G (jacobianMatrix (fun v ↦
        (pappusSolidParam hG (torusNonEuclideanFrame G R) v).val) u) ≤ C := by
      refine ⟨((|cosX G R| * max 1 (sinX G r) + sinX G R * max 1 (cosX G r)) / sinX G R) *
          max 1 (sinX G r), fun u hu ↦ ?_⟩
      rw [hpv_on u hu, torusNonEuclidean_frameNormalSpeed_eq hG hsR.ne']
      have hu1 : u 1 ∈ Icc 0 r := by
        have h1 := hu (0 : Fin 2).succ trivial
        change u (0 : Fin 2).succ ∈ Icc 0 (torusSolidUpper G R r (0 : Fin 2).succ) at h1
        rwa [torusSolidUpper_succ, torusLeafUpper_zero] at h1
      have hsin_nn : 0 ≤ sinX G (u 1) := by
        cases G with
        | euclidean => exact False.elim (hG rfl)
        | spherical =>
            rw [sinX_spherical]
            exact Real.sin_nonneg_of_mem_Icc ⟨hu1.1, hu1.2.trans (hπr rfl).le⟩
        | hyperbolic => rw [sinX_hyperbolic]; exact Real.sinh_nonneg_iff.mpr hu1.1
      have hsin_le : sinX G (u 1) ≤ max 1 (sinX G r) := by
        cases G with
        | euclidean => exact False.elim (hG rfl)
        | spherical => rw [sinX_spherical]; exact (Real.sin_le_one _).trans (le_max_left _ _)
        | hyperbolic =>
            rw [sinX_hyperbolic, sinX_hyperbolic]
            exact (Real.sinh_le_sinh.mpr hu1.2).trans (le_max_right _ _)
      have hcos_le : cosX G (u 1) ≤ max 1 (cosX G r) := by
        cases G with
        | euclidean => exact False.elim (hG rfl)
        | spherical => rw [cosX_spherical]; exact (Real.cos_le_one _).trans (le_max_left _ _)
        | hyperbolic =>
            rw [cosX_hyperbolic, cosX_hyperbolic]
            exact (Real.cosh_le_cosh.mpr (by
              rw [abs_of_nonneg hu1.1, abs_of_nonneg hr.le]; exact hu1.2)).trans (le_max_right _ _)
      refine mul_le_mul (div_le_div_of_nonneg_right (add_le_add ?_
        (mul_le_mul_of_nonneg_left hcos_le hsR.le)) hsR.le) hsin_le hsin_nn (by positivity)
      calc cosX G R * sinX G (u 1) * Real.sin (u 2)
          ≤ |cosX G R| * sinX G (u 1) * |Real.sin (u 2)| := by
            refine (le_abs_self _).trans_eq ?_; rw [abs_mul, abs_mul, abs_of_nonneg hsin_nn]
        _ ≤ |cosX G R| * max 1 (sinX G r) * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left hsin_le (abs_nonneg _)) (Real.abs_sin_le_one _)
            (abs_nonneg _) (by positivity)
        _ = |cosX G R| * max 1 (sinX G r) := mul_one _
    rcases hC with ⟨C, hC⟩
    rw [torusNonEuclidean_solid_eq_image hG R r]
    exact MeasureTheory.integrableOn_const (hs := by
      rw [show (fun k ↦ Icc (0 : ℝ) (torusSolidUpper G R r k)) =
        fun i ↦ Icc ((0 : Fin 3 → ℝ) i) (torusSolidUpper G R r i) from rfl, hmeas_eq]
      exact setLIntegral_ofReal_ne_top_of_le (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        (volume_pi_Icc_lt_top _ _) hC)
  hρ_leaf_int t _ := MeasureTheory.integrableOn_const (hs :=
    (torusNonEuclidean_leaf_props hG (R := R) hr (fun h ↦ by linarith [hπ h, hr, hRr]) t).1)
  hleaf_centroid t _ := by
    have hvec :=
      (torusNonEuclidean_leaf_props hG (R := R) hr (fun h ↦ by linarith [hπ h, hr, hRr]) t).2.2.1
    rw [hvec]
    exact congrArg (· • (torusNonEuclideanCurve G R t).val)
      (manifoldCenteredMass_eq_of_integralVec_nonneg (fun _ _ ↦ zero_le_one)
        (by positivity) hvec).symm

/-- Unified `PappusSolid G 2` wrapper for `torusNonEuclideanPappusSolid`. -/
def torusPappusSolid_nonEuclidean {G : GeometryKind} (hG : G ≠ .euclidean) {R r : ℝ}
    (hr : 0 < r) (hRr : r < R) (hπ : G = .spherical → R + r < Real.pi) : PappusSolid G 2 :=
  PappusSolid.nonEuclidean (torusNonEuclideanPappusSolid hG hr hRr hπ)

/-- Each non-Euclidean leaf equals
`Metric.closedBall (P.c t) r ∩ hyperplaneAt hG (P.polarVec ht)`. -/
theorem leaf_torusNonEuclideanPappusSolid {G : GeometryKind} (hG : G ≠ .euclidean) {R r : ℝ}
    (hr : 0 < r) (hRr : r < R) (hπ : G = .spherical → R + r < Real.pi) {t : ℝ}
    (ht : t ∈ Icc (torusNonEuclideanPappusSolid hG hr hRr hπ).a
      (torusNonEuclideanPappusSolid hG hr hRr hπ).b) :
    (torusNonEuclideanPappusSolid hG hr hRr hπ).leaf t =
      Metric.closedBall ((torusNonEuclideanPappusSolid hG hr hRr hπ).c t) r ∩
        hyperplaneAt hG ((torusNonEuclideanPappusSolid hG hr hRr hπ).polarVec ht) := by
  let P := torusNonEuclideanPappusSolid hG hr hRr hπ
  have hpol : P.polarVec ht = torusPolarVec hG R t :=
    PolarVector.ext
      (by rw [NonEuclideanPappusSolid.vec_polarVec, NonEuclideanPappusSolid.pVec_def]; rfl)
  change P.leaf t = Metric.closedBall (P.c t) r ∩ hyperplaneAt hG (P.polarVec ht)
  rw [P.leaf_of_mem_Icc ht, show P.leafParam t = pappusLeafParam hG (P.F t) from
    funext (P.leafParam_def t), hpol]
  exact (torusNonEuclidean_leaf_props hG (R := R) hr (fun h ↦ by linarith [hπ h, hr, hRr]) t).2.2.2

/-- The Pappus solid `torusNonEuclideanPappusSolid` equals `solidTorus G R r`. -/
theorem solid_torusNonEuclideanPappusSolid {G : GeometryKind} (hG : G ≠ .euclidean) {R r : ℝ}
    (hr : 0 < r) (hRr : r < R) (hπ : G = .spherical → R + r < Real.pi) :
    (torusNonEuclideanPappusSolid hG hr hRr hπ).solid = solidTorus G R r := by
  let P := torusNonEuclideanPappusSolid hG hr hRr hπ
  have hsR := sinX_pos_of_torus hG hr hRr hπ
  have hR0 : 0 ≤ R := (lt_trans hr hRr).le
  have hπr : G = .spherical → r < Real.pi := fun h ↦ by linarith [hπ h, hr, hRr]
  refine Subset.antisymm ?_ ?_
  · rintro q hq; rw [NonEuclideanPappusSolid.solid_eq_biUnion_leaf, mem_iUnion₂] at hq
    rcases hq with ⟨t, ht, hqt⟩
    rw [mem_solidTorus]
    refine ⟨P.c t, (mem_torusCenterCircle G R _).mpr ⟨rfl, rfl, ?_⟩, ?_⟩
    · change (sinX G R * Real.cos (t / sinX G R)) ^ 2 +
        (sinX G R * Real.sin (t / sinX G R)) ^ 2 = sinX G R ^ 2
      linear_combination sinX G R ^ 2 * Real.cos_sq_add_sin_sq (t / sinX G R)
    · rw [P.leaf_of_mem_Icc ht, show P.leafParam t = pappusLeafParam hG (P.F t) from
        funext (P.leafParam_def t)] at hqt
      change q ∈ pappusLeafParam hG (torusNonEuclideanFrame G R t) ''
        (Set.univ.pi fun i ↦ Icc 0 (torusLeafUpper r i)) at hqt
      rw [(torusNonEuclidean_leaf_props hG (R := R) hr hπr t).2.2.2] at hqt
      exact hqt.1
  · intro q hq
    set ρ := Real.sqrt (q.val 0 ^ 2 + q.val 1 ^ 2)
    obtain ⟨θ, hθ, hcos, hsin⟩ := exists_polar_xy (q.val 0) (q.val 1)
    set t := sinX G R * θ
    have ha_eq : P.a = 0 := rfl
    have hb_eq : P.b = 2 * Real.pi * sinX G R := rfl
    have ht : t ∈ Icc P.a P.b := by
      rw [ha_eq, hb_eq]
      exact ⟨mul_nonneg hsR.le hθ.1, by nlinarith [hθ.2]⟩
    have htR : t / sinX G R = θ := mul_div_cancel_left₀ θ hsR.ne'
    have hmem_hyp : q ∈ hyperplaneAt hG (P.polarVec ht) := by
      rw [mem_hyperplaneAt hG, NonEuclideanPappusSolid.vec_polarVec,
        NonEuclideanPappusSolid.pVec_def]
      change ambientBilin G 3 q.val (colVec (torusNonEuclideanFrame G R t) 0) = 0
      rw [ambientBilin_apply, Fin.sum_univ_three, colVec_apply, colVec_apply, colVec_apply,
        colVec_apply]
      dsimp only [torusNonEuclideanFrame]
      change q.val 0 * (-Real.sin (t / sinX G R)) + q.val 1 * Real.cos (t / sinX G R) +
        q.val 2 * 0 + deltaSign G * (q.val 3 * 0) = 0
      rw [htR]
      linear_combination Real.cos θ * hsin.symm - Real.sin θ * hcos.symm
    have hmem_ball : q ∈ Metric.closedBall (P.c t) r := by
      have hbil : ambientBilin G 3 q.val (P.c t).val =
          sinX G R * ρ + deltaSign G * (cosX G R * q.val 3) := by
        change ambientBilin G 3 q.val (torusNonEuclideanCurve G R t).val = _
        rw [ambientBilin_apply, Fin.sum_univ_three]
        change q.val 0 * (sinX G R * Real.cos (t / sinX G R)) +
          q.val 1 * (sinX G R * Real.sin (t / sinX G R)) + q.val 2 * 0 +
          deltaSign G * (q.val 3 * cosX G R) = _
        rw [htR]
        linear_combination sinX G R * (Real.cos θ * hcos.symm + Real.sin θ * hsin.symm +
          ρ * Real.cos_sq_add_sin_sq θ)
      rw [mem_closedBall]
      cases G
      · exact False.elim (hG rfl)
      · rw [mem_solidTorus_spherical_iff hR0 (by linarith [hπ rfl]) hr.le (hπr rfl).le] at hq
        refine (Real.strictAntiOn_cos.le_iff_ge ⟨hr.le, (hπr rfl).le⟩
          (ModelSpace.dist_spherical_mem_Icc q (P.c t))).mp ?_
        rw [ModelSpace.cos_dist_spherical, hbil]; simpa using hq
      · rw [mem_solidTorus_hyperbolic_iff hR0 hr.le] at hq
        have habs : |dist q (P.c t)| ≤ |r| := Real.cosh_le_cosh.mp (by
          rw [ModelSpace.cosh_dist_hyperbolic, hbil, sinX_hyperbolic, cosX_hyperbolic,
            deltaSign_hyperbolic]
          linarith)
        rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr.le] at habs
    have hpol : P.polarVec ht = torusPolarVec hG R t :=
      PolarVector.ext
        (by rw [NonEuclideanPappusSolid.vec_polarVec, NonEuclideanPappusSolid.pVec_def]; rfl)
    exact P.leaf_subset_solid t (by
      rw [P.leaf_of_mem_Icc ht, show P.leafParam t = pappusLeafParam hG (P.F t) from
        funext (P.leafParam_def t)]
      change q ∈ pappusLeafParam hG (torusNonEuclideanFrame G R t) ''
        (Set.univ.pi fun i ↦ Icc 0 (torusLeafUpper r i))
      rw [(torusNonEuclidean_leaf_props hG (R := R) hr hπr t).2.2.2, ← hpol]
      exact ⟨hmem_ball, hmem_hyp⟩)

private lemma manifoldTotalMass_solidTorus_nonEuclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    {R r : ℝ} (hr : 0 < r) (hRr : r < R) (hπ : G = .spherical → R + r < Real.pi) :
    manifoldTotalMass G 3 (solidTorus G R r) 1 = 2 * Real.pi ^ 2 * sinX G R * sinX G r ^ 2 := by
  let P := torusNonEuclideanPappusSolid hG hr hRr hπ
  have hp := P.totalMass_solid_eq_intervalIntegral
  rw [solid_torusNonEuclideanPappusSolid hG hr hRr hπ] at hp
  have hπr : G = .spherical → r < Real.pi := fun h ↦ by linarith [hπ h, hr, hRr]
  have hconst : ∀ t ∈ uIcc P.a P.b,
      manifoldCenteredMass G 2 (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t =
        Real.pi * sinX G r ^ 2 := fun t ht ↦ by
    have ht_cc : t ∈ Icc P.a P.b := Set.uIcc_of_le P.hab ▸ ht
    have hvec : manifoldIntegralVec G 2 (P.leaf t) P.ρ =
        (Real.pi * sinX G r ^ 2) • (P.c t).val := by
      rw [P.leaf_of_mem_Icc ht_cc, show P.leafParam t = pappusLeafParam hG (P.F t) from
        funext (P.leafParam_def t)]
      exact (torusNonEuclidean_leaf_props hG (R := R) hr hπr t).2.2.1
    have hmc : manifoldCenteredMass G 2 (P.leaf t) P.ρ (P.rho_nonneg_leaf t) =
        Real.pi * sinX G r ^ 2 :=
      manifoldCenteredMass_eq_of_integralVec_nonneg (P.rho_nonneg_leaf t) (by positivity) hvec
    have hcs : P.cosSlant t = 1 := by
      rw [NonEuclideanPappusSolid.cosSlant_def, NonEuclideanPappusSolid.tVec_def,
        NonEuclideanPappusSolid.pVec_def]
      change ambientBilin G 3 (colVec (torusNonEuclideanFrameDeriv G R t) (Fin.last 3))
        (colVec (torusNonEuclideanFrame G R t) 0) = 1
      rw [colVec_torusNonEuclideanFrameDeriv_last]
      exact ((isJOrthonormal_iff_cols G _).mp
        (isJOrthonormal_torusNonEuclideanFrame hG R t) 0 0).trans
        (gramMatrix_apply_castSucc_castSucc G 0)
    rw [hmc, hcs, mul_one]
  change manifoldTotalMass G (2 + 1) (solidTorus G R r) P.ρ = _
  rw [hp, intervalIntegral.integral_congr hconst, intervalIntegral.integral_const]
  have ha_eq : P.a = 0 := rfl
  have hb_eq : P.b = 2 * Real.pi * sinX G R := rfl
  rw [ha_eq, hb_eq, sub_zero, smul_eq_mul]; ring

/-- **Spherical Solid Torus Volume (Subsection 5.4.1)**: for $0 < r < R < \pi - r$,
$\mathrm{Vol}(\text{spherical solid torus in } \mathbb{S}^3) = 2\pi^2 \sin R \sin^2 r$. -/
theorem manifoldTotalMass_solidTorus_spherical {R r : ℝ} (hr : 0 < r) (hRr : r < R)
    (hR_lt : R < Real.pi - r) :
    manifoldTotalMass .spherical 3 (solidTorus .spherical R r) 1 =
      2 * Real.pi ^ 2 * Real.sin R * Real.sin r ^ 2 := by
  simpa only [sinX_spherical] using
    manifoldTotalMass_solidTorus_nonEuclidean (G := .spherical) (by decide) hr hRr
      (fun _ ↦ by linarith)

/-- **Hyperbolic Solid Torus Volume (Subsection 5.4.1)**: for $0 < r < R$,
$\mathrm{Vol}(\text{hyperbolic solid torus in } \mathbb{H}^3) = 2\pi^2 \sinh R \sinh^2 r$. -/
theorem manifoldTotalMass_solidTorus_hyperbolic {R r : ℝ} (hr : 0 < r) (hRr : r < R) :
    manifoldTotalMass .hyperbolic 3 (solidTorus .hyperbolic R r) 1 =
      2 * Real.pi ^ 2 * Real.sinh R * Real.sinh r ^ 2 := by
  simpa only [sinX_hyperbolic] using
    manifoldTotalMass_solidTorus_nonEuclidean (G := .hyperbolic) (by decide) hr hRr
      (fun h ↦ False.elim (by cases h))

end Papers.arxiv_2412_03080
