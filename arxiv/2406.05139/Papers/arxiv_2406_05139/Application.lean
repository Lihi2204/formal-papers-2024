module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05139.CurvatureEllipse
public import Papers.arxiv_2406_05139.SolitonInstances

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cylindrical-Helix Application, Non-Vacuity Witnesses, and Boundary Counterexamples

This module formalizes under standard Lean axioms the geometric invariant evaluations on the
cylindrical-helix Betchov–Da Rios soliton surface, joint non-degeneracy and hyperbolic/Wintgen
witnesses on the two-frequency 3-ellipsoid soliton family, and genuine-carrier counterexamples
documenting sign and boundary branches for Ahmet Kazan and Mustafa Altın, arXiv:2406.05139v1:

1. **Cylindrical-helix Betchov–Da Rios soliton (`exampleBDRSurface`)**: metric coefficients, area
   element, vanishing Ganchev–Milousheva second-fundamental-form coefficients `(l11, l12, l22)`
   and invariants `(ganchevK, ganchevH)`, vanishing Gaussian curvature and Gaussian torsion,
   mean curvature vector `(-1 / (2 * √2)) • exampleN`, flatness, semi-umbilicity, non-minimality,
   and global flat-inflection curvature-ellipse classification (`Δ = 0`, `K = 0`, `rank A = 1`).
2. **Joint non-vacuity and positive-torsion Wintgen witness (`ellipsoidBDRSurface 1 4`)**: global
   domain `Set.univ` with everywhere non-vanishing `kn < 0`, `kg2 < 0`, `tg1 > 0`, global
   hyperbolic curvature-ellipse locus (`IsHyperbolicPoint`), flatness, non-minimality,
   non-semi-umbilicity, and positive-torsion Wintgen ideal witness at `wintgenPosTorsionPoint`.
3. **Genuine-carrier counterexamples (`README.md#formalization-notes`)**:
   * `erratum_areaElement_and_gaussianTorsion_neg_tg1` on `ellipsoidInwardBDRSurface 1 4` at `0`;
   * `erratum_curvatureEllipse_kg2_zero_opposite_sign` on `rotatingBDRSurface` at
     `rotatingOrigin`;
   * `erratum_wintgenIdeal_neg_gaussianTorsion` on `ellipsoidBDRSurface 1 4` at
     `wintgenNegTorsionPoint`.

## Source correspondence & errata

* Section 6 (`arXiv:2406.05139v1`, lines 1557–1661): Eqs. `(6.1)`–`(6.8)`.
* `README.md#formalization-notes`: genuine `BetchovDaRiosED2Surface` counterexamples for
  $\tau_g^1 < 0$ sign normalization, parabolic $\kappa_g^2 = 0$ opposite-sign rank collapse, and
  the $K_N < 0$ Wintgen ideal branch.
-/

public section

open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace

noncomputable section
namespace Papers.arxiv_2406_05139

/-! ### 1. Complete Geometric Invariant Evaluations on `exampleBDRSurface` -/

section ExampleApplication
variable (p : EuclideanSpace ℝ (Fin 2))

private lemma sqrt_two_ne_zero : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'

/-- First-fundamental-form coefficients and area element of `exampleBDRSurface` at `p`. -/
theorem exampleBDRSurface_metric :
    exampleBDRSurface.g11 p = 1 ∧ exampleBDRSurface.g12 p = 0 ∧
      exampleBDRSurface.g22 p = 1 / 8 ∧ exampleBDRSurface.areaElement p = 1 / (2 * √2) := by
  have hp := mem_exampleBDRSurface_domain p
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs2 := sqrt_two_ne_zero
  have htg_pos : 0 < (1 / √2 : ℝ) := by positivity
  refine ⟨exampleBDRSurface.g11_eq hp, exampleBDRSurface.g12_eq hp, ?_, ?_⟩
  · rw [exampleBDRSurface.g22_eq hp, exampleBDRSurface_kn, exampleBDRSurface_tg1]
    field_simp [hs2]; rw [show (√2 : ℝ) ^ 6 = ((√2 : ℝ) ^ 2) ^ 3 by ring, hsq2]; norm_num
  · rw [exampleBDRSurface.areaElement_eq hp, exampleBDRSurface_kn, exampleBDRSurface_tg1,
      abs_of_pos htg_pos]
    field_simp [hs2]; rw [hsq2]

/-- Vanishing Ganchev–Milousheva second-fundamental-form coefficients `(l11, l12, l22)` on
`exampleBDRSurface`, showing every point is a Ganchev–Milousheva flat point. -/
theorem exampleBDRSurface_l_eq_zero :
    exampleBDRSurface.l11 p = 0 ∧ exampleBDRSurface.l12 p = 0 ∧ exampleBDRSurface.l22 p = 0 := by
  have hp := mem_exampleBDRSurface_domain p
  exact ⟨by rw [exampleBDRSurface.l11_eq hp, exampleBDRSurface_kg2]; ring,
    by rw [exampleBDRSurface.l12_eq_a23 hp, exampleBDRSurface_a23]; ring,
    by rw [exampleBDRSurface.l22_eq_a34 hp, exampleBDRSurface_kg2]; ring⟩

/-- Vanishing first Ganchev–Milousheva curvature invariant `ganchevK` on `exampleBDRSurface`. -/
@[simp, grind =] theorem exampleBDRSurface_ganchevK : exampleBDRSurface.ganchevK p = 0 := by
  rw [exampleBDRSurface.ganchevK_eq_a23_a34 (mem_exampleBDRSurface_domain p),
    exampleBDRSurface_kg2, exampleBDRSurface_a23]; ring

/-- Vanishing second Ganchev–Milousheva curvature invariant `ganchevH` on `exampleBDRSurface`. -/
@[simp, grind =] theorem exampleBDRSurface_ganchevH : exampleBDRSurface.ganchevH p = 0 := by
  rw [exampleBDRSurface.ganchevH_eq_a34 (mem_exampleBDRSurface_domain p), exampleBDRSurface_kg2]
  ring

/-- Vanishing Gaussian curvature $K(p) = 0$ on `exampleBDRSurface`. -/
@[simp, grind =] theorem exampleBDRSurface_gaussianCurvature :
    exampleBDRSurface.gaussianCurvature p = 0 := by
  rw [exampleBDRSurface.gaussianCurvature_eq_a34 (mem_exampleBDRSurface_domain p),
    exampleBDRSurface_a34, exampleBDRSurface_kg2]; ring

/-- Vanishing Gaussian torsion $K_N(p) = 0$ on `exampleBDRSurface`. -/
@[simp, grind =] theorem exampleBDRSurface_gaussianTorsion :
    exampleBDRSurface.gaussianTorsion p = 0 := by
  rw [exampleBDRSurface.gaussianTorsion_eq_ganchevH (mem_exampleBDRSurface_domain p),
    exampleBDRSurface_ganchevH]

/-- Mean curvature vector $\vec{H}(p) = -\frac{1}{2\sqrt{2}} N(p)$ on `exampleBDRSurface`. -/
theorem exampleBDRSurface_meanCurvatureVec :
    exampleBDRSurface.meanCurvatureVec p = (-1 / (2 * √2) : ℝ) • exampleN p := by
  have hp := mem_exampleBDRSurface_domain p
  rw [exampleBDRSurface.meanCurvatureVec_eq_E_N hp, exampleBDRSurface.h11_1_eq hp,
    exampleBDRSurface.h22_1_eq_a23 hp, exampleBDRSurface.h11_2_eq hp,
    exampleBDRSurface.h22_2_eq_a34 hp, exampleBDRSurface_a23, exampleBDRSurface_a34,
    exampleBDRSurface_kn, exampleBDRSurface_N]
  have h0 : ((0 : ℝ) + -0 / ((-1 / √2) ^ 2 * exampleBDRSurface.tg1 p)) / 2 = 0 := by ring
  have h1 : (-1 / √2 + 0 / ((-1 / √2) ^ 2 * exampleBDRSurface.tg1 p)) / 2 =
      -1 / (2 * √2) := by ring
  rw [h0, h1, zero_smul, zero_add]

/-- Global flatness, semi-umbilicity, and non-minimality of `exampleBDRSurface`. -/
theorem exampleBDRSurface_isFlat_and_isSemiUmbilic_and_not_isMinimal :
    exampleBDRSurface.IsFlat ∧ exampleBDRSurface.IsSemiUmbilic ∧
      ¬ exampleBDRSurface.IsMinimal := by
  refine ⟨exampleBDRSurface.isFlat_iff.mpr fun q _ ↦
      (exampleBDRSurface.isFlatAt_iff q).mpr (exampleBDRSurface_gaussianCurvature q),
    exampleBDRSurface.isSemiUmbilic_iff.mpr fun q _ ↦
      (exampleBDRSurface.isSemiUmbilicAt_iff q).mpr (exampleBDRSurface_gaussianTorsion q), ?_⟩
  intro hmin
  have h0 : exampleBDRSurface.meanCurvatureVec 0 = 0 :=
    (exampleBDRSurface.isMinimalAt_iff 0).mp
      (exampleBDRSurface.isMinimal_iff.mp hmin 0 (mem_exampleBDRSurface_domain 0))
  rw [exampleBDRSurface_meanCurvatureVec] at h0
  have hn := congrArg norm h0
  rw [norm_smul, Real.norm_eq_abs, norm_exampleN, mul_one, norm_zero, abs_eq_zero] at hn
  exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero sqrt_two_ne_zero) hn

/-- Vanishing Mochida–Romero-Fuster–Ruas resultant determinant $\Delta(p) = 0$ on
`exampleBDRSurface`. -/
@[simp, grind =] theorem exampleBDRSurface_ellipseDelta :
    exampleBDRSurface.ellipseDelta p = 0 := by
  rw [exampleBDRSurface.ellipseDelta_eq_quarter_ganchevK (mem_exampleBDRSurface_domain p),
    exampleBDRSurface_ganchevK, mul_zero]

/-- Unit rank $\mathrm{rank}(A(p)) = 1$ of the second-fundamental-form coefficient matrix on
`exampleBDRSurface`. -/
theorem exampleBDRSurface_rank_ellipseMatrixA :
    Matrix.rank (exampleBDRSurface.ellipseMatrixA p) = 1 := by
  have hp := mem_exampleBDRSurface_domain p
  rw [exampleBDRSurface.rank_ellipseMatrixA_eq_one_iff_isInflection hp,
    SurfaceFourSpace.QuadraticPair.isInflection_iff]
  simp only [BetchovDaRiosED2Surface.quadraticPair_a, BetchovDaRiosED2Surface.quadraticPair_b,
    BetchovDaRiosED2Surface.quadraticPair_c, BetchovDaRiosED2Surface.quadraticPair_l,
    BetchovDaRiosED2Surface.quadraticPair_m, BetchovDaRiosED2Surface.quadraticPair_n,
    exampleBDRSurface.h11_1_eq hp, exampleBDRSurface.h12_1_eq hp,
    exampleBDRSurface.h22_1_eq_a23 hp, exampleBDRSurface.h12_2_eq hp,
    exampleBDRSurface_kg2, exampleBDRSurface_a23]
  exact ⟨by ring, by ring, by ring⟩

/-- Every point of `exampleBDRSurface` is a flat-type inflection point ($\Delta(p) = 0$ and
$K(p) = 0$). -/
theorem exampleBDRSurface_isFlatInflectionPoint :
    exampleBDRSurface.IsFlatInflectionPoint p := by
  rw [exampleBDRSurface.isFlatInflectionPoint_iff]
  exact ⟨exampleBDRSurface_ellipseDelta p, exampleBDRSurface_gaussianCurvature p⟩

/-- Strict Wintgen inequality (`¬ IsWintgenIdealAt`) at every point of `exampleBDRSurface`. -/
theorem exampleBDRSurface_not_isWintgenIdealAt :
    ¬ exampleBDRSurface.IsWintgenIdealAt p := by
  rw [exampleBDRSurface.isWintgenIdealAt_iff (mem_exampleBDRSurface_domain p),
    exampleBDRSurface_a34, exampleBDRSurface_kn, exampleBDRSurface_tg1, exampleBDRSurface_kg2]
  have hs2 := sqrt_two_ne_zero
  have h12 : (-1 / √2 : ℝ) ≠ 0 := div_ne_zero (by norm_num) hs2
  have hp12 : (1 / √2 : ℝ) ≠ 0 := div_ne_zero one_ne_zero hs2
  rintro ⟨_, h1 | h2⟩
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h12) hp12)
      (by rw [mul_zero, sub_zero]; exact h12) h1.symm
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h12) hp12)
      (by rw [mul_zero, add_zero]; exact h12) h2.symm

end ExampleApplication

/-! ### 2. Joint Non-Vacuity, Hyperbolic Locus, and Positive-Torsion Wintgen Witness -/

section EllipsoidInvariants
variable {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) (p : EuclideanSpace ℝ (Fin 2))

/-- Global flatness of `ellipsoidBDRSurface w₁ w₂` for $0 < w_1 < w_2$. -/
theorem ellipsoidBDRSurface_isFlat : (ellipsoidBDRSurface w₁ w₂ hw₁ hw).IsFlat :=
  (ellipsoidBDRSurface w₁ w₂ hw₁ hw).isFlat_iff_a34.mpr fun q _ ↦ by
    rw [ellipsoidBDRSurface_a34, ellipsoidBDRSurface_kn_apply, ellipsoidBDRSurface_tg1_apply,
      ellipsoidBDRSurface_kg2_apply]

/-- Vanishing Gaussian curvature on `ellipsoidBDRSurface w₁ w₂`. -/
@[simp, grind =] theorem ellipsoidBDRSurface_gaussianCurvature :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).gaussianCurvature p = 0 :=
  ((ellipsoidBDRSurface w₁ w₂ hw₁ hw).isFlatAt_iff p).mp
    ((ellipsoidBDRSurface w₁ w₂ hw₁ hw).isFlat_iff.mp (ellipsoidBDRSurface_isFlat hw₁ hw) p
      (mem_ellipsoidBDRSurface_domain w₁ w₂ hw₁ hw p))

/-- Closed-form Gaussian torsion formula $K_N = \kappa_g^2 (\kappa_n^2 - (\kappa_g^2)^2) /
\kappa_n$ on `ellipsoidBDRSurface w₁ w₂`. -/
theorem ellipsoidBDRSurface_gaussianTorsion :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).gaussianTorsion p =
      ellipsoidKappaG2 w₁ w₂ p *
        (ellipsoidKappaN w₁ w₂ p ^ 2 - ellipsoidKappaG2 w₁ w₂ p ^ 2) /
        ellipsoidKappaN w₁ w₂ p := by
  set S := ellipsoidBDRSurface w₁ w₂ hw₁ hw
  have hp := mem_ellipsoidBDRSurface_domain w₁ w₂ hw₁ hw p
  have htg := ellipsoidBDRSurface_tg1_pos w₁ w₂ hw₁ hw p
  obtain ⟨hkn0, _, htg0⟩ := ellipsoidCurvatures_ne_zero hw₁ hw p
  rw [S.gaussianTorsion_eq_a34_of_tg1_pos hp htg, ellipsoidBDRSurface_a34,
    ellipsoidBDRSurface_kn_apply, ellipsoidBDRSurface_kg2_apply, ellipsoidBDRSurface_tg1_apply]
  field_simp [hkn0, htg0]

/-- Every point of `ellipsoidBDRSurface w₁ w₂` is a hyperbolic curvature-ellipse point
($\Delta(p) < 0$). -/
theorem ellipsoidBDRSurface_isHyperbolicPoint :
    (ellipsoidBDRSurface w₁ w₂ hw₁ hw).IsHyperbolicPoint p := by
  set S := ellipsoidBDRSurface w₁ w₂ hw₁ hw
  have hp := mem_ellipsoidBDRSurface_domain w₁ w₂ hw₁ hw p
  obtain ⟨hkn0, hkg0, htg0⟩ := ellipsoidCurvatures_ne_zero hw₁ hw p
  rw [S.curvatureEllipse_hyperbolic_iff hp, ellipsoidBDRSurface_a23, ellipsoidBDRSurface_a34,
    ellipsoidBDRSurface_kn_apply, ellipsoidBDRSurface_kg2_apply, ellipsoidBDRSurface_tg1_apply]
  have hnz : ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p *
      ellipsoidKappaG2 w₁ w₂ p ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hkn0 htg0) (pow_ne_zero 2 hkg0)
  rw [show 4 * (ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p * ellipsoidKappaG2 w₁ w₂ p ^ 2) *
      ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p * ellipsoidKappaG2 w₁ w₂ p ^ 2 + 0 ^ 2 =
      4 * (ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p * ellipsoidKappaG2 w₁ w₂ p ^ 2) ^ 2
      by ring]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero hnz)

/-- Non-minimality (`¬ IsMinimalAt`) at every point of `ellipsoidBDRSurface w₁ w₂`. -/
theorem ellipsoidBDRSurface_not_isMinimalAt :
    ¬ (ellipsoidBDRSurface w₁ w₂ hw₁ hw).IsMinimalAt p := by
  set S := ellipsoidBDRSurface w₁ w₂ hw₁ hw
  have hp := mem_ellipsoidBDRSurface_domain w₁ w₂ hw₁ hw p
  obtain ⟨hkn0, _, htg0⟩ := ellipsoidCurvatures_ne_zero hw₁ hw p
  rw [S.isMinimalAt_iff_a23_a34 hp, ellipsoidBDRSurface_a34, ellipsoidBDRSurface_kn_apply,
    ellipsoidBDRSurface_tg1_apply]
  rintro ⟨_, heq⟩
  have hpos : 0 < ellipsoidKappaN w₁ w₂ p ^ 2 + ellipsoidKappaG2 w₁ w₂ p ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hkn0) (sq_nonneg _)
  exact mul_ne_zero (mul_ne_zero hkn0 htg0) hpos.ne'
    (by linear_combination heq : ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p *
      (ellipsoidKappaN w₁ w₂ p ^ 2 + ellipsoidKappaG2 w₁ w₂ p ^ 2) = 0)

end EllipsoidInvariants

/-- Joint non-degeneracy, global hyperbolic locus, flatness, non-minimality, non-semi-umbilicity,
and positive-Gaussian-torsion Wintgen ideal witness on `ellipsoidBDRSurface 1 4`. -/
theorem ellipsoidBDRSurface_nondegenerate_witness :
    let S := ellipsoidBDRSurface 1 4 (by norm_num) (by norm_num)
    let p₁ := wintgenPosTorsionPoint
    S.domain = Set.univ ∧
      (∀ p, S.kn p < 0 ∧ S.kg2 p < 0 ∧ 0 < S.tg1 p) ∧
      (∀ p, S.IsHyperbolicPoint p) ∧
      S.IsFlat ∧ ¬ S.IsMinimal ∧ ¬ S.IsSemiUmbilic ∧
      S.IsWintgenIdealAt p₁ ∧ 0 < S.gaussianTorsion p₁ ∧ 0 < ‖S.ellipseVecB p₁‖ ∧
      S.a23 p₁ = 0 ∧ S.a34 p₁ = S.kn p₁ ^ 2 * S.tg1 p₁ * (S.kn p₁ - 2 * S.kg2 p₁) ∧
      S.a34 p₁ ≠ S.kn p₁ ^ 2 * S.tg1 p₁ * (S.kn p₁ + 2 * S.kg2 p₁) := by
  dsimp only
  set S := ellipsoidBDRSurface 1 4 (by norm_num) (by norm_num)
  set p₁ := wintgenPosTorsionPoint
  have hp₁ : p₁ ∈ S.domain := mem_ellipsoidBDRSurface_domain 1 4 (by norm_num) (by norm_num) p₁
  obtain ⟨_, hKN_pos, _, ha34_pos, ha34_ne⟩ := ellipsoid_wintgen_pos_torsion_witness
  have ha23 : S.a23 p₁ = 0 := ellipsoidBDRSurface_a23 1 4 (by norm_num) (by norm_num) p₁
  have ha34_eq : S.a34 p₁ = S.kn p₁ ^ 2 * S.tg1 p₁ * (S.kn p₁ - 2 * S.kg2 p₁) := by
    rwa [ellipsoidBDRSurface_a34, ellipsoidBDRSurface_kn_apply, ellipsoidBDRSurface_tg1_apply,
      ellipsoidBDRSurface_kg2_apply]
  have ha34_neq : S.a34 p₁ ≠ S.kn p₁ ^ 2 * S.tg1 p₁ * (S.kn p₁ + 2 * S.kg2 p₁) := by
    rwa [ellipsoidBDRSurface_a34, ellipsoidBDRSurface_kn_apply, ellipsoidBDRSurface_tg1_apply,
      ellipsoidBDRSurface_kg2_apply]
  have hKN : 0 < S.gaussianTorsion p₁ := by
    rwa [ellipsoidBDRSurface_gaussianTorsion (by norm_num) (by norm_num) p₁]
  have hwint : S.IsWintgenIdealAt p₁ :=
    (S.isWintgenIdealAt_iff hp₁).mpr ⟨ha23, Or.inl ha34_eq⟩
  have hBpos : 0 < ‖S.ellipseVecB p₁‖ := by
    rw [((S.isWintgenIdealAt_iff_curvatureEllipse_circle hp₁).mp hwint).1,
      S.ellipseVecC_eq_E_N hp₁, S.h12_1_eq hp₁, S.h12_2_eq hp₁, zero_smul, add_zero, norm_smul,
      Real.norm_eq_abs, abs_neg, S.unit_E hp₁, mul_one, abs_pos]
    exact (ellipsoidBDRSurface_kg2_neg 1 4 (by norm_num) (by norm_num) p₁).ne
  refine ⟨ellipsoidBDRSurface_domain 1 4 _ _,
    fun p ↦ ⟨ellipsoidBDRSurface_kn_neg 1 4 _ _ p, ellipsoidBDRSurface_kg2_neg 1 4 _ _ p,
      ellipsoidBDRSurface_tg1_pos 1 4 _ _ p⟩,
    fun p ↦ ellipsoidBDRSurface_isHyperbolicPoint (by norm_num) (by norm_num) p,
    ellipsoidBDRSurface_isFlat (by norm_num) (by norm_num),
    fun hmin ↦ ellipsoidBDRSurface_not_isMinimalAt (by norm_num) (by norm_num) p₁
      (S.isMinimal_iff.mp hmin p₁ hp₁),
    fun hsemi ↦ hKN.ne' ((S.isSemiUmbilicAt_iff p₁).mp (S.isSemiUmbilic_iff.mp hsemi p₁ hp₁)),
    hwint, hKN, hBpos, ha23, ha34_eq, ha34_neq⟩

/-! ### 3. Genuine-Carrier Counterexamples Documenting Sign and Boundary Branches -/

/-- On `ellipsoidInwardBDRSurface 1 4` at `0`: $\tau_g^1(0) < 0$, the surface area element
$\sqrt{g_{11} g_{22} - g_{12}^2} = \kappa_n^2 |\tau_g^1|$ strictly differs from the un-absoluted
product $\kappa_n^2 \tau_g^1$, and both $h(0) = K_N(0) \ne 0$ equal the negation of (and hence
strictly differ from) the un-absoluted jet ratio in $\tau_g^1$. -/
theorem erratum_areaElement_and_gaussianTorsion_neg_tg1 :
    let S := ellipsoidInwardBDRSurface 1 4 (by norm_num) (by norm_num)
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let unabsJet := S.kg2 p *
      ((-(S.kn p * S.kg2 p) ^ 2 + S.kn p ^ 4 + 2 * partialU S.kn p ^ 2 +
          2 * S.kn p * partialUU S.kn p) * S.tg1 p +
        (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) * S.kn p) /
      (S.kn p ^ 3 * S.tg1 p)
    p ∈ S.domain ∧ S.tg1 p < 0 ∧
      S.areaElement p = -S.kn p ^ 2 * S.tg1 p ∧ S.areaElement p ≠ S.kn p ^ 2 * S.tg1 p ∧
      S.ganchevH p = S.gaussianTorsion p ∧ S.gaussianTorsion p ≠ 0 ∧
      S.ganchevH p = -unabsJet ∧ S.gaussianTorsion p = -unabsJet ∧
      S.ganchevH p ≠ unabsJet ∧ S.gaussianTorsion p ≠ unabsJet := by
  dsimp only
  set S := ellipsoidInwardBDRSurface 1 4 (by norm_num) (by norm_num)
  set p : EuclideanSpace ℝ (Fin 2) := 0
  have hp : p ∈ S.domain := mem_ellipsoidInwardBDRSurface_domain 1 4 (by norm_num) (by norm_num) p
  have hkn_pos : 0 < S.kn p := ellipsoidInwardBDRSurface_kn_pos 1 4 (by norm_num) (by norm_num) p
  have hkg_pos : 0 < S.kg2 p :=
    ellipsoidInwardBDRSurface_kg2_pos 1 4 (by norm_num) (by norm_num) p
  have htg_neg : S.tg1 p < 0 :=
    ellipsoidInwardBDRSurface_tg1_neg 1 4 (by norm_num) (by norm_num) p
  have harea : S.areaElement p = -S.kn p ^ 2 * S.tg1 p := by
    rw [S.areaElement_eq hp, abs_of_neg htg_neg]; ring
  have harea_ne : S.areaElement p ≠ S.kn p ^ 2 * S.tg1 p := by
    rw [harea]; intro heq
    have hprod_neg : S.kn p ^ 2 * S.tg1 p < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hkn_pos) htg_neg
    linarith
  have hp1 : p 1 = 0 := rfl
  have hc2 : ellipsoidCos 1 4 0 ^ 2 = 1 / 2 := by
    rw [ellipsoidCos_def, mul_zero, Real.exp_zero, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 1)]; norm_num
  have hs2 : ellipsoidSin 1 4 0 ^ 2 = 1 / 2 := by
    linarith [ellipsoidCos_sq_add_sin_sq 1 4 0, hc2]
  have hL2 : ellipsoidNormalLen 1 4 0 ^ 2 = 17 / 2 := by
    rw [ellipsoidNormalLen_sq (by norm_num) (by norm_num) 0, hc2, hs2]; norm_num
  have hkn2 : S.kn p ^ 2 = 17 / 2 := by
    rw [ellipsoidInwardBDRSurface_kn_apply, ellipsoidKappaN_apply, hp1, neg_neg, hL2]
  have hkg2 : S.kg2 p ^ 2 = 32 / 17 := by
    rw [ellipsoidInwardBDRSurface_kg2_apply, ellipsoidKappaG2_apply, hp1, neg_sq, div_pow, hL2]
    norm_num
  have hKN_eq : S.gaussianTorsion p = -S.kg2 p * (S.kn p ^ 2 - S.kg2 p ^ 2) / S.kn p := by
    rw [S.gaussianTorsion_eq_a34 hp, ellipsoidInwardBDRSurface_a34, abs_of_neg htg_neg]
    field_simp [hkn_pos.ne', htg_neg.ne]; ring
  have hKN_neg : S.gaussianTorsion p < 0 := by
    rw [hKN_eq, hkn2, hkg2]
    exact div_neg_of_neg_of_pos (by linarith) hkn_pos
  have hH_eq_KN : S.ganchevH p = S.gaussianTorsion p := (S.gaussianTorsion_eq_ganchevH hp).symm
  set unabsJet := S.kg2 p *
    ((-(S.kn p * S.kg2 p) ^ 2 + S.kn p ^ 4 + 2 * partialU S.kn p ^ 2 +
        2 * S.kn p * partialUU S.kn p) * S.tg1 p +
      (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) * S.kn p) /
    (S.kn p ^ 3 * S.tg1 p)
  have hKN_unabs : S.gaussianTorsion p = -unabsJet := by
    rw [S.gaussianTorsion_eq hp, abs_of_neg htg_neg]
    simp only [unabsJet]; field_simp [hkn_pos.ne', htg_neg.ne]
  have hH_unabs : S.ganchevH p = -unabsJet := hH_eq_KN.trans hKN_unabs
  refine ⟨hp, htg_neg, harea, harea_ne, hH_eq_KN, hKN_neg.ne, hH_unabs, hKN_unabs, ?_, ?_⟩
  · intro hbad; linarith [hKN_neg, hH_eq_KN, hH_unabs]
  · intro hbad; linarith [hKN_neg, hKN_unabs]

/-- On `rotatingBDRSurface` at `rotatingOrigin`: $4 a_{34} \kappa_n \tau_g^1 (\kappa_g^2)^2 +
a_{23}^2 = 0$, $\kappa_g^2 = 0$, and $a_{34} = 1 > 0$ and $\kappa_n \tau_g^1 = -1 < 0$ have
opposite signs, yet $\mathrm{rank}(A(p)) = 1$, so `rotatingOrigin` is a real inflection point and
not a non-degenerate parabolic point. -/
theorem erratum_curvatureEllipse_kg2_zero_opposite_sign :
    let S := rotatingBDRSurface
    let p := rotatingOrigin
    p ∈ S.domain ∧
      4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 = 0 ∧
      S.kg2 p = 0 ∧ 0 < S.a34 p ∧ S.kn p * S.tg1 p < 0 ∧
      Matrix.rank (S.ellipseMatrixA p) = 1 ∧
      S.IsRealInflectionPoint p ∧ ¬ S.IsNonDegenerateParabolicPoint p := by
  dsimp only
  set S := rotatingBDRSurface
  set p := rotatingOrigin
  have hp : p ∈ S.domain := rotatingOrigin_mem_rotatingBDRSurface_domain
  have hpar : 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 = 0 := by
    rw [rotatingBDRSurface_kg2_rotatingOrigin, rotatingBDRSurface_a23_rotatingOrigin]; ring
  have hkg : S.kg2 p = 0 := rotatingBDRSurface_kg2_rotatingOrigin
  have ha34_pos : 0 < S.a34 p := by rw [rotatingBDRSurface_a34_rotatingOrigin]; norm_num
  have hkt_neg : S.kn p * S.tg1 p < 0 := by
    rw [rotatingBDRSurface_kn_rotatingOrigin, rotatingBDRSurface_tg1_rotatingOrigin]; norm_num
  have hsign : S.a34 p * (S.kn p * S.tg1 p) < 0 := mul_neg_of_pos_of_neg ha34_pos hkt_neg
  obtain ⟨hreal, hnot_ndp⟩ :=
    S.curvatureEllipse_parabolic_kg2_eq_zero_opposite_sign hp hpar hkg hsign
  have hrank : Matrix.rank (S.ellipseMatrixA p) = 1 :=
    ((S.isRealInflectionPoint_iff p).mp hreal).2.2
  exact ⟨hp, hpar, hkg, ha34_pos, hkt_neg, hrank, hreal, hnot_ndp⟩

/-- On `ellipsoidBDRSurface 1 4` at `wintgenNegTorsionPoint`: Wintgen equality
$K(p) + |K_N(p)| = \|\vec{H}(p)\|^2$ holds and the curvature ellipse is a circle of strictly
positive radius, while $K_N(p) < 0$, $a_{23}(p) = 0$, and $a_{34}(p) = \kappa_n^2 \tau_g^1
(\kappa_n + 2 \kappa_g^2) \ne \kappa_n^2 \tau_g^1 (\kappa_n - 2 \kappa_g^2)$. -/
theorem erratum_wintgenIdeal_neg_gaussianTorsion :
    let S := ellipsoidBDRSurface 1 4 (by norm_num) (by norm_num)
    let p := wintgenNegTorsionPoint
    p ∈ S.domain ∧ S.IsWintgenIdealAt p ∧
      0 < ‖S.ellipseVecB p‖ ∧ ‖S.ellipseVecB p‖ = ‖S.ellipseVecC p‖ ∧
      ⟪S.ellipseVecB p, S.ellipseVecC p⟫ = 0 ∧
      S.gaussianTorsion p < 0 ∧ S.a23 p = 0 ∧
      S.a34 p = S.kn p ^ 2 * S.tg1 p * (S.kn p + 2 * S.kg2 p) ∧
      S.a34 p ≠ S.kn p ^ 2 * S.tg1 p * (S.kn p - 2 * S.kg2 p) := by
  dsimp only
  set S := ellipsoidBDRSurface 1 4 (by norm_num) (by norm_num)
  set p := wintgenNegTorsionPoint
  have hp : p ∈ S.domain := mem_ellipsoidBDRSurface_domain 1 4 (by norm_num) (by norm_num) p
  obtain ⟨hKN_neg, _, ha34_plus, ha34_ne_minus⟩ := ellipsoid_wintgen_neg_torsion_counterexample
  have ha23 : S.a23 p = 0 := ellipsoidBDRSurface_a23 1 4 (by norm_num) (by norm_num) p
  have ha34_eq : S.a34 p = S.kn p ^ 2 * S.tg1 p * (S.kn p + 2 * S.kg2 p) := by
    rwa [ellipsoidBDRSurface_a34, ellipsoidBDRSurface_kn_apply, ellipsoidBDRSurface_tg1_apply,
      ellipsoidBDRSurface_kg2_apply]
  have ha34_neq : S.a34 p ≠ S.kn p ^ 2 * S.tg1 p * (S.kn p - 2 * S.kg2 p) := by
    rwa [ellipsoidBDRSurface_a34, ellipsoidBDRSurface_kn_apply, ellipsoidBDRSurface_tg1_apply,
      ellipsoidBDRSurface_kg2_apply]
  have hKN : S.gaussianTorsion p < 0 := by
    rwa [ellipsoidBDRSurface_gaussianTorsion (by norm_num) (by norm_num) p]
  have hwint : S.IsWintgenIdealAt p :=
    (S.isWintgenIdealAt_iff hp).mpr ⟨ha23, Or.inr ha34_eq⟩
  obtain ⟨hBC_norm, hBC_orth⟩ := (S.isWintgenIdealAt_iff_curvatureEllipse_circle hp).mp hwint
  have hBpos : 0 < ‖S.ellipseVecB p‖ := by
    rw [hBC_norm, S.ellipseVecC_eq_E_N hp, S.h12_1_eq hp, S.h12_2_eq hp, zero_smul, add_zero,
      norm_smul, Real.norm_eq_abs, abs_neg, S.unit_E hp, mul_one, abs_pos]
    exact (ellipsoidBDRSurface_kg2_neg 1 4 (by norm_num) (by norm_num) p).ne
  exact ⟨hp, hwint, hBpos, hBC_norm, hBC_orth, hKN, ha23, ha34_eq, ha34_neq⟩

end Papers.arxiv_2406_05139
end
