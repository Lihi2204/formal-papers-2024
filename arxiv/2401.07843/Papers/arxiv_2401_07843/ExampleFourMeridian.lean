module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Jana, "Characterization and
   dynamics of certain classes of polynomial vector fields on the torus", arXiv:2401.07843,
   https://arxiv.org/abs/2401.07843, DOI: https://doi.org/10.1016/j.jmaa.2024.128875. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.CompactFlows
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Papers.arxiv_2401_07843.Defs
public import Papers.arxiv_2401_07843.InvariantCurves

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card
import Papers.arxiv_2401_07843.Classification
import Papers.arxiv_2401_07843.MeridianPolarFlow
import Papers.arxiv_2401_07843.MeridianStability
import Papers.arxiv_2401_07843.Meridians

/-!
# Example 5.5 and Figure 1 Phase Portrait on the Torus

Complete formalization of Example 5.5 and Figure 1 from Supriyo Jana, *"Characterization and
dynamics of certain classes of polynomial vector fields on the torus"* (`arXiv:2401.07843`,
`manuscript_rev2.tex`, L587–631): the concrete cubic vector field
`(1/4 * x * z + x * y^2, 1/4 * y * z - x^2 * y, 1/2 * (-a^2 * (x^2 + y^2) + z^2 + a^4 - 1))`
is tangent to $\mathbb{T}^2_a$ ($a > 1$), has exact vector-field degree `3`, admits exactly the
four invariant meridians on `x = 0` and `y = 0`, has polar angular speed
$\dot{\theta} = -(r^2/2)\sin(2\theta)$, and has orbitally asymptotically stable left/right
meridian limit cycles (`(±1, 0)`) alternating with orbitally unstable top/bottom meridian limit
cycles (`(0, ±1)`).

## Main declarations

* `Papers.arxiv_2401_07843.exampleFourMeridianField`: concrete cubic vector field of Example 5.5.
* `Papers.arxiv_2401_07843.vecFieldDegree_exampleFourMeridianField`,
  `Papers.arxiv_2401_07843.isVecFieldOnTorus_exampleFourMeridianField`,
  `Papers.arxiv_2401_07843.invariantMeridians_exampleFourMeridianField`,
  `Papers.arxiv_2401_07843.exampleFourMeridianField_polar_angular_speed`,
  `Papers.arxiv_2401_07843.exampleFourMeridianField_phase_portrait`: complete verification of
  degree, torus tangency, the four invariant meridians, the polar angular drift formula, and the
  alternating stability phase portrait of Figure 1.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`,
Section 5): Example 5.5 and Figure 1 (`\label{fig:fig1}`, L587–631).

## Formalization Notes

None.

Developed under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_07843

open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial PaperLib.Dynamics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Poly3" => MvPolynomial (Fin 3) ℝ

/-! ### 1. Cubic Torus Field of Example 5.5 -/

/-- The cubic polynomial vector field of Example 5.5 (`manuscript_rev2.tex`, L588–595):
`(1/4 * x * z + x * y^2, 1/4 * y * z - x^2 * y, 1/2 * (-a^2 * (x^2 + y^2) + z^2 + a^4 - 1))`. -/
noncomputable def exampleFourMeridianField (a : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![C (1 / 4 : ℝ) * X 0 * X 2 + X 0 * X 1 ^ 2,
    C (1 / 4 : ℝ) * X 1 * X 2 - X 0 ^ 2 * X 1,
    C (1 / 2 : ℝ) * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))]

/-- Definitional expansion of `exampleFourMeridianField`. -/
theorem exampleFourMeridianField_def (a : ℝ) :
    exampleFourMeridianField a =
      ![C (1 / 4 : ℝ) * X 0 * X 2 + X 0 * X 1 ^ 2,
        C (1 / 4 : ℝ) * X 1 * X 2 - X 0 ^ 2 * X 1,
        C (1 / 2 : ℝ) * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))] := by
  rfl

@[simp, grind =]
theorem exampleFourMeridianField_zero (a : ℝ) :
    exampleFourMeridianField a 0 = C (1 / 4 : ℝ) * X 0 * X 2 + X 0 * X 1 ^ 2 := by rfl

@[simp, grind =]
theorem exampleFourMeridianField_one (a : ℝ) :
    exampleFourMeridianField a 1 = C (1 / 4 : ℝ) * X 1 * X 2 - X 0 ^ 2 * X 1 := by rfl

@[simp, grind =]
theorem exampleFourMeridianField_two (a : ℝ) :
    exampleFourMeridianField a 2 =
      C (1 / 2 : ℝ) * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) := by
  rfl

/-- `exampleFourMeridianField a` equals `cubicTorusField a (X 0 * X 1) 1 0 0`. -/
theorem exampleFourMeridianField_eq_cubicTorusField (a : ℝ) :
    exampleFourMeridianField a = cubicTorusField a (X 0 * X 1) 1 0 0 := by
  funext i
  rw [exampleFourMeridianField_def, cubicTorusField_def]
  fin_cases i <;> simp <;> ring

private lemma deg_X01_le_two : (X 0 * X 1 : Poly3).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

/-- `exampleFourMeridianField a` has exact vector-field degree `3` for every `a : ℝ`. -/
theorem vecFieldDegree_exampleFourMeridianField (a : ℝ) :
    MvPolynomial.vecFieldDegree (exampleFourMeridianField a) = 3 := by
  have hle : vecFieldDegree (exampleFourMeridianField a) ≤ 3 := by
    rw [exampleFourMeridianField_eq_cubicTorusField]
    have hK' : (1 : Poly3).totalDegree ≤ 1 := by simp
    exact vecFieldDegree_cubicTorusField_le a deg_X01_le_two hK' 0 0
  have h0_deg : (exampleFourMeridianField a 0).totalDegree = 3 := by
    have hdeg1 : (C (1 / 4 : ℝ) * X 0 * X 2 : Poly3).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by
        have h0 : (C (1 / 4 : ℝ) * X 0 : Poly3).totalDegree ≤ 1 :=
          (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
        rw [totalDegree_X]; omega)
    have hdeg2 : (X 0 * X 1 ^ 2 : Poly3).totalDegree = 3 := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero 0) (pow_ne_zero 2 (X_ne_zero 1)),
        totalDegree_X, totalDegree_X_pow]
    rw [exampleFourMeridianField_zero]
    exact totalDegree_add_eq_right_of_totalDegree_lt (hdeg1.trans_lt (by omega)) |>.trans hdeg2
  refine le_antisymm hle ?_
  calc 3 = (exampleFourMeridianField a 0).totalDegree := h0_deg.symm
    _ ≤ vecFieldDegree (exampleFourMeridianField a) := totalDegree_le_vecFieldDegree _ 0

/-- `exampleFourMeridianField a` is a vector field tangent to `torusSet a`. -/
theorem isVecFieldOnTorus_exampleFourMeridianField (a : ℝ) :
    IsVecFieldOnTorus a (exampleFourMeridianField a) := by
  rw [exampleFourMeridianField_eq_cubicTorusField]
  exact isVecFieldOnTorus_cubicTorusField a (X 0 * X 1) 1 0 0

private lemma meridianPlanePoly_x : meridianPlanePoly 1 0 = X 0 := by
  simp [meridianPlanePoly_def]

private lemma meridianPlanePoly_y : meridianPlanePoly 0 1 = X 1 := by
  simp [meridianPlanePoly_def]

private lemma meridianPlaneSet_x_ne_y :
    meridianPlaneSet 1 0 ≠ meridianPlaneSet 0 1 := by
  intro heq
  obtain ⟨lam, _, h0, _⟩ :=
    (meridianPlaneSet_eq_iff (Or.inl one_ne_zero) (Or.inr one_ne_zero)).mp heq
  linarith

/-- For `1 < a`, `exampleFourMeridianField a` has finite invariant meridians of cardinality `4`,
consisting precisely of the four ray meridians on the planes `{x = 0}` and `{y = 0}`. -/
theorem invariantMeridians_exampleFourMeridianField {a : ℝ} (ha : 1 < a) :
    {M | IsInvariantMeridian a (exampleFourMeridianField a) M}.Finite ∧
      {M | IsInvariantMeridian a (exampleFourMeridianField a) M}.ncard = 4 ∧
      {M | IsInvariantMeridian a (exampleFourMeridianField a) M} =
        {rayMeridian a 1 0, rayMeridian a 0 1, rayMeridian a (-1) 0, rayMeridian a 0 (-1)} := by
  rw [exampleFourMeridianField_eq_cubicTorusField]
  have h₁ : (1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 := Or.inl one_ne_zero
  have h₂ : (0 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0 := Or.inr one_ne_zero
  have hf_eq : (X 0 * X 1 : Poly3) =
      C 1 * meridianPlanePoly 1 0 * meridianPlanePoly 0 1 := by
    rw [meridianPlanePoly_x, meridianPlanePoly_y, C_1, one_mul]
  have hfour :=
    (four_invariantMeridians_cubicTorusField_iff ha deg_X01_le_two 1 0 0 h₁ h₂
      meridianPlaneSet_x_ne_y).mpr ⟨⟨1, one_ne_zero, hf_eq⟩, rfl, rfl⟩
  obtain ⟨hfin, hcard, hinv₁, hinv₂⟩ := hfour
  have hset : {M | IsInvariantMeridian a (cubicTorusField a (X 0 * X 1) 1 0 0) M} =
      {rayMeridian a 1 0, rayMeridian a 0 1, rayMeridian a (-1) 0, rayMeridian a 0 (-1)} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ hfin).symm
    · rintro M (rfl | rfl | rfl | rfl)
      · rw [Set.mem_ofPred_eq, isInvariantMeridian_rayMeridian_iff ha (by norm_num),
          isInvariantMeridianPlane_cubicTorusField_zero_zero_iff _ _ _ (Or.inr (by norm_num))]
        exact ⟨X 0, by rw [meridianPlanePoly_def]; simp; ring⟩
      · rw [Set.mem_ofPred_eq, isInvariantMeridian_rayMeridian_iff ha (by norm_num),
          isInvariantMeridianPlane_cubicTorusField_zero_zero_iff _ _ _ (Or.inl (by norm_num))]
        exact ⟨-X 1, by rw [meridianPlanePoly_def]; simp⟩
      · rw [Set.mem_ofPred_eq, isInvariantMeridian_rayMeridian_iff ha (by norm_num),
          isInvariantMeridianPlane_cubicTorusField_zero_zero_iff _ _ _ (Or.inr (by norm_num))]
        exact ⟨-X 0, by rw [meridianPlanePoly_def]; simp; ring⟩
      · rw [Set.mem_ofPred_eq, isInvariantMeridian_rayMeridian_iff ha (by norm_num),
          isInvariantMeridianPlane_cubicTorusField_zero_zero_iff _ _ _ (Or.inl (by norm_num))]
        exact ⟨X 1, by
          rw [meridianPlanePoly_def, neg_neg, map_one, map_zero, one_mul, zero_mul, add_zero,
            mul_comm]⟩
    · have hne_rays :
          rayMeridian a 1 0 ≠ rayMeridian a 0 1 ∧
          rayMeridian a 1 0 ≠ rayMeridian a (-1) 0 ∧
          rayMeridian a 1 0 ≠ rayMeridian a 0 (-1) ∧
          rayMeridian a 0 1 ≠ rayMeridian a (-1) 0 ∧
          rayMeridian a 0 1 ≠ rayMeridian a 0 (-1) ∧
          rayMeridian a (-1) 0 ≠ rayMeridian a 0 (-1) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          have h := rayMeridian_inj ha (by norm_num) (by norm_num) heq <;> norm_num at h
      have hcard_4 :
          ({rayMeridian a 1 0, rayMeridian a 0 1,
            rayMeridian a (-1) 0, rayMeridian a 0 (-1)} : Set (Set ℝ³)).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by simp [hne_rays.1, hne_rays.2.1, hne_rays.2.2.1]),
          Set.ncard_insert_of_notMem (by simp [hne_rays.2.2.2.1, hne_rays.2.2.2.2.1]),
          Set.ncard_pair hne_rays.2.2.2.2.2]
      rw [hcard_4, hcard]
  exact ⟨hfin, hcard, hset⟩

/-- Polar angular speed for `exampleFourMeridianField a` (`manuscript_rev2.tex`, L596):
both at any point `p = (r cos θ, r sin θ, z)` where `(x P₁ - y P₀) / r² = -(r² / 2) sin(2θ)`, and
as `HasDerivAt θ (-(r(t)^2 / 2) * sin(2 * θ(t))) t` along any solution `γ(t)` with polar
coordinates `γ_0(t) = r(t) cos θ(t)`, `γ_1(t) = r(t) sin θ(t)` and `r(t) ≠ 0`. -/
theorem exampleFourMeridianField_polar_angular_speed (a : ℝ) :
    (∀ (p : EuclideanSpace ℝ (Fin 3)) (r θ : ℝ), r ≠ 0 →
      p 0 = r * Real.cos θ → p 1 = r * Real.sin θ →
      (p 0 * MvPolynomial.realPolyVecField (exampleFourMeridianField a) p 1 -
        p 1 * MvPolynomial.realPolyVecField (exampleFourMeridianField a) p 0) /
          (p 0 ^ 2 + p 1 ^ 2) = -(r ^ 2 / 2) * Real.sin (2 * θ)) ∧
    (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (r θ : ℝ → ℝ) (t : ℝ),
      HasDerivAt γ (MvPolynomial.realPolyVecField (exampleFourMeridianField a) (γ t)) t →
      (∀ s, (γ s) 0 = r s * Real.cos (θ s)) →
      (∀ s, (γ s) 1 = r s * Real.sin (θ s)) →
      HasDerivAt r (deriv r t) t → HasDerivAt θ (deriv θ t) t →
      r t ≠ 0 →
      HasDerivAt θ (-(r t ^ 2 / 2) * Real.sin (2 * θ t)) t) := by
  refine ⟨fun p r θ hr hp0 hp1 ↦ ?_, fun γ r θ t hγ hγ0 hγ1 hr_d hθ_d hrt ↦ ?_⟩
  · have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
      rw [two_mul, Real.sin_add]; ring
    simp only [realPolyVecField_ofLp_apply, exampleFourMeridianField_zero,
      exampleFourMeridianField_one, evalEuclidean_add, evalEuclidean_sub, evalEuclidean_mul,
      evalEuclidean_pow, evalEuclidean_C, evalEuclidean_X]
    rw [hp0, hp1, hsin2]
    have hden : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [hcs, mul_one]
    rw [hden]
    have hnum : r * Real.cos θ * (1 / 4 * (r * Real.sin θ) * p.ofLp 2 -
          (r * Real.cos θ) ^ 2 * (r * Real.sin θ)) -
        r * Real.sin θ * (1 / 4 * (r * Real.cos θ) * p.ofLp 2 +
          r * Real.cos θ * (r * Real.sin θ) ^ 2) =
        -(r ^ 2 * (r ^ 2 * (Real.sin θ * Real.cos θ))) := by
      calc _ = -(r ^ 4 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
        _ = -(r ^ 2 * (r ^ 2 * (Real.sin θ * Real.cos θ))) := by rw [hcs, mul_one]; ring
    rw [hnum]; field_simp [hr]
  · have hx_field : HasDerivAt (fun s ↦ (γ s) 0)
        ((realPolyVecField (exampleFourMeridianField a) (γ t)) 0) t :=
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t hγ
    have hy_field : HasDerivAt (fun s ↦ (γ s) 1)
        ((realPolyVecField (exampleFourMeridianField a) (γ t)) 1) t :=
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t hγ
    have hx_pol : HasDerivAt (fun s ↦ r s * Real.cos (θ s))
        (deriv r t * Real.cos (θ t) + r t * (-Real.sin (θ t) * deriv θ t)) t := by
      simpa [neg_mul] using hr_d.fun_mul ((Real.hasDerivAt_cos (θ t)).comp t hθ_d)
    have hy_pol : HasDerivAt (fun s ↦ r s * Real.sin (θ s))
        (deriv r t * Real.sin (θ t) + r t * (Real.cos (θ t) * deriv θ t)) t := by
      simpa using hr_d.fun_mul ((Real.hasDerivAt_sin (θ t)).comp t hθ_d)
    have hx_eq_fun : (fun s ↦ (γ s) 0) = (fun s ↦ r s * Real.cos (θ s)) := funext hγ0
    have hy_eq_fun : (fun s ↦ (γ s) 1) = (fun s ↦ r s * Real.sin (θ s)) := funext hγ1
    have hx_eq := hx_field.unique (hx_eq_fun ▸ hx_pol)
    have hy_eq := hy_field.unique (hy_eq_fun ▸ hy_pol)
    have hrot : (γ t) 0 * (realPolyVecField (exampleFourMeridianField a) (γ t)) 1 -
        (γ t) 1 * (realPolyVecField (exampleFourMeridianField a) (γ t)) 0 =
        r t ^ 2 * deriv θ t := by
      rw [hγ0 t, hγ1 t, hx_eq, hy_eq]
      calc (r t * Real.cos (θ t)) *
            (deriv r t * Real.sin (θ t) + r t * (Real.cos (θ t) * deriv θ t)) -
            (r t * Real.sin (θ t)) *
            (deriv r t * Real.cos (θ t) + r t * (-Real.sin (θ t) * deriv θ t))
          = r t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * deriv θ t := by ring
        _ = r t ^ 2 * deriv θ t := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hpt : (γ t) 0 * (realPolyVecField (exampleFourMeridianField a) (γ t)) 1 -
        (γ t) 1 * (realPolyVecField (exampleFourMeridianField a) (γ t)) 0 =
        r t ^ 2 * (-(r t ^ 2 / 2) * Real.sin (2 * θ t)) := by
      have hcs : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
      have hsin2 : Real.sin (2 * θ t) = 2 * Real.sin (θ t) * Real.cos (θ t) := by
        rw [two_mul, Real.sin_add]; ring
      simp only [realPolyVecField_ofLp_apply, exampleFourMeridianField_zero,
        exampleFourMeridianField_one, evalEuclidean_add, evalEuclidean_sub, evalEuclidean_mul,
        evalEuclidean_pow, evalEuclidean_C, evalEuclidean_X]
      rw [hγ0 t, hγ1 t, hsin2]
      calc (r t * Real.cos (θ t)) * (1 / 4 * (r t * Real.sin (θ t)) * (γ t).ofLp 2 -
              (r t * Real.cos (θ t)) ^ 2 * (r t * Real.sin (θ t))) -
            (r t * Real.sin (θ t)) * (1 / 4 * (r t * Real.cos (θ t)) * (γ t).ofLp 2 +
              r t * Real.cos (θ t) * (r t * Real.sin (θ t)) ^ 2)
          = -(r t ^ 4 * Real.sin (θ t) * Real.cos (θ t) *
              (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2)) := by ring
        _ = r t ^ 2 * (-(r t ^ 2 / 2) * (2 * Real.sin (θ t) * Real.cos (θ t))) := by
            rw [hcs, mul_one]; ring
    have hder_eq : deriv θ t = -(r t ^ 2 / 2) * Real.sin (2 * θ t) :=
      mul_left_cancel₀ (pow_ne_zero 2 hrt) (hrot.symm.trans hpt)
    exact hder_eq ▸ hθ_d

/-- Phase portrait of Example 5.5 and Figure 1 (`manuscript_rev2.tex`, L587–631) on `torusSet a`
(`1 < a`): all four invariant meridians are limit cycles, the right/left meridians (`(±1, 0)`) are
orbitally asymptotically stable, and the top/bottom meridians (`(0, ±1)`) are orbitally unstable. -/
theorem exampleFourMeridianField_phase_portrait {a : ℝ} (ha : 1 < a) :
    let v := MvPolynomial.realPolyVecField (exampleFourMeridianField a)
    Dynamics.IsLimitCycleIn v (torusSet a) (rayMeridian a 1 0) ∧
      Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (rayMeridian a 1 0) ∧
      Dynamics.IsLimitCycleIn v (torusSet a) (rayMeridian a (-1) 0) ∧
      Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (rayMeridian a (-1) 0) ∧
      Dynamics.IsLimitCycleIn v (torusSet a) (rayMeridian a 0 1) ∧
      Dynamics.IsOrbitallyUnstableIn v (torusSet a) (rayMeridian a 0 1) ∧
      Dynamics.IsLimitCycleIn v (torusSet a) (rayMeridian a 0 (-1)) ∧
      Dynamics.IsOrbitallyUnstableIn v (torusSet a) (rayMeridian a 0 (-1)) := by
  obtain ⟨hfin, hcard, hset⟩ := invariantMeridians_exampleFourMeridianField ha
  rw [exampleFourMeridianField_eq_cubicTorusField] at hfin hcard hset ⊢
  have hK' : ∀ M, IsInvariantMeridian a (cubicTorusField a (X 0 * X 1) 1 0 0) M →
      ∀ p ∈ M, MvPolynomial.evalEuclidean (1 : Poly3) p ≠ 0 := fun _ _ _ _ ↦ by simp
  have hlc_all :=
    (four_invariantMeridians_isLimitCycleIn_iff ha deg_X01_le_two 1 0 0 hfin hcard).mpr hK'
  have hmem10 : rayMeridian a 1 0 ∈
      {M | IsInvariantMeridian a (cubicTorusField a (X 0 * X 1) 1 0 0) M} := by
    rw [hset]; simp
  have hmem01 : rayMeridian a 0 1 ∈
      {M | IsInvariantMeridian a (cubicTorusField a (X 0 * X 1) 1 0 0) M} := by
    rw [hset]; simp
  have hmem_m10 : rayMeridian a (-1) 0 ∈
      {M | IsInvariantMeridian a (cubicTorusField a (X 0 * X 1) 1 0 0) M} := by
    rw [hset]; simp
  have hmem0m1 : rayMeridian a 0 (-1) ∈
      {M | IsInvariantMeridian a (cubicTorusField a (X 0 * X 1) 1 0 0) M} := by
    rw [hset]; simp
  have hlc10 := hlc_all _ hmem10
  have hlc01 := hlc_all _ hmem01
  have hlcm10 := hlc_all _ hmem_m10
  have hlc0m1 := hlc_all _ hmem0m1
  have hf_yx : (X 0 * X 1 : Poly3) = C 1 * meridianPlanePoly 0 1 * meridianPlanePoly 1 0 := by
    rw [meridianPlanePoly_y, meridianPlanePoly_x, C_1, one_mul, mul_comm]
  have hf_xy : (X 0 * X 1 : Poly3) = C 1 * meridianPlanePoly 1 0 * meridianPlanePoly 0 1 := by
    rw [meridianPlanePoly_x, meridianPlanePoly_y, C_1, one_mul]
  have hst10 : IsOrbitallyAsymptoticallyStableIn
      (realPolyVecField (cubicTorusField a (X 0 * X 1) 1 0 0)) (torusSet a)
      (rayMeridian a 1 0) :=
    isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (by norm_num) hlc10.isPeriodicOrbitIn hf_yx
      (by norm_num) (by norm_num)
  have hstm10 : IsOrbitallyAsymptoticallyStableIn
      (realPolyVecField (cubicTorusField a (X 0 * X 1) 1 0 0)) (torusSet a)
      (rayMeridian a (-1) 0) :=
    isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (by norm_num) hlcm10.isPeriodicOrbitIn hf_yx
      (by norm_num) (by norm_num)
  have hun01 : IsOrbitallyUnstableIn
      (realPolyVecField (cubicTorusField a (X 0 * X 1) 1 0 0)) (torusSet a)
      (rayMeridian a 0 1) :=
    isOrbitallyUnstableIn_of_neg_kappa ha (by norm_num) hlc01.isPeriodicOrbitIn hf_xy
      (by norm_num) (by norm_num)
  have hun0m1 : IsOrbitallyUnstableIn
      (realPolyVecField (cubicTorusField a (X 0 * X 1) 1 0 0)) (torusSet a)
      (rayMeridian a 0 (-1)) :=
    isOrbitallyUnstableIn_of_neg_kappa ha (by norm_num) hlc0m1.isPeriodicOrbitIn hf_xy
      (by norm_num) (by norm_num)
  exact ⟨hlc10, hst10, hlcm10, hstm10, hlc01, hun01, hlc0m1, hun0m1⟩

end Papers.arxiv_2401_07843
