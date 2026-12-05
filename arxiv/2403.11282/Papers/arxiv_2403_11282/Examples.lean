module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aykut Has, Beyhan Yılmaz, "On non-Newtonian
   Helices in Multiplicative Euclidean Space", arXiv:2403.11282 (v1),
   https://arxiv.org/abs/2403.11282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11282.GCladAndHierarchy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Multiplicative Helices and Strict Hierarchy Witnesses

Formalizes the concrete examples from Sections 2, 3, and 4 of Has & Yılmaz, *On non-Newtonian
Helices in Multiplicative Euclidean Space*, `arXiv:2403.11282v1`, together with a repaired
unit-speed multiplicative slant helix proving strictness of
$\{\text{multiplicative general helices}\} \subsetneq \{\text{multiplicative slant helices}\}$
(Conclusion 4.21).

## Main declarations

- `Papers.arxiv_2403_11282.mulExampleU`, `mulExampleV`: multiplicative orthogonal vectors and
  cross product from Section 2 (Figures 1–2).
- `Papers.arxiv_2403_11282.mulGeneralHelixExample`: the repaired unit-speed multiplicative general
  helix from Section 3 and Example 4.13 (`\label{fig2}`, with third coordinate $(e^4 /_* e^5)
  \cdot_* s$ instead of the printed $(e^4 /_* e^5) \cdot_*
  e^s$; see `README.md#formalization-notes`), with verified
  Frenet trihedron, curvature $\kappa = e^3 /_* e^5$, torsion $\tau = e^4 /_* e^5$, and
  `IsMulGeneralHelix`.
- `Papers.arxiv_2403_11282.mulSlantHelixExample`: unit-speed multiplicative slant helix on
  $(e^{-\pi/2}, e^{\pi/2})_*$ with curvature $\kappa(s) = e^{\sqrt{3} \cos(\log s)}$ and constant
  normal angle $\langle \mathbf{n}(s), (0_*, 0_*, 1_*) \rangle_* = e^{1/2}$, witnessing strict
  inclusion of multiplicative general helices inside multiplicative slant helices.
-/

public section

open Filter Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11282

open RStar

section Section2OrthogonalExample

/-- First vector $\mathbf{u} = (e^{1/2}, e^{-3/4}, e^{3/2})$ from Section 2 (Figures 1–2). -/
noncomputable def mulExampleU : EStar3 :=
  ![ofReal (1 / 2), ofReal (-3 / 4), ofReal (3 / 2)]

/-- Second vector $\mathbf{v} = (e^{3/4}, e, e^{1/4})$ from Section 2 (Figures 1–2). -/
noncomputable def mulExampleV : EStar3 :=
  ![ofReal (3 / 4), ofReal 1, ofReal (1 / 4)]

theorem mulExampleU_orth_mulExampleV : IsOrthogonalStar mulExampleU mulExampleV := by
  rw [isOrthogonalStar_iff, Fin.sum_univ_three]
  simp only [mulExampleU, mulExampleV, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, logStar_ofReal]
  norm_num

theorem crossStar_mulExampleU_mulExampleV :
    crossStar mulExampleU mulExampleV =
      ![ofReal (-27 / 16), ofReal 1, ofReal (17 / 16)] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · apply logStar_injective
    change logStar (crossStar mulExampleU mulExampleV 0) =
      logStar (![ofReal (-27 / 16), ofReal 1, ofReal (17 / 16)] 0)
    rw [crossStar_coord_zero]
    simp only [mulExampleU, mulExampleV, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, logStar_ofReal]
    norm_num
  · apply logStar_injective
    change logStar (crossStar mulExampleU mulExampleV 1) =
      logStar (![ofReal (-27 / 16), ofReal 1, ofReal (17 / 16)] 1)
    rw [crossStar_coord_one]
    simp only [mulExampleU, mulExampleV, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, logStar_ofReal]
    norm_num
  · apply logStar_injective
    change logStar (crossStar mulExampleU mulExampleV 2) =
      logStar (![ofReal (-27 / 16), ofReal 1, ofReal (17 / 16)] 2)
    rw [crossStar_coord_two]
    simp only [mulExampleU, mulExampleV, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, logStar_ofReal]
    norm_num

theorem mulExample_orthogonal_system :
    IsOrthogonalStar mulExampleU mulExampleV ∧
      IsOrthogonalStar (crossStar mulExampleU mulExampleV) mulExampleU ∧
      IsOrthogonalStar (crossStar mulExampleU mulExampleV) mulExampleV :=
  ⟨mulExampleU_orth_mulExampleV,
    innerStar_crossStar_left mulExampleU mulExampleV,
    innerStar_crossStar_right mulExampleU mulExampleV⟩

end Section2OrthogonalExample

section GeneralHelixExample

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Section 3 & Example 4.13 repaired unit-speed multiplicative general helix:
$\mathbf{x}(s) = ((e^3 /_* e^5) \cdot_* \cos_* s,\ (e^3 /_* e^5) \cdot_* \sin_* s,\
(e^4 /_* e^5) \cdot_* s)$ (repairing the literal $e^s$ typo in lines 282 and 507; see
`erratum_example4_13_non_unit_speed`). -/
noncomputable def mulGeneralHelixExample (s : RStar) : EStar3 :=
  ![mulStar (divStar (ofReal 3) (ofReal 5)) (cosStar s),
    mulStar (divStar (ofReal 3) (ofReal 5)) (sinStar s),
    mulStar (divStar (ofReal 4) (ofReal 5)) s]

private lemma logCurve_mulGeneralHelixExample :
    logCurve mulGeneralHelixExample = fun t ↦
      (toLp 2 ![(3 / 5 : ℝ) * Real.cos t, (3 / 5 : ℝ) * Real.sin t, (4 / 5 : ℝ) * t] : ℝ³) := by
  ext t i
  rw [logCurve_coord, logPullback_def]
  fin_cases i <;>
    simp [mulGeneralHelixExample, logStar_mulStar, logStar_divStar,
      logStar_ofReal, logStar_cosStar, logStar_sinStar]

private lemma hasDerivAt_piLp3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun u ↦ (toLp 2 ![f₀ u, f₁ u, f₂ u] : ℝ³))
      (toLp 2 ![d₀, d₁, d₂] : ℝ³) t := by
  have h := ((h₀.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : ℝ³)).add
    (h₁.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : ℝ³))).add
    (h₂.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ℝ³))
  convert h using 1
  · ext u i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

private lemma hasDerivAt_logCurve_mulGeneralHelixExample (t : ℝ) :
    HasDerivAt (logCurve mulGeneralHelixExample)
      (toLp 2 ![-(3 / 5 : ℝ) * Real.sin t, (3 / 5 : ℝ) * Real.cos t, (4 / 5 : ℝ)] : ℝ³) t := by
  rw [logCurve_mulGeneralHelixExample]
  exact hasDerivAt_piLp3
    (by simpa [neg_mul] using ((Real.hasDerivAt_cos t).const_mul (3 / 5 : ℝ)))
    (by simpa using ((Real.hasDerivAt_sin t).const_mul (3 / 5 : ℝ)))
    (by simpa using ((hasDerivAt_id t).const_mul (4 / 5 : ℝ)))

private lemma hasDerivAt_deriv_logCurve_mulGeneralHelixExample (t : ℝ) :
    HasDerivAt (deriv (logCurve mulGeneralHelixExample))
      (toLp 2 ![-(3 / 5 : ℝ) * Real.cos t, -(3 / 5 : ℝ) * Real.sin t, 0] : ℝ³) t := by
  have hev : deriv (logCurve mulGeneralHelixExample) =
      fun u ↦ (toLp 2 ![-(3 / 5 : ℝ) * Real.sin u, (3 / 5 : ℝ) * Real.cos u, (4 / 5 : ℝ)] : ℝ³) :=
    funext fun u ↦ (hasDerivAt_logCurve_mulGeneralHelixExample u).deriv
  rw [hev]
  exact hasDerivAt_piLp3
    (by simpa [neg_mul] using ((Real.hasDerivAt_sin t).const_mul (-(3 / 5 : ℝ))))
    (by simpa [neg_mul] using ((Real.hasDerivAt_cos t).const_mul (3 / 5 : ℝ)))
    (hasDerivAt_const t (4 / 5 : ℝ))

private lemma hasDerivAt_deriv2_logCurve_mulGeneralHelixExample (t : ℝ) :
    HasDerivAt (deriv (deriv (logCurve mulGeneralHelixExample)))
      (toLp 2 ![(3 / 5 : ℝ) * Real.sin t, -(3 / 5 : ℝ) * Real.cos t, 0] : ℝ³) t := by
  have hev : deriv (deriv (logCurve mulGeneralHelixExample)) =
      fun u ↦ (toLp 2 ![-(3 / 5 : ℝ) * Real.cos u, -(3 / 5 : ℝ) * Real.sin u, 0] : ℝ³) :=
    funext fun u ↦ (hasDerivAt_deriv_logCurve_mulGeneralHelixExample u).deriv
  rw [hev]
  exact hasDerivAt_piLp3
    (by simpa [neg_mul] using ((Real.hasDerivAt_cos t).const_mul (-(3 / 5 : ℝ))))
    (by simpa [neg_mul] using ((Real.hasDerivAt_sin t).const_mul (-(3 / 5 : ℝ))))
    (hasDerivAt_const t (0 : ℝ))

theorem mulGeneralHelixExample_smooth (I : Set RStar) (n : ℕ) :
    IsMulSmoothOn mulGeneralHelixExample I n := by
  rw [isMulSmoothOn_iff]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hpi : ContDiff ℝ n (fun t : ℝ ↦
      (![(3 / 5 : ℝ) * Real.cos t, (3 / 5 : ℝ) * Real.sin t, (4 / 5 : ℝ) * t] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const.mul Real.contDiff_cos
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const.mul contDiff_id
  have heq : (e.symm ∘ fun t : ℝ ↦
      (![(3 / 5 : ℝ) * Real.cos t, (3 / 5 : ℝ) * Real.sin t, (4 / 5 : ℝ) * t] : Fin 3 → ℝ)) =
      logCurve mulGeneralHelixExample := by
    ext t; rw [Function.comp_apply, logCurve_mulGeneralHelixExample]; rfl
  rw [← heq]
  exact (e.symm.contDiff.comp hpi).contDiffOn

theorem mulGeneralHelixExample_unitSpeed (I : Set RStar) :
    IsUnitSpeedMulCurve mulGeneralHelixExample I := by
  rw [isUnitSpeedMulCurve_iff_logCurve fun s _ ↦
    (hasDerivAt_logCurve_mulGeneralHelixExample (logStar s)).differentiableAt]
  intro t _
  rw [(hasDerivAt_logCurve_mulGeneralHelixExample t).deriv]
  have hsq :
      ‖(toLp 2 ![-(3 / 5 : ℝ) * Real.sin t, (3 / 5 : ℝ) * Real.cos t, (4 / 5 : ℝ)] : ℝ³)‖ ^ 2 =
      1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    have htrig := Real.sin_sq_add_cos_sq t
    linear_combination (9 / 25 : ℝ) * htrig
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Section 3 & Example 4.13 explicit multiplicative Frenet frame, curvature
$\kappa(s) = e^3 /_* e^5$, and torsion $\tau(s) = e^4 /_* e^5$ of `mulGeneralHelixExample`. -/
theorem mulGeneralHelixExample_frenet_and_invariants (s : RStar) :
    mulTangent mulGeneralHelixExample s =
        ![negStar (mulStar (divStar (ofReal 3) (ofReal 5)) (sinStar s)),
          mulStar (divStar (ofReal 3) (ofReal 5)) (cosStar s),
          divStar (ofReal 4) (ofReal 5)] ∧
      mulCurvature mulGeneralHelixExample s = divStar (ofReal 3) (ofReal 5) ∧
      mulNormal mulGeneralHelixExample s =
        ![negStar (cosStar s), negStar (sinStar s), zeroStar] ∧
      mulBinormal mulGeneralHelixExample s =
        ![mulStar (divStar (ofReal 4) (ofReal 5)) (sinStar s),
          negStar (mulStar (divStar (ofReal 4) (ofReal 5)) (cosStar s)),
          divStar (ofReal 3) (ofReal 5)] ∧
      mulTorsion mulGeneralHelixExample s = divStar (ofReal 4) (ofReal 5) ∧
      mulTorsionCurvatureRatio mulGeneralHelixExample s = divStar (ofReal 4) (ofReal 3) := by
  have hd1 := hasDerivAt_logCurve_mulGeneralHelixExample (logStar s)
  have hd2 := hasDerivAt_deriv_logCurve_mulGeneralHelixExample (logStar s)
  have hT : mulTangent mulGeneralHelixExample s =
      ![negStar (mulStar (divStar (ofReal 3) (ofReal 5)) (sinStar s)),
        mulStar (divStar (ofReal 3) (ofReal 5)) (cosStar s),
        divStar (ofReal 4) (ofReal 5)] := by
    apply toEuclidean.injective
    rw [mulTangent_def, toEuclidean_vecMulStarDeriv hd1.differentiableAt, hd1.deriv]
    ext i; fin_cases i <;>
      simp [toEuclidean_apply, logStar_negStar, logStar_mulStar, logStar_divStar,
        logStar_ofReal, logStar_sinStar, logStar_cosStar]
  have hd2_vec : vecMulStarDeriv2 mulGeneralHelixExample s =
      ![negStar (mulStar (divStar (ofReal 3) (ofReal 5)) (cosStar s)),
        negStar (mulStar (divStar (ofReal 3) (ofReal 5)) (sinStar s)),
        zeroStar] := by
    have hev : logCurve (vecMulStarDeriv mulGeneralHelixExample) =
        deriv (logCurve mulGeneralHelixExample) := by
      ext t i
      rw [logCurve_coord, logPullback_def, ← toEuclidean_apply,
        toEuclidean_vecMulStarDeriv (by
          rw [logStar_ofReal]
          exact (hasDerivAt_logCurve_mulGeneralHelixExample t).differentiableAt),
        logStar_ofReal]
    apply toEuclidean.injective
    rw [vecMulStarDeriv2_def,
      toEuclidean_vecMulStarDeriv (by rw [hev]; exact hd2.differentiableAt), hev, hd2.deriv]
    ext i; fin_cases i <;>
      simp [toEuclidean_apply, logStar_negStar, logStar_mulStar, logStar_divStar,
        logStar_ofReal, logStar_sinStar, logStar_cosStar]
  have hκ : mulCurvature mulGeneralHelixExample s = divStar (ofReal 3) (ofReal 5) := by
    apply logStar_injective
    rw [mulCurvature_def, hd2_vec, logStar_normStar, Fin.sum_univ_three, logStar_divStar,
      logStar_ofReal]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      logStar_negStar, logStar_mulStar, logStar_divStar, logStar_ofReal, logStar_cosStar,
      logStar_sinStar, logStar_zeroStar]
    have htrig := Real.sin_sq_add_cos_sq (logStar s)
    have hsum : (-(3 / 5 * Real.cos (logStar s))) ^ 2 +
        (-(3 / 5 * Real.sin (logStar s))) ^ 2 + 0 ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      linear_combination (9 / 25 : ℝ) * htrig
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hN : mulNormal mulGeneralHelixExample s =
      ![negStar (cosStar s), negStar (sinStar s), zeroStar] := by
    apply logVec_injective; ext i
    rw [mulNormal_def, hd2_vec, hκ]
    fin_cases i <;>
      simp [logVec_apply, smulStar_apply, logStar_invStar, logStar_divStar, logStar_ofReal,
        logStar_negStar, logStar_mulStar, logStar_cosStar, logStar_sinStar, logStar_zeroStar] <;>
      ring
  have hB : mulBinormal mulGeneralHelixExample s =
      ![mulStar (divStar (ofReal 4) (ofReal 5)) (sinStar s),
        negStar (mulStar (divStar (ofReal 4) (ofReal 5)) (cosStar s)),
        divStar (ofReal 3) (ofReal 5)] := by
    refine funext fun i ↦ ?_
    rw [mulBinormal_def, hT, hN]
    fin_cases i
    · apply logStar_injective
      change logStar (crossStar _ _ 0) = logStar (![_, _, _] 0)
      rw [crossStar_coord_zero]
      simp [logStar_negStar, logStar_mulStar, logStar_divStar, logStar_ofReal, logStar_sinStar,
        logStar_cosStar, logStar_zeroStar]
    · apply logStar_injective
      change logStar (crossStar _ _ 1) = logStar (![_, _, _] 1)
      rw [crossStar_coord_one]
      simp [logStar_negStar, logStar_mulStar, logStar_divStar, logStar_ofReal, logStar_sinStar,
        logStar_cosStar, logStar_zeroStar]
    · apply logStar_injective
      change logStar (crossStar _ _ 2) = logStar (![_, _, _] 2)
      rw [crossStar_coord_two]
      simp [logStar_negStar, logStar_mulStar, logStar_divStar, logStar_ofReal, logStar_sinStar,
        logStar_cosStar]
      have htrig := Real.sin_sq_add_cos_sq (logStar s)
      linear_combination (3 / 5 : ℝ) * htrig
  have hN_all : ∀ u : RStar, mulNormal mulGeneralHelixExample u =
      ![negStar (cosStar u), negStar (sinStar u), zeroStar] := by
    intro u
    have hd1u := hasDerivAt_logCurve_mulGeneralHelixExample (logStar u)
    have hd2u := hasDerivAt_deriv_logCurve_mulGeneralHelixExample (logStar u)
    have hd2u_vec : vecMulStarDeriv2 mulGeneralHelixExample u =
        ![negStar (mulStar (divStar (ofReal 3) (ofReal 5)) (cosStar u)),
          negStar (mulStar (divStar (ofReal 3) (ofReal 5)) (sinStar u)),
          zeroStar] := by
      have hev : logCurve (vecMulStarDeriv mulGeneralHelixExample) =
          deriv (logCurve mulGeneralHelixExample) := by
        ext t i
        rw [logCurve_coord, logPullback_def, ← toEuclidean_apply,
          toEuclidean_vecMulStarDeriv (by
            rw [logStar_ofReal]
            exact (hasDerivAt_logCurve_mulGeneralHelixExample t).differentiableAt),
          logStar_ofReal]
      apply toEuclidean.injective
      rw [vecMulStarDeriv2_def,
        toEuclidean_vecMulStarDeriv (by rw [hev]; exact hd2u.differentiableAt), hev, hd2u.deriv]
      ext i; fin_cases i <;>
        simp [toEuclidean_apply, logStar_negStar, logStar_mulStar, logStar_divStar,
          logStar_ofReal, logStar_sinStar, logStar_cosStar]
    have hκu : mulCurvature mulGeneralHelixExample u = divStar (ofReal 3) (ofReal 5) := by
      apply logStar_injective
      rw [mulCurvature_def, hd2u_vec, logStar_normStar, Fin.sum_univ_three, logStar_divStar,
        logStar_ofReal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        logStar_negStar, logStar_mulStar, logStar_divStar, logStar_ofReal, logStar_cosStar,
        logStar_sinStar, logStar_zeroStar]
      have htrig := Real.sin_sq_add_cos_sq (logStar u)
      have hsum : (-(3 / 5 * Real.cos (logStar u))) ^ 2 +
          (-(3 / 5 * Real.sin (logStar u))) ^ 2 + 0 ^ 2 = (3 / 5 : ℝ) ^ 2 := by
        linear_combination (9 / 25 : ℝ) * htrig
      rw [hsum, Real.sqrt_sq (by norm_num)]
    apply logVec_injective; ext i
    rw [mulNormal_def, hd2u_vec, hκu]
    fin_cases i <;>
      simp [logVec_apply, smulStar_apply, logStar_invStar, logStar_divStar, logStar_ofReal,
        logStar_negStar, logStar_mulStar, logStar_cosStar, logStar_sinStar, logStar_zeroStar] <;>
      ring
  have hdN : vecMulStarDeriv (mulNormal mulGeneralHelixExample) s =
      ![sinStar s, negStar (cosStar s), zeroStar] := by
    have hN_fn : logCurve (mulNormal mulGeneralHelixExample) =
        fun u ↦ (toLp 2 ![-Real.cos u, -Real.sin u, 0] : ℝ³) := by
      ext u j
      rw [logCurve_coord, logPullback_def]
      fin_cases j <;> simp [hN_all, logStar_ofReal]
    have hdN_at : HasDerivAt (logCurve (mulNormal mulGeneralHelixExample))
        (toLp 2 ![Real.sin (logStar s), -Real.cos (logStar s), 0] : ℝ³) (logStar s) := by
      rw [hN_fn]
      exact hasDerivAt_piLp3
        (by simpa [Pi.neg_def] using (Real.hasDerivAt_cos (logStar s)).neg)
        (by simpa [Pi.neg_def] using (Real.hasDerivAt_sin (logStar s)).neg)
        (hasDerivAt_const (logStar s) (0 : ℝ))
    apply toEuclidean.injective
    rw [toEuclidean_vecMulStarDeriv hdN_at.differentiableAt, hdN_at.deriv]
    ext i; fin_cases i <;>
      simp [toEuclidean_apply, logStar_sinStar, logStar_negStar, logStar_cosStar,
        logStar_zeroStar]
  have hτ : mulTorsion mulGeneralHelixExample s = divStar (ofReal 4) (ofReal 5) := by
    apply logStar_injective
    rw [mulTorsion_def, hdN, hB, logStar_innerStar, Fin.sum_univ_three, logStar_divStar,
      logStar_ofReal]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      logStar_sinStar, logStar_negStar, logStar_cosStar, logStar_mulStar, logStar_divStar,
      logStar_ofReal, logStar_zeroStar]
    have htrig := Real.sin_sq_add_cos_sq (logStar s)
    linear_combination (4 / 5 : ℝ) * htrig
  refine ⟨hT, hκ, hN, hB, hτ, ?_⟩
  apply logStar_injective
  rw [logStar_mulTorsionCurvatureRatio, hτ, hκ, logStar_divStar, logStar_divStar, logStar_divStar,
    logStar_ofReal, logStar_ofReal, logStar_ofReal]
  norm_num

/-- `mulGeneralHelixExample` is a multiplicative general helix on any $I \subset \mathbb{R}_*$
with axis $(0_*, 0_*, 1_*)$ and constant tangent inner product $e^4 /_* e^5$. -/
theorem mulGeneralHelixExample_isMulGeneralHelix (I : Set RStar) :
    IsMulGeneralHelix mulGeneralHelixExample I := by
  rw [isMulGeneralHelix_iff]
  refine ⟨![zeroStar, zeroStar, oneStar], ?_, divStar (ofReal 4) (ofReal 5), fun s _ ↦ ?_⟩
  · rw [isUnitStar_iff_sum_sq, Fin.sum_univ_three]
    simp [logStar_zeroStar, logStar_oneStar]
  · apply logStar_injective
    rw [(mulGeneralHelixExample_frenet_and_invariants s).1, logStar_innerStar, Fin.sum_univ_three]
    simp [logStar_zeroStar, logStar_oneStar, logStar_divStar, logStar_ofReal]

end GeneralHelixExample

section SlantHelixStrictnessExample

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Unit-speed multiplicative slant helix on $(e^{-\pi/2}, e^{\pi/2})_*$:
$\mathbf{x}_{\mathrm{sh}}(s) = (e^{\frac{3}{4}\sin(\log s) + \frac{1}{12}\sin(3\log s)},\
e^{-\frac{3}{4}\cos(\log s) - \frac{1}{12}\cos(3\log s)},\ e^{-\frac{\sqrt{3}}{2}\cos(\log s)})$.
Its principal normal makes constant multiplicative angle $\arccos_*(e^{1/2})$ with
$(0_*, 0_*, 1_*)$, while it is not a multiplicative general helix, proving strictness of
$\{\text{multiplicative general helices}\} \subsetneq \{\text{multiplicative slant helices}\}$
(Conclusion 4.21). -/
noncomputable def mulSlantHelixExample (s : RStar) : EStar3 :=
  ![ofReal ((3 / 4 : ℝ) * Real.sin (logStar s) + (1 / 12 : ℝ) * Real.sin (3 * logStar s)),
    ofReal (-(3 / 4 : ℝ) * Real.cos (logStar s) - (1 / 12 : ℝ) * Real.cos (3 * logStar s)),
    ofReal (-(Real.sqrt 3 / 2) * Real.cos (logStar s))]

private lemma logCurve_mulSlantHelixExample :
    logCurve mulSlantHelixExample = fun t ↦ (toLp 2
      ![(3 / 4 : ℝ) * Real.sin t + (1 / 12 : ℝ) * Real.sin (3 * t),
        -(3 / 4 : ℝ) * Real.cos t - (1 / 12 : ℝ) * Real.cos (3 * t),
        -(Real.sqrt 3 / 2) * Real.cos t] : ℝ³) := by
  ext t i
  rw [logCurve_coord, logPullback_def]
  fin_cases i <;> simp [mulSlantHelixExample, logStar_ofReal]

private lemma hasDerivAt_logCurve_mulSlantHelixExample (t : ℝ) :
    HasDerivAt (logCurve mulSlantHelixExample)
      (toLp 2 ![(3 / 4 : ℝ) * Real.cos t + (1 / 4 : ℝ) * Real.cos (3 * t),
        (3 / 4 : ℝ) * Real.sin t + (1 / 4 : ℝ) * Real.sin (3 * t),
        (Real.sqrt 3 / 2) * Real.sin t] : ℝ³) t := by
  rw [logCurve_mulSlantHelixExample]
  have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  exact hasDerivAt_piLp3
    (by convert ((Real.hasDerivAt_sin t).const_mul (3 / 4 : ℝ)).add
          (((Real.hasDerivAt_sin (3 * t)).comp t h3).const_mul (1 / 12 : ℝ)) using 1
        · ext u; simp only [Function.comp_apply, Pi.add_apply]
        · ring)
    (by convert ((Real.hasDerivAt_cos t).const_mul (-(3 / 4 : ℝ))).sub
          (((Real.hasDerivAt_cos (3 * t)).comp t h3).const_mul (1 / 12 : ℝ)) using 1
        · ext u; simp only [Function.comp_apply, Pi.sub_apply]
        · ring)
    (by convert (Real.hasDerivAt_cos t).const_mul (-(Real.sqrt 3 / 2)) using 1; ring)

private lemma hasDerivAt_deriv_logCurve_mulSlantHelixExample (t : ℝ) :
    HasDerivAt (deriv (logCurve mulSlantHelixExample))
      (toLp 2 ![-(3 / 4 : ℝ) * Real.sin t - (3 / 4 : ℝ) * Real.sin (3 * t),
        (3 / 4 : ℝ) * Real.cos t + (3 / 4 : ℝ) * Real.cos (3 * t),
        (Real.sqrt 3 / 2) * Real.cos t] : ℝ³) t := by
  have hev : deriv (logCurve mulSlantHelixExample) = fun u ↦ (toLp 2
      ![(3 / 4 : ℝ) * Real.cos u + (1 / 4 : ℝ) * Real.cos (3 * u),
        (3 / 4 : ℝ) * Real.sin u + (1 / 4 : ℝ) * Real.sin (3 * u),
        (Real.sqrt 3 / 2) * Real.sin u] : ℝ³) :=
    funext fun u ↦ (hasDerivAt_logCurve_mulSlantHelixExample u).deriv
  rw [hev]
  have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  exact hasDerivAt_piLp3
    (by convert ((Real.hasDerivAt_cos t).const_mul (3 / 4 : ℝ)).add
          (((Real.hasDerivAt_cos (3 * t)).comp t h3).const_mul (1 / 4 : ℝ)) using 1
        · ext u; simp only [Function.comp_apply, Pi.add_apply]
        · ring)
    (by convert ((Real.hasDerivAt_sin t).const_mul (3 / 4 : ℝ)).add
          (((Real.hasDerivAt_sin (3 * t)).comp t h3).const_mul (1 / 4 : ℝ)) using 1
        · ext u; simp only [Function.comp_apply, Pi.add_apply]
        · ring)
    (by convert (Real.hasDerivAt_sin t).const_mul (Real.sqrt 3 / 2) using 1)

theorem mulSlantHelixExample_unitSpeed (I : Set RStar) :
    IsUnitSpeedMulCurve mulSlantHelixExample I := by
  rw [isUnitSpeedMulCurve_iff_logCurve fun s _ ↦
    (hasDerivAt_logCurve_mulSlantHelixExample (logStar s)).differentiableAt]
  intro t _
  rw [(hasDerivAt_logCurve_mulSlantHelixExample t).deriv]
  have hsq : ‖(toLp 2 ![(3 / 4 : ℝ) * Real.cos t + (1 / 4 : ℝ) * Real.cos (3 * t),
      (3 / 4 : ℝ) * Real.sin t + (1 / 4 : ℝ) * Real.sin (3 * t),
      (Real.sqrt 3 / 2) * Real.sin t] : ℝ³)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    have hc3 := Real.cos_three_mul t
    have hs3 := Real.sin_three_mul t
    have htrig := Real.sin_sq_add_cos_sq t
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hc3, hs3]
    linear_combination ((1 / 4 : ℝ) * Real.sin t ^ 2) * hsq3 +
      ((Real.sin t ^ 2 + Real.cos t ^ 2) ^ 2 + (Real.sin t ^ 2 + Real.cos t ^ 2) + 1 -
        3 * Real.sin t ^ 2 - 3 * Real.sin t ^ 2 * Real.cos t ^ 2) * htrig
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `mulSlantHelixExample` is a multiplicative slant helix on
$I_{\mathrm{sh}} = (e^{-\pi/2}, e^{\pi/2})_*$ with nonzero curvature
$\kappa(s) = e^{\sqrt{3}\cos(\log s)}$ and constant principal normal inner product
$\langle \mathbf{n}(s), (0_*, 0_*, 1_*) \rangle_* = e^{1/2}$, yet is NOT a multiplicative general
helix on $I_{\mathrm{sh}}$. -/
theorem mulSlantHelixExample_isMulSlantHelix_and_not_general :
    let I := mulIoo (ofReal (-Real.pi / 2)) (ofReal (Real.pi / 2))
    IsMulSlantHelix mulSlantHelixExample I ∧
      (∀ s ∈ I, mulCurvature mulSlantHelixExample s ≠ zeroStar) ∧
      ¬ IsMulGeneralHelix mulSlantHelixExample I := by
  intro I
  have hd2_vec : ∀ s : RStar, vecMulStarDeriv2 mulSlantHelixExample s =
      ![ofReal (-(3 / 4 : ℝ) * Real.sin (logStar s) - (3 / 4 : ℝ) * Real.sin (3 * logStar s)),
        ofReal ((3 / 4 : ℝ) * Real.cos (logStar s) + (3 / 4 : ℝ) * Real.cos (3 * logStar s)),
        ofReal ((Real.sqrt 3 / 2) * Real.cos (logStar s))] := by
    intro s
    have hd2 := hasDerivAt_deriv_logCurve_mulSlantHelixExample (logStar s)
    have hev : logCurve (vecMulStarDeriv mulSlantHelixExample) =
        deriv (logCurve mulSlantHelixExample) := by
      ext t i
      rw [logCurve_coord, logPullback_def, ← toEuclidean_apply,
        toEuclidean_vecMulStarDeriv (by
          rw [logStar_ofReal]
          exact (hasDerivAt_logCurve_mulSlantHelixExample t).differentiableAt),
        logStar_ofReal]
    apply toEuclidean.injective
    rw [vecMulStarDeriv2_def,
      toEuclidean_vecMulStarDeriv (by rw [hev]; exact hd2.differentiableAt), hev, hd2.deriv]
    ext i; fin_cases i <;>
      simp [toEuclidean_apply, logStar_ofReal]
  have hκ_val : ∀ s ∈ I,
      mulCurvature mulSlantHelixExample s = ofReal (Real.sqrt 3 * Real.cos (logStar s)) := by
    intro s hs
    have hmem : logStar s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [mem_mulIoo_iff, logStar_ofReal, logStar_ofReal] at hs
      exact ⟨by linarith [hs.1], hs.2⟩
    have hcos_pos : 0 < Real.cos (logStar s) := Real.cos_pos_of_mem_Ioo hmem
    apply logStar_injective
    rw [mulCurvature_def, hd2_vec s, logStar_normStar, Fin.sum_univ_three, logStar_ofReal]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, logStar_ofReal]
    have hc3 := Real.cos_three_mul (logStar s)
    have hs3 := Real.sin_three_mul (logStar s)
    have htrig := Real.sin_sq_add_cos_sq (logStar s)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    set t := logStar s
    have hsum : (-(3 / 4 : ℝ) * Real.sin t - (3 / 4 : ℝ) * Real.sin (3 * t)) ^ 2 +
        ((3 / 4 : ℝ) * Real.cos t + (3 / 4 : ℝ) * Real.cos (3 * t)) ^ 2 +
        (Real.sqrt 3 / 2 * Real.cos t) ^ 2 = (Real.sqrt 3 * Real.cos t) ^ 2 := by
      have ha : -(3 / 4 : ℝ) * Real.sin t - (3 / 4 : ℝ) * Real.sin (3 * t) =
          -3 * Real.sin t * Real.cos t ^ 2 := by
        linear_combination -(3 / 4 : ℝ) * hs3 + 3 * Real.sin t * htrig
      have hb : (3 / 4 : ℝ) * Real.cos t + (3 / 4 : ℝ) * Real.cos (3 * t) =
          3 * Real.cos t ^ 3 - (3 / 2 : ℝ) * Real.cos t := by
        linear_combination (3 / 4 : ℝ) * hc3
      rw [ha, hb]
      linear_combination (9 * Real.cos t ^ 4) * htrig +
        ((1 / 4 : ℝ) * Real.cos t ^ 2 - Real.cos t ^ 2) * hsq3
    rw [hsum, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hcos_pos.le)]
  have hκ_ne : ∀ s ∈ I, mulCurvature mulSlantHelixExample s ≠ zeroStar := by
    intro s hs h0
    have hmem : logStar s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [mem_mulIoo_iff, logStar_ofReal, logStar_ofReal] at hs
      exact ⟨by linarith [hs.1], hs.2⟩
    have h1 := congrArg logStar (hκ_val s hs)
    rw [h0, logStar_zeroStar, logStar_ofReal] at h1
    have hpos : 0 < Real.sqrt 3 * Real.cos (logStar s) :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.cos_pos_of_mem_Ioo hmem)
    linarith
  refine ⟨?_, hκ_ne, ?_⟩
  · rw [isMulSlantHelix_iff]
    refine ⟨![zeroStar, zeroStar, oneStar], ?_, ofReal (1 / 2), fun s hs ↦ ?_⟩
    · rw [isUnitStar_iff_sum_sq, Fin.sum_univ_three]
      simp [logStar_zeroStar, logStar_oneStar]
    · have hmem : logStar s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rw [mem_mulIoo_iff, logStar_ofReal, logStar_ofReal] at hs
        exact ⟨by linarith [hs.1], hs.2⟩
      have hcos_ne : Real.cos (logStar s) ≠ 0 := (Real.cos_pos_of_mem_Ioo hmem).ne'
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      apply logStar_injective
      rw [mulNormal_def, hd2_vec s, hκ_val s hs, logStar_innerStar, Fin.sum_univ_three,
        logStar_ofReal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        smulStar_apply, logStar_mulStar, logStar_invStar, logStar_ofReal, logStar_zeroStar,
        logStar_oneStar]
      field_simp [hsq3, hcos_ne]
      ring
  · rw [isMulGeneralHelix_iff]
    rintro ⟨v, hv, c, hc⟩
    have hmem_pt : ∀ r : ℝ, -Real.pi / 2 < r → r < Real.pi / 2 → ofReal r ∈ I := by
      intro r hr1 hr2
      change ofReal r ∈ mulIoo (ofReal (-Real.pi / 2)) (ofReal (Real.pi / 2))
      rw [mem_mulIoo_iff, logStar_ofReal, logStar_ofReal, logStar_ofReal]
      exact ⟨hr1, hr2⟩
    have htan_pt : ∀ r : ℝ, innerStar (mulTangent mulSlantHelixExample (ofReal r)) v = c →
        ((3 / 4 : ℝ) * Real.cos r + (1 / 4 : ℝ) * Real.cos (3 * r)) * logStar (v 0) +
        ((3 / 4 : ℝ) * Real.sin r + (1 / 4 : ℝ) * Real.sin (3 * r)) * logStar (v 1) +
        ((Real.sqrt 3 / 2) * Real.sin r) * logStar (v 2) = logStar c := by
      intro r hcr
      have hd1 := hasDerivAt_logCurve_mulSlantHelixExample r
      have hT_r : mulTangent mulSlantHelixExample (ofReal r) =
          ![ofReal ((3 / 4 : ℝ) * Real.cos r + (1 / 4 : ℝ) * Real.cos (3 * r)),
            ofReal ((3 / 4 : ℝ) * Real.sin r + (1 / 4 : ℝ) * Real.sin (3 * r)),
            ofReal ((Real.sqrt 3 / 2) * Real.sin r)] := by
        apply toEuclidean.injective
        rw [mulTangent_def, toEuclidean_vecMulStarDeriv
          (by rw [logStar_ofReal]; exact hd1.differentiableAt), logStar_ofReal, hd1.deriv]
        ext i; fin_cases i <;> simp [toEuclidean_apply, logStar_ofReal]
      have h1 := congrArg logStar hcr
      rw [hT_r, logStar_innerStar, Fin.sum_univ_three] at h1
      simpa [logStar_ofReal] using h1
    have heq0 := htan_pt 0
      (hc _ (hmem_pt 0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
    have heqp3 := htan_pt (Real.pi / 3)
      (hc _ (hmem_pt (Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
    have heqm3 := htan_pt (-Real.pi / 3)
      (hc _ (hmem_pt (-Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
    have heqp4 := htan_pt (Real.pi / 4)
      (hc _ (hmem_pt (Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
    have h3p3 : 3 * (Real.pi / 3) = Real.pi := by ring
    have h3m3 : 3 * (-Real.pi / 3) = -Real.pi := by ring
    have h3p4 : 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
    rw [h3p3] at heqp3
    rw [h3m3] at heqm3
    rw [h3p4, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four] at heqp4
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, neg_div,
      Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi, Real.sin_pi,
      Real.cos_neg, Real.sin_neg] at heq0 heqp3 heqm3
    ring_nf at heq0 heqp3 heqm3 heqp4
    rw [Real.sq_sqrt (by norm_num)] at heqp3 heqm3
    have hv0 : logStar (v 0) = 0 := by linarith
    have hv12 : Real.sqrt 3 * logStar (v 1) + 2 * logStar (v 2) = 0 := by linarith
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hv2 : logStar (v 2) = 0 := by
      have h1 : Real.sqrt 2 * (2 * logStar (v 1) + Real.sqrt 3 * logStar (v 2)) = 0 := by
        linear_combination 4 * heqp4 - 4 * heq0 + (4 - Real.sqrt 2) * hv0
      have h2 : 2 * logStar (v 1) + Real.sqrt 3 * logStar (v 2) = 0 :=
        (mul_eq_zero.mp h1).resolve_left hsq2
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination 2 * hv12 - Real.sqrt 3 * h2 + logStar (v 2) * h3
    have hv1 : logStar (v 1) = 0 := by
      have h1 : Real.sqrt 3 * logStar (v 1) = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left hsq3
    have hunit_v := (isUnitStar_iff_sum_sq v).mp hv
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hunit_v
    norm_num at hunit_v

end SlantHelixStrictnessExample

end Papers.arxiv_2403_11282
